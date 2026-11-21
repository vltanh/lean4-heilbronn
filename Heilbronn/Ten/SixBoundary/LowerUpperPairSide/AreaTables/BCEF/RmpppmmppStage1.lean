module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_EF/rmpppmmpp-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpppmmppStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(837293/1000000)), ((21139/200000),(571579/1000000)), ((415693/1000000),(881577/1000000)), ((83193/200000),(907/1000)), ((21139/200000),(293619/500000)), ((83193/200000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((229693/1000000),(7533/10000)), ((119863/1000000),(667273/1000000)), ((247149/1000000),(907/1000)), ((101793/200000),(907/1000)), ((159939/200000),(1)), ((119863/1000000),(373919/500000))]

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
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (1,3,7) true,
   Bracket.fact (2,4,7) true, Bracket.fact (2,4,8) false, Bracket.fact (3,5,8) false,
   Bracket.fact (0,7,9) true, Bracket.fact (4,8,9) true, Bracket.fact (1,7,9) false,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (0,2,8) true,
   Bracket.fact (4,7,9) true, Bracket.fact (0,2,7) true, Bracket.fact (5,7,9) true,
   Bracket.fact (3,5,7) true, Bracket.fact (0,8,9) false, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(116807/200000)⟩, ⟨areaIndex (2,4,9),false,(204033821081/250000000000)⟩, ⟨areaIndex (1,5,9),false,(97334773741/100000000000)⟩,
   ⟨areaIndex (1,4,9),false,(178861/200000)⟩, ⟨areaIndex (1,4,5),false,(293619/500000)⟩, ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩,
   ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,3,4),false,(178861/200000)⟩, ⟨areaIndex (1,2,9),false,(145058510779/250000000000)⟩,
   ⟨areaIndex (1,2,8),false,(351862487/500000000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩,
   ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,5),false,(258424945803/500000000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩,
   ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,3,4),false,(84884049911/100000000000)⟩, ⟨areaIndex (0,2,9),false,(347/500)⟩,
   ⟨areaIndex (0,2,4),false,(846296644443/1000000000000)⟩, ⟨areaIndex (0,1,9),false,(33113522151/40000000000)⟩, ⟨areaIndex (0,1,4),false,(584690171087/1000000000000)⟩,
   ⟨areaIndex (0,1,3),false,(877136057353/1000000000000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,9),true,(279/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(279/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,5,9),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(279/1000)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,9),true,(279/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(83193/200000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,9),true,(347/500)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩,
   ⟨areaIndex (1,3,8),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(83193/200000)⟩,
   ⟨areaIndex (1,3,4),true,(347/500)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(279/1000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,5,9),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(93/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(279/1000)⟩, ⟨areaIndex (0,2,9),true,(279/1000)⟩,
   ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(21139/200000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (116807/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (204033821081/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (97334773741/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (178861/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (293619/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,9) false false
      [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3])] (140788110957/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (198034073/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (178861/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,9) true false
      [((1),[2, 13]), ((-1),[1, 13])] (145058510779/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,8) true false
      [((1),[2, 11]), ((-1),[1, 11])] (351862487/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (387941/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (1,2,3) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.1
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (258424945803/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (787137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (84884049911/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (0,2,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.acs_ceiling
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (846296644443/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (33113522151/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (584690171087/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (877136057353/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (83193/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (83193/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (21139/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (1,3,4) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨1,2,3,4,9⟩

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨1,3,4,7,8⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨4,0,1,3,5⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨4,1,2,8,9⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨5,0,1,3,4⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .six 0 7 1 4 5 9

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .six 1 4 0 3 7 9

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .six 1 4 0 3 8 9

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 1 4 3 5 8 9

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 3 5 2 4 8 9

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 4 9 1 2 3 8

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .affine (0,1,3,7)

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .affine (0,2,4,7)

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (0,4,8,9)

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (1,2,4,7)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (1,3,4,8)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (2,3,4,8)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (2,4,8,9)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (4,5,8,9)

def clause19 : Clause := [(relation19.index facts false).getD []]

def terms20 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause20 : Clause := [(terms20.index facts).getD []]

theorem clause20_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause20).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms20 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms20,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms21 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause21 : Clause := [(terms21.index facts).getD []]

theorem clause21_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause21).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms21 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms21,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation22 : Relation := .fan (0,1,9) 7

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .fan (0,4,9) 8

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .fan (1,2,4) 7

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .fan (1,3,8) 7

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .fan (2,4,5) 7

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .fan (2,4,9) 8

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .fan (2,5,8) 7

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .fan (3,4,7) 8

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .fan (4,7,9) 8

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .plucker ⟨0,1,4,5,9⟩

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .plucker ⟨3,1,2,4,9⟩

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .plucker ⟨4,1,2,3,8⟩

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .six 0 7 1 3 4 9

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .six 2 4 3 5 8 9

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .six 2 7 1 3 4 9

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .six 3 8 1 2 4 9

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .affine (1,4,8,9)

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .plucker ⟨3,2,5,8,9⟩

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .six 0 7 2 3 4 5

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .fan (1,8,9) 7

def clause41 : Clause := [(relation41.index facts false).getD []]

def terms42 : SignedPoly := [((-1),[(1,2,8),(2,5,8)]), ((-1023/1000),[(1,2,8)]), ((1023/1000),[(1,2,5)])]

def clause42 : Clause := [(terms42.index facts).getD []]

theorem clause42_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause42).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms42 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 2) (b := 1) (c := 0) (d := 5) (e := 8) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms42,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation43 : Relation := .fan (0,2,9) 7

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .fan (2,5,9) 7

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .plucker ⟨4,1,2,3,9⟩

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .six 2 5 1 3 4 9

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .affine (0,2,3,7)

def clause47 : Clause := [(relation47.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   clause20_holds S hs,
   clause21_holds S hs,
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   clause42_holds S hs,
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[7, 49, 33],⟨areaIndex (1,3,8),false,(141661/200000)⟩⟩, .regular ⟨.polynomial 1,[59, 51, 56, 55, 4],⟨areaIndex (1,2,3),true,(101183/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[56, 49, 54, 51, 1],⟨areaIndex (1,4,7),true,(25833/250000)⟩⟩, .regular ⟨.polynomial 3,[76, 38, 67, 57, 19],⟨areaIndex (1,4,5),true,(4431/40000)⟩⟩,
   .regular ⟨.polynomial 4,[62, 27, 52, 44, 5],⟨areaIndex (1,4,8),true,(887/8000)⟩⟩, .regular ⟨.polynomial 5,[77, 40, 69, 58, 9],⟨areaIndex (0,3,5),true,(5503/50000)⟩⟩,
   .regular ⟨.polynomial 6,[2, 65, 32, 77, 54, 68, 8],⟨areaIndex (0,4,7),true,(2071/20000)⟩⟩, .regular ⟨.polynomial 7,[36, 80, 66, 61, 72, 4, 10],⟨areaIndex (0,3,7),true,(93907/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[74, 56, 36, 81, 73, 3, 15],⟨areaIndex (0,8,9),true,(94691/1000000)⟩⟩, .regular ⟨.polynomial 9,[40, 57, 37, 5, 39, 4, 16],⟨areaIndex (5,8,9),true,(95219/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[50, 40, 33, 55, 49, 41, 10],⟨areaIndex (2,8,9),true,(125473/1000000)⟩⟩, .regular ⟨.polynomial 11,[9, 34, 62, 50, 67, 43, 14],⟨areaIndex (2,3,8),true,(7911/62500)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(7911/62500)⟩, ⟨areaIndex (2,8,9),true,(125473/1000000)⟩, ⟨areaIndex (5,8,9),true,(95219/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(94691/1000000)⟩, ⟨areaIndex (0,3,7),true,(93907/1000000)⟩, ⟨areaIndex (0,4,7),true,(2071/20000)⟩,
   ⟨areaIndex (0,3,5),true,(5503/50000)⟩, ⟨areaIndex (1,4,8),true,(887/8000)⟩, ⟨areaIndex (1,4,5),true,(4431/40000)⟩,
   ⟨areaIndex (1,4,7),true,(25833/250000)⟩, ⟨areaIndex (1,2,3),true,(101183/1000000)⟩, ⟨areaIndex (1,3,8),false,(141661/200000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[83, 4, 64],⟨areaIndex (0,1,3),true,(279907/1000000)⟩⟩, .regular ⟨.polynomial 13,[82, 6, 54],⟨areaIndex (0,2,4),true,(5791/20000)⟩⟩,
   .regular ⟨.polynomial 14,[77, 5, 37],⟨areaIndex (0,4,9),true,(280691/1000000)⟩⟩, .regular ⟨.polynomial 15,[72, 12, 56],⟨areaIndex (1,2,4),true,(72333/250000)⟩⟩,
   .regular ⟨.polynomial 16,[23, 11, 49],⟨areaIndex (1,3,8),false,(69043/100000)⟩⟩, .regular ⟨.polynomial 17,[5, 57, 50],⟨areaIndex (2,3,4),true,(4884/15625)⟩⟩,
   .regular ⟨.polynomial 18,[58, 7, 41],⟨areaIndex (2,4,9),true,(311473/1000000)⟩⟩, .regular ⟨.polynomial 19,[46, 42, 9],⟨areaIndex (4,5,9),true,(281219/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[55],⟨areaIndex (2,3,5),false,(721/1000)⟩⟩, .regular ⟨.polynomial 21,[3],⟨areaIndex (2,4,5),false,(10741/15625)⟩⟩,
   .regular ⟨.polynomial 21,[64],⟨areaIndex (2,3,4),false,(721/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[44, 75, 15, 94, 91, 78, 66],⟨areaIndex (2,7,9),true,(1409/12500)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(1409/12500)⟩, ⟨areaIndex (2,3,4),false,(721/1000)⟩, ⟨areaIndex (2,4,5),false,(10741/15625)⟩,
   ⟨areaIndex (2,3,5),false,(721/1000)⟩, ⟨areaIndex (4,5,9),true,(281219/1000000)⟩, ⟨areaIndex (2,4,9),true,(311473/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(4884/15625)⟩, ⟨areaIndex (1,3,8),false,(69043/100000)⟩, ⟨areaIndex (1,2,4),true,(72333/250000)⟩,
   ⟨areaIndex (0,4,9),true,(280691/1000000)⟩, ⟨areaIndex (0,2,4),true,(5791/20000)⟩, ⟨areaIndex (0,1,3),true,(279907/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[43, 70, 83, 95, 90, 75, 52],⟨areaIndex (3,7,8),true,(22779/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[42, 1, 84, 94, 19, 70, 55],⟨areaIndex (3,5,7),true,(2781/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[43, 2, 85, 95, 90, 68, 6],⟨areaIndex (4,5,7),true,(143147/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[44, 3, 86, 96, 88, 64, 17],⟨areaIndex (5,7,8),true,(59111/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,0,4, true⟩,[37, 64, 75, 85, 101, 14, 91],⟨areaIndex (0,4,7),true,(30163/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[36, 63, 26, 81, 84, 72, 10],⟨areaIndex (2,7,9),true,(115719/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[37, 63, 25, 81, 102, 24, 94],⟨areaIndex (0,5,8),true,(19023/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[38, 64, 26, 82, 86, 74, 12],⟨areaIndex (2,8,9),true,(161157/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[15, 7, 79, 84, 104, 26, 1],⟨areaIndex (0,5,7),true,(47791/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,1,4, true⟩,[16, 8, 80, 85, 87, 28],⟨areaIndex (1,4,7),true,(21683/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[11, 67, 74, 22, 32, 41],⟨areaIndex (1,3,8),false,(325273/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,4, true⟩,[12, 68, 75, 23, 19, 89],⟨areaIndex (1,4,8),true,(126837/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(126837/1000000)⟩, ⟨areaIndex (1,3,8),false,(325273/500000)⟩, ⟨areaIndex (1,4,7),true,(21683/200000)⟩,
   ⟨areaIndex (0,5,7),true,(47791/500000)⟩, ⟨areaIndex (2,8,9),true,(161157/1000000)⟩, ⟨areaIndex (0,5,8),true,(19023/200000)⟩,
   ⟨areaIndex (2,7,9),true,(115719/1000000)⟩, ⟨areaIndex (0,4,7),true,(30163/250000)⟩, ⟨areaIndex (5,7,8),true,(59111/500000)⟩,
   ⟨areaIndex (4,5,7),true,(143147/1000000)⟩, ⟨areaIndex (3,5,7),true,(2781/20000)⟩, ⟨areaIndex (3,7,8),true,(22779/200000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[15, 10, 74, 80, 110, 23, 108],⟨areaIndex (0,1,7),true,(29277/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[15, 10, 75, 78, 14, 37],⟨areaIndex (3,4,7),false,(9452/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,1,2, true⟩,[39, 61, 6, 78, 48, 46],⟨areaIndex (1,2,8),false,(26607/40000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,9, false⟩,[39, 66, 70, 72, 104, 24, 99],⟨areaIndex (0,8,9),true,(122887/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[40, 67, 71, 73, 69, 64, 62],⟨areaIndex (7,8,9),true,(61309/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[3, 66, 16, 74, 35, 105, 8],⟨areaIndex (0,5,8),true,(96019/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[5, 101, 88],⟨areaIndex (0,1,9),true,(75777/250000)⟩⟩, .regular ⟨.polynomial 23,[106, 3, 66],⟨areaIndex (0,4,9),true,(308887/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[101, 10, 85],⟨areaIndex (1,2,4),true,(58883/200000)⟩⟩, .regular ⟨.polynomial 25,[97, 92, 20],⟨areaIndex (1,3,8),true,(59979/200000)⟩⟩,
   .regular ⟨.polynomial 26,[87, 84, 19],⟨areaIndex (2,4,5),true,(329147/1000000)⟩⟩, .regular ⟨.polynomial 27,[87, 15, 70],⟨areaIndex (2,4,9),true,(347157/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(347157/1000000)⟩, ⟨areaIndex (2,4,5),true,(329147/1000000)⟩, ⟨areaIndex (1,3,8),true,(59979/200000)⟩,
   ⟨areaIndex (1,2,4),true,(58883/200000)⟩, ⟨areaIndex (0,4,9),true,(308887/1000000)⟩, ⟨areaIndex (0,1,9),true,(75777/250000)⟩,
   ⟨areaIndex (0,5,8),true,(96019/1000000)⟩, ⟨areaIndex (7,8,9),true,(61309/500000)⟩, ⟨areaIndex (0,8,9),true,(122887/1000000)⟩,
   ⟨areaIndex (1,2,8),false,(26607/40000)⟩, ⟨areaIndex (3,4,7),false,(9452/15625)⟩, ⟨areaIndex (0,1,7),true,(29277/250000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 28,[86, 84, 20],⟨areaIndex (2,5,8),true,(152111/500000)⟩⟩, .regular ⟨.polynomial 29,[82, 24, 74],⟨areaIndex (3,4,7),true,(59979/200000)⟩⟩,
   .regular ⟨.polynomial 30,[75, 73, 9],⟨areaIndex (4,7,9),true,(154309/500000)⟩⟩, .regular ⟨.polynomial 31,[123, 7, 8, 115, 71],⟨areaIndex (0,5,9),true,(97343/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[7, 102, 107, 106, 55],⟨areaIndex (1,2,3),true,(51393/500000)⟩⟩, .regular ⟨.polynomial 2,[107, 100, 105, 17, 18],⟨areaIndex (1,4,7),true,(3667/31250)⟩⟩,
   .regular ⟨.polynomial 32,[1, 86, 108, 97, 31],⟨areaIndex (1,3,9),true,(4111/40000)⟩⟩, .regular ⟨.polynomial 33,[10, 88, 109, 95, 32],⟨areaIndex (1,4,8),true,(127493/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[110, 115, 88, 19, 1, 27, 59],⟨areaIndex (0,3,7),true,(98213/1000000)⟩⟩, .regular ⟨.polynomial 35,[88, 9, 85, 10, 87, 97, 34],⟨areaIndex (5,8,9),true,(9923/100000)⟩⟩,
   .regular ⟨.polynomial 36,[112, 28, 90, 115, 3, 99, 61],⟨areaIndex (2,3,7),true,(110159/1000000)⟩⟩, .regular ⟨.polynomial 37,[14, 87, 11, 13, 114, 92, 62],⟨areaIndex (2,3,8),true,(78351/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(78351/500000)⟩, ⟨areaIndex (2,3,7),true,(110159/1000000)⟩, ⟨areaIndex (5,8,9),true,(9923/100000)⟩,
   ⟨areaIndex (0,3,7),true,(98213/1000000)⟩, ⟨areaIndex (1,4,8),true,(127493/1000000)⟩, ⟨areaIndex (1,3,9),true,(4111/40000)⟩,
   ⟨areaIndex (1,4,7),true,(3667/31250)⟩, ⟨areaIndex (1,2,3),true,(51393/500000)⟩, ⟨areaIndex (0,5,9),true,(97343/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(154309/500000)⟩, ⟨areaIndex (3,4,7),true,(59979/200000)⟩, ⟨areaIndex (2,5,8),true,(152111/500000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 12,[23, 3, 112],⟨areaIndex (0,1,3),true,(308321/1000000)⟩⟩, .regular ⟨.polynomial 15,[118, 7, 102],⟨areaIndex (1,2,4),true,(18959/62500)⟩⟩,
   .regular ⟨.polynomial 38,[6, 65, 85],⟨areaIndex (1,8,9),false,(168453/250000)⟩⟩, .regular ⟨.polynomial 17,[3, 103, 96],⟨areaIndex (2,3,4),true,(171351/500000)⟩⟩,
   .regular ⟨.polynomial 19,[91, 87, 6],⟨areaIndex (4,5,9),true,(28523/100000)⟩⟩, .regular ⟨.polynomial 21,[1],⟨areaIndex (2,4,5),false,(328649/500000)⟩⟩,
   .regular ⟨.polynomial 21,[19],⟨areaIndex (2,3,4),false,(670853/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[86, 113, 126, 30, 133, 21, 95],⟨areaIndex (3,7,8),true,(58121/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[85, 38, 127, 137, 62, 113, 98],⟨areaIndex (3,5,7),true,(139123/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[86, 39, 128, 138, 133, 22, 4],⟨areaIndex (4,5,7),true,(37601/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[87, 40, 129, 139, 28, 21, 12],⟨areaIndex (5,7,8),true,(124349/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[32, 107, 118, 128, 16, 114, 99],⟨areaIndex (3,7,9),true,(47183/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(47183/500000)⟩, ⟨areaIndex (5,7,8),true,(124349/1000000)⟩, ⟨areaIndex (4,5,7),true,(37601/250000)⟩,
   ⟨areaIndex (3,5,7),true,(139123/1000000)⟩, ⟨areaIndex (3,7,8),true,(58121/500000)⟩, ⟨areaIndex (2,3,4),false,(670853/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(328649/500000)⟩, ⟨areaIndex (4,5,9),true,(28523/100000)⟩, ⟨areaIndex (2,3,4),true,(171351/500000)⟩,
   ⟨areaIndex (1,8,9),false,(168453/250000)⟩, ⟨areaIndex (1,2,4),true,(18959/62500)⟩, ⟨areaIndex (0,1,3),true,(308321/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[79, 22, 18, 124, 127, 115, 24],⟨areaIndex (2,7,9),true,(11943/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[80, 106, 17, 27, 128, 116, 25],⟨areaIndex (2,8,9),true,(44557/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[39, 6, 121, 126, 146, 68, 32],⟨areaIndex (0,5,7),true,(9587/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,1,4, true⟩,[40, 7, 122, 127, 129, 19],⟨areaIndex (1,4,7),true,(58719/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,0,4, true⟩,[13, 35, 122, 123, 149, 139, 32],⟨areaIndex (0,4,7),true,(125107/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[10, 110, 117, 17, 88, 87],⟨areaIndex (1,2,8),false,(656971/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[11, 111, 118, 18, 25, 85],⟨areaIndex (1,3,8),false,(316051/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,4, true⟩,[12, 112, 119, 19, 17, 133],⟨areaIndex (1,4,8),true,(138261/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[13, 113, 120, 20, 13],⟨areaIndex (2,3,8),false,(484853/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[60, 12, 119, 22, 155, 20, 153],⟨areaIndex (0,1,7),true,(120773/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[16, 12, 120, 123, 15, 82],⟨areaIndex (3,4,7),false,(140913/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,9, false⟩,[83, 110, 114, 116, 148, 39, 31],⟨areaIndex (0,8,9),true,(32017/250000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(32017/250000)⟩, ⟨areaIndex (3,4,7),false,(140913/250000)⟩, ⟨areaIndex (0,1,7),true,(120773/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(484853/1000000)⟩, ⟨areaIndex (1,4,8),true,(138261/1000000)⟩, ⟨areaIndex (1,3,8),false,(316051/500000)⟩,
   ⟨areaIndex (1,2,8),false,(656971/1000000)⟩, ⟨areaIndex (0,4,7),true,(125107/1000000)⟩, ⟨areaIndex (1,4,7),true,(58719/500000)⟩,
   ⟨areaIndex (0,5,7),true,(9587/100000)⟩, ⟨areaIndex (2,8,9),true,(44557/250000)⟩, ⟨areaIndex (2,7,9),true,(11943/100000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[84, 111, 115, 117, 12, 33, 106],⟨areaIndex (7,8,9),true,(127551/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[2, 110, 17, 118, 79, 149, 10],⟨areaIndex (0,5,8),true,(3009/31250)⟩⟩,
   .regular ⟨.polynomial 22,[4, 145, 132],⟨areaIndex (0,1,9),true,(306773/1000000)⟩⟩, .regular ⟨.polynomial 23,[150, 3, 110],⟨areaIndex (0,4,9),true,(78517/250000)⟩⟩,
   .regular ⟨.polynomial 24,[145, 12, 129],⟨areaIndex (1,2,4),true,(151719/500000)⟩⟩, .regular ⟨.polynomial 25,[141, 136, 21],⟨areaIndex (1,3,8),true,(151121/500000)⟩⟩,
   .regular ⟨.polynomial 26,[131, 128, 20],⟨areaIndex (2,4,5),true,(84101/250000)⟩⟩, .regular ⟨.polynomial 27,[131, 17, 114],⟨areaIndex (2,4,9),true,(91057/250000)⟩⟩,
   .regular ⟨.polynomial 28,[130, 128, 21],⟨areaIndex (2,5,8),true,(310349/1000000)⟩⟩, .regular ⟨.polynomial 29,[126, 25, 118],⟨areaIndex (3,4,7),true,(151121/500000)⟩⟩,
   .regular ⟨.polynomial 30,[119, 117, 9],⟨areaIndex (4,7,9),true,(313551/1000000)⟩⟩, .regular ⟨.polynomial 31,[167, 7, 8, 159, 115],⟨areaIndex (0,5,9),true,(79/800)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(79/800)⟩, ⟨areaIndex (4,7,9),true,(313551/1000000)⟩, ⟨areaIndex (3,4,7),true,(151121/500000)⟩,
   ⟨areaIndex (2,5,8),true,(310349/1000000)⟩, ⟨areaIndex (2,4,9),true,(91057/250000)⟩, ⟨areaIndex (2,4,5),true,(84101/250000)⟩,
   ⟨areaIndex (1,3,8),true,(151121/500000)⟩, ⟨areaIndex (1,2,4),true,(151719/500000)⟩, ⟨areaIndex (0,4,9),true,(78517/250000)⟩,
   ⟨areaIndex (0,1,9),true,(306773/1000000)⟩, ⟨areaIndex (0,5,8),true,(3009/31250)⟩, ⟨areaIndex (7,8,9),true,(127551/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 1,[7, 41, 151, 150, 99],⟨areaIndex (1,2,3),true,(107041/1000000)⟩⟩, .regular ⟨.polynomial 2,[151, 144, 149, 17, 18],⟨areaIndex (1,4,7),true,(122449/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[1, 130, 152, 141, 31],⟨areaIndex (1,3,9),true,(111047/1000000)⟩⟩, .regular ⟨.polynomial 39,[144, 127, 142, 130, 18],⟨areaIndex (3,5,9),true,(12203/125000)⟩⟩,
   .regular ⟨.polynomial 33,[11, 133, 154, 140, 33],⟨areaIndex (1,4,8),true,(69137/500000)⟩⟩, .regular ⟨.polynomial 34,[155, 160, 133, 19, 2, 24, 104],⟨areaIndex (0,3,7),true,(12533/125000)⟩⟩,
   .regular ⟨.polynomial 40,[38, 27, 137, 171, 11, 0, 81],⟨areaIndex (0,4,7),true,(128337/1000000)⟩⟩, .regular ⟨.polynomial 35,[134, 11, 131, 12, 3, 143, 36],⟨areaIndex (5,8,9),true,(110661/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[158, 31, 136, 161, 5, 145, 107],⟨areaIndex (2,3,7),true,(113899/1000000)⟩⟩, .regular ⟨.polynomial 37,[16, 133, 13, 15, 160, 138, 108],⟨areaIndex (2,3,8),true,(164321/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[24, 4, 158],⟨areaIndex (0,1,3),true,(314037/1000000)⟩⟩, .regular ⟨.polynomial 15,[164, 9, 148],⟨areaIndex (1,2,4),true,(308449/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(308449/1000000)⟩, ⟨areaIndex (0,1,3),true,(314037/1000000)⟩, ⟨areaIndex (2,3,8),true,(164321/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(113899/1000000)⟩, ⟨areaIndex (5,8,9),true,(110661/1000000)⟩, ⟨areaIndex (0,4,7),true,(128337/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(12533/125000)⟩, ⟨areaIndex (1,4,8),true,(69137/500000)⟩, ⟨areaIndex (3,5,9),true,(12203/125000)⟩,
   ⟨areaIndex (1,3,9),true,(111047/1000000)⟩, ⟨areaIndex (1,4,7),true,(122449/1000000)⟩, ⟨areaIndex (1,2,3),true,(107041/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 17,[2, 148, 141],⟨areaIndex (2,3,4),true,(350321/1000000)⟩⟩, .regular ⟨.polynomial 19,[136, 132, 5],⟨areaIndex (4,5,9),true,(296661/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[1],⟨areaIndex (2,4,5),false,(649679/1000000)⟩⟩, .regular ⟨.polynomial 21,[20],⟨areaIndex (2,3,4),false,(165899/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[131, 158, 171, 30, 178, 22, 140],⟨areaIndex (3,7,8),true,(58253/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[130, 40, 172, 182, 107, 158, 13],⟨areaIndex (3,5,7),true,(142423/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[131, 41, 173, 183, 178, 23, 4],⟨areaIndex (4,5,7),true,(152909/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[132, 42, 174, 184, 29, 22, 11],⟨areaIndex (5,7,8),true,(126899/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[38, 152, 163, 173, 17, 159, 144],⟨areaIndex (3,7,9),true,(47777/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[124, 23, 19, 169, 172, 160, 25],⟨areaIndex (2,7,9),true,(24241/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[125, 151, 17, 28, 173, 161, 26],⟨areaIndex (2,8,9),true,(36933/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[40, 6, 166, 171, 191, 113, 33],⟨areaIndex (0,5,7),true,(95993/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(95993/1000000)⟩, ⟨areaIndex (2,8,9),true,(36933/200000)⟩, ⟨areaIndex (2,7,9),true,(24241/200000)⟩,
   ⟨areaIndex (3,7,9),true,(47777/500000)⟩, ⟨areaIndex (5,7,8),true,(126899/1000000)⟩, ⟨areaIndex (4,5,7),true,(152909/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(142423/1000000)⟩, ⟨areaIndex (3,7,8),true,(58253/500000)⟩, ⟨areaIndex (2,3,4),false,(165899/250000)⟩,
   ⟨areaIndex (2,4,5),false,(649679/1000000)⟩, ⟨areaIndex (4,5,9),true,(296661/1000000)⟩, ⟨areaIndex (2,3,4),true,(350321/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,8), 7,1,4, true⟩,[41, 7, 167, 172, 174, 19],⟨areaIndex (1,4,7),true,(2449/20000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[9, 154, 161, 15, 132, 131],⟨areaIndex (1,2,8),false,(655671/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[10, 155, 162, 16, 25, 129],⟨areaIndex (1,3,8),false,(628639/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,4, true⟩,[11, 156, 163, 17, 15, 177],⟨areaIndex (1,4,8),true,(17561/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[12, 157, 164, 18, 12],⟨areaIndex (2,3,8),false,(119399/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[104, 11, 163, 20, 199, 18, 197],⟨areaIndex (0,1,7),true,(121511/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[15, 11, 164, 167, 14, 126],⟨areaIndex (3,4,7),false,(111443/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,9, false⟩,[127, 154, 158, 160, 192, 39, 31],⟨areaIndex (0,8,9),true,(129117/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[128, 155, 159, 161, 11, 33, 150],⟨areaIndex (7,8,9),true,(64263/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[2, 154, 16, 162, 123, 193, 9],⟨areaIndex (0,5,8),true,(48173/500000)⟩⟩,
   .regular ⟨.polynomial 22,[4, 189, 176],⟨areaIndex (0,1,9),true,(307511/1000000)⟩⟩, .regular ⟨.polynomial 23,[194, 3, 154],⟨areaIndex (0,4,9),true,(315117/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(315117/1000000)⟩, ⟨areaIndex (0,1,9),true,(307511/1000000)⟩, ⟨areaIndex (0,5,8),true,(48173/500000)⟩,
   ⟨areaIndex (7,8,9),true,(64263/500000)⟩, ⟨areaIndex (0,8,9),true,(129117/1000000)⟩, ⟨areaIndex (3,4,7),false,(111443/200000)⟩,
   ⟨areaIndex (0,1,7),true,(121511/1000000)⟩, ⟨areaIndex (2,3,8),false,(119399/250000)⟩, ⟨areaIndex (1,4,8),true,(17561/125000)⟩,
   ⟨areaIndex (1,3,8),false,(628639/1000000)⟩, ⟨areaIndex (1,2,8),false,(655671/1000000)⟩, ⟨areaIndex (1,4,7),true,(2449/20000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 24,[189, 11, 173],⟨areaIndex (1,2,4),true,(6169/20000)⟩⟩, .regular ⟨.polynomial 25,[185, 180, 20],⟨areaIndex (1,3,8),true,(151253/500000)⟩⟩,
   .regular ⟨.polynomial 26,[175, 172, 19],⟨areaIndex (2,4,5),true,(338909/1000000)⟩⟩, .regular ⟨.polynomial 27,[175, 16, 158],⟨areaIndex (2,4,9),true,(74133/200000)⟩⟩,
   .regular ⟨.polynomial 28,[174, 172, 20],⟨areaIndex (2,5,8),true,(312899/1000000)⟩⟩, .regular ⟨.polynomial 29,[170, 24, 162],⟨areaIndex (3,4,7),true,(151253/500000)⟩⟩,
   .regular ⟨.polynomial 30,[163, 161, 9],⟨areaIndex (4,7,9),true,(157263/500000)⟩⟩, .regular ⟨.polynomial 31,[211, 7, 8, 203, 159],⟨areaIndex (0,5,9),true,(49517/500000)⟩⟩,
   .regular ⟨.polynomial 1,[7, 41, 195, 194, 143],⟨areaIndex (1,2,3),true,(11047/100000)⟩⟩, .regular ⟨.polynomial 2,[195, 188, 193, 17, 18],⟨areaIndex (1,4,7),true,(123453/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[1, 174, 196, 185, 30],⟨areaIndex (1,3,9),true,(56371/500000)⟩⟩, .regular ⟨.polynomial 39,[188, 171, 186, 174, 18],⟨areaIndex (3,5,9),true,(24777/250000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(24777/250000)⟩, ⟨areaIndex (1,3,9),true,(56371/500000)⟩, ⟨areaIndex (1,4,7),true,(123453/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(11047/100000)⟩, ⟨areaIndex (0,5,9),true,(49517/500000)⟩, ⟨areaIndex (4,7,9),true,(157263/500000)⟩,
   ⟨areaIndex (3,4,7),true,(151253/500000)⟩, ⟨areaIndex (2,5,8),true,(312899/1000000)⟩, ⟨areaIndex (2,4,9),true,(74133/200000)⟩,
   ⟨areaIndex (2,4,5),true,(338909/1000000)⟩, ⟨areaIndex (1,3,8),true,(151253/500000)⟩, ⟨areaIndex (1,2,4),true,(6169/20000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 34,[198, 203, 176, 18, 1, 41, 147],⟨areaIndex (0,3,7),true,(20197/200000)⟩⟩, .regular ⟨.polynomial 40,[36, 25, 180, 214, 10, 0, 124],⟨areaIndex (0,4,7),true,(130097/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[177, 10, 174, 11, 2, 186, 34],⟨areaIndex (5,8,9),true,(113333/1000000)⟩⟩, .regular ⟨.polynomial 36,[201, 29, 179, 204, 4, 188, 150],⟨areaIndex (2,3,7),true,(115453/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[15, 176, 12, 14, 203, 181, 151],⟨areaIndex (2,3,8),true,(167127/1000000)⟩⟩, .regular ⟨.polynomial 12,[23, 4, 201],⟨areaIndex (0,1,3),true,(39437/125000)⟩⟩,
   .regular ⟨.polynomial 15,[207, 8, 191],⟨areaIndex (1,2,4),true,(309453/1000000)⟩⟩, .regular ⟨.polynomial 17,[2, 191, 184],⟨areaIndex (2,3,4),true,(353127/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[179, 175, 5],⟨areaIndex (4,5,9),true,(299333/1000000)⟩⟩, .regular ⟨.polynomial 21,[1],⟨areaIndex (2,4,5),false,(646873/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[19],⟨areaIndex (2,3,4),false,(661091/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[174, 201, 214, 29, 221, 21, 183],⟨areaIndex (3,7,8),true,(14567/125000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(14567/125000)⟩, ⟨areaIndex (2,3,4),false,(661091/1000000)⟩, ⟨areaIndex (2,4,5),false,(646873/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(299333/1000000)⟩, ⟨areaIndex (2,3,4),true,(353127/1000000)⟩, ⟨areaIndex (1,2,4),true,(309453/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(39437/125000)⟩, ⟨areaIndex (2,3,8),true,(167127/1000000)⟩, ⟨areaIndex (2,3,7),true,(115453/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(113333/1000000)⟩, ⟨areaIndex (0,4,7),true,(130097/1000000)⟩, ⟨areaIndex (0,3,7),true,(20197/200000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[173, 38, 215, 225, 150, 201, 12],⟨areaIndex (3,5,7),true,(143481/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[174, 39, 216, 226, 221, 22, 4],⟨areaIndex (4,5,7),true,(153603/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[175, 40, 217, 227, 28, 21, 11],⟨areaIndex (5,7,8),true,(127641/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[37, 195, 206, 216, 16, 202, 187],⟨areaIndex (3,7,9),true,(479/5000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[167, 22, 18, 212, 215, 203, 24],⟨areaIndex (2,7,9),true,(60937/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[168, 194, 37, 27, 216, 204, 25],⟨areaIndex (2,8,9),true,(93461/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[39, 6, 209, 214, 234, 156, 32],⟨areaIndex (0,5,7),true,(48009/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[8, 196, 203, 14, 174, 173],⟨areaIndex (1,2,8),false,(131043/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[9, 197, 204, 15, 23, 171],⟨areaIndex (1,3,8),false,(627149/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,4, true⟩,[10, 198, 205, 16, 14, 219],⟨areaIndex (1,4,8),true,(70581/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[11, 199, 206, 17, 11],⟨areaIndex (2,3,8),false,(475091/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[146, 10, 205, 19, 241, 17, 239],⟨areaIndex (0,1,7),true,(121699/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(121699/1000000)⟩, ⟨areaIndex (2,3,8),false,(475091/1000000)⟩, ⟨areaIndex (1,4,8),true,(70581/500000)⟩,
   ⟨areaIndex (1,3,8),false,(627149/1000000)⟩, ⟨areaIndex (1,2,8),false,(131043/200000)⟩, ⟨areaIndex (0,5,7),true,(48009/500000)⟩,
   ⟨areaIndex (2,8,9),true,(93461/500000)⟩, ⟨areaIndex (2,7,9),true,(60937/500000)⟩, ⟨areaIndex (3,7,9),true,(479/5000)⟩,
   ⟨areaIndex (5,7,8),true,(127641/1000000)⟩, ⟨areaIndex (4,5,7),true,(153603/1000000)⟩, ⟨areaIndex (3,5,7),true,(143481/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[14, 10, 206, 209, 13, 168],⟨areaIndex (3,4,7),false,(554969/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,9, false⟩,[169, 196, 200, 202, 234, 37, 29],⟨areaIndex (0,8,9),true,(12933/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[170, 197, 201, 203, 10, 31, 192],⟨areaIndex (7,8,9),true,(128721/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[2, 196, 15, 204, 165, 235, 8],⟨areaIndex (0,5,8),true,(24091/250000)⟩⟩,
   .regular ⟨.polynomial 22,[4, 231, 218],⟨areaIndex (0,1,9),true,(307699/1000000)⟩⟩, .regular ⟨.polynomial 23,[236, 3, 196],⟨areaIndex (0,4,9),true,(31533/100000)⟩⟩,
   .regular ⟨.polynomial 25,[226, 221, 18],⟨areaIndex (1,3,8),true,(37817/125000)⟩⟩, .regular ⟨.polynomial 26,[216, 213, 17],⟨areaIndex (2,4,5),true,(339603/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[216, 14, 199],⟨areaIndex (2,4,9),true,(186461/500000)⟩⟩, .regular ⟨.polynomial 28,[215, 213, 18],⟨areaIndex (2,5,8),true,(313641/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[211, 22, 203],⟨areaIndex (3,4,7),true,(37817/125000)⟩⟩, .regular ⟨.polynomial 30,[204, 202, 8],⟨areaIndex (4,7,9),true,(314721/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(314721/1000000)⟩, ⟨areaIndex (3,4,7),true,(37817/125000)⟩, ⟨areaIndex (2,5,8),true,(313641/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(186461/500000)⟩, ⟨areaIndex (2,4,5),true,(339603/1000000)⟩, ⟨areaIndex (1,3,8),true,(37817/125000)⟩,
   ⟨areaIndex (0,4,9),true,(31533/100000)⟩, ⟨areaIndex (0,1,9),true,(307699/1000000)⟩, ⟨areaIndex (0,5,8),true,(24091/250000)⟩,
   ⟨areaIndex (7,8,9),true,(128721/1000000)⟩, ⟨areaIndex (0,8,9),true,(12933/100000)⟩, ⟨areaIndex (3,4,7),false,(554969/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 31,[252, 6, 7, 244, 200],⟨areaIndex (0,5,9),true,(49549/500000)⟩⟩, .regular ⟨.polynomial 1,[30, 38, 236, 235, 184],⟨areaIndex (1,2,3),true,(111181/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[236, 229, 234, 16, 17],⟨areaIndex (1,4,7),true,(61923/500000)⟩⟩, .regular ⟨.polynomial 32,[1, 215, 237, 226, 28],⟨areaIndex (1,3,9),true,(11327/100000)⟩⟩,
   .regular ⟨.polynomial 39,[229, 212, 227, 215, 17],⟨areaIndex (3,5,9),true,(9963/100000)⟩⟩, .regular ⟨.polynomial 34,[239, 244, 217, 17, 1, 39, 188],⟨areaIndex (0,3,7),true,(101303/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[34, 23, 221, 255, 10, 0, 165],⟨areaIndex (0,4,7),true,(13073/100000)⟩⟩, .regular ⟨.polynomial 35,[218, 10, 215, 11, 2, 227, 32],⟨areaIndex (5,8,9),true,(114251/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[242, 27, 220, 245, 4, 229, 191],⟨areaIndex (2,3,7),true,(116027/1000000)⟩⟩, .regular ⟨.polynomial 37,[38, 217, 12, 14, 244, 222, 192],⟨areaIndex (2,3,8),true,(21001/125000)⟩⟩,
   .regular ⟨.polynomial 12,[22, 4, 242],⟨areaIndex (0,1,3),true,(158001/500000)⟩⟩, .regular ⟨.polynomial 15,[248, 8, 232],⟨areaIndex (1,2,4),true,(154923/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(154923/500000)⟩, ⟨areaIndex (0,1,3),true,(158001/500000)⟩, ⟨areaIndex (2,3,8),true,(21001/125000)⟩,
   ⟨areaIndex (2,3,7),true,(116027/1000000)⟩, ⟨areaIndex (5,8,9),true,(114251/1000000)⟩, ⟨areaIndex (0,4,7),true,(13073/100000)⟩,
   ⟨areaIndex (0,3,7),true,(101303/1000000)⟩, ⟨areaIndex (3,5,9),true,(9963/100000)⟩, ⟨areaIndex (1,3,9),true,(11327/100000)⟩,
   ⟨areaIndex (1,4,7),true,(61923/500000)⟩, ⟨areaIndex (1,2,3),true,(111181/1000000)⟩, ⟨areaIndex (0,5,9),true,(49549/500000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 17,[2, 232, 225],⟨areaIndex (2,3,4),true,(44251/125000)⟩⟩, .regular ⟨.polynomial 19,[220, 216, 5],⟨areaIndex (4,5,9),true,(300251/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[1],⟨areaIndex (2,4,5),false,(80749/125000)⟩⟩, .regular ⟨.polynomial 21,[19],⟨areaIndex (2,3,4),false,(660397/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[215, 242, 255, 28, 262, 21, 224],⟨areaIndex (3,7,8),true,(116539/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[214, 36, 256, 266, 191, 242, 12],⟨areaIndex (3,5,7),true,(35963/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[215, 37, 257, 267, 262, 22, 4],⟨areaIndex (4,5,7),true,(153819/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[216, 38, 258, 268, 27, 21, 11],⟨areaIndex (5,7,8),true,(127877/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[36, 236, 247, 257, 16, 243, 228],⟨areaIndex (3,7,9),true,(95877/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[208, 22, 18, 253, 256, 244, 24],⟨areaIndex (2,7,9),true,(122109/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[209, 235, 36, 27, 257, 245, 25],⟨areaIndex (2,8,9),true,(37539/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[38, 6, 250, 255, 275, 197, 31],⟨areaIndex (0,5,7),true,(24007/250000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(24007/250000)⟩, ⟨areaIndex (2,8,9),true,(37539/200000)⟩, ⟨areaIndex (2,7,9),true,(122109/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(95877/1000000)⟩, ⟨areaIndex (5,7,8),true,(127877/1000000)⟩, ⟨areaIndex (4,5,7),true,(153819/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(35963/250000)⟩, ⟨areaIndex (3,7,8),true,(116539/1000000)⟩, ⟨areaIndex (2,3,4),false,(660397/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(80749/125000)⟩, ⟨areaIndex (4,5,9),true,(300251/1000000)⟩, ⟨areaIndex (2,3,4),true,(44251/125000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[8, 237, 244, 14, 215, 214],⟨areaIndex (1,2,8),false,(40943/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[9, 238, 245, 15, 23, 212],⟨areaIndex (1,3,8),false,(626769/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,4, true⟩,[10, 239, 246, 16, 14, 260],⟨areaIndex (1,4,8),true,(28273/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[11, 240, 247, 17, 11],⟨areaIndex (2,3,8),false,(474397/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[187, 10, 246, 19, 282, 17, 280],⟨areaIndex (0,1,7),true,(30441/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[14, 10, 247, 250, 13, 209],⟨areaIndex (3,4,7),false,(55433/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,9, false⟩,[210, 237, 241, 243, 275, 36, 29],⟨areaIndex (0,8,9),true,(64687/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[211, 238, 242, 244, 10, 31, 233],⟨areaIndex (7,8,9),true,(32191/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[2, 237, 15, 245, 206, 276, 8],⟨areaIndex (0,5,8),true,(9637/100000)⟩⟩, .regular ⟨.polynomial 22,[4, 272, 259],⟨areaIndex (0,1,9),true,(76941/250000)⟩⟩,
   .regular ⟨.polynomial 23,[277, 3, 237],⟨areaIndex (0,4,9),true,(157687/500000)⟩⟩, .regular ⟨.polynomial 25,[267, 262, 18],⟨areaIndex (1,3,8),true,(302539/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(302539/1000000)⟩, ⟨areaIndex (0,4,9),true,(157687/500000)⟩, ⟨areaIndex (0,1,9),true,(76941/250000)⟩,
   ⟨areaIndex (0,5,8),true,(9637/100000)⟩, ⟨areaIndex (7,8,9),true,(32191/250000)⟩, ⟨areaIndex (0,8,9),true,(64687/500000)⟩,
   ⟨areaIndex (3,4,7),false,(55433/100000)⟩, ⟨areaIndex (0,1,7),true,(30441/250000)⟩, ⟨areaIndex (2,3,8),false,(474397/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(28273/200000)⟩, ⟨areaIndex (1,3,8),false,(626769/1000000)⟩, ⟨areaIndex (1,2,8),false,(40943/62500)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 26,[257, 254, 17],⟨areaIndex (2,4,5),true,(339819/1000000)⟩⟩, .regular ⟨.polynomial 27,[257, 14, 240],⟨areaIndex (2,4,9),true,(74739/200000)⟩⟩,
   .regular ⟨.polynomial 28,[256, 254, 18],⟨areaIndex (2,5,8),true,(313877/1000000)⟩⟩, .regular ⟨.polynomial 29,[252, 22, 244],⟨areaIndex (3,4,7),true,(302539/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[245, 243, 8],⟨areaIndex (4,7,9),true,(78691/250000)⟩⟩, .regular ⟨.polynomial 31,[293, 6, 7, 285, 241],⟨areaIndex (0,5,9),true,(19823/200000)⟩⟩,
   .regular ⟨.polynomial 1,[30, 38, 277, 276, 225],⟨areaIndex (1,2,3),true,(55707/500000)⟩⟩, .regular ⟨.polynomial 2,[277, 270, 275, 16, 17],⟨areaIndex (1,4,7),true,(123951/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[1, 256, 278, 267, 28],⟨areaIndex (1,3,9),true,(113421/1000000)⟩⟩, .regular ⟨.polynomial 39,[270, 253, 268, 256, 17],⟨areaIndex (3,5,9),true,(1559/15625)⟩⟩,
   .regular ⟨.polynomial 34,[280, 285, 258, 17, 1, 39, 229],⟨areaIndex (0,3,7),true,(25353/250000)⟩⟩, .regular ⟨.polynomial 40,[34, 23, 262, 296, 10, 0, 206],⟨areaIndex (0,4,7),true,(130933/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(130933/1000000)⟩, ⟨areaIndex (0,3,7),true,(25353/250000)⟩, ⟨areaIndex (3,5,9),true,(1559/15625)⟩,
   ⟨areaIndex (1,3,9),true,(113421/1000000)⟩, ⟨areaIndex (1,4,7),true,(123951/1000000)⟩, ⟨areaIndex (1,2,3),true,(55707/500000)⟩,
   ⟨areaIndex (0,5,9),true,(19823/200000)⟩, ⟨areaIndex (4,7,9),true,(78691/250000)⟩, ⟨areaIndex (3,4,7),true,(302539/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(313877/1000000)⟩, ⟨areaIndex (2,4,9),true,(74739/200000)⟩, ⟨areaIndex (2,4,5),true,(339819/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 35,[259, 10, 256, 11, 2, 268, 32],⟨areaIndex (5,8,9),true,(114531/1000000)⟩⟩, .regular ⟨.polynomial 36,[283, 27, 261, 286, 4, 270, 232],⟨areaIndex (2,3,7),true,(4649/40000)⟩⟩,
   .regular ⟨.polynomial 37,[38, 258, 12, 14, 285, 263, 233],⟨areaIndex (2,3,8),true,(168311/1000000)⟩⟩, .regular ⟨.polynomial 12,[22, 4, 283],⟨areaIndex (0,1,3),true,(19761/62500)⟩⟩,
   .regular ⟨.polynomial 15,[289, 8, 273],⟨areaIndex (1,2,4),true,(309951/1000000)⟩⟩, .regular ⟨.polynomial 17,[2, 273, 266],⟨areaIndex (2,3,4),true,(354311/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[261, 257, 5],⟨areaIndex (4,5,9),true,(300531/1000000)⟩⟩, .regular ⟨.polynomial 21,[1],⟨areaIndex (2,4,5),false,(645689/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[19],⟨areaIndex (2,3,4),false,(660181/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[254, 35, 296, 306, 231, 282, 11],⟨areaIndex (3,5,7),true,(35989/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[255, 36, 297, 307, 302, 21, 3],⟨areaIndex (4,5,7),true,(30777/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[256, 37, 298, 308, 26, 20, 10],⟨areaIndex (5,7,8),true,(2559/20000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(2559/20000)⟩, ⟨areaIndex (4,5,7),true,(30777/200000)⟩, ⟨areaIndex (3,5,7),true,(35989/250000)⟩,
   ⟨areaIndex (2,3,4),false,(660181/1000000)⟩, ⟨areaIndex (2,4,5),false,(645689/1000000)⟩, ⟨areaIndex (4,5,9),true,(300531/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(354311/1000000)⟩, ⟨areaIndex (1,2,4),true,(309951/1000000)⟩, ⟨areaIndex (0,1,3),true,(19761/62500)⟩,
   ⟨areaIndex (2,3,8),true,(168311/1000000)⟩, ⟨areaIndex (2,3,7),true,(4649/40000)⟩, ⟨areaIndex (5,8,9),true,(114531/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[35, 276, 287, 297, 15, 283, 268],⟨areaIndex (3,7,9),true,(95899/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[248, 21, 17, 293, 296, 284, 23],⟨areaIndex (2,7,9),true,(122189/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,4, false⟩,[249, 275, 35, 26, 262, 258],⟨areaIndex (0,4,8),false,(534213/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[250, 276, 36, 27, 298, 286, 25],⟨areaIndex (2,8,9),true,(187957/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,4,5, true⟩,[251, 277, 37, 28, 248, 244],⟨areaIndex (4,5,8),false,(48509/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[39, 48, 292, 297, 317, 239, 32],⟨areaIndex (0,5,7),true,(96031/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[9, 279, 286, 15, 257, 256],⟨areaIndex (1,2,8),false,(655049/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[10, 280, 287, 16, 24, 254],⟨areaIndex (1,3,8),false,(78331/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,4, true⟩,[11, 281, 288, 17, 15, 302],⟨areaIndex (1,4,8),true,(141427/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[12, 282, 289, 18, 12],⟨areaIndex (2,3,8),false,(474181/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[229, 12, 288, 20, 324, 18, 322],⟨areaIndex (0,1,7),true,(60893/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[15, 12, 289, 292, 14, 251],⟨areaIndex (3,4,7),false,(554127/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(554127/1000000)⟩, ⟨areaIndex (0,1,7),true,(60893/500000)⟩, ⟨areaIndex (2,3,8),false,(474181/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(141427/1000000)⟩, ⟨areaIndex (1,3,8),false,(78331/125000)⟩, ⟨areaIndex (1,2,8),false,(655049/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(96031/1000000)⟩, ⟨areaIndex (4,5,8),false,(48509/125000)⟩, ⟨areaIndex (2,8,9),true,(187957/1000000)⟩,
   ⟨areaIndex (0,4,8),false,(534213/1000000)⟩, ⟨areaIndex (2,7,9),true,(122189/1000000)⟩, ⟨areaIndex (3,7,9),true,(95899/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,0,9, false⟩,[252, 279, 283, 285, 317, 37, 30],⟨areaIndex (0,8,9),true,(129383/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[253, 280, 284, 286, 12, 32, 275],⟨areaIndex (7,8,9),true,(64387/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[2, 279, 57, 287, 248, 318, 8],⟨areaIndex (0,5,8),true,(96371/1000000)⟩⟩, .regular ⟨.polynomial 22,[4, 314, 301],⟨areaIndex (0,1,9),true,(153893/500000)⟩⟩,
   .regular ⟨.polynomial 23,[319, 3, 279],⟨areaIndex (0,4,9),true,(315383/1000000)⟩⟩, .regular ⟨.polynomial 26,[298, 295, 18],⟨areaIndex (2,4,5),true,(67977/200000)⟩⟩,
   .regular ⟨.polynomial 27,[298, 14, 281],⟨areaIndex (2,4,9),true,(373957/1000000)⟩⟩, .regular ⟨.polynomial 28,[297, 295, 19],⟨areaIndex (2,5,8),true,(6279/20000)⟩⟩,
   .regular ⟨.polynomial 30,[285, 283, 6],⟨areaIndex (4,7,9),true,(157387/500000)⟩⟩, .regular ⟨.polynomial 31,[333, 4, 5, 325, 281],⟨areaIndex (0,5,9),true,(1239/12500)⟩⟩,
   .regular ⟨.polynomial 1,[29, 37, 317, 316, 265],⟨areaIndex (1,2,3),true,(111479/1000000)⟩⟩, .regular ⟨.polynomial 2,[317, 310, 315, 14, 15],⟨areaIndex (1,4,7),true,(7749/62500)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(7749/62500)⟩, ⟨areaIndex (1,2,3),true,(111479/1000000)⟩, ⟨areaIndex (0,5,9),true,(1239/12500)⟩,
   ⟨areaIndex (4,7,9),true,(157387/500000)⟩, ⟨areaIndex (2,5,8),true,(6279/20000)⟩, ⟨areaIndex (2,4,9),true,(373957/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(67977/200000)⟩, ⟨areaIndex (0,4,9),true,(315383/1000000)⟩, ⟨areaIndex (0,1,9),true,(153893/500000)⟩,
   ⟨areaIndex (0,5,8),true,(96371/1000000)⟩, ⟨areaIndex (7,8,9),true,(64387/500000)⟩, ⟨areaIndex (0,8,9),true,(129383/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 32,[1, 296, 318, 307, 27],⟨areaIndex (1,3,9),true,(28367/250000)⟩⟩, .regular ⟨.polynomial 39,[310, 293, 308, 296, 15],⟨areaIndex (3,5,9),true,(49911/500000)⟩⟩,
   .regular ⟨.polynomial 34,[320, 325, 298, 15, 1, 38, 269],⟨areaIndex (0,3,7),true,(101447/1000000)⟩⟩, .regular ⟨.polynomial 40,[33, 21, 302, 336, 9, 0, 246],⟨areaIndex (0,4,7),true,(131001/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[299, 9, 296, 10, 2, 308, 31],⟨areaIndex (5,8,9),true,(114621/1000000)⟩⟩, .regular ⟨.polynomial 36,[323, 27, 301, 326, 4, 310, 272],⟨areaIndex (2,3,7),true,(29073/250000)⟩⟩,
   .regular ⟨.polynomial 37,[37, 298, 11, 54, 325, 303, 273],⟨areaIndex (2,3,8),true,(168411/1000000)⟩⟩, .regular ⟨.polynomial 12,[20, 4, 323],⟨areaIndex (0,1,3),true,(316233/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[329, 8, 313],⟨areaIndex (1,2,4),true,(9687/31250)⟩⟩, .regular ⟨.polynomial 17,[2, 313, 306],⟨areaIndex (2,3,4),true,(354411/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[301, 297, 5],⟨areaIndex (4,5,9),true,(300621/1000000)⟩⟩, .regular ⟨.polynomial 21,[1],⟨areaIndex (2,4,5),false,(645589/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(645589/1000000)⟩, ⟨areaIndex (4,5,9),true,(300621/1000000)⟩, ⟨areaIndex (2,3,4),true,(354411/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(9687/31250)⟩, ⟨areaIndex (0,1,3),true,(316233/1000000)⟩, ⟨areaIndex (2,3,8),true,(168411/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(29073/250000)⟩, ⟨areaIndex (5,8,9),true,(114621/1000000)⟩, ⟨areaIndex (0,4,7),true,(131001/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(101447/1000000)⟩, ⟨areaIndex (3,5,9),true,(49911/500000)⟩, ⟨areaIndex (1,3,9),true,(28367/250000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 21,[18],⟨areaIndex (2,3,4),false,(132023/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[294, 35, 336, 346, 271, 322, 11],⟨areaIndex (3,5,7),true,(143989/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[295, 36, 337, 347, 342, 20, 3],⟨areaIndex (4,5,7),true,(76953/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[296, 37, 338, 348, 24, 19, 10],⟨areaIndex (5,7,8),true,(127973/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[33, 316, 327, 337, 15, 323, 308],⟨areaIndex (3,7,9),true,(19181/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[288, 61, 17, 333, 336, 324, 22],⟨areaIndex (2,7,9),true,(122217/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[289, 315, 33, 66, 337, 325, 23],⟨areaIndex (2,8,9),true,(94023/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[35, 86, 330, 335, 355, 277, 28],⟨areaIndex (0,5,7),true,(3001/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[7, 317, 324, 13, 295, 294],⟨areaIndex (1,2,8),false,(655037/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[8, 318, 325, 14, 22, 292],⟨areaIndex (1,3,8),false,(156653/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,4, true⟩,[9, 319, 326, 15, 13, 340],⟨areaIndex (1,4,8),true,(28289/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[10, 320, 327, 16, 10],⟨areaIndex (2,3,8),false,(94823/200000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(94823/200000)⟩, ⟨areaIndex (1,4,8),true,(28289/200000)⟩, ⟨areaIndex (1,3,8),false,(156653/250000)⟩,
   ⟨areaIndex (1,2,8),false,(655037/1000000)⟩, ⟨areaIndex (0,5,7),true,(3001/31250)⟩, ⟨areaIndex (2,8,9),true,(94023/500000)⟩,
   ⟨areaIndex (2,7,9),true,(122217/1000000)⟩, ⟨areaIndex (3,7,9),true,(19181/200000)⟩, ⟨areaIndex (5,7,8),true,(127973/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(76953/500000)⟩, ⟨areaIndex (3,5,7),true,(143989/1000000)⟩, ⟨areaIndex (2,3,4),false,(132023/200000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[267, 10, 326, 18, 362, 16, 360],⟨areaIndex (0,1,7),true,(60897/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[13, 10, 327, 330, 12, 289],⟨areaIndex (3,4,7),false,(554063/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,9, false⟩,[290, 317, 321, 323, 355, 33, 28],⟨areaIndex (0,8,9),true,(64693/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[291, 318, 322, 324, 10, 30, 313],⟨areaIndex (7,8,9),true,(128777/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[2, 317, 95, 325, 286, 356, 8],⟨areaIndex (0,5,8),true,(24093/250000)⟩⟩, .regular ⟨.polynomial 22,[4, 352, 339],⟨areaIndex (0,1,9),true,(153897/500000)⟩⟩,
   .regular ⟨.polynomial 23,[357, 3, 317],⟨areaIndex (0,4,9),true,(157693/500000)⟩⟩, .regular ⟨.polynomial 26,[336, 333, 16],⟨areaIndex (2,4,5),true,(169953/500000)⟩⟩,
   .regular ⟨.polynomial 27,[336, 13, 319],⟨areaIndex (2,4,9),true,(187023/500000)⟩⟩, .regular ⟨.polynomial 28,[335, 333, 17],⟨areaIndex (2,5,8),true,(313973/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[323, 321, 6],⟨areaIndex (4,7,9),true,(314777/1000000)⟩⟩, .regular ⟨.polynomial 31,[371, 4, 5, 363, 319],⟨areaIndex (0,5,9),true,(49561/500000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(49561/500000)⟩, ⟨areaIndex (4,7,9),true,(314777/1000000)⟩, ⟨areaIndex (2,5,8),true,(313973/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(187023/500000)⟩, ⟨areaIndex (2,4,5),true,(169953/500000)⟩, ⟨areaIndex (0,4,9),true,(157693/500000)⟩,
   ⟨areaIndex (0,1,9),true,(153897/500000)⟩, ⟨areaIndex (0,5,8),true,(24093/250000)⟩, ⟨areaIndex (7,8,9),true,(128777/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(64693/500000)⟩, ⟨areaIndex (3,4,7),false,(554063/1000000)⟩, ⟨areaIndex (0,1,7),true,(60897/500000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 1,[27, 35, 355, 354, 303],⟨areaIndex (1,2,3),true,(223/2000)⟩⟩, .regular ⟨.polynomial 2,[355, 348, 353, 14, 15],⟨areaIndex (1,4,7),true,(61997/500000)⟩⟩,
   .regular ⟨.polynomial 32,[1, 334, 356, 345, 25],⟨areaIndex (1,3,9),true,(56741/500000)⟩⟩, .regular ⟨.polynomial 39,[348, 331, 346, 334, 15],⟨areaIndex (3,5,9),true,(19967/200000)⟩⟩,
   .regular ⟨.polynomial 34,[358, 363, 336, 15, 1, 36, 307],⟨areaIndex (0,3,7),true,(50729/500000)⟩⟩, .regular ⟨.polynomial 40,[31, 21, 340, 374, 9, 0, 284],⟨areaIndex (0,4,7),true,(131023/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[337, 9, 334, 10, 2, 346, 29],⟨areaIndex (5,8,9),true,(2293/20000)⟩⟩, .regular ⟨.polynomial 36,[361, 25, 339, 364, 4, 348, 310],⟨areaIndex (2,3,7),true,(23263/200000)⟩⟩,
   .regular ⟨.polynomial 37,[35, 336, 11, 92, 363, 341, 311],⟨areaIndex (2,3,8),true,(42111/250000)⟩⟩, .regular ⟨.polynomial 12,[20, 4, 361],⟨areaIndex (0,1,3),true,(79063/250000)⟩⟩,
   .regular ⟨.polynomial 15,[367, 8, 351],⟨areaIndex (1,2,4),true,(154997/500000)⟩⟩, .regular ⟨.polynomial 17,[2, 351, 344],⟨areaIndex (2,3,4),true,(88611/250000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(88611/250000)⟩, ⟨areaIndex (1,2,4),true,(154997/500000)⟩, ⟨areaIndex (0,1,3),true,(79063/250000)⟩,
   ⟨areaIndex (2,3,8),true,(42111/250000)⟩, ⟨areaIndex (2,3,7),true,(23263/200000)⟩, ⟨areaIndex (5,8,9),true,(2293/20000)⟩,
   ⟨areaIndex (0,4,7),true,(131023/1000000)⟩, ⟨areaIndex (0,3,7),true,(50729/500000)⟩, ⟨areaIndex (3,5,9),true,(19967/200000)⟩,
   ⟨areaIndex (1,3,9),true,(56741/500000)⟩, ⟨areaIndex (1,4,7),true,(61997/500000)⟩, ⟨areaIndex (1,2,3),true,(223/2000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 19,[339, 335, 5],⟨areaIndex (4,5,9),true,(6013/20000)⟩⟩, .regular ⟨.polynomial 21,[1],⟨areaIndex (2,4,5),false,(161389/250000)⟩⟩,
   .regular ⟨.polynomial 21,[18],⟨areaIndex (2,3,4),false,(330047/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[332, 33, 374, 384, 309, 360, 11],⟨areaIndex (3,5,7),true,(71999/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[333, 34, 375, 385, 380, 20, 3],⟨areaIndex (4,5,7),true,(153913/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[334, 35, 376, 386, 24, 19, 10],⟨areaIndex (5,7,8),true,(127981/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[33, 354, 365, 375, 15, 361, 346],⟨areaIndex (3,7,9),true,(95907/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[326, 99, 17, 371, 374, 362, 22],⟨areaIndex (2,7,9),true,(61113/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[327, 353, 33, 104, 375, 363, 23],⟨areaIndex (2,8,9),true,(47019/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[6, 354, 361, 12, 332, 331],⟨areaIndex (1,2,8),false,(655033/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[7, 355, 362, 13, 21, 329],⟨areaIndex (1,3,8),false,(626601/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,4, true⟩,[8, 356, 363, 14, 12, 377],⟨areaIndex (1,4,8),true,(141451/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(141451/1000000)⟩, ⟨areaIndex (1,3,8),false,(626601/1000000)⟩, ⟨areaIndex (1,2,8),false,(655033/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(47019/250000)⟩, ⟨areaIndex (2,7,9),true,(61113/500000)⟩, ⟨areaIndex (3,7,9),true,(95907/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(127981/1000000)⟩, ⟨areaIndex (4,5,7),true,(153913/1000000)⟩, ⟨areaIndex (3,5,7),true,(71999/500000)⟩,
   ⟨areaIndex (2,3,4),false,(330047/500000)⟩, ⟨areaIndex (2,4,5),false,(161389/250000)⟩, ⟨areaIndex (4,5,9),true,(6013/20000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[9, 357, 364, 15, 9],⟨areaIndex (2,3,8),false,(237047/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[304, 9, 363, 17, 399, 15, 397],⟨areaIndex (0,1,7),true,(30449/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[326, 353, 357, 359, 305, 12],⟨areaIndex (2,5,8),false,(594177/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[327, 354, 358, 360, 8, 28, 349],⟨areaIndex (7,8,9),true,(64389/500000)⟩⟩,
   .regular ⟨.polynomial 41,[375, 374, 0],⟨areaIndex (1,8,9),true,(157389/500000)⟩⟩, .regular ⟨.polynomial 26,[370, 367, 12],⟨areaIndex (2,4,5),true,(339913/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[370, 9, 353],⟨areaIndex (2,4,9),true,(93519/250000)⟩⟩, .regular ⟨.polynomial 28,[369, 367, 13],⟨areaIndex (2,5,8),true,(313981/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[357, 355, 4],⟨areaIndex (4,7,9),true,(157389/500000)⟩⟩, .regular ⟨.polynomial 1,[22, 30, 388, 387, 336],⟨areaIndex (1,2,3),true,(55753/500000)⟩⟩,
   .regular ⟨.polynomial 2,[388, 381, 386, 10, 11],⟨areaIndex (1,4,7),true,(123997/1000000)⟩⟩, .regular ⟨.polynomial 32,[1, 367, 389, 378, 20],⟨areaIndex (1,3,9),true,(56743/500000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(56743/500000)⟩, ⟨areaIndex (1,4,7),true,(123997/1000000)⟩, ⟨areaIndex (1,2,3),true,(55753/500000)⟩,
   ⟨areaIndex (4,7,9),true,(157389/500000)⟩, ⟨areaIndex (2,5,8),true,(313981/1000000)⟩, ⟨areaIndex (2,4,9),true,(93519/250000)⟩,
   ⟨areaIndex (2,4,5),true,(339913/1000000)⟩, ⟨areaIndex (1,8,9),true,(157389/500000)⟩, ⟨areaIndex (7,8,9),true,(64389/500000)⟩,
   ⟨areaIndex (2,5,8),false,(594177/1000000)⟩, ⟨areaIndex (0,1,7),true,(30449/250000)⟩, ⟨areaIndex (2,3,8),false,(237047/500000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 39,[381, 364, 379, 367, 11],⟨areaIndex (3,5,9),true,(312/3125)⟩⟩, .regular ⟨.polynomial 34,[391, 396, 369, 11, 1, 31, 340],⟨areaIndex (0,3,7),true,(50731/500000)⟩⟩,
   .regular ⟨.polynomial 40,[26, 54, 373, 407, 8, 0, 317],⟨areaIndex (0,4,7),true,(13103/100000)⟩⟩, .regular ⟨.polynomial 35,[370, 8, 367, 9, 2, 379, 24],⟨areaIndex (5,8,9),true,(114659/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[394, 20, 372, 397, 4, 381, 343],⟨areaIndex (2,3,7),true,(58161/500000)⟩⟩, .regular ⟨.polynomial 37,[30, 369, 10, 125, 396, 374, 344],⟨areaIndex (2,3,8),true,(33691/200000)⟩⟩,
   .regular ⟨.polynomial 12,[16, 4, 394],⟨areaIndex (0,1,3),true,(158129/500000)⟩⟩, .regular ⟨.polynomial 15,[400, 8, 384],⟨areaIndex (1,2,4),true,(309997/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[2, 384, 377],⟨areaIndex (2,3,4),true,(70891/200000)⟩⟩, .regular ⟨.polynomial 19,[372, 368, 5],⟨areaIndex (4,5,9),true,(300659/1000000)⟩⟩,
   .support 42 ⟨areaIndex (1,2,8), areaIndex (2,5,8), areaIndex (1,2,5), (1023/1000)⟩ [402, 19] ⟨areaIndex (1,2,5),true,(116951/1000000)⟩, .regular ⟨.polynomial 21,[2],⟨areaIndex (2,4,5),false,(129109/200000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(129109/200000)⟩, ⟨areaIndex (1,2,5),true,(116951/1000000)⟩, ⟨areaIndex (4,5,9),true,(300659/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(70891/200000)⟩, ⟨areaIndex (1,2,4),true,(309997/1000000)⟩, ⟨areaIndex (0,1,3),true,(158129/500000)⟩,
   ⟨areaIndex (2,3,8),true,(33691/200000)⟩, ⟨areaIndex (2,3,7),true,(58161/500000)⟩, ⟨areaIndex (5,8,9),true,(114659/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(13103/100000)⟩, ⟨areaIndex (0,3,7),true,(50731/500000)⟩, ⟨areaIndex (3,5,9),true,(312/3125)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 21,[18],⟨areaIndex (2,3,4),false,(660087/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[366, 29, 408, 418, 343, 394, 12],⟨areaIndex (3,5,7),true,(72001/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[367, 30, 409, 419, 414, 20, 4],⟨areaIndex (4,5,7),true,(30783/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[368, 31, 410, 420, 58, 19, 11],⟨areaIndex (5,7,8),true,(127983/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[30, 388, 399, 409, 16, 395, 380],⟨areaIndex (3,7,9),true,(23977/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[360, 133, 18, 405, 408, 396, 22],⟨areaIndex (2,7,9),true,(122229/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[361, 387, 30, 138, 409, 397, 23],⟨areaIndex (2,8,9),true,(94043/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[6, 388, 395, 13, 21, 362],⟨areaIndex (1,3,8),false,(626597/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,4, true⟩,[7, 389, 396, 14, 12, 410],⟨areaIndex (1,4,8),true,(141453/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[8, 390, 397, 15, 8],⟨areaIndex (2,3,8),false,(474087/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[337, 8, 396, 17, 432, 15, 430],⟨areaIndex (0,1,7),true,(121797/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[359, 386, 390, 392, 338, 11],⟨areaIndex (2,5,8),false,(23767/40000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(23767/40000)⟩, ⟨areaIndex (0,1,7),true,(121797/1000000)⟩, ⟨areaIndex (2,3,8),false,(474087/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(141453/1000000)⟩, ⟨areaIndex (1,3,8),false,(626597/1000000)⟩, ⟨areaIndex (2,8,9),true,(94043/500000)⟩,
   ⟨areaIndex (2,7,9),true,(122229/1000000)⟩, ⟨areaIndex (3,7,9),true,(23977/250000)⟩, ⟨areaIndex (5,7,8),true,(127983/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(30783/200000)⟩, ⟨areaIndex (3,5,7),true,(72001/500000)⟩, ⟨areaIndex (2,3,4),false,(660087/1000000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 22,[1, 419, 406],⟨areaIndex (0,1,9),true,(307797/1000000)⟩⟩, .regular ⟨.polynomial 43,[430, 420, 7],⟨areaIndex (0,2,9),true,(308229/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[403, 400, 11],⟨areaIndex (2,4,5),true,(67983/200000)⟩⟩, .regular ⟨.polynomial 27,[403, 8, 386],⟨areaIndex (2,4,9),true,(187043/500000)⟩⟩,
   .regular ⟨.polynomial 28,[402, 400, 12],⟨areaIndex (2,5,8),true,(313983/1000000)⟩⟩, .regular ⟨.polynomial 44,[403, 11, 387],⟨areaIndex (2,5,9),true,(308229/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[22, 30, 421, 420, 369],⟨areaIndex (1,2,3),true,(27877/250000)⟩⟩, .regular ⟨.polynomial 2,[421, 414, 419, 10, 11],⟨areaIndex (1,4,7),true,(61999/500000)⟩⟩,
   .regular ⟨.polynomial 32,[1, 400, 422, 411, 19],⟨areaIndex (1,3,9),true,(7093/62500)⟩⟩, .regular ⟨.polynomial 39,[414, 397, 412, 400, 11],⟨areaIndex (3,5,9),true,(99841/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[373, 21, 26, 402, 424],⟨areaIndex (2,4,9),false,(809063/1000000)⟩⟩, .regular ⟨.polynomial 34,[425, 430, 403, 12, 2, 32, 374],⟨areaIndex (0,3,7),true,(101463/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(101463/1000000)⟩, ⟨areaIndex (2,4,9),false,(809063/1000000)⟩, ⟨areaIndex (3,5,9),true,(99841/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(7093/62500)⟩, ⟨areaIndex (1,4,7),true,(61999/500000)⟩, ⟨areaIndex (1,2,3),true,(27877/250000)⟩,
   ⟨areaIndex (2,5,9),true,(308229/1000000)⟩, ⟨areaIndex (2,5,8),true,(313983/1000000)⟩, ⟨areaIndex (2,4,9),true,(187043/500000)⟩,
   ⟨areaIndex (2,4,5),true,(67983/200000)⟩, ⟨areaIndex (0,2,9),true,(308229/1000000)⟩, ⟨areaIndex (0,1,9),true,(307797/1000000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 40,[27, 88, 407, 441, 9, 0, 351],⟨areaIndex (0,4,7),true,(131033/1000000)⟩⟩, .regular ⟨.polynomial 35,[404, 9, 401, 10, 3, 413, 24],⟨areaIndex (5,8,9),true,(57331/500000)⟩⟩,
   .regular ⟨.polynomial 46,[377, 353, 406, 27, 5, 11, 428],⟨areaIndex (2,5,9),false,(857841/1000000)⟩⟩, .regular ⟨.polynomial 36,[429, 21, 407, 432, 6, 416, 378],⟨areaIndex (2,3,7),true,(4653/40000)⟩⟩,
   .regular ⟨.polynomial 37,[32, 404, 12, 160, 431, 409, 379],⟨areaIndex (2,3,8),true,(168459/1000000)⟩⟩, .regular ⟨.polynomial 12,[18, 5, 429],⟨areaIndex (0,1,3),true,(15813/50000)⟩⟩,
   .regular ⟨.polynomial 47,[447, 6, 2],⟨areaIndex (0,2,3),true,(77697/250000)⟩⟩, .regular ⟨.polynomial 13,[448, 6, 420],⟨areaIndex (0,2,4),true,(317033/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[437, 12, 421],⟨areaIndex (1,2,4),true,(154999/500000)⟩⟩, .regular ⟨.polynomial 17,[4, 421, 414],⟨areaIndex (2,3,4),true,(354459/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[422, 11, 405],⟨areaIndex (2,8,9),false,(623063/1000000)⟩⟩, .regular ⟨.polynomial 19,[410, 406, 9],⟨areaIndex (4,5,9),true,(150331/500000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(150331/500000)⟩, ⟨areaIndex (2,8,9),false,(623063/1000000)⟩, ⟨areaIndex (2,3,4),true,(354459/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(154999/500000)⟩, ⟨areaIndex (0,2,4),true,(317033/1000000)⟩, ⟨areaIndex (0,2,3),true,(77697/250000)⟩,
   ⟨areaIndex (0,1,3),true,(15813/50000)⟩, ⟨areaIndex (2,3,8),true,(168459/1000000)⟩, ⟨areaIndex (2,3,7),true,(4653/40000)⟩,
   ⟨areaIndex (2,5,9),false,(857841/1000000)⟩, ⟨areaIndex (5,8,9),true,(57331/500000)⟩, ⟨areaIndex (0,4,7),true,(131033/1000000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 21,[2],⟨areaIndex (2,4,5),false,(645541/1000000)⟩⟩, .regular ⟨.polynomial 21,[22],⟨areaIndex (2,3,4),false,(132017/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[393, 166, 18, 438, 441, 429, 22],⟨areaIndex (2,7,9),true,(12223/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[394, 420, 30, 171, 442, 430, 23],⟨areaIndex (2,8,9),true,(18809/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,9, true⟩,[391, 411, 59, 31, 27, 400],⟨areaIndex (0,8,9),false,(617391/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,4, true⟩,[3, 422, 429, 12, 8, 443],⟨areaIndex (1,4,8),true,(70727/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[4, 423, 430, 13, 4],⟨areaIndex (2,3,8),false,(94817/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,4, false⟩,[6, 40, 429, 432, 409, 455],⟨areaIndex (0,4,7),false,(117811/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[7, 41, 430, 433, 6, 392],⟨areaIndex (3,4,7),false,(277017/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[8, 42, 431, 434, 372, 428],⟨areaIndex (3,5,7),false,(59133/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[9, 43, 432, 435, 9],⟨areaIndex (4,5,7),false,(459541/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(459541/1000000)⟩, ⟨areaIndex (3,5,7),false,(59133/125000)⟩, ⟨areaIndex (3,4,7),false,(277017/500000)⟩,
   ⟨areaIndex (0,4,7),false,(117811/200000)⟩, ⟨areaIndex (2,3,8),false,(94817/200000)⟩, ⟨areaIndex (1,4,8),true,(70727/500000)⟩,
   ⟨areaIndex (0,8,9),false,(617391/1000000)⟩, ⟨areaIndex (2,8,9),true,(18809/100000)⟩, ⟨areaIndex (2,7,9),true,(12223/100000)⟩,
   ⟨areaIndex (2,3,4),false,(132017/200000)⟩, ⟨areaIndex (2,4,5),false,(645541/1000000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(15813/50000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,7),true,(121797/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(77697/250000)⟩, ⟨areaIndex (0,2,4),true,(317033/1000000)⟩, ⟨areaIndex (0,2,4),false,(846296644443/1000000000000)⟩,
   ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,9),true,(308229/1000000)⟩,
   ⟨areaIndex (0,2,9),false,(347/500)⟩, ⟨areaIndex (0,3,4),true,(279/1000)⟩, ⟨areaIndex (0,3,4),false,(84884049911/100000000000)⟩,
   ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,3,7),true,(101463/1000000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,9),true,(93/1000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),false,(258424945803/500000000000)⟩, ⟨areaIndex (0,4,7),true,(131033/1000000)⟩, ⟨areaIndex (0,4,7),false,(117811/200000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,8),false,(534213/1000000)⟩, ⟨areaIndex (0,4,9),true,(157693/500000)⟩,
   ⟨areaIndex (0,5,7),true,(3001/31250)⟩, ⟨areaIndex (0,5,8),true,(24093/250000)⟩, ⟨areaIndex (0,5,9),true,(49561/500000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,8,9),false,(617391/1000000)⟩, ⟨areaIndex (1,2,3),true,(27877/250000)⟩,
   ⟨areaIndex (1,2,4),true,(154999/500000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,8),true,(279/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,3,4),true,(347/500)⟩,
   ⟨areaIndex (1,3,5),true,(83193/200000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,8),true,(302539/1000000)⟩, ⟨areaIndex (1,3,9),true,(7093/62500)⟩, ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩,
   ⟨areaIndex (1,4,5),false,(293619/500000)⟩, ⟨areaIndex (1,4,7),true,(61999/500000)⟩, ⟨areaIndex (1,4,8),true,(70727/500000)⟩,
   ⟨areaIndex (1,4,9),true,(347/500)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,4),true,(354459/1000000)⟩, ⟨areaIndex (2,3,4),false,(132017/200000)⟩, ⟨areaIndex (2,3,5),true,(83193/200000)⟩,
   ⟨areaIndex (2,3,5),false,(721/1000)⟩, ⟨areaIndex (2,3,7),true,(4653/40000)⟩, ⟨areaIndex (2,3,8),true,(168459/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(94817/200000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(67983/200000)⟩,
   ⟨areaIndex (2,4,5),false,(645541/1000000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,9),true,(187043/500000)⟩, ⟨areaIndex (2,4,9),false,(809063/1000000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
   ⟨areaIndex (2,5,8),true,(313983/1000000)⟩, ⟨areaIndex (2,5,8),false,(23767/40000)⟩, ⟨areaIndex (2,5,9),true,(308229/1000000)⟩,
   ⟨areaIndex (2,5,9),false,(857841/1000000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(12223/100000)⟩,
   ⟨areaIndex (2,8,9),true,(18809/100000)⟩, ⟨areaIndex (2,8,9),false,(623063/1000000)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩,
   ⟨areaIndex (3,4,5),false,(116807/200000)⟩, ⟨areaIndex (3,4,7),false,(277017/500000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,5,7),false,(59133/125000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,9),true,(99841/1000000)⟩, ⟨areaIndex (3,7,9),true,(23977/250000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,5,7),false,(459541/1000000)⟩, ⟨areaIndex (4,5,8),false,(48509/125000)⟩, ⟨areaIndex (4,5,9),true,(150331/500000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(157389/500000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(57331/500000)⟩]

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
  have hsub : exported.all (state32.contains) = true := by decide +kernel
  intro e he
  exact hb33 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpppmmppStage1
