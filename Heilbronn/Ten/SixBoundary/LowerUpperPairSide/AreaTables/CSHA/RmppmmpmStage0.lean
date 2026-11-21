module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage CS_HA/rmppmmpm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSHA.RmppmmpmStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((25743/200000),(294227/500000)), ((53369/500000),(201211/500000)), ((479979/1000000),(414613/500000)), ((606769/1000000),(907/1000)), ((40027/125000),(101709/125000)), ((75843/125000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((122289/250000),(82921/100000)), ((211119/1000000),(629471/1000000)), ((53369/500000),(557657/1000000)), ((357307/1000000),(420077/500000)), ((206407/250000),(1)), ((45309/125000),(724949/1000000))]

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
   Bracket.fact (1,7,8) true, Bracket.fact (2,7,8) true, Bracket.fact (7,8,9) false,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) false,
   Bracket.fact (5,7,9) true, Bracket.fact (5,8,9) true, Bracket.fact (0,2,7) true,
   Bracket.fact (0,2,8) true, Bracket.fact (4,7,9) true, Bracket.fact (3,5,7) true,
   Bracket.fact (4,8,9) true, Bracket.fact (3,5,8) true, Bracket.fact (1,5,7) false,
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true,
   Bracket.fact (0,4,8) true, Bracket.fact (1,3,7) false, Bracket.fact (2,4,7) false,
   Bracket.fact (0,7,9) true, Bracket.fact (1,7,9) false, Bracket.fact (0,4,7) false,
   Bracket.fact (1,4,7) false, Bracket.fact (0,8,9) false, Bracket.fact (1,8,9) false,
   Bracket.fact (1,3,8) true, Bracket.fact (1,4,8) true, Bracket.fact (2,4,8) true]

def seeds : List Endpoint :=
  [⟨areaIndex (2,7,9),false,(44253835873/125000000000)⟩, ⟨areaIndex (2,5,9),false,(867981296071/1000000000000)⟩, ⟨areaIndex (2,5,7),false,(651363861109/1000000000000)⟩,
   ⟨areaIndex (2,4,9),false,(635841027087/1000000000000)⟩, ⟨areaIndex (2,4,5),false,(51236793989/62500000000)⟩, ⟨areaIndex (2,3,5),false,(955361953/1000000000)⟩,
   ⟨areaIndex (2,3,4),false,(664926041/1000000000)⟩, ⟨areaIndex (1,5,9),false,(485320803181/500000000000)⟩, ⟨areaIndex (1,4,9),false,(50992637649/62500000000)⟩,
   ⟨areaIndex (1,3,9),false,(15200192823/31250000000)⟩, ⟨areaIndex (1,3,5),false,(495036683/500000000)⟩, ⟨areaIndex (1,2,3),false,(81912077/125000000)⟩,
   ⟨areaIndex (0,5,9),false,(174257/200000)⟩, ⟨areaIndex (0,4,5),false,(17723505213/25000000000)⟩, ⟨areaIndex (0,3,5),false,(174257/200000)⟩,
   ⟨areaIndex (0,2,9),false,(347/500)⟩, ⟨areaIndex (0,2,3),false,(213150156349/250000000000)⟩, ⟨areaIndex (0,1,9),false,(64338259089/100000000000)⟩,
   ⟨areaIndex (0,1,3),false,(179160979603/250000000000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,5,9),true,(347/500)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(279/1000)⟩,
   ⟨areaIndex (2,4,9),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(40027/125000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,5,9),true,(347/500)⟩,
   ⟨areaIndex (1,5,8),true,(93/1000)⟩, ⟨areaIndex (1,5,7),true,(279/1000)⟩, ⟨areaIndex (1,3,9),true,(279/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(12134933369/20000000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,5,9),true,(279/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(279/1000)⟩,
   ⟨areaIndex (0,4,9),true,(3573777207/15625000000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(279/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(9522127443/62500000000)⟩, ⟨areaIndex (0,2,4),true,(192982911799/500000000000)⟩,
   ⟨areaIndex (0,1,9),true,(279/1000)⟩, ⟨areaIndex (0,1,8),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,7,9) false false
      [((-1),[8, 13]), ((1),[2, 13]), ((1),[9, 12]), ((-1),[2, 9])] (44253835873/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (867981296071/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,7) false false
      [((1),[2, 9]), ((1),[5, 8]), ((-1),[2, 5])] (651363861109/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (635841027087/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (51236793989/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (955361953/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (664926041/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (485320803181/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (50992637649/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,9) false false
      [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3])] (15200192823/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (495036683/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,3) true false
      [((1),[2, 3]), ((-1),[1, 3])] (81912077/125000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (174257/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (17723505213/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (174257/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (0,2,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.acs_ceiling
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (213150156349/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (64338259089/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (179160979603/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (40027/125000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (12134933369/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,9) false true
      [((1),[4, 13]), ((-1),[0, 4]), ((-1),[12]), ((1),[0, 12])] (3573777207/15625000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (9522127443/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (192982911799/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .plucker ⟨0,4,5,7,9⟩

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨2,0,1,3,4⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨2,3,5,7,9⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨5,0,1,2,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨5,2,3,4,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨5,2,7,8,9⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨9,0,1,5,7⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨9,2,3,4,5⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 0 1 2 5 7 9

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 0 4 2 5 7 8

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 0 7 1 3 5 9

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 0 8 1 2 3 5

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 0 8 2 3 4 5

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 0 8 2 4 5 9

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 1 7 2 3 4 5

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 1 9 0 2 5 7

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 2 4 0 1 7 9

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .six 3 5 0 2 4 8

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .six 4 8 0 1 5 9

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .affine (0,1,7,9)

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .affine (0,2,3,7)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (0,2,7,9)

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .affine (0,3,5,8)

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (0,5,8,9)

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (1,4,7,9)

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (2,4,5,8)

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .affine (2,4,7,9)

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .affine (2,5,7,8)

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

def terms33 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms34 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms34 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms34,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms35 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms36 : SignedPoly := [((-10137/20000),[]), ((-1),[(1,5,9)]), ((1),[(5,7,8)]), ((1),[(7,8,9)])]

def clause36 : Clause := [(terms36.index facts).getD []]

theorem clause36_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause36).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms36 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 1 9 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms36,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms37 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(3,7,8)]), ((1),[(5,7,8)])]

def clause37 : Clause := [(terms37.index facts).getD []]

theorem clause37_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause37).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms37 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 3 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms37,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms38 : SignedPoly := [((-10137/20000),[]), ((-1),[(2,5,9)]), ((1),[(5,7,8)]), ((1),[(7,8,9)])]

def clause38 : Clause := [(terms38.index facts).getD []]

theorem clause38_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause38).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms38 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 9 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms38,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation39 : Relation := .fan (0,1,9) 7

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .fan (0,3,5) 8

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .fan (0,5,7) 8

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .fan (0,5,9) 8

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .fan (1,2,3) 7

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .fan (1,5,7) 8

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .fan (2,3,4) 7

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .fan (2,3,8) 7

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .fan (2,5,7) 8

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .plucker ⟨1,0,3,5,9⟩

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .plucker ⟨2,1,3,5,7⟩

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .plucker ⟨3,1,2,4,5⟩

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .plucker ⟨4,0,2,3,8⟩

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .plucker ⟨5,0,2,7,8⟩

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .plucker ⟨5,1,2,8,9⟩

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .plucker ⟨9,0,1,3,5⟩

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .six 2 5 0 1 7 9

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .six 2 5 0 3 4 8

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .six 2 5 0 3 7 8

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .six 2 5 0 3 8 9

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .six 2 7 0 1 5 9

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .six 7 9 0 2 3 5

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .six 7 9 2 3 4 5

def clause61 : Clause := [(relation61.index facts false).getD []]

def relation62 : Relation := .affine (0,4,5,8)

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .affine (0,5,7,8)

def clause63 : Clause := [(relation63.index facts false).getD []]

def relation64 : Relation := .affine (1,2,3,7)

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .affine (1,5,7,8)

def clause65 : Clause := [(relation65.index facts false).getD []]

def relation66 : Relation := .fan (0,2,3) 7

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .plucker ⟨3,0,2,4,5⟩

def clause67 : Clause := [(relation67.index facts false).getD []]

def relation68 : Relation := .six 1 3 2 5 7 8

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .affine (2,3,7,8)

def clause69 : Clause := [(relation69.index facts false).getD []]

def relation70 : Relation := .fan (1,3,5) 8

def clause70 : Clause := [(relation70.index facts true).getD []]

def relation71 : Relation := .fan (1,5,9) 7

def clause71 : Clause := [(relation71.index facts false).getD []]

def relation72 : Relation := .fan (2,4,5) 8

def clause72 : Clause := [(relation72.index facts true).getD []]

def relation73 : Relation := .plucker ⟨5,1,2,7,8⟩

def clause73 : Clause := [(relation73.index facts true).getD []]

def relation74 : Relation := .plucker ⟨5,2,4,7,8⟩

def clause74 : Clause := [(relation74.index facts true).getD []]

def relation75 : Relation := .six 0 3 2 5 7 8

def clause75 : Clause := [(relation75.index facts true).getD []]

def relation76 : Relation := .six 4 8 1 2 3 5

def clause76 : Clause := [(relation76.index facts true).getD []]

def relation77 : Relation := .affine (1,3,5,8)

def clause77 : Clause := [(relation77.index facts true).getD []]

def relation78 : Relation := .affine (1,4,5,8)

def clause78 : Clause := [(relation78.index facts true).getD []]

def relation79 : Relation := .affine (1,5,7,9)

def clause79 : Clause := [(relation79.index facts true).getD []]

def relation80 : Relation := .fan (1,8,9) 7

def clause80 : Clause := [(relation80.index facts false).getD []]

def relation81 : Relation := .six 1 8 3 4 5 9

def clause81 : Clause := [(relation81.index facts true).getD []]

def relation82 : Relation := .six 7 9 0 1 3 5

def clause82 : Clause := [(relation82.index facts true).getD []]

def relation83 : Relation := .plucker ⟨5,0,2,3,4⟩

def clause83 : Clause := [(relation83.index facts false).getD []]

def relation84 : Relation := .plucker ⟨7,0,1,5,9⟩

def clause84 : Clause := [(relation84.index facts false).getD []]

def relation85 : Relation := .plucker ⟨9,1,3,4,5⟩

def clause85 : Clause := [(relation85.index facts true).getD []]

def relation86 : Relation := .plucker ⟨7,1,2,5,8⟩

def clause86 : Clause := [(relation86.index facts false).getD []]

def relation87 : Relation := .plucker ⟨7,2,3,5,9⟩

def clause87 : Clause := [(relation87.index facts true).getD []]

def relation88 : Relation := .affine (2,3,5,8)

def clause88 : Clause := [(relation88.index facts true).getD []]

def relation89 : Relation := .plucker ⟨7,1,2,3,5⟩

def clause89 : Clause := [(relation89.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   clause32_holds S hs,
   clause33_holds S hs,
   clause34_holds S hs,
   clause35_holds S hs,
   clause36_holds S hs,
   clause37_holds S hs,
   clause38_holds S hs,
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation86 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation87 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation88 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation89 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[53, 47, 51, 50, 12],⟨areaIndex (0,4,7),true,(5151/50000)⟩⟩, .regular ⟨.polynomial 1,[61, 44, 60, 47, 19],⟨areaIndex (1,2,5),true,(1796/15625)⟩⟩,
   .regular ⟨.polynomial 2,[62, 38, 58, 48, 18],⟨areaIndex (1,2,4),true,(156733/1000000)⟩⟩, .regular ⟨.polynomial 3,[37, 30, 36, 32, 8],⟨areaIndex (2,7,9),true,(23679/250000)⟩⟩,
   .regular ⟨.polynomial 4,[47, 38, 46, 39, 15],⟨areaIndex (3,5,7),true,(92301/500000)⟩⟩, .regular ⟨.polynomial 5,[40, 30, 38, 31, 11],⟨areaIndex (3,5,9),true,(110073/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[65, 33, 54, 4, 13],⟨areaIndex (0,2,5),true,(99533/1000000)⟩⟩, .regular ⟨.polynomial 7,[39, 1, 34, 33, 12],⟨areaIndex (4,5,9),true,(104451/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[43, 28, 36, 3, 10],⟨areaIndex (3,5,8),true,(31361/250000)⟩⟩, .regular ⟨.polynomial 9,[37, 28, 36, 29, 11],⟨areaIndex (5,8,9),true,(22473/200000)⟩⟩,
   .regular ⟨.polynomial 10,[58, 47, 57, 48, 27],⟨areaIndex (5,7,9),true,(28129/200000)⟩⟩, .regular ⟨.polynomial 11,[44, 3, 38, 36, 14],⟨areaIndex (3,5,9),true,(116783/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(116783/1000000)⟩, ⟨areaIndex (5,7,9),true,(28129/200000)⟩, ⟨areaIndex (5,8,9),true,(22473/200000)⟩,
   ⟨areaIndex (3,5,8),true,(31361/250000)⟩, ⟨areaIndex (4,5,9),true,(104451/1000000)⟩, ⟨areaIndex (0,2,5),true,(99533/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(110073/1000000)⟩, ⟨areaIndex (3,5,7),true,(92301/500000)⟩, ⟨areaIndex (2,7,9),true,(23679/250000)⟩,
   ⟨areaIndex (1,2,4),true,(156733/1000000)⟩, ⟨areaIndex (1,2,5),true,(1796/15625)⟩, ⟨areaIndex (0,4,7),true,(5151/50000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[41, 69, 1, 72, 8, 71, 13],⟨areaIndex (0,1,7),true,(57449/500000)⟩⟩, .regular ⟨.polynomial 13,[42, 65, 33, 69, 41, 12, 26],⟨areaIndex (2,7,8),true,(20149/200000)⟩⟩,
   .regular ⟨.polynomial 14,[57, 61, 2, 1, 55, 64, 21],⟨areaIndex (0,3,7),true,(152153/1000000)⟩⟩, .regular ⟨.polynomial 15,[61, 64, 50, 73, 13, 69, 25],⟨areaIndex (0,2,8),true,(102193/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[52, 65, 42, 0, 51, 68, 20],⟨areaIndex (0,3,8),true,(60987/500000)⟩⟩, .regular ⟨.polynomial 17,[9, 1, 44, 69, 47, 66, 21],⟨areaIndex (0,8,9),true,(123401/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[54, 58, 44, 63, 50, 60, 23],⟨areaIndex (1,4,7),true,(60851/500000)⟩⟩, .regular ⟨.polynomial 19,[12, 56, 48, 76, 69, 63, 26],⟨areaIndex (0,2,7),true,(116463/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[57, 76, 67, 17, 77, 51, 23],⟨areaIndex (0,1,7),true,(15023/125000)⟩⟩, .regular ⟨.polynomial 21,[77, 12, 73, 56, 5, 47, 35],⟨areaIndex (2,4,8),true,(70277/500000)⟩⟩,
   .regular ⟨.polynomial 22,[81, 43, 60, 74, 79, 45, 34],⟨areaIndex (1,4,8),true,(113783/1000000)⟩⟩, .regular ⟨.polynomial 23,[2, 70, 60],⟨areaIndex (0,1,9),true,(38273/125000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(38273/125000)⟩, ⟨areaIndex (1,4,8),true,(113783/1000000)⟩, ⟨areaIndex (2,4,8),true,(70277/500000)⟩,
   ⟨areaIndex (0,1,7),true,(15023/125000)⟩, ⟨areaIndex (0,2,7),true,(116463/1000000)⟩, ⟨areaIndex (1,4,7),true,(60851/500000)⟩,
   ⟨areaIndex (0,8,9),true,(123401/1000000)⟩, ⟨areaIndex (0,3,8),true,(60987/500000)⟩, ⟨areaIndex (0,2,8),true,(102193/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(152153/1000000)⟩, ⟨areaIndex (2,7,8),true,(20149/200000)⟩, ⟨areaIndex (0,1,7),true,(57449/500000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[4, 9, 58],⟨areaIndex (0,2,3),true,(22601/62500)⟩⟩, .regular ⟨.polynomial 25,[5, 72, 21],⟨areaIndex (0,2,9),true,(304179/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[9, 75, 17],⟨areaIndex (0,3,5),true,(170209/500000)⟩⟩, .regular ⟨.polynomial 27,[76, 9, 17],⟨areaIndex (0,5,9),true,(164383/500000)⟩⟩,
   .regular ⟨.polynomial 28,[9, 65, 50],⟨areaIndex (1,4,9),true,(153851/500000)⟩⟩, .regular ⟨.polynomial 29,[7, 57, 52],⟨areaIndex (2,4,5),true,(163277/500000)⟩⟩,
   .regular ⟨.polynomial 30,[61, 26, 52],⟨areaIndex (2,4,9),true,(70179/250000)⟩⟩, .regular ⟨.polynomial 31,[59, 17, 51],⟨areaIndex (2,5,7),true,(57349/200000)⟩⟩,
   .regular ⟨.polynomial 32,[78],⟨areaIndex (1,2,5),true,(279/1000)⟩⟩, .regular ⟨.polynomial 33,[86],⟨areaIndex (0,2,5),true,(279/1000)⟩⟩,
   .regular ⟨.polynomial 34,[60],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 35,[71],⟨areaIndex (2,4,5),false,(721/1000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(721/1000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (0,2,5),true,(279/1000)⟩,
   ⟨areaIndex (1,2,5),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(57349/200000)⟩, ⟨areaIndex (2,4,9),true,(70179/250000)⟩,
   ⟨areaIndex (2,4,5),true,(163277/500000)⟩, ⟨areaIndex (1,4,9),true,(153851/500000)⟩, ⟨areaIndex (0,5,9),true,(164383/500000)⟩,
   ⟨areaIndex (0,3,5),true,(170209/500000)⟩, ⟨areaIndex (0,2,9),true,(304179/1000000)⟩, ⟨areaIndex (0,2,3),true,(22601/62500)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,9), 7,1,5, false⟩,[53, 73, 83, 15, 95, 43],⟨areaIndex (1,5,7),false,(676589/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,2,5, false⟩,[54, 74, 84, 16, 3, 4, 38],⟨areaIndex (2,5,7),false,(536393/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,5,9, true⟩,[55, 75, 85, 17, 10, 76],⟨areaIndex (5,7,9),true,(147839/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[54, 35, 86, 19, 94, 75, 64],⟨areaIndex (3,4,7),true,(5041/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[55, 36, 87, 20, 13, 75, 28],⟨areaIndex (3,5,7),true,(112327/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,2, false⟩,[55, 32, 90, 24, 101, 87, 8],⟨areaIndex (1,2,8),true,(34723/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,7,9, false⟩,[56, 33, 91, 25, 89, 66, 3],⟨areaIndex (7,8,9),true,(100677/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[56, 66, 92, 95, 22, 24, 83],⟨areaIndex (1,7,8),true,(4413/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,9, false⟩,[57, 67, 93, 96, 20, 15, 82],⟨areaIndex (1,8,9),true,(357257/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[58, 68, 94, 97, 20, 81, 80],⟨areaIndex (2,3,8),true,(172139/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[59, 69, 95, 98, 26, 77, 14],⟨areaIndex (2,7,8),true,(121493/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,9, false⟩,[60, 70, 96, 99, 21, 16, 74],⟨areaIndex (2,8,9),true,(338009/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(338009/1000000)⟩, ⟨areaIndex (2,7,8),true,(121493/1000000)⟩, ⟨areaIndex (2,3,8),true,(172139/500000)⟩,
   ⟨areaIndex (1,8,9),true,(357257/1000000)⟩, ⟨areaIndex (1,7,8),true,(4413/31250)⟩, ⟨areaIndex (7,8,9),true,(100677/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(34723/250000)⟩, ⟨areaIndex (3,5,7),true,(112327/500000)⟩, ⟨areaIndex (3,4,7),true,(5041/40000)⟩,
   ⟨areaIndex (5,7,9),true,(147839/1000000)⟩, ⟨areaIndex (2,5,7),false,(536393/1000000)⟩, ⟨areaIndex (1,5,7),false,(676589/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[61, 71, 97, 100, 33, 8, 7],⟨areaIndex (3,7,8),true,(14239/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,3,9, true⟩,[12, 69, 5, 88, 90, 37, 73],⟨areaIndex (3,8,9),true,(12353/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[56, 10, 81, 84, 16, 23, 103],⟨areaIndex (0,5,7),true,(28759/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[16, 10, 19, 85, 97, 18],⟨areaIndex (1,2,7),true,(29203/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,9, false⟩,[17, 11, 20, 86, 85, 79],⟨areaIndex (2,7,9),true,(100561/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,2, false⟩,[18, 44, 81, 7, 28, 19],⟨areaIndex (0,2,8),true,(142981/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,8, true⟩,[57, 76, 1, 85, 0, 106, 36],⟨areaIndex (0,7,8),true,(26189/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,1,8, true⟩,[58, 77, 2, 86, 13, 32, 10],⟨areaIndex (1,7,8),true,(76533/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,0,5, true⟩,[18, 76, 9, 84, 22, 5],⟨areaIndex (0,5,8),true,(19647/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,2,4, true⟩,[19, 77, 10, 85, 21, 88],⟨areaIndex (2,4,8),false,(227431/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,2,9, true⟩,[20, 78, 11, 86, 59, 58],⟨areaIndex (2,8,9),false,(314191/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[21, 79, 12, 87, 95, 85, 19],⟨areaIndex (3,4,8),true,(65487/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(65487/500000)⟩, ⟨areaIndex (2,8,9),false,(314191/500000)⟩, ⟨areaIndex (2,4,8),false,(227431/500000)⟩,
   ⟨areaIndex (0,5,8),true,(19647/200000)⟩, ⟨areaIndex (1,7,8),true,(76533/500000)⟩, ⟨areaIndex (0,7,8),true,(26189/250000)⟩,
   ⟨areaIndex (0,2,8),true,(142981/1000000)⟩, ⟨areaIndex (2,7,9),true,(100561/1000000)⟩, ⟨areaIndex (1,2,7),true,(29203/250000)⟩,
   ⟨areaIndex (0,5,7),true,(28759/100000)⟩, ⟨areaIndex (3,8,9),true,(12353/100000)⟩, ⟨areaIndex (3,7,8),true,(14239/100000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[22, 80, 13, 88, 95, 19],⟨areaIndex (3,5,8),true,(39819/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[23, 81, 14, 89, 88, 22],⟨areaIndex (5,8,9),true,(72979/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[63, 23, 9, 30, 122, 121, 38],⟨areaIndex (0,1,7),true,(163427/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,0,1, false⟩,[64, 1, 15, 91, 123, 122, 39],⟨areaIndex (0,1,8),true,(115841/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,1,5, true⟩,[65, 2, 16, 92, 31, 102],⟨areaIndex (1,5,8),true,(60637/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[6, 22, 12, 18, 101, 5, 90],⟨areaIndex (3,4,7),true,(128877/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[86, 23],⟨areaIndex (1,5,9),true,(700527/1000000)⟩⟩, .regular ⟨.polynomial 37,[18, 87],⟨areaIndex (2,3,5),true,(4639/6250)⟩⟩,
   .regular ⟨.polynomial 38,[88, 25],⟨areaIndex (2,5,9),true,(700527/1000000)⟩⟩, .regular ⟨.polynomial 39,[6, 116, 106],⟨areaIndex (0,1,9),true,(349427/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[53, 13, 9],⟨areaIndex (0,3,5),true,(75897/200000)⟩⟩, .regular ⟨.polynomial 41,[14, 16, 91],⟨areaIndex (0,5,7),true,(295991/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(295991/1000000)⟩, ⟨areaIndex (0,3,5),true,(75897/200000)⟩, ⟨areaIndex (0,1,9),true,(349427/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(700527/1000000)⟩, ⟨areaIndex (2,3,5),true,(4639/6250)⟩, ⟨areaIndex (1,5,9),true,(700527/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(128877/1000000)⟩, ⟨areaIndex (1,5,8),true,(60637/500000)⟩, ⟨areaIndex (0,1,8),true,(115841/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(163427/1000000)⟩, ⟨areaIndex (5,8,9),true,(72979/500000)⟩, ⟨areaIndex (3,5,8),true,(39819/250000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 42,[15, 54, 10],⟨areaIndex (0,5,9),true,(183797/500000)⟩⟩, .regular ⟨.polynomial 43,[21, 115, 107],⟨areaIndex (1,2,3),true,(75703/250000)⟩⟩,
   .regular ⟨.polynomial 44,[9, 18, 94],⟨areaIndex (1,5,7),true,(18367/50000)⟩⟩, .regular ⟨.polynomial 45,[109, 106, 9],⟨areaIndex (2,3,4),true,(314877/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[110, 29, 27],⟨areaIndex (2,3,8),true,(356883/1000000)⟩⟩, .regular ⟨.polynomial 47,[105, 30, 97],⟨areaIndex (2,5,7),true,(307493/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[137, 119, 8, 121, 85],⟨areaIndex (0,1,3),true,(122579/500000)⟩⟩, .regular ⟨.polynomial 49,[5, 1, 46, 113, 44],⟨areaIndex (1,2,7),true,(131267/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[114, 11, 113, 2, 45],⟨areaIndex (2,7,9),true,(51679/500000)⟩⟩, .regular ⟨.polynomial 50,[7, 107, 124, 5, 46],⟨areaIndex (1,3,4),true,(241689/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[14, 107, 115, 108, 88],⟨areaIndex (3,5,9),true,(5841/50000)⟩⟩, .regular ⟨.polynomial 51,[139, 23, 135, 7, 25],⟨areaIndex (0,3,4),true,(87757/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(87757/500000)⟩, ⟨areaIndex (3,5,9),true,(5841/50000)⟩, ⟨areaIndex (1,3,4),true,(241689/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(51679/500000)⟩, ⟨areaIndex (1,2,7),true,(131267/1000000)⟩, ⟨areaIndex (0,1,3),true,(122579/500000)⟩,
   ⟨areaIndex (2,5,7),true,(307493/1000000)⟩, ⟨areaIndex (2,3,8),true,(356883/1000000)⟩, ⟨areaIndex (2,3,4),true,(314877/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(18367/50000)⟩, ⟨areaIndex (1,2,3),true,(75703/250000)⟩, ⟨areaIndex (0,5,9),true,(183797/500000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 52,[50, 104, 12, 112, 46],⟨areaIndex (0,5,8),true,(24923/250000)⟩⟩, .regular ⟨.polynomial 53,[52, 23, 18, 113, 86],⟨areaIndex (1,5,8),true,(60987/500000)⟩⟩,
   .regular ⟨.polynomial 7,[56, 3, 17, 112, 51],⟨areaIndex (4,5,9),true,(3559/31250)⟩⟩, .regular ⟨.polynomial 8,[19, 107, 115, 46, 49],⟨areaIndex (3,5,8),true,(4191/25000)⟩⟩,
   .regular ⟨.polynomial 9,[116, 49, 19, 108, 50],⟨areaIndex (5,8,9),true,(147089/1000000)⟩⟩, .regular ⟨.polynomial 54,[19, 6, 16, 130, 96],⟨areaIndex (0,3,9),true,(29543/200000)⟩⟩,
   .regular ⟨.polynomial 11,[123, 3, 21, 115, 93],⟨areaIndex (3,5,9),true,(59559/500000)⟩⟩, .regular ⟨.polynomial 14,[134, 138, 0, 28, 132, 19, 98],⟨areaIndex (0,3,7),true,(163269/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[18, 7, 24, 28, 59, 75, 102],⟨areaIndex (0,2,8),true,(75853/500000)⟩⟩, .regular ⟨.polynomial 18,[17, 18, 119, 13, 63, 135, 58],⟨areaIndex (1,4,7),true,(174469/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[131, 60, 141, 61, 24, 16, 95],⟨areaIndex (0,1,7),true,(7343/40000)⟩⟩, .regular ⟨.polynomial 56,[11, 123, 35, 61, 147, 27, 59],⟨areaIndex (0,3,8),true,(8453/50000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(8453/50000)⟩, ⟨areaIndex (0,1,7),true,(7343/40000)⟩, ⟨areaIndex (1,4,7),true,(174469/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(75853/500000)⟩, ⟨areaIndex (0,3,7),true,(163269/1000000)⟩, ⟨areaIndex (3,5,9),true,(59559/500000)⟩,
   ⟨areaIndex (0,3,9),true,(29543/200000)⟩, ⟨areaIndex (5,8,9),true,(147089/1000000)⟩, ⟨areaIndex (3,5,8),true,(4191/25000)⟩,
   ⟨areaIndex (4,5,9),true,(3559/31250)⟩, ⟨areaIndex (1,5,8),true,(60987/500000)⟩, ⟨areaIndex (0,5,8),true,(24923/250000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 57,[4, 124, 47, 62, 0, 18, 61],⟨areaIndex (0,7,8),true,(3683/31250)⟩⟩, .regular ⟨.polynomial 58,[1, 28, 47, 63, 7, 125, 62],⟨areaIndex (0,8,9),true,(183719/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[157, 17, 25, 18, 28, 20, 105],⟨areaIndex (0,2,7),true,(170311/1000000)⟩⟩, .regular ⟨.polynomial 21,[155, 11, 151, 31, 6, 125, 113],⟨areaIndex (2,4,8),true,(2121/12500)⟩⟩,
   .regular ⟨.polynomial 60,[32, 147, 29, 19, 66, 124, 116],⟨areaIndex (5,7,9),true,(78699/500000)⟩⟩, .regular ⟨.polynomial 61,[25, 0, 127, 20, 71, 125, 66],⟨areaIndex (4,7,9),true,(24681/250000)⟩⟩,
   .regular ⟨.polynomial 23,[7, 149, 139],⟨areaIndex (0,1,9),true,(14783/40000)⟩⟩, .regular ⟨.polynomial 24,[4, 11, 137],⟨areaIndex (0,2,3),true,(21329/50000)⟩⟩,
   .regular ⟨.polynomial 25,[5, 151, 23],⟨areaIndex (0,2,9),true,(366669/1000000)⟩⟩, .regular ⟨.polynomial 26,[9, 20, 17],⟨areaIndex (0,3,5),true,(54549/125000)⟩⟩,
   .regular ⟨.polynomial 62,[158, 21, 129],⟨areaIndex (0,4,5),true,(71423/250000)⟩⟩, .regular ⟨.polynomial 63,[22, 10, 127],⟨areaIndex (0,5,7),true,(77637/250000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(77637/250000)⟩, ⟨areaIndex (0,4,5),true,(71423/250000)⟩, ⟨areaIndex (0,3,5),true,(54549/125000)⟩,
   ⟨areaIndex (0,2,9),true,(366669/1000000)⟩, ⟨areaIndex (0,2,3),true,(21329/50000)⟩, ⟨areaIndex (0,1,9),true,(14783/40000)⟩,
   ⟨areaIndex (4,7,9),true,(24681/250000)⟩, ⟨areaIndex (5,7,9),true,(78699/500000)⟩, ⟨areaIndex (2,4,8),true,(2121/12500)⟩,
   ⟨areaIndex (0,2,7),true,(170311/1000000)⟩, ⟨areaIndex (0,8,9),true,(183719/1000000)⟩, ⟨areaIndex (0,7,8),true,(3683/31250)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 27,[23, 10, 19],⟨areaIndex (0,5,9),true,(861/2000)⟩⟩, .regular ⟨.polynomial 64,[29, 151, 143],⟨areaIndex (1,2,3),true,(317267/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[24, 54, 130],⟨areaIndex (1,5,7),true,(9201/25000)⟩⟩, .regular ⟨.polynomial 29,[11, 139, 134],⟨areaIndex (2,4,5),true,(2223/6250)⟩⟩,
   .regular ⟨.polynomial 30,[143, 31, 10],⟨areaIndex (2,4,9),true,(147541/500000)⟩⟩, .regular ⟨.polynomial 32,[3],⟨areaIndex (1,2,5),true,(317267/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[7],⟨areaIndex (0,2,5),true,(71423/250000)⟩⟩, .regular ⟨.polynomial 35,[39],⟨areaIndex (2,4,5),false,(685123/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[4],⟨areaIndex (2,3,4),false,(4027/6250)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,2,5, false⟩,[134, 154, 164, 22, 2, 3, 118],⟨areaIndex (2,5,7),false,(264947/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,5,9, true⟩,[135, 155, 165, 23, 9, 51],⟨areaIndex (5,7,9),true,(5109/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[134, 38, 166, 20, 35, 43, 144],⟨areaIndex (3,4,7),true,(135021/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(135021/1000000)⟩, ⟨areaIndex (5,7,9),true,(5109/31250)⟩, ⟨areaIndex (2,5,7),false,(264947/500000)⟩,
   ⟨areaIndex (2,3,4),false,(4027/6250)⟩, ⟨areaIndex (2,4,5),false,(685123/1000000)⟩, ⟨areaIndex (0,2,5),true,(71423/250000)⟩,
   ⟨areaIndex (1,2,5),true,(317267/1000000)⟩, ⟨areaIndex (2,4,9),true,(147541/500000)⟩, ⟨areaIndex (2,4,5),true,(2223/6250)⟩,
   ⟨areaIndex (1,5,7),true,(9201/25000)⟩, ⟨areaIndex (1,2,3),true,(317267/1000000)⟩, ⟨areaIndex (0,5,9),true,(861/2000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[135, 39, 167, 21, 14, 52, 29],⟨areaIndex (3,5,7),true,(249871/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[136, 40, 168, 22, 25, 44, 71],⟨areaIndex (3,7,8),true,(161581/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,7,9, false⟩,[136, 34, 37, 26, 169, 146, 3],⟨areaIndex (7,8,9),true,(106677/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[136, 146, 38, 175, 44, 41, 166],⟨areaIndex (1,3,8),true,(18127/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[137, 147, 39, 176, 29, 30, 13],⟨areaIndex (1,7,8),true,(6283/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[138, 148, 40, 177, 26, 156, 47],⟨areaIndex (2,7,8),true,(131279/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,9, false⟩,[139, 149, 41, 178, 21, 13, 57],⟨areaIndex (2,8,9),true,(357659/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[136, 151, 164, 169, 63, 31, 29],⟨areaIndex (0,7,8),true,(69497/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,3,9, true⟩,[91, 148, 3, 42, 169, 37, 152],⟨areaIndex (3,8,9),true,(126327/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[94, 8, 51, 163, 25, 14],⟨areaIndex (0,2,7),true,(173913/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[95, 9, 52, 164, 20, 16],⟨areaIndex (1,2,7),true,(140091/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,0,5, true⟩,[13, 151, 5, 159, 16, 23],⟨areaIndex (0,5,8),true,(26161/250000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(26161/250000)⟩, ⟨areaIndex (1,2,7),true,(140091/1000000)⟩, ⟨areaIndex (0,2,7),true,(173913/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(126327/1000000)⟩, ⟨areaIndex (0,7,8),true,(69497/500000)⟩, ⟨areaIndex (2,8,9),true,(357659/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(131279/1000000)⟩, ⟨areaIndex (1,7,8),true,(6283/31250)⟩, ⟨areaIndex (1,3,8),true,(18127/62500)⟩,
   ⟨areaIndex (7,8,9),true,(106677/1000000)⟩, ⟨areaIndex (3,7,8),true,(161581/1000000)⟩, ⟨areaIndex (3,5,7),true,(249871/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[14, 152, 6, 160, 56, 158, 12],⟨areaIndex (3,4,8),true,(27863/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[15, 153, 7, 161, 65, 12],⟨areaIndex (3,5,8),true,(87061/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[16, 154, 8, 162, 65, 15],⟨areaIndex (5,8,9),true,(3791/25000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[136, 16, 54, 57, 195, 194, 32],⟨areaIndex (0,1,7),true,(9549/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,0,1, false⟩,[137, 1, 9, 164, 196, 195, 33],⟨areaIndex (0,1,8),true,(122633/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,1,5, true⟩,[138, 2, 10, 165, 23, 70],⟨areaIndex (1,5,8),true,(26097/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,2,9, true⟩,[139, 3, 11, 166, 139],⟨areaIndex (2,8,9),false,(311671/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[0, 16, 58, 13, 63, 6, 164],⟨areaIndex (3,4,7),true,(138651/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[160, 17],⟨areaIndex (1,5,9),true,(706527/1000000)⟩⟩, .regular ⟨.polynomial 37,[19, 161],⟨areaIndex (2,3,5),true,(761431/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[162, 19],⟨areaIndex (2,5,9),true,(706527/1000000)⟩⟩, .regular ⟨.polynomial 39,[7, 190, 180],⟨areaIndex (0,1,9),true,(18849/50000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(18849/50000)⟩, ⟨areaIndex (2,5,9),true,(706527/1000000)⟩, ⟨areaIndex (2,3,5),true,(761431/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(706527/1000000)⟩, ⟨areaIndex (3,4,7),true,(138651/1000000)⟩, ⟨areaIndex (2,8,9),false,(311671/500000)⟩,
   ⟨areaIndex (1,5,8),true,(26097/200000)⟩, ⟨areaIndex (0,1,8),true,(122633/1000000)⟩, ⟨areaIndex (0,1,7),true,(9549/50000)⟩,
   ⟨areaIndex (5,8,9),true,(3791/25000)⟩, ⟨areaIndex (3,5,8),true,(87061/500000)⟩, ⟨areaIndex (3,4,8),true,(27863/200000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 66,[14, 52, 178],⟨areaIndex (0,2,3),true,(215091/500000)⟩⟩, .regular ⟨.polynomial 40,[49, 13, 11],⟨areaIndex (0,3,5),true,(223913/500000)⟩⟩,
   .regular ⟨.polynomial 41,[14, 18, 166],⟨areaIndex (0,5,7),true,(168319/500000)⟩⟩, .regular ⟨.polynomial 42,[15, 49, 12],⟨areaIndex (0,5,9),true,(440003/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[17, 190, 182],⟨areaIndex (1,2,3),true,(326091/1000000)⟩⟩, .regular ⟨.polynomial 44,[11, 24, 169],⟨areaIndex (1,5,7),true,(424541/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[184, 181, 10],⟨areaIndex (2,3,4),true,(324651/1000000)⟩⟩, .regular ⟨.polynomial 47,[179, 25, 171],⟨areaIndex (2,5,7),true,(317279/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[211, 193, 8, 195, 159],⟨areaIndex (0,1,3),true,(262381/1000000)⟩⟩, .regular ⟨.polynomial 49,[4, 1, 39, 187, 118],⟨areaIndex (1,2,7),true,(146601/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[188, 11, 187, 2, 119],⟨areaIndex (2,7,9),true,(6561/62500)⟩⟩, .regular ⟨.polynomial 67,[10, 181, 9, 4, 120],⟨areaIndex (0,3,4),true,(204403/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(204403/1000000)⟩, ⟨areaIndex (2,7,9),true,(6561/62500)⟩, ⟨areaIndex (1,2,7),true,(146601/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(262381/1000000)⟩, ⟨areaIndex (2,5,7),true,(317279/1000000)⟩, ⟨areaIndex (2,3,4),true,(324651/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(424541/1000000)⟩, ⟨areaIndex (1,2,3),true,(326091/1000000)⟩, ⟨areaIndex (0,5,9),true,(440003/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(168319/500000)⟩, ⟨areaIndex (0,3,5),true,(223913/500000)⟩, ⟨areaIndex (0,2,3),true,(215091/500000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 50,[7, 182, 199, 5, 121],⟨areaIndex (1,3,4),true,(125307/500000)⟩⟩, .regular ⟨.polynomial 5,[15, 182, 190, 183, 40],⟨areaIndex (3,5,9),true,(123327/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[43, 178, 11, 186, 40],⟨areaIndex (0,5,8),true,(109223/1000000)⟩⟩, .regular ⟨.polynomial 53,[45, 24, 18, 187, 160],⟨areaIndex (1,5,8),true,(16391/125000)⟩⟩,
   .regular ⟨.polynomial 7,[48, 2, 17, 186, 125],⟨areaIndex (4,5,9),true,(120807/1000000)⟩⟩, .regular ⟨.polynomial 8,[19, 181, 189, 40, 43],⟨areaIndex (3,5,8),true,(17749/100000)⟩⟩,
   .regular ⟨.polynomial 9,[190, 43, 19, 182, 44],⟨areaIndex (5,8,9),true,(152693/1000000)⟩⟩, .regular ⟨.polynomial 54,[19, 5, 15, 204, 170],⟨areaIndex (0,3,9),true,(174371/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[207, 211, 6, 28, 205, 17, 171],⟨areaIndex (0,3,7),true,(89581/500000)⟩⟩, .regular ⟨.polynomial 15,[16, 6, 23, 28, 51, 69, 175],⟨areaIndex (0,2,8),true,(184461/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[14, 42, 186, 17, 194, 208, 176],⟨areaIndex (2,7,8),true,(132309/1000000)⟩⟩, .regular ⟨.polynomial 18,[16, 17, 193, 13, 55, 209, 132],⟨areaIndex (1,4,7),true,(203461/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(203461/1000000)⟩, ⟨areaIndex (2,7,8),true,(132309/1000000)⟩, ⟨areaIndex (0,2,8),true,(184461/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(89581/500000)⟩, ⟨areaIndex (0,3,9),true,(174371/1000000)⟩, ⟨areaIndex (5,8,9),true,(152693/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(17749/100000)⟩, ⟨areaIndex (4,5,9),true,(120807/1000000)⟩, ⟨areaIndex (1,5,8),true,(16391/125000)⟩,
   ⟨areaIndex (0,5,8),true,(109223/1000000)⟩, ⟨areaIndex (3,5,9),true,(123327/1000000)⟩, ⟨areaIndex (1,3,4),true,(125307/500000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 55,[205, 53, 215, 54, 24, 16, 169],⟨areaIndex (0,1,7),true,(50601/250000)⟩⟩, .regular ⟨.polynomial 56,[13, 197, 36, 54, 221, 27, 53],⟨areaIndex (0,3,8),true,(189197/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[0, 27, 41, 55, 6, 198, 135],⟨areaIndex (0,8,9),true,(205049/1000000)⟩⟩, .regular ⟨.polynomial 59,[230, 16, 23, 17, 27, 19, 178],⟨areaIndex (0,2,7),true,(199739/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[228, 10, 224, 30, 6, 198, 186],⟨areaIndex (2,4,8),true,(44897/250000)⟩⟩, .regular ⟨.polynomial 60,[31, 220, 27, 18, 58, 197, 189],⟨areaIndex (5,7,9),true,(42339/250000)⟩⟩,
   .regular ⟨.polynomial 61,[23, 0, 200, 19, 62, 198, 139],⟨areaIndex (4,7,9),true,(26963/250000)⟩⟩, .regular ⟨.polynomial 23,[6, 222, 212],⟨areaIndex (0,1,9),true,(97101/250000)⟩⟩,
   .regular ⟨.polynomial 24,[4, 11, 210],⟨areaIndex (0,2,3),true,(471901/1000000)⟩⟩, .regular ⟨.polynomial 25,[5, 224, 22],⟨areaIndex (0,2,9),true,(79543/200000)⟩⟩,
   .regular ⟨.polynomial 26,[8, 19, 16],⟨areaIndex (0,3,5),true,(47591/100000)⟩⟩, .regular ⟨.polynomial 62,[231, 20, 202],⟨areaIndex (0,4,5),true,(295223/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(295223/1000000)⟩, ⟨areaIndex (0,3,5),true,(47591/100000)⟩, ⟨areaIndex (0,2,9),true,(79543/200000)⟩,
   ⟨areaIndex (0,2,3),true,(471901/1000000)⟩, ⟨areaIndex (0,1,9),true,(97101/250000)⟩, ⟨areaIndex (4,7,9),true,(26963/250000)⟩,
   ⟨areaIndex (5,7,9),true,(42339/250000)⟩, ⟨areaIndex (2,4,8),true,(44897/250000)⟩, ⟨areaIndex (0,2,7),true,(199739/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(205049/1000000)⟩, ⟨areaIndex (0,3,8),true,(189197/1000000)⟩, ⟨areaIndex (0,1,7),true,(50601/250000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 63,[21, 52, 200],⟨areaIndex (0,5,7),true,(341217/1000000)⟩⟩, .regular ⟨.polynomial 27,[22, 10, 18],⟨areaIndex (0,5,9),true,(93393/200000)⟩⟩,
   .regular ⟨.polynomial 64,[28, 224, 216],⟨areaIndex (1,2,3),true,(332601/1000000)⟩⟩, .regular ⟨.polynomial 28,[15, 220, 8],⟨areaIndex (1,4,9),true,(404313/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[24, 59, 204],⟨areaIndex (1,5,7),true,(13287/31250)⟩⟩, .regular ⟨.polynomial 69,[219, 18, 63],⟨areaIndex (2,3,8),true,(38689/100000)⟩⟩,
   .regular ⟨.polynomial 29,[13, 214, 209],⟨areaIndex (2,4,5),true,(91397/250000)⟩⟩, .regular ⟨.polynomial 30,[218, 32, 12],⟨areaIndex (2,4,9),true,(76457/250000)⟩⟩,
   .regular ⟨.polynomial 31,[216, 21, 208],⟨areaIndex (2,5,7),true,(318309/1000000)⟩⟩, .regular ⟨.polynomial 32,[6],⟨areaIndex (1,2,5),true,(332601/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[10],⟨areaIndex (0,2,5),true,(295223/1000000)⟩⟩, .regular ⟨.polynomial 35,[40],⟨areaIndex (2,4,5),false,(675349/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(675349/1000000)⟩, ⟨areaIndex (0,2,5),true,(295223/1000000)⟩, ⟨areaIndex (1,2,5),true,(332601/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(318309/1000000)⟩, ⟨areaIndex (2,4,9),true,(76457/250000)⟩, ⟨areaIndex (2,4,5),true,(91397/250000)⟩,
   ⟨areaIndex (2,3,8),true,(38689/100000)⟩, ⟨areaIndex (1,5,7),true,(13287/31250)⟩, ⟨areaIndex (1,4,9),true,(404313/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(332601/1000000)⟩, ⟨areaIndex (0,5,9),true,(93393/200000)⟩, ⟨areaIndex (0,5,7),true,(341217/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 35,[5],⟨areaIndex (2,3,4),false,(158603/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,2,5, false⟩,[210, 230, 240, 24, 2, 3, 194],⟨areaIndex (2,5,7),false,(5263/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,5,9, true⟩,[211, 231, 241, 25, 12, 53],⟨areaIndex (5,7,9),true,(84813/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[210, 40, 242, 23, 39, 44, 220],⟨areaIndex (3,4,7),true,(140893/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[211, 41, 243, 24, 17, 54, 38],⟨areaIndex (3,5,7),true,(262169/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[212, 42, 244, 25, 27, 11, 68],⟨areaIndex (3,7,8),true,(170753/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[213, 43, 245, 26, 18, 11, 37],⟨areaIndex (4,5,7),true,(179991/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,7,9, false⟩,[213, 37, 40, 29, 246, 223, 4],⟨areaIndex (7,8,9),true,(109639/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[213, 223, 41, 252, 47, 43, 243],⟨areaIndex (1,3,8),true,(2391/8000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[214, 224, 42, 253, 32, 33, 16],⟨areaIndex (1,7,8),true,(231791/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[215, 225, 43, 254, 30, 233, 13],⟨areaIndex (2,7,8),true,(68279/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,9, false⟩,[216, 226, 44, 255, 25, 15, 60],⟨areaIndex (2,8,9),true,(185223/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(185223/500000)⟩, ⟨areaIndex (2,7,8),true,(68279/500000)⟩, ⟨areaIndex (1,7,8),true,(231791/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(2391/8000)⟩, ⟨areaIndex (7,8,9),true,(109639/1000000)⟩, ⟨areaIndex (4,5,7),true,(179991/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(170753/1000000)⟩, ⟨areaIndex (3,5,7),true,(262169/1000000)⟩, ⟨areaIndex (3,4,7),true,(140893/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(84813/500000)⟩, ⟨areaIndex (2,5,7),false,(5263/10000)⟩, ⟨areaIndex (2,3,4),false,(158603/250000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[213, 228, 241, 246, 67, 34, 33],⟨areaIndex (0,7,8),true,(151117/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,3,9, true⟩,[168, 225, 3, 45, 246, 47, 229],⟨areaIndex (3,8,9),true,(32239/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,4,9, true⟩,[169, 226, 4, 46, 22, 45, 31],⟨areaIndex (4,8,9),true,(1913/12500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[172, 10, 18, 241, 24, 17],⟨areaIndex (1,2,7),true,(37707/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,9, false⟩,[173, 11, 19, 242, 241, 65],⟨areaIndex (2,7,9),true,(52541/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,0,5, true⟩,[15, 229, 6, 237, 18, 28],⟨areaIndex (0,5,8),true,(56231/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[16, 230, 7, 238, 59, 236, 14],⟨areaIndex (3,4,8),true,(35599/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[17, 231, 8, 239, 69, 14],⟨areaIndex (3,5,8),true,(1447/8000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,4,5, false⟩,[18, 232, 9, 240, 25, 13],⟨areaIndex (4,5,8),true,(48203/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[19, 233, 10, 241, 70, 18],⟨areaIndex (5,8,9),true,(7741/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,0,1, false⟩,[215, 0, 10, 242, 274, 273, 38],⟨areaIndex (0,1,8),true,(124651/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,1,5, true⟩,[216, 1, 11, 243, 25, 74],⟨areaIndex (1,5,8),true,(67513/500000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(67513/500000)⟩, ⟨areaIndex (0,1,8),true,(124651/1000000)⟩, ⟨areaIndex (5,8,9),true,(7741/50000)⟩,
   ⟨areaIndex (4,5,8),true,(48203/500000)⟩, ⟨areaIndex (3,5,8),true,(1447/8000)⟩, ⟨areaIndex (3,4,8),true,(35599/250000)⟩,
   ⟨areaIndex (0,5,8),true,(56231/500000)⟩, ⟨areaIndex (2,7,9),true,(52541/500000)⟩, ⟨areaIndex (1,2,7),true,(37707/250000)⟩,
   ⟨areaIndex (4,8,9),true,(1913/12500)⟩, ⟨areaIndex (3,8,9),true,(32239/250000)⟩, ⟨areaIndex (0,7,8),true,(151117/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,5), 8,2,9, true⟩,[217, 2, 12, 244, 217],⟨areaIndex (2,8,9),false,(310081/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[0, 17, 8, 14, 66, 6, 242],⟨areaIndex (3,4,7),true,(142323/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[20, 238],⟨areaIndex (2,3,5),true,(770603/1000000)⟩⟩, .regular ⟨.polynomial 38,[239, 19],⟨areaIndex (2,5,9),true,(709489/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[50, 10, 8],⟨areaIndex (0,3,5),true,(241267/500000)⟩⟩, .regular ⟨.polynomial 41,[11, 16, 241],⟨areaIndex (0,5,7),true,(356579/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[12, 51, 8],⟨areaIndex (0,5,9),true,(472331/1000000)⟩⟩, .regular ⟨.polynomial 43,[15, 265, 257],⟨areaIndex (1,2,3),true,(84207/250000)⟩⟩,
   .regular ⟨.polynomial 70,[23, 8, 12],⟨areaIndex (1,3,5),true,(76847/125000)⟩⟩, .regular ⟨.polynomial 44,[9, 23, 245],⟨areaIndex (1,5,7),true,(459817/1000000)⟩⟩,
   .regular ⟨.polynomial 71,[0, 263, 31],⟨areaIndex (1,5,9),true,(722443/1000000)⟩⟩, .regular ⟨.polynomial 45,[261, 258, 9],⟨areaIndex (2,3,4),true,(328323/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(328323/1000000)⟩, ⟨areaIndex (1,5,9),true,(722443/1000000)⟩, ⟨areaIndex (1,5,7),true,(459817/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(76847/125000)⟩, ⟨areaIndex (1,2,3),true,(84207/250000)⟩, ⟨areaIndex (0,5,9),true,(472331/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(356579/1000000)⟩, ⟨areaIndex (0,3,5),true,(241267/500000)⟩, ⟨areaIndex (2,5,9),true,(709489/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(770603/1000000)⟩, ⟨areaIndex (3,4,7),true,(142323/1000000)⟩, ⟨areaIndex (2,8,9),false,(310081/500000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 72,[55, 256, 15],⟨areaIndex (2,4,5),true,(184497/500000)⟩⟩, .regular ⟨.polynomial 47,[257, 26, 249],⟨areaIndex (2,5,7),true,(161279/500000)⟩⟩,
   .regular ⟨.polynomial 48,[289, 271, 54, 5, 237],⟨areaIndex (0,1,3),true,(54547/200000)⟩⟩, .regular ⟨.polynomial 49,[7, 1, 41, 265, 196],⟨areaIndex (1,2,7),true,(15389/100000)⟩⟩,
   .regular ⟨.polynomial 3,[266, 12, 265, 2, 197],⟨areaIndex (2,7,9),true,(105821/1000000)⟩⟩, .regular ⟨.polynomial 67,[56, 259, 12, 5, 198],⟨areaIndex (0,3,4),true,(111529/500000)⟩⟩,
   .regular ⟨.polynomial 50,[10, 260, 9, 6, 199],⟨areaIndex (1,3,4),true,(128539/500000)⟩⟩, .regular ⟨.polynomial 5,[16, 260, 268, 261, 42],⟨areaIndex (3,5,9),true,(126597/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[45, 256, 14, 264, 42],⟨areaIndex (0,5,8),true,(14397/125000)⟩⟩, .regular ⟨.polynomial 73,[47, 257, 11, 265, 43],⟨areaIndex (1,5,8),true,(17503/125000)⟩⟩,
   .regular ⟨.polynomial 7,[9, 2, 18, 264, 203],⟨areaIndex (4,5,9),true,(124251/1000000)⟩⟩, .regular ⟨.polynomial 8,[20, 259, 267, 42, 45],⟨areaIndex (3,5,8),true,(5703/31250)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(5703/31250)⟩, ⟨areaIndex (4,5,9),true,(124251/1000000)⟩, ⟨areaIndex (1,5,8),true,(17503/125000)⟩,
   ⟨areaIndex (0,5,8),true,(14397/125000)⟩, ⟨areaIndex (3,5,9),true,(126597/1000000)⟩, ⟨areaIndex (1,3,4),true,(128539/500000)⟩,
   ⟨areaIndex (0,3,4),true,(111529/500000)⟩, ⟨areaIndex (2,7,9),true,(105821/1000000)⟩, ⟨areaIndex (1,2,7),true,(15389/100000)⟩,
   ⟨areaIndex (0,1,3),true,(54547/200000)⟩, ⟨areaIndex (2,5,7),true,(161279/500000)⟩, ⟨areaIndex (2,4,5),true,(184497/500000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 74,[11, 260, 268, 41, 46],⟨areaIndex (4,5,8),true,(6063/62500)⟩⟩, .regular ⟨.polynomial 9,[269, 46, 21, 261, 47],⟨areaIndex (5,8,9),true,(9709/62500)⟩⟩,
   .regular ⟨.polynomial 54,[66, 6, 19, 283, 249],⟨areaIndex (0,3,9),true,(23303/125000)⟩⟩, .regular ⟨.polynomial 75,[13, 73, 263, 66, 271, 78, 257],⟨areaIndex (2,7,8),true,(8721/62500)⟩⟩,
   .regular ⟨.polynomial 14,[19, 291, 8, 75, 285, 22, 251],⟨areaIndex (0,3,7),true,(46949/250000)⟩⟩, .regular ⟨.polynomial 18,[17, 19, 271, 13, 16, 287, 210],⟨areaIndex (1,4,7),true,(110031/500000)⟩⟩,
   .regular ⟨.polynomial 55,[283, 55, 293, 56, 70, 16, 247],⟨areaIndex (0,1,7),true,(105803/500000)⟩⟩, .regular ⟨.polynomial 56,[13, 275, 36, 56, 299, 28, 55],⟨areaIndex (0,3,8),true,(4977/25000)⟩⟩,
   .regular ⟨.polynomial 58,[0, 28, 42, 57, 5, 276, 213],⟨areaIndex (0,8,9),true,(216817/1000000)⟩⟩, .regular ⟨.polynomial 59,[308, 16, 26, 17, 73, 19, 256],⟨areaIndex (0,2,7),true,(13381/62500)⟩⟩,
   .regular ⟨.polynomial 22,[309, 43, 23, 302, 74, 9, 262],⟨areaIndex (1,4,8),true,(34173/250000)⟩⟩, .regular ⟨.polynomial 76,[27, 10, 32, 0, 61, 40, 261],⟨areaIndex (2,4,8),true,(187229/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(187229/1000000)⟩, ⟨areaIndex (1,4,8),true,(34173/250000)⟩, ⟨areaIndex (0,2,7),true,(13381/62500)⟩,
   ⟨areaIndex (0,8,9),true,(216817/1000000)⟩, ⟨areaIndex (0,3,8),true,(4977/25000)⟩, ⟨areaIndex (0,1,7),true,(105803/500000)⟩,
   ⟨areaIndex (1,4,7),true,(110031/500000)⟩, ⟨areaIndex (0,3,7),true,(46949/250000)⟩, ⟨areaIndex (2,7,8),true,(8721/62500)⟩,
   ⟨areaIndex (0,3,9),true,(23303/125000)⟩, ⟨areaIndex (5,8,9),true,(9709/62500)⟩, ⟨areaIndex (4,5,8),true,(6063/62500)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 60,[33, 299, 31, 19, 61, 276, 268],⟨areaIndex (5,7,9),true,(44037/250000)⟩⟩, .regular ⟨.polynomial 61,[25, 0, 279, 20, 24, 277, 218],⟨areaIndex (4,7,9),true,(1757/15625)⟩⟩,
   .regular ⟨.polynomial 23,[7, 301, 291],⟨areaIndex (0,1,9),true,(198803/500000)⟩⟩, .regular ⟨.polynomial 24,[5, 10, 289],⟨areaIndex (0,2,3),true,(123723/250000)⟩⟩,
   .regular ⟨.polynomial 25,[6, 303, 23],⟨areaIndex (0,2,9),true,(412917/1000000)⟩⟩, .regular ⟨.polynomial 26,[9, 20, 17],⟨areaIndex (0,3,5),true,(31047/62500)⟩⟩,
   .regular ⟨.polynomial 62,[310, 21, 17],⟨areaIndex (0,4,5),true,(9537/31250)⟩⟩, .regular ⟨.polynomial 63,[22, 54, 279],⟨areaIndex (0,5,7),true,(359293/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[23, 11, 18],⟨areaIndex (0,5,9),true,(487337/1000000)⟩⟩, .regular ⟨.polynomial 64,[29, 303, 295],⟨areaIndex (1,2,3),true,(33989/100000)⟩⟩,
   .regular ⟨.polynomial 77,[61, 24, 22],⟨areaIndex (1,3,5),true,(124279/200000)⟩⟩, .regular ⟨.polynomial 78,[12, 25, 22],⟨areaIndex (1,4,5),true,(93431/250000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(93431/250000)⟩, ⟨areaIndex (1,3,5),true,(124279/200000)⟩, ⟨areaIndex (1,2,3),true,(33989/100000)⟩,
   ⟨areaIndex (0,5,9),true,(487337/1000000)⟩, ⟨areaIndex (0,5,7),true,(359293/1000000)⟩, ⟨areaIndex (0,4,5),true,(9537/31250)⟩,
   ⟨areaIndex (0,3,5),true,(31047/62500)⟩, ⟨areaIndex (0,2,9),true,(412917/1000000)⟩, ⟨areaIndex (0,2,3),true,(123723/250000)⟩,
   ⟨areaIndex (0,1,9),true,(198803/500000)⟩, ⟨areaIndex (4,7,9),true,(1757/15625)⟩, ⟨areaIndex (5,7,9),true,(44037/250000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 28,[18, 301, 10],⟨areaIndex (1,4,9),true,(42551/100000)⟩⟩, .regular ⟨.polynomial 65,[27, 63, 285],⟨areaIndex (1,5,7),true,(92963/200000)⟩⟩,
   .regular ⟨.polynomial 79,[0, 303, 13],⟨areaIndex (1,5,9),true,(733963/1000000)⟩⟩, .regular ⟨.polynomial 69,[301, 23, 69],⟨areaIndex (2,3,8),true,(403289/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[16, 296, 27],⟨areaIndex (2,4,5),true,(377237/1000000)⟩⟩, .regular ⟨.polynomial 30,[300, 36, 15],⟨areaIndex (2,4,9),true,(311269/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[298, 26, 290],⟨areaIndex (2,5,7),true,(10173/31250)⟩⟩, .regular ⟨.polynomial 32,[9],⟨areaIndex (1,2,5),true,(33989/100000)⟩⟩,
   .regular ⟨.polynomial 33,[13],⟨areaIndex (0,2,5),true,(9537/31250)⟩⟩, .regular ⟨.polynomial 35,[45],⟨areaIndex (2,4,5),false,(671677/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[5],⟨areaIndex (2,3,4),false,(622763/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,2,5, false⟩,[292, 312, 322, 28, 2, 3, 276],⟨areaIndex (2,5,7),false,(261903/500000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,5,7),false,(261903/500000)⟩, ⟨areaIndex (2,3,4),false,(622763/1000000)⟩, ⟨areaIndex (2,4,5),false,(671677/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(9537/31250)⟩, ⟨areaIndex (1,2,5),true,(33989/100000)⟩, ⟨areaIndex (2,5,7),true,(10173/31250)⟩,
   ⟨areaIndex (2,4,9),true,(311269/1000000)⟩, ⟨areaIndex (2,4,5),true,(377237/1000000)⟩, ⟨areaIndex (2,3,8),true,(403289/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(733963/1000000)⟩, ⟨areaIndex (1,5,7),true,(92963/200000)⟩, ⟨areaIndex (1,4,9),true,(42551/100000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,9), 7,4,5, false⟩,[293, 313, 323, 29, 17, 12, 37],⟨areaIndex (4,5,7),true,(37293/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,5,9, true⟩,[294, 314, 324, 30, 16, 10],⟨areaIndex (5,7,9),true,(176537/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[293, 45, 325, 28, 44, 50, 303],⟨areaIndex (3,4,7),true,(28873/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[294, 46, 326, 29, 21, 60, 43],⟨areaIndex (3,5,7),true,(134669/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[295, 47, 327, 30, 32, 12, 74],⟨areaIndex (3,7,8),true,(17641/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,7,9, false⟩,[295, 41, 44, 33, 328, 305, 3],⟨areaIndex (7,8,9),true,(112087/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[295, 41, 45, 334, 51, 47, 19],⟨areaIndex (1,3,8),true,(76753/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[296, 42, 46, 335, 36, 37, 17],⟨areaIndex (1,7,8),true,(61549/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[297, 43, 47, 336, 34, 315, 13],⟨areaIndex (2,7,8),true,(70037/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,9, false⟩,[298, 44, 48, 337, 28, 15, 65],⟨areaIndex (2,8,9),true,(377417/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[295, 310, 323, 328, 71, 38, 37],⟨areaIndex (0,7,8),true,(156503/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,3,9, true⟩,[250, 307, 3, 49, 328, 51, 311],⟨areaIndex (3,8,9),true,(130791/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(130791/1000000)⟩, ⟨areaIndex (0,7,8),true,(156503/1000000)⟩, ⟨areaIndex (2,8,9),true,(377417/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(70037/500000)⟩, ⟨areaIndex (1,7,8),true,(61549/250000)⟩, ⟨areaIndex (1,3,8),true,(76753/250000)⟩,
   ⟨areaIndex (7,8,9),true,(112087/1000000)⟩, ⟨areaIndex (3,7,8),true,(17641/100000)⟩, ⟨areaIndex (3,5,7),true,(134669/500000)⟩,
   ⟨areaIndex (3,4,7),true,(28873/200000)⟩, ⟨areaIndex (5,7,9),true,(176537/1000000)⟩, ⟨areaIndex (4,5,7),true,(37293/200000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(1,7,5), 8,4,9, true⟩,[251, 308, 4, 50, 23, 49, 34],⟨areaIndex (4,8,9),true,(79887/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[254, 9, 18, 323, 27, 17],⟨areaIndex (1,2,7),true,(78421/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,9, false⟩,[255, 10, 19, 324, 323, 70],⟨areaIndex (2,7,9),true,(106127/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,0,5, true⟩,[15, 311, 6, 319, 18, 31],⟨areaIndex (0,5,8),true,(4719/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,1,3, true⟩,[16, 312, 7, 320, 30, 302, 334],⟨areaIndex (1,3,8),false,(561647/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,1,5, true⟩,[17, 313, 8, 321, 21, 27],⟨areaIndex (1,5,8),true,(17859/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[18, 314, 9, 322, 66, 320, 15],⟨areaIndex (3,4,8),true,(1439/10000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[19, 315, 10, 323, 76, 15],⟨areaIndex (3,5,8),true,(92319/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,4,5, false⟩,[20, 316, 11, 324, 27, 19],⟨areaIndex (4,5,8),true,(100083/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[21, 317, 12, 325, 77, 19],⟨areaIndex (5,8,9),true,(15731/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,0,1, false⟩,[299, 0, 12, 326, 358, 357, 43],⟨areaIndex (0,1,8),true,(125637/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,2,9, true⟩,[300, 1, 13, 327, 300],⟨areaIndex (2,8,9),false,(77209/125000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (2,8,9),false,(77209/125000)⟩, ⟨areaIndex (0,1,8),true,(125637/1000000)⟩, ⟨areaIndex (5,8,9),true,(15731/100000)⟩,
   ⟨areaIndex (4,5,8),true,(100083/1000000)⟩, ⟨areaIndex (3,5,8),true,(92319/500000)⟩, ⟨areaIndex (3,4,8),true,(1439/10000)⟩,
   ⟨areaIndex (1,5,8),true,(17859/125000)⟩, ⟨areaIndex (1,3,8),false,(561647/1000000)⟩, ⟨areaIndex (0,5,8),true,(4719/40000)⟩,
   ⟨areaIndex (2,7,9),true,(106127/1000000)⟩, ⟨areaIndex (1,2,7),true,(78421/500000)⟩, ⟨areaIndex (4,8,9),true,(79887/500000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[0, 18, 9, 15, 72, 5, 325],⟨areaIndex (3,4,7),true,(2257/15625)⟩⟩, .regular ⟨.polynomial 37,[20, 321],⟨areaIndex (2,3,5),true,(38813/50000)⟩⟩,
   .regular ⟨.polynomial 38,[322, 20],⟨areaIndex (2,5,9),true,(711937/1000000)⟩⟩, .regular ⟨.polynomial 40,[55, 11, 7],⟨areaIndex (0,3,5),true,(501693/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[12, 17, 324],⟨areaIndex (0,5,7),true,(183739/500000)⟩⟩, .regular ⟨.polynomial 42,[13, 56, 7],⟨areaIndex (0,5,9),true,(246051/500000)⟩⟩,
   .regular ⟨.polynomial 43,[16, 348, 340],⟨areaIndex (1,2,3),true,(171421/500000)⟩⟩, .regular ⟨.polynomial 70,[24, 13, 11],⟨areaIndex (1,3,5),true,(317261/500000)⟩⟩,
   .regular ⟨.polynomial 44,[14, 24, 328],⟨areaIndex (1,5,7),true,(120517/250000)⟩⟩, .regular ⟨.polynomial 71,[0, 346, 31],⟨areaIndex (1,5,9),true,(150321/200000)⟩⟩,
   .regular ⟨.polynomial 71,[317, 1, 347],⟨areaIndex (5,7,9),false,(197787/500000)⟩⟩, .regular ⟨.polynomial 80,[27, 348, 29],⟨areaIndex (1,8,9),true,(451283/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(451283/1000000)⟩, ⟨areaIndex (5,7,9),false,(197787/500000)⟩, ⟨areaIndex (1,5,9),true,(150321/200000)⟩,
   ⟨areaIndex (1,5,7),true,(120517/250000)⟩, ⟨areaIndex (1,3,5),true,(317261/500000)⟩, ⟨areaIndex (1,2,3),true,(171421/500000)⟩,
   ⟨areaIndex (0,5,9),true,(246051/500000)⟩, ⟨areaIndex (0,5,7),true,(183739/500000)⟩, ⟨areaIndex (0,3,5),true,(501693/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(711937/1000000)⟩, ⟨areaIndex (2,3,5),true,(38813/50000)⟩, ⟨areaIndex (3,4,7),true,(2257/15625)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 45,[346, 343, 11],⟨areaIndex (2,3,4),true,(20653/62500)⟩⟩, .regular ⟨.polynomial 72,[61, 341, 16],⟨areaIndex (2,4,5),true,(47539/125000)⟩⟩,
   .regular ⟨.polynomial 47,[342, 29, 334],⟨areaIndex (2,5,7),true,(163037/500000)⟩⟩, .regular ⟨.polynomial 49,[8, 0, 43, 349, 280],⟨areaIndex (1,2,7),true,(31621/200000)⟩⟩,
   .regular ⟨.polynomial 3,[350, 13, 349, 1, 281],⟨areaIndex (2,7,9),true,(106433/1000000)⟩⟩, .regular ⟨.polynomial 67,[61, 343, 13, 4, 282],⟨areaIndex (0,3,4),true,(116763/500000)⟩⟩,
   .regular ⟨.polynomial 50,[11, 344, 10, 5, 283],⟨areaIndex (1,3,4),true,(266329/1000000)⟩⟩, .regular ⟨.polynomial 5,[17, 344, 352, 345, 44],⟨areaIndex (3,5,9),true,(12981/100000)⟩⟩,
   .regular ⟨.polynomial 52,[47, 340, 15, 348, 44],⟨areaIndex (0,5,8),true,(29857/250000)⟩⟩, .regular ⟨.polynomial 73,[49, 341, 12, 349, 45],⟨areaIndex (1,5,8),true,(29187/200000)⟩⟩,
   .regular ⟨.polynomial 8,[20, 342, 350, 42, 46],⟨areaIndex (3,5,8),true,(92821/500000)⟩⟩, .regular ⟨.polynomial 74,[9, 343, 351, 46, 47],⟨areaIndex (4,5,8),true,(100629/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(100629/1000000)⟩, ⟨areaIndex (3,5,8),true,(92821/500000)⟩, ⟨areaIndex (1,5,8),true,(29187/200000)⟩,
   ⟨areaIndex (0,5,8),true,(29857/250000)⟩, ⟨areaIndex (3,5,9),true,(12981/100000)⟩, ⟨areaIndex (1,3,4),true,(266329/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(116763/500000)⟩, ⟨areaIndex (2,7,9),true,(106433/1000000)⟩, ⟨areaIndex (1,2,7),true,(31621/200000)⟩,
   ⟨areaIndex (2,5,7),true,(163037/500000)⟩, ⟨areaIndex (2,4,5),true,(47539/125000)⟩, ⟨areaIndex (2,3,4),true,(20653/62500)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 9,[352, 46, 21, 344, 48],⟨areaIndex (5,8,9),true,(31549/200000)⟩⟩, .regular ⟨.polynomial 54,[70, 5, 19, 366, 332],⟨areaIndex (0,3,9),true,(194623/1000000)⟩⟩,
   .regular ⟨.polynomial 75,[11, 78, 346, 70, 354, 81, 340],⟨areaIndex (2,7,8),true,(73687/500000)⟩⟩, .regular ⟨.polynomial 14,[19, 374, 7, 80, 368, 22, 334],⟨areaIndex (0,3,7),true,(97361/500000)⟩⟩,
   .regular ⟨.polynomial 18,[15, 19, 354, 12, 14, 370, 293],⟨areaIndex (1,4,7),true,(230839/1000000)⟩⟩, .regular ⟨.polynomial 81,[355, 17, 9, 78, 354, 7, 36],⟨areaIndex (4,5,9),true,(65241/500000)⟩⟩,
   .regular ⟨.polynomial 55,[367, 57, 377, 58, 75, 15, 331],⟨areaIndex (0,1,7),true,(54621/250000)⟩⟩, .regular ⟨.polynomial 56,[13, 359, 36, 58, 383, 29, 57],⟨areaIndex (0,3,8),true,(51299/250000)⟩⟩,
   .regular ⟨.polynomial 58,[0, 29, 44, 59, 6, 360, 297],⟨areaIndex (0,8,9),true,(225029/1000000)⟩⟩, .regular ⟨.polynomial 59,[392, 16, 27, 17, 78, 18, 340],⟨areaIndex (0,2,7),true,(8957/40000)⟩⟩,
   .regular ⟨.polynomial 22,[393, 45, 24, 386, 79, 10, 346],⟨areaIndex (1,4,8),true,(143201/1000000)⟩⟩, .regular ⟨.polynomial 76,[28, 11, 33, 0, 63, 40, 345],⟨areaIndex (2,4,8),true,(98261/500000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(98261/500000)⟩, ⟨areaIndex (1,4,8),true,(143201/1000000)⟩, ⟨areaIndex (0,2,7),true,(8957/40000)⟩,
   ⟨areaIndex (0,8,9),true,(225029/1000000)⟩, ⟨areaIndex (0,3,8),true,(51299/250000)⟩, ⟨areaIndex (0,1,7),true,(54621/250000)⟩,
   ⟨areaIndex (4,5,9),true,(65241/500000)⟩, ⟨areaIndex (1,4,7),true,(230839/1000000)⟩, ⟨areaIndex (0,3,7),true,(97361/500000)⟩,
   ⟨areaIndex (2,7,8),true,(73687/500000)⟩, ⟨areaIndex (0,3,9),true,(194623/1000000)⟩, ⟨areaIndex (5,8,9),true,(31549/200000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 82,[28, 383, 32, 373, 395, 360, 25],⟨areaIndex (0,1,3),true,(28899/100000)⟩⟩, .regular ⟨.polynomial 60,[35, 384, 33, 20, 64, 361, 353],⟨areaIndex (5,7,9),true,(180589/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[25, 0, 364, 21, 24, 362, 303],⟨areaIndex (4,7,9),true,(57851/500000)⟩⟩, .regular ⟨.polynomial 23,[8, 386, 376],⟨areaIndex (0,1,9),true,(101121/250000)⟩⟩,
   .regular ⟨.polynomial 24,[6, 12, 374],⟨areaIndex (0,2,3),true,(511647/1000000)⟩⟩, .regular ⟨.polynomial 25,[7, 388, 24],⟨areaIndex (0,2,9),true,(211679/500000)⟩⟩,
   .regular ⟨.polynomial 26,[10, 21, 19],⟨areaIndex (0,3,5),true,(255133/500000)⟩⟩, .regular ⟨.polynomial 62,[395, 22, 19],⟨areaIndex (0,4,5),true,(313057/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[23, 57, 364],⟨areaIndex (0,5,7),true,(368931/1000000)⟩⟩, .regular ⟨.polynomial 27,[24, 12, 20],⟨areaIndex (0,5,9),true,(251101/500000)⟩⟩,
   .regular ⟨.polynomial 64,[30, 388, 380],⟨areaIndex (1,2,3),true,(68821/200000)⟩⟩, .regular ⟨.polynomial 77,[64, 25, 24],⟨areaIndex (1,3,5),true,(638589/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (1,3,5),true,(638589/1000000)⟩, ⟨areaIndex (1,2,3),true,(68821/200000)⟩, ⟨areaIndex (0,5,9),true,(251101/500000)⟩,
   ⟨areaIndex (0,5,7),true,(368931/1000000)⟩, ⟨areaIndex (0,4,5),true,(313057/1000000)⟩, ⟨areaIndex (0,3,5),true,(255133/500000)⟩,
   ⟨areaIndex (0,2,9),true,(211679/500000)⟩, ⟨areaIndex (0,2,3),true,(511647/1000000)⟩, ⟨areaIndex (0,1,9),true,(101121/250000)⟩,
   ⟨areaIndex (4,7,9),true,(57851/500000)⟩, ⟨areaIndex (5,7,9),true,(180589/1000000)⟩, ⟨areaIndex (0,1,3),true,(28899/100000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 78,[13, 26, 24],⟨areaIndex (1,4,5),true,(77953/200000)⟩⟩, .regular ⟨.polynomial 28,[20, 386, 10],⟨areaIndex (1,4,9),true,(439541/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[28, 66, 370],⟨areaIndex (1,5,7),true,(485131/1000000)⟩⟩, .regular ⟨.polynomial 79,[0, 388, 13],⟨areaIndex (1,5,9),true,(2371/3125)⟩⟩,
   .regular ⟨.polynomial 69,[386, 25, 71],⟨areaIndex (2,3,8),true,(26049/62500)⟩⟩, .regular ⟨.polynomial 29,[17, 381, 29],⟨areaIndex (2,4,5),true,(390151/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[385, 37, 15],⟨areaIndex (2,4,9),true,(63027/200000)⟩⟩, .regular ⟨.polynomial 31,[383, 28, 375],⟨areaIndex (2,5,7),true,(166687/500000)⟩⟩,
   .regular ⟨.polynomial 32,[9],⟨areaIndex (1,2,5),true,(68821/200000)⟩⟩, .regular ⟨.polynomial 33,[13],⟨areaIndex (0,2,5),true,(313057/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[45],⟨areaIndex (2,4,5),false,(41847/62500)⟩⟩, .regular ⟨.polynomial 35,[5],⟨areaIndex (2,3,4),false,(609849/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(609849/1000000)⟩, ⟨areaIndex (2,4,5),false,(41847/62500)⟩, ⟨areaIndex (0,2,5),true,(313057/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(68821/200000)⟩, ⟨areaIndex (2,5,7),true,(166687/500000)⟩, ⟨areaIndex (2,4,9),true,(63027/200000)⟩,
   ⟨areaIndex (2,4,5),true,(390151/1000000)⟩, ⟨areaIndex (2,3,8),true,(26049/62500)⟩, ⟨areaIndex (1,5,9),true,(2371/3125)⟩,
   ⟨areaIndex (1,5,7),true,(485131/1000000)⟩, ⟨areaIndex (1,4,9),true,(439541/1000000)⟩, ⟨areaIndex (1,4,5),true,(77953/200000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,9), 7,2,5, false⟩,[377, 397, 407, 29, 2, 3, 361],⟨areaIndex (2,5,7),false,(522059/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,4,5, false⟩,[378, 398, 408, 30, 17, 12, 31],⟨areaIndex (4,5,7),true,(194351/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,5,9, true⟩,[379, 399, 409, 31, 16, 10],⟨areaIndex (5,7,9),true,(22783/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[378, 46, 410, 29, 45, 50, 388],⟨areaIndex (3,4,7),true,(14637/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[379, 47, 411, 30, 21, 62, 44],⟨areaIndex (3,5,7),true,(54957/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[380, 48, 412, 31, 33, 12, 77],⟨areaIndex (3,7,8),true,(90263/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,7,9, false⟩,[380, 43, 45, 34, 413, 390, 3],⟨areaIndex (7,8,9),true,(57011/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[380, 43, 46, 419, 30, 48, 19],⟨areaIndex (1,3,8),true,(318379/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[381, 44, 47, 420, 37, 39, 17],⟨areaIndex (1,7,8),true,(31943/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,9, false⟩,[382, 45, 48, 421, 27, 14, 66],⟨areaIndex (2,8,9),true,(382549/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[379, 394, 407, 412, 71, 38, 37],⟨areaIndex (0,7,8),true,(39963/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,2,7, false⟩,[334, 391, 2, 49, 55, 15],⟨areaIndex (2,7,8),true,(29529/200000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(29529/200000)⟩, ⟨areaIndex (0,7,8),true,(39963/250000)⟩, ⟨areaIndex (2,8,9),true,(382549/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(31943/125000)⟩, ⟨areaIndex (1,3,8),true,(318379/1000000)⟩, ⟨areaIndex (7,8,9),true,(57011/500000)⟩,
   ⟨areaIndex (3,7,8),true,(90263/500000)⟩, ⟨areaIndex (3,5,7),true,(54957/200000)⟩, ⟨areaIndex (3,4,7),true,(14637/100000)⟩,
   ⟨areaIndex (5,7,9),true,(22783/125000)⟩, ⟨areaIndex (4,5,7),true,(194351/1000000)⟩, ⟨areaIndex (2,5,7),false,(522059/1000000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.barycentric ⟨(1,7,5), 8,3,9, true⟩,[335, 392, 3, 50, 413, 52, 396],⟨areaIndex (3,8,9),true,(132469/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,4,9, true⟩,[336, 393, 4, 51, 23, 43, 34],⟨areaIndex (4,8,9),true,(165797/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[339, 9, 18, 408, 27, 17],⟨areaIndex (1,2,7),true,(161761/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,0,5, true⟩,[14, 395, 3, 403, 17, 30],⟨areaIndex (0,5,8),true,(121489/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,1,3, true⟩,[15, 396, 4, 404, 29, 386, 418],⟨areaIndex (1,3,8),false,(559463/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,1,5, true⟩,[16, 397, 5, 405, 20, 26],⟨areaIndex (1,5,8),true,(3693/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[17, 398, 6, 406, 65, 404, 14],⟨areaIndex (3,4,8),true,(72403/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[18, 399, 7, 407, 77, 14],⟨areaIndex (3,5,8),true,(187233/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,4,5, false⟩,[19, 400, 8, 408, 26, 18],⟨areaIndex (4,5,8),true,(104123/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[20, 401, 9, 409, 78, 18],⟨areaIndex (5,8,9),true,(159293/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,0,1, false⟩,[383, 0, 12, 410, 442, 441, 42],⟨areaIndex (0,1,8),true,(63187/500000)⟩⟩, .regular ⟨.polynomial 37,[17, 403],⟨areaIndex (2,3,5),true,(97547/125000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(97547/125000)⟩, ⟨areaIndex (0,1,8),true,(63187/500000)⟩, ⟨areaIndex (5,8,9),true,(159293/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(104123/1000000)⟩, ⟨areaIndex (3,5,8),true,(187233/1000000)⟩, ⟨areaIndex (3,4,8),true,(72403/500000)⟩,
   ⟨areaIndex (1,5,8),true,(3693/25000)⟩, ⟨areaIndex (1,3,8),false,(559463/1000000)⟩, ⟨areaIndex (0,5,8),true,(121489/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(161761/1000000)⟩, ⟨areaIndex (4,8,9),true,(165797/1000000)⟩, ⟨areaIndex (3,8,9),true,(132469/1000000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 38,[404, 17],⟨areaIndex (2,5,9),true,(44617/62500)⟩⟩, .regular ⟨.polynomial 40,[53, 9, 5],⟨areaIndex (0,3,5),true,(256959/500000)⟩⟩,
   .regular ⟨.polynomial 41,[10, 15, 406],⟨areaIndex (0,5,7),true,(374341/1000000)⟩⟩, .regular ⟨.polynomial 42,[11, 54, 5],⟨areaIndex (0,5,9),true,(505811/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[13, 430, 422],⟨areaIndex (1,2,3),true,(347761/1000000)⟩⟩, .regular ⟨.polynomial 70,[21, 11, 9],⟨areaIndex (1,3,5),true,(163333/250000)⟩⟩,
   .regular ⟨.polynomial 44,[12, 21, 410],⟨areaIndex (1,5,7),true,(62033/125000)⟩⟩, .regular ⟨.polynomial 71,[0, 428, 28],⟨areaIndex (1,5,9),true,(96441/125000)⟩⟩,
   .regular ⟨.polynomial 71,[399, 1, 429],⟨areaIndex (5,7,9),false,(190689/500000)⟩⟩, .regular ⟨.polynomial 80,[24, 430, 26],⟨areaIndex (1,8,9),true,(231283/500000)⟩⟩,
   .regular ⟨.polynomial 45,[428, 425, 30],⟨areaIndex (2,3,4),true,(33237/100000)⟩⟩, .regular ⟨.polynomial 72,[59, 423, 14],⟨areaIndex (2,4,5),true,(78729/200000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(78729/200000)⟩, ⟨areaIndex (2,3,4),true,(33237/100000)⟩, ⟨areaIndex (1,8,9),true,(231283/500000)⟩,
   ⟨areaIndex (5,7,9),false,(190689/500000)⟩, ⟨areaIndex (1,5,9),true,(96441/125000)⟩, ⟨areaIndex (1,5,7),true,(62033/125000)⟩,
   ⟨areaIndex (1,3,5),true,(163333/250000)⟩, ⟨areaIndex (1,2,3),true,(347761/1000000)⟩, ⟨areaIndex (0,5,9),true,(505811/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(374341/1000000)⟩, ⟨areaIndex (0,3,5),true,(256959/500000)⟩, ⟨areaIndex (2,5,9),true,(44617/62500)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 47,[424, 24, 416],⟨areaIndex (2,5,7),true,(66729/200000)⟩⟩, .regular ⟨.polynomial 49,[8, 0, 40, 431, 362],⟨areaIndex (1,2,7),true,(20401/125000)⟩⟩,
   .regular ⟨.polynomial 3,[432, 13, 431, 1, 363],⟨areaIndex (2,7,9),true,(6713/62500)⟩⟩, .regular ⟨.polynomial 67,[58, 425, 13, 4, 364],⟨areaIndex (0,3,4),true,(240787/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[11, 426, 10, 5, 365],⟨areaIndex (1,3,4),true,(275071/1000000)⟩⟩, .regular ⟨.polynomial 5,[17, 426, 434, 427, 41],⟨areaIndex (3,5,9),true,(133187/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[44, 422, 15, 430, 41],⟨areaIndex (0,5,8),true,(122453/1000000)⟩⟩, .regular ⟨.polynomial 73,[46, 423, 12, 431, 42],⟨areaIndex (1,5,8),true,(149703/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[20, 424, 432, 39, 43],⟨areaIndex (3,5,8),true,(187967/1000000)⟩⟩, .regular ⟨.polynomial 74,[9, 425, 433, 43, 44],⟨areaIndex (4,5,8),true,(52373/500000)⟩⟩,
   .regular ⟨.polynomial 9,[434, 43, 21, 426, 45],⟨areaIndex (5,8,9),true,(79819/500000)⟩⟩, .regular ⟨.polynomial 54,[67, 5, 19, 448, 414],⟨areaIndex (0,3,9),true,(200891/1000000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(200891/1000000)⟩, ⟨areaIndex (5,8,9),true,(79819/500000)⟩, ⟨areaIndex (4,5,8),true,(52373/500000)⟩,
   ⟨areaIndex (3,5,8),true,(187967/1000000)⟩, ⟨areaIndex (1,5,8),true,(149703/1000000)⟩, ⟨areaIndex (0,5,8),true,(122453/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(133187/1000000)⟩, ⟨areaIndex (1,3,4),true,(275071/1000000)⟩, ⟨areaIndex (0,3,4),true,(240787/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(6713/62500)⟩, ⟨areaIndex (1,2,7),true,(20401/125000)⟩, ⟨areaIndex (2,5,7),true,(66729/200000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 10,[20, 445, 455, 16, 425],⟨areaIndex (5,7,9),true,(184637/1000000)⟩⟩, .regular ⟨.polynomial 75,[12, 77, 429, 68, 437, 81, 423],⟨areaIndex (2,7,8),true,(153973/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[20, 457, 8, 79, 451, 23, 417],⟨areaIndex (0,3,7),true,(200177/1000000)⟩⟩, .regular ⟨.polynomial 18,[16, 20, 437, 13, 15, 453, 376],⟨areaIndex (1,4,7),true,(238953/1000000)⟩⟩,
   .regular ⟨.polynomial 81,[438, 18, 10, 77, 437, 8, 35],⟨areaIndex (4,5,9),true,(33967/250000)⟩⟩, .regular ⟨.polynomial 55,[450, 55, 460, 56, 73, 16, 414],⟨areaIndex (0,1,7),true,(56473/250000)⟩⟩,
   .regular ⟨.polynomial 56,[14, 442, 35, 56, 466, 30, 55],⟨areaIndex (0,3,8),true,(26193/125000)⟩⟩, .regular ⟨.polynomial 57,[4, 443, 49, 57, 0, 18, 380],⟨areaIndex (0,7,8),true,(39979/250000)⟩⟩,
   .regular ⟨.polynomial 58,[1, 31, 43, 58, 8, 444, 381],⟨areaIndex (0,8,9),true,(115623/500000)⟩⟩, .regular ⟨.polynomial 59,[476, 18, 29, 19, 77, 20, 424],⟨areaIndex (0,2,7),true,(29297/125000)⟩⟩,
   .regular ⟨.polynomial 22,[477, 44, 26, 470, 78, 12, 430],⟨areaIndex (1,4,8),true,(37169/250000)⟩⟩, .regular ⟨.polynomial 76,[30, 13, 35, 0, 62, 40, 429],⟨areaIndex (2,4,8),true,(102153/500000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(102153/500000)⟩, ⟨areaIndex (1,4,8),true,(37169/250000)⟩, ⟨areaIndex (0,2,7),true,(29297/125000)⟩,
   ⟨areaIndex (0,8,9),true,(115623/500000)⟩, ⟨areaIndex (0,7,8),true,(39979/250000)⟩, ⟨areaIndex (0,3,8),true,(26193/125000)⟩,
   ⟨areaIndex (0,1,7),true,(56473/250000)⟩, ⟨areaIndex (4,5,9),true,(33967/250000)⟩, ⟨areaIndex (1,4,7),true,(238953/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(200177/1000000)⟩, ⟨areaIndex (2,7,8),true,(153973/1000000)⟩, ⟨areaIndex (5,7,9),true,(184637/1000000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 82,[30, 467, 34, 457, 479, 444, 27],⟨areaIndex (0,1,3),true,(61463/200000)⟩⟩, .regular ⟨.polynomial 61,[26, 12, 447, 22, 25, 445, 386],⟨areaIndex (4,7,9),true,(29759/250000)⟩⟩,
   .regular ⟨.polynomial 23,[8, 469, 459],⟨areaIndex (0,1,9),true,(102973/250000)⟩⟩, .regular ⟨.polynomial 24,[5, 12, 457],⟨areaIndex (0,2,3),true,(527553/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[9, 21, 19],⟨areaIndex (0,3,5),true,(129991/250000)⟩⟩, .regular ⟨.polynomial 62,[477, 22, 19],⟨areaIndex (0,4,5),true,(320199/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[23, 10, 446],⟨areaIndex (0,5,7),true,(375369/1000000)⟩⟩, .regular ⟨.polynomial 27,[24, 10, 20],⟨areaIndex (0,5,9),true,(513337/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[30, 470, 462],⟨areaIndex (1,2,3),true,(43651/125000)⟩⟩, .regular ⟨.polynomial 77,[61, 25, 24],⟨areaIndex (1,3,5),true,(656049/1000000)⟩⟩,
   .regular ⟨.polynomial 78,[11, 26, 24],⟨areaIndex (1,4,5),true,(129/320)⟩⟩, .regular ⟨.polynomial 28,[19, 468, 9],⟨areaIndex (1,4,9),true,(450989/1000000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(450989/1000000)⟩, ⟨areaIndex (1,4,5),true,(129/320)⟩, ⟨areaIndex (1,3,5),true,(656049/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(43651/125000)⟩, ⟨areaIndex (0,5,9),true,(513337/1000000)⟩, ⟨areaIndex (0,5,7),true,(375369/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(320199/1000000)⟩, ⟨areaIndex (0,3,5),true,(129991/250000)⟩, ⟨areaIndex (0,2,3),true,(527553/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(102973/250000)⟩, ⟨areaIndex (4,7,9),true,(29759/250000)⟩, ⟨areaIndex (0,1,3),true,(61463/200000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 65,[28, 63, 452],⟨areaIndex (1,5,7),true,(498247/1000000)⟩⟩, .regular ⟨.polynomial 79,[0, 470, 24],⟨areaIndex (1,5,9),true,(193971/250000)⟩⟩,
   .regular ⟨.polynomial 69,[468, 24, 68],⟨areaIndex (2,3,8),true,(427499/1000000)⟩⟩, .regular ⟨.polynomial 29,[15, 463, 29],⟨areaIndex (2,4,5),true,(100513/250000)⟩⟩,
   .regular ⟨.polynomial 31,[464, 26, 456],⟨areaIndex (2,5,7),true,(339973/1000000)⟩⟩, .regular ⟨.polynomial 32,[8],⟨areaIndex (1,2,5),true,(43651/125000)⟩⟩,
   .regular ⟨.polynomial 33,[12],⟨areaIndex (0,2,5),true,(320199/1000000)⟩⟩, .regular ⟨.polynomial 35,[44],⟨areaIndex (2,4,5),false,(66763/100000)⟩⟩,
   .regular ⟨.polynomial 35,[4],⟨areaIndex (2,3,4),false,(149487/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,2,5, false⟩,[458, 478, 488, 27, 2, 3, 442],⟨areaIndex (2,5,7),false,(520289/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,4,5, false⟩,[459, 479, 489, 28, 16, 11, 29],⟨areaIndex (4,5,7),true,(25143/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,5,9, true⟩,[460, 480, 490, 29, 15, 9],⟨areaIndex (5,7,9),true,(93177/500000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(93177/500000)⟩, ⟨areaIndex (4,5,7),true,(25143/125000)⟩, ⟨areaIndex (2,5,7),false,(520289/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(149487/250000)⟩, ⟨areaIndex (2,4,5),false,(66763/100000)⟩, ⟨areaIndex (0,2,5),true,(320199/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(43651/125000)⟩, ⟨areaIndex (2,5,7),true,(339973/1000000)⟩, ⟨areaIndex (2,4,5),true,(100513/250000)⟩,
   ⟨areaIndex (2,3,8),true,(427499/1000000)⟩, ⟨areaIndex (1,5,9),true,(193971/250000)⟩, ⟨areaIndex (1,5,7),true,(498247/1000000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[459, 45, 491, 26, 44, 49, 469],⟨areaIndex (3,4,7),true,(147949/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[460, 46, 492, 27, 20, 61, 43],⟨areaIndex (3,5,7),true,(139887/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[461, 47, 493, 28, 31, 11, 73],⟨areaIndex (3,7,8),true,(183933/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,7,9, false⟩,[461, 42, 44, 32, 494, 471, 3],⟨areaIndex (7,8,9),true,(115451/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[461, 42, 45, 500, 27, 47, 18],⟨areaIndex (1,3,8),true,(82453/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[462, 43, 46, 501, 35, 37, 16],⟨areaIndex (1,7,8),true,(2111/8000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[459, 474, 487, 492, 67, 35, 33],⟨areaIndex (0,7,8),true,(162327/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,2,7, false⟩,[414, 471, 1, 47, 53, 14],⟨areaIndex (2,7,8),true,(6201/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,3,9, true⟩,[415, 472, 2, 48, 493, 50, 476],⟨areaIndex (3,8,9),true,(134239/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,4,9, true⟩,[416, 473, 3, 49, 21, 40, 31],⟨areaIndex (4,8,9),true,(42807/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[419, 8, 17, 488, 25, 16],⟨areaIndex (1,2,7),true,(1667/10000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,0,5, true⟩,[13, 475, 3, 483, 16, 28],⟨areaIndex (0,5,8),true,(12433/100000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(12433/100000)⟩, ⟨areaIndex (1,2,7),true,(1667/10000)⟩, ⟨areaIndex (4,8,9),true,(42807/250000)⟩,
   ⟨areaIndex (3,8,9),true,(134239/1000000)⟩, ⟨areaIndex (2,7,8),true,(6201/40000)⟩, ⟨areaIndex (0,7,8),true,(162327/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(2111/8000)⟩, ⟨areaIndex (1,3,8),true,(82453/250000)⟩, ⟨areaIndex (7,8,9),true,(115451/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(183933/1000000)⟩, ⟨areaIndex (3,5,7),true,(139887/500000)⟩, ⟨areaIndex (3,4,7),true,(147949/1000000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,5), 8,1,3, true⟩,[14, 476, 4, 484, 27, 466, 498],⟨areaIndex (1,3,8),false,(278543/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,1,5, true⟩,[15, 477, 5, 485, 19, 24],⟨areaIndex (1,5,8),true,(151479/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[16, 478, 6, 486, 63, 484, 13],⟨areaIndex (3,4,8),true,(18201/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[17, 479, 7, 487, 75, 13],⟨areaIndex (3,5,8),true,(94749/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,4,5, false⟩,[18, 480, 8, 488, 24, 17],⟨areaIndex (4,5,8),true,(107819/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[19, 481, 9, 489, 76, 17],⟨areaIndex (5,8,9),true,(10057/62500)⟩⟩,
   .regular ⟨.polynomial 37,[15, 482],⟨areaIndex (2,3,5),true,(783783/1000000)⟩⟩, .regular ⟨.polynomial 38,[483, 15],⟨areaIndex (2,5,9),true,(715301/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[49, 8, 4],⟨areaIndex (0,3,5),true,(130843/250000)⟩⟩, .regular ⟨.polynomial 41,[9, 14, 485],⟨areaIndex (0,5,7),true,(379657/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[10, 49, 4],⟨areaIndex (0,5,9),true,(64561/125000)⟩⟩, .regular ⟨.polynomial 43,[12, 509, 501],⟨areaIndex (1,2,3),true,(3527/10000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(3527/10000)⟩, ⟨areaIndex (0,5,9),true,(64561/125000)⟩, ⟨areaIndex (0,5,7),true,(379657/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(130843/250000)⟩, ⟨areaIndex (2,5,9),true,(715301/1000000)⟩, ⟨areaIndex (2,3,5),true,(783783/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(10057/62500)⟩, ⟨areaIndex (4,5,8),true,(107819/1000000)⟩, ⟨areaIndex (3,5,8),true,(94749/500000)⟩,
   ⟨areaIndex (3,4,8),true,(18201/125000)⟩, ⟨areaIndex (1,5,8),true,(151479/1000000)⟩, ⟨areaIndex (1,3,8),false,(278543/500000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 70,[19, 10, 8],⟨areaIndex (1,3,5),true,(670789/1000000)⟩⟩, .regular ⟨.polynomial 44,[11, 19, 489],⟨areaIndex (1,5,7),true,(254177/500000)⟩⟩,
   .regular ⟨.polynomial 71,[0, 507, 26],⟨areaIndex (1,5,9),true,(196927/250000)⟩⟩, .regular ⟨.polynomial 71,[478, 1, 508],⟨areaIndex (5,7,9),false,(46161/125000)⟩⟩,
   .regular ⟨.polynomial 80,[22, 509, 24],⟨areaIndex (1,8,9),true,(236163/500000)⟩⟩, .regular ⟨.polynomial 45,[507, 504, 28],⟨areaIndex (2,3,4),true,(333949/1000000)⟩⟩,
   .regular ⟨.polynomial 72,[54, 502, 13],⟨areaIndex (2,4,5),true,(3241/8000)⟩⟩, .regular ⟨.polynomial 47,[503, 23, 495],⟨areaIndex (2,5,7),true,(13641/40000)⟩⟩,
   .regular ⟨.polynomial 49,[8, 0, 38, 510, 441],⟨areaIndex (1,2,7),true,(84209/500000)⟩⟩, .regular ⟨.polynomial 3,[511, 13, 510, 1, 442],⟨areaIndex (2,7,9),true,(108311/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[54, 504, 13, 4, 443],⟨areaIndex (0,3,4),true,(246793/1000000)⟩⟩, .regular ⟨.polynomial 50,[11, 505, 10, 5, 444],⟨areaIndex (1,3,4),true,(141571/500000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(141571/500000)⟩, ⟨areaIndex (0,3,4),true,(246793/1000000)⟩, ⟨areaIndex (2,7,9),true,(108311/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(84209/500000)⟩, ⟨areaIndex (2,5,7),true,(13641/40000)⟩, ⟨areaIndex (2,4,5),true,(3241/8000)⟩,
   ⟨areaIndex (2,3,4),true,(333949/1000000)⟩, ⟨areaIndex (1,8,9),true,(236163/500000)⟩, ⟨areaIndex (5,7,9),false,(46161/125000)⟩,
   ⟨areaIndex (1,5,9),true,(196927/250000)⟩, ⟨areaIndex (1,5,7),true,(254177/500000)⟩, ⟨areaIndex (1,3,5),true,(670789/1000000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 5,[17, 505, 513, 506, 39],⟨areaIndex (3,5,9),true,(136367/1000000)⟩⟩, .regular ⟨.polynomial 83,[495, 41, 42, 507, 18],⟨areaIndex (0,4,5),false,(176043/250000)⟩⟩,
   .regular ⟨.polynomial 52,[43, 502, 16, 510, 40],⟨areaIndex (0,5,8),true,(125097/1000000)⟩⟩, .regular ⟨.polynomial 73,[45, 503, 13, 511, 41],⟨areaIndex (1,5,8),true,(76643/500000)⟩⟩,
   .regular ⟨.polynomial 8,[21, 504, 512, 38, 42],⟨areaIndex (3,5,8),true,(190107/1000000)⟩⟩, .regular ⟨.polynomial 74,[10, 505, 513, 42, 43],⟨areaIndex (4,5,8),true,(6773/62500)⟩⟩,
   .regular ⟨.polynomial 9,[514, 42, 22, 506, 44],⟨areaIndex (5,8,9),true,(161167/1000000)⟩⟩, .regular ⟨.polynomial 54,[64, 6, 20, 528, 494],⟨areaIndex (0,3,9),true,(103163/500000)⟩⟩,
   .regular ⟨.polynomial 10,[21, 525, 535, 17, 505],⟨areaIndex (5,7,9),true,(188519/1000000)⟩⟩, .regular ⟨.polynomial 75,[13, 74, 509, 65, 517, 78, 503],⟨areaIndex (2,7,8),true,(159693/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[21, 537, 9, 76, 531, 24, 497],⟨areaIndex (0,3,7),true,(102567/500000)⟩⟩, .regular ⟨.polynomial 18,[17, 21, 517, 14, 16, 533, 456],⟨areaIndex (1,4,7),true,(245979/1000000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(245979/1000000)⟩, ⟨areaIndex (0,3,7),true,(102567/500000)⟩, ⟨areaIndex (2,7,8),true,(159693/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(188519/1000000)⟩, ⟨areaIndex (0,3,9),true,(103163/500000)⟩, ⟨areaIndex (5,8,9),true,(161167/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(6773/62500)⟩, ⟨areaIndex (3,5,8),true,(190107/1000000)⟩, ⟨areaIndex (1,5,8),true,(76643/500000)⟩,
   ⟨areaIndex (0,5,8),true,(125097/1000000)⟩, ⟨areaIndex (0,4,5),false,(176043/250000)⟩, ⟨areaIndex (3,5,9),true,(136367/1000000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 81,[518, 19, 11, 73, 517, 8, 35],⟨areaIndex (4,5,9),true,(140833/1000000)⟩⟩, .regular ⟨.polynomial 55,[530, 54, 540, 55, 70, 17, 494],⟨areaIndex (0,1,7),true,(233553/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[15, 522, 35, 55, 546, 31, 54],⟨areaIndex (0,3,8),true,(13337/62500)⟩⟩, .regular ⟨.polynomial 57,[4, 523, 48, 56, 0, 19, 460],⟨areaIndex (0,7,8),true,(166201/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[1, 32, 43, 57, 8, 524, 461],⟨areaIndex (0,8,9),true,(59209/250000)⟩⟩, .regular ⟨.polynomial 59,[556, 19, 30, 20, 74, 21, 504],⟨areaIndex (0,2,7),true,(61177/250000)⟩⟩,
   .regular ⟨.polynomial 22,[557, 44, 27, 550, 75, 12, 510],⟨areaIndex (1,4,8),true,(30717/200000)⟩⟩, .regular ⟨.polynomial 76,[31, 13, 36, 0, 61, 40, 509],⟨areaIndex (2,4,8),true,(105773/500000)⟩⟩,
   .regular ⟨.polynomial 82,[31, 547, 35, 537, 559, 524, 28],⟨areaIndex (0,1,3),true,(324153/1000000)⟩⟩, .regular ⟨.polynomial 61,[27, 12, 527, 23, 26, 525, 466],⟨areaIndex (4,7,9),true,(15257/125000)⟩⟩,
   .regular ⟨.polynomial 23,[8, 549, 539],⟨areaIndex (0,1,9),true,(419553/1000000)⟩⟩, .regular ⟨.polynomial 24,[5, 12, 537],⟨areaIndex (0,2,3),true,(271421/500000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(271421/500000)⟩, ⟨areaIndex (0,1,9),true,(419553/1000000)⟩, ⟨areaIndex (4,7,9),true,(15257/125000)⟩,
   ⟨areaIndex (0,1,3),true,(324153/1000000)⟩, ⟨areaIndex (2,4,8),true,(105773/500000)⟩, ⟨areaIndex (1,4,8),true,(30717/200000)⟩,
   ⟨areaIndex (0,2,7),true,(61177/250000)⟩, ⟨areaIndex (0,8,9),true,(59209/250000)⟩, ⟨areaIndex (0,7,8),true,(166201/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(13337/62500)⟩, ⟨areaIndex (0,1,7),true,(233553/1000000)⟩, ⟨areaIndex (4,5,9),true,(140833/1000000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.polynomial 26,[9, 21, 19],⟨areaIndex (0,3,5),true,(132149/250000)⟩⟩, .regular ⟨.polynomial 62,[557, 22, 19],⟨areaIndex (0,4,5),true,(65293/200000)⟩⟩,
   .regular ⟨.polynomial 63,[23, 10, 526],⟨areaIndex (0,5,7),true,(192149/500000)⟩⟩, .regular ⟨.polynomial 27,[24, 10, 20],⟨areaIndex (0,5,9),true,(5231/10000)⟩⟩,
   .regular ⟨.polynomial 64,[31, 550, 542],⟨areaIndex (1,2,3),true,(177209/500000)⟩⟩, .regular ⟨.polynomial 77,[60, 25, 24],⟨areaIndex (1,3,5),true,(134641/200000)⟩⟩,
   .regular ⟨.polynomial 78,[11, 26, 24],⟨areaIndex (1,4,5),true,(415239/1000000)⟩⟩, .regular ⟨.polynomial 28,[19, 548, 9],⟨areaIndex (1,4,9),true,(92207/200000)⟩⟩,
   .regular ⟨.polynomial 65,[28, 62, 532],⟨areaIndex (1,5,7),true,(510161/1000000)⟩⟩, .regular ⟨.polynomial 79,[0, 550, 24],⟨areaIndex (1,5,9),true,(2474/3125)⟩⟩,
   .regular ⟨.polynomial 69,[548, 24, 67],⟨areaIndex (2,3,8),true,(218313/500000)⟩⟩, .regular ⟨.polynomial 29,[15, 543, 29],⟨areaIndex (2,4,5),true,(206457/500000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(206457/500000)⟩, ⟨areaIndex (2,3,8),true,(218313/500000)⟩, ⟨areaIndex (1,5,9),true,(2474/3125)⟩,
   ⟨areaIndex (1,5,7),true,(510161/1000000)⟩, ⟨areaIndex (1,4,9),true,(92207/200000)⟩, ⟨areaIndex (1,4,5),true,(415239/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(134641/200000)⟩, ⟨areaIndex (1,2,3),true,(177209/500000)⟩, ⟨areaIndex (0,5,9),true,(5231/10000)⟩,
   ⟨areaIndex (0,5,7),true,(192149/500000)⟩, ⟨areaIndex (0,4,5),true,(65293/200000)⟩, ⟨areaIndex (0,3,5),true,(132149/250000)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.polynomial 31,[544, 26, 536],⟨areaIndex (2,5,7),true,(345693/1000000)⟩⟩, .regular ⟨.polynomial 32,[8],⟨areaIndex (1,2,5),true,(177209/500000)⟩⟩,
   .regular ⟨.polynomial 33,[12],⟨areaIndex (0,2,5),true,(65293/200000)⟩⟩, .regular ⟨.polynomial 35,[45],⟨areaIndex (2,4,5),false,(666051/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[4],⟨areaIndex (2,3,4),false,(293543/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,2,5, false⟩,[538, 558, 568, 27, 2, 3, 522],⟨areaIndex (2,5,7),false,(51863/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,4,5, false⟩,[539, 559, 569, 28, 16, 11, 29],⟨areaIndex (4,5,7),true,(20733/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,5,9, true⟩,[540, 560, 570, 29, 15, 9],⟨areaIndex (5,7,9),true,(190049/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[539, 46, 571, 26, 45, 50, 549],⟨areaIndex (3,4,7),true,(14929/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[540, 47, 572, 27, 20, 62, 44],⟨areaIndex (3,5,7),true,(142169/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[541, 48, 573, 28, 31, 11, 73],⟨areaIndex (3,7,8),true,(187113/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,7,9, false⟩,[541, 42, 44, 32, 574, 551, 3],⟨areaIndex (7,8,9),true,(3649/31250)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(3649/31250)⟩, ⟨areaIndex (3,7,8),true,(187113/1000000)⟩, ⟨areaIndex (3,5,7),true,(142169/500000)⟩,
   ⟨areaIndex (3,4,7),true,(14929/100000)⟩, ⟨areaIndex (5,7,9),true,(190049/1000000)⟩, ⟨areaIndex (4,5,7),true,(20733/100000)⟩,
   ⟨areaIndex (2,5,7),false,(51863/100000)⟩, ⟨areaIndex (2,3,4),false,(293543/500000)⟩, ⟨areaIndex (2,4,5),false,(666051/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(65293/200000)⟩, ⟨areaIndex (1,2,5),true,(177209/500000)⟩, ⟨areaIndex (2,5,7),true,(345693/1000000)⟩] ++ state42

theorem steps43_checked : replay facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[46, 42, 45, 580, 27, 48, 18],⟨areaIndex (1,3,8),true,(42621/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[47, 43, 46, 581, 35, 37, 16],⟨areaIndex (1,7,8),true,(68073/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,2,7, false⟩,[493, 550, 0, 46, 53, 13],⟨areaIndex (2,7,8),true,(162273/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,3,9, true⟩,[494, 551, 1, 47, 572, 50, 555],⟨areaIndex (3,8,9),true,(136019/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,4,9, true⟩,[495, 552, 2, 48, 20, 39, 30],⟨areaIndex (4,8,9),true,(88103/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[498, 7, 16, 567, 24, 15],⟨areaIndex (1,2,7),true,(171423/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,0,5, true⟩,[12, 554, 3, 562, 15, 27],⟨areaIndex (0,5,8),true,(127453/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,1,3, true⟩,[13, 555, 4, 563, 26, 545, 577],⟨areaIndex (1,3,8),false,(277383/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,1,5, true⟩,[14, 556, 5, 564, 18, 23],⟨areaIndex (1,5,8),true,(31007/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[15, 557, 6, 565, 63, 563, 12],⟨areaIndex (3,4,8),true,(1463/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[16, 558, 7, 566, 75, 12],⟨areaIndex (3,5,8),true,(191533/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,4,5, false⟩,[17, 559, 8, 567, 23, 16],⟨areaIndex (4,5,8),true,(111221/1000000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(111221/1000000)⟩, ⟨areaIndex (3,5,8),true,(191533/1000000)⟩, ⟨areaIndex (3,4,8),true,(1463/10000)⟩,
   ⟨areaIndex (1,5,8),true,(31007/200000)⟩, ⟨areaIndex (1,3,8),false,(277383/500000)⟩, ⟨areaIndex (0,5,8),true,(127453/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(171423/1000000)⟩, ⟨areaIndex (4,8,9),true,(88103/500000)⟩, ⟨areaIndex (3,8,9),true,(136019/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(162273/1000000)⟩, ⟨areaIndex (1,7,8),true,(68073/250000)⟩, ⟨areaIndex (1,3,8),true,(42621/125000)⟩] ++ state43

theorem steps44_checked : replay facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[18, 560, 9, 568, 76, 16],⟨areaIndex (5,8,9),true,(81173/500000)⟩⟩, .regular ⟨.polynomial 37,[14, 561],⟨areaIndex (2,3,5),true,(786963/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[562, 14],⟨areaIndex (2,5,9),true,(358309/500000)⟩⟩, .regular ⟨.polynomial 40,[48, 8, 4],⟨areaIndex (0,3,5),true,(266189/500000)⟩⟩,
   .regular ⟨.polynomial 41,[9, 48, 564],⟨areaIndex (0,5,7),true,(193327/500000)⟩⟩, .regular ⟨.polynomial 42,[10, 48, 4],⟨areaIndex (0,5,9),true,(105327/200000)⟩⟩,
   .regular ⟨.polynomial 43,[12, 588, 580],⟨areaIndex (1,2,3),true,(357423/1000000)⟩⟩, .regular ⟨.polynomial 70,[18, 10, 8],⟨areaIndex (1,3,5),true,(42971/62500)⟩⟩,
   .regular ⟨.polynomial 44,[11, 18, 568],⟨areaIndex (1,5,7),true,(520327/1000000)⟩⟩, .regular ⟨.polynomial 71,[0, 586, 25],⟨areaIndex (1,5,9),true,(50211/62500)⟩⟩,
   .regular ⟨.polynomial 71,[557, 1, 587],⟨areaIndex (5,7,9),false,(71463/200000)⟩⟩, .regular ⟨.polynomial 80,[21, 588, 23],⟨areaIndex (1,8,9),true,(24103/50000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(24103/50000)⟩, ⟨areaIndex (5,7,9),false,(71463/200000)⟩, ⟨areaIndex (1,5,9),true,(50211/62500)⟩,
   ⟨areaIndex (1,5,7),true,(520327/1000000)⟩, ⟨areaIndex (1,3,5),true,(42971/62500)⟩, ⟨areaIndex (1,2,3),true,(357423/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(105327/200000)⟩, ⟨areaIndex (0,5,7),true,(193327/500000)⟩, ⟨areaIndex (0,3,5),true,(266189/500000)⟩,
   ⟨areaIndex (2,5,9),true,(358309/500000)⟩, ⟨areaIndex (2,3,5),true,(786963/1000000)⟩, ⟨areaIndex (5,8,9),true,(81173/500000)⟩] ++ state44

theorem steps45_checked : replay facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step :=
  [.regular ⟨.polynomial 45,[586, 583, 27],⟨areaIndex (2,3,4),true,(33529/100000)⟩⟩, .regular ⟨.polynomial 72,[53, 581, 13],⟨areaIndex (2,4,5),true,(415767/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[582, 23, 574],⟨areaIndex (2,5,7),true,(348273/1000000)⟩⟩, .regular ⟨.polynomial 49,[8, 0, 37, 589, 520],⟨areaIndex (1,2,7),true,(34717/200000)⟩⟩,
   .regular ⟨.polynomial 3,[590, 13, 589, 1, 521],⟨areaIndex (2,7,9),true,(109189/1000000)⟩⟩, .regular ⟨.polynomial 67,[53, 583, 13, 4, 522],⟨areaIndex (0,3,4),true,(15779/62500)⟩⟩,
   .regular ⟨.polynomial 50,[11, 584, 10, 5, 523],⟨areaIndex (1,3,4),true,(290809/1000000)⟩⟩, .regular ⟨.polynomial 5,[17, 584, 592, 585, 38],⟨areaIndex (3,5,9),true,(69697/500000)⟩⟩,
   .regular ⟨.polynomial 83,[574, 40, 41, 586, 18],⟨areaIndex (0,4,5),false,(349419/500000)⟩⟩, .regular ⟨.polynomial 52,[42, 581, 16, 589, 39],⟨areaIndex (0,5,8),true,(1023/8000)⟩⟩,
   .regular ⟨.polynomial 73,[44, 582, 13, 590, 40],⟨areaIndex (1,5,8),true,(78429/500000)⟩⟩, .regular ⟨.polynomial 8,[21, 583, 591, 37, 41],⟨areaIndex (3,5,8),true,(24013/125000)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(24013/125000)⟩, ⟨areaIndex (1,5,8),true,(78429/500000)⟩, ⟨areaIndex (0,5,8),true,(1023/8000)⟩,
   ⟨areaIndex (0,4,5),false,(349419/500000)⟩, ⟨areaIndex (3,5,9),true,(69697/500000)⟩, ⟨areaIndex (1,3,4),true,(290809/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(15779/62500)⟩, ⟨areaIndex (2,7,9),true,(109189/1000000)⟩, ⟨areaIndex (1,2,7),true,(34717/200000)⟩,
   ⟨areaIndex (2,5,7),true,(348273/1000000)⟩, ⟨areaIndex (2,4,5),true,(415767/1000000)⟩, ⟨areaIndex (2,3,4),true,(33529/100000)⟩] ++ state45

theorem steps46_checked : replay facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step :=
  [.regular ⟨.polynomial 74,[10, 584, 592, 41, 42],⟨areaIndex (4,5,8),true,(27933/250000)⟩⟩, .regular ⟨.polynomial 9,[593, 41, 22, 585, 43],⟨areaIndex (5,8,9),true,(81291/500000)⟩⟩,
   .regular ⟨.polynomial 84,[21, 603, 613, 17, 15],⟨areaIndex (0,1,7),true,(7377/31250)⟩⟩, .regular ⟨.polynomial 54,[64, 7, 21, 608, 574],⟨areaIndex (0,3,9),true,(211627/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[22, 605, 615, 18, 585],⟨areaIndex (5,7,9),true,(192251/1000000)⟩⟩, .regular ⟨.polynomial 85,[610, 76, 19, 594, 577],⟨areaIndex (3,5,9),true,(139733/1000000)⟩⟩,
   .regular ⟨.polynomial 75,[15, 75, 590, 66, 598, 79, 584],⟨areaIndex (2,7,8),true,(33027/200000)⟩⟩, .regular ⟨.polynomial 14,[23, 618, 1, 4, 612, 26, 578],⟨areaIndex (0,3,7),true,(210997/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[19, 23, 598, 16, 18, 614, 537],⟨areaIndex (1,4,7),true,(126389/500000)⟩⟩, .regular ⟨.polynomial 81,[599, 21, 3, 74, 598, 10, 37],⟨areaIndex (4,5,9),true,(145791/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[611, 55, 621, 56, 71, 19, 575],⟨areaIndex (0,1,7),true,(15081/62500)⟩⟩, .regular ⟨.polynomial 56,[17, 603, 37, 56, 627, 33, 55],⟨areaIndex (0,3,8),true,(216843/1000000)⟩⟩]

def state47 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(216843/1000000)⟩, ⟨areaIndex (0,1,7),true,(15081/62500)⟩, ⟨areaIndex (4,5,9),true,(145791/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(126389/500000)⟩, ⟨areaIndex (0,3,7),true,(210997/1000000)⟩, ⟨areaIndex (2,7,8),true,(33027/200000)⟩,
   ⟨areaIndex (3,5,9),true,(139733/1000000)⟩, ⟨areaIndex (5,7,9),true,(192251/1000000)⟩, ⟨areaIndex (0,3,9),true,(211627/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(7377/31250)⟩, ⟨areaIndex (5,8,9),true,(81291/500000)⟩, ⟨areaIndex (4,5,8),true,(27933/250000)⟩] ++ state46

theorem steps47_checked : replay facts clauses state46 steps47 = some state47 := by decide +kernel

def steps48 : List Step :=
  [.regular ⟨.polynomial 57,[4, 604, 49, 57, 0, 21, 541],⟨areaIndex (0,7,8),true,(21531/125000)⟩⟩, .regular ⟨.polynomial 58,[1, 34, 45, 58, 9, 605, 542],⟨areaIndex (0,8,9),true,(3781/15625)⟩⟩,
   .regular ⟨.polynomial 59,[637, 21, 32, 22, 75, 23, 585],⟨areaIndex (0,2,7),true,(255181/1000000)⟩⟩, .regular ⟨.polynomial 22,[638, 46, 29, 631, 76, 14, 591],⟨areaIndex (1,4,8),true,(79181/500000)⟩⟩,
   .regular ⟨.polynomial 76,[33, 15, 38, 0, 62, 42, 590],⟨areaIndex (2,4,8),true,(218581/1000000)⟩⟩, .regular ⟨.polynomial 82,[33, 628, 37, 618, 640, 605, 30],⟨areaIndex (0,1,3),true,(170859/500000)⟩⟩,
   .regular ⟨.polynomial 61,[29, 13, 608, 25, 28, 606, 547],⟨areaIndex (4,7,9),true,(3903/31250)⟩⟩, .regular ⟨.polynomial 23,[8, 630, 620],⟨areaIndex (0,1,9),true,(13353/31250)⟩⟩,
   .regular ⟨.polynomial 24,[5, 12, 618],⟨areaIndex (0,2,3),true,(279589/500000)⟩⟩, .regular ⟨.polynomial 26,[9, 23, 21],⟨areaIndex (0,3,5),true,(268411/500000)⟩⟩,
   .regular ⟨.polynomial 62,[638, 24, 21],⟨areaIndex (0,4,5),true,(332607/1000000)⟩⟩, .regular ⟨.polynomial 63,[25, 10, 607],⟨areaIndex (0,5,7),true,(393123/1000000)⟩⟩]

def state48 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(393123/1000000)⟩, ⟨areaIndex (0,4,5),true,(332607/1000000)⟩, ⟨areaIndex (0,3,5),true,(268411/500000)⟩,
   ⟨areaIndex (0,2,3),true,(279589/500000)⟩, ⟨areaIndex (0,1,9),true,(13353/31250)⟩, ⟨areaIndex (4,7,9),true,(3903/31250)⟩,
   ⟨areaIndex (0,1,3),true,(170859/500000)⟩, ⟨areaIndex (2,4,8),true,(218581/1000000)⟩, ⟨areaIndex (1,4,8),true,(79181/500000)⟩,
   ⟨areaIndex (0,2,7),true,(255181/1000000)⟩, ⟨areaIndex (0,8,9),true,(3781/15625)⟩, ⟨areaIndex (0,7,8),true,(21531/125000)⟩] ++ state47

theorem steps48_checked : replay facts clauses state47 steps48 = some state48 := by decide +kernel

def steps49 : List Step :=
  [.regular ⟨.polynomial 27,[26, 10, 22],⟨areaIndex (0,5,9),true,(532441/1000000)⟩⟩, .regular ⟨.polynomial 64,[33, 631, 623],⟨areaIndex (1,2,3),true,(71917/200000)⟩⟩,
   .regular ⟨.polynomial 77,[61, 27, 26],⟨areaIndex (1,3,5),true,(68993/100000)⟩⟩, .regular ⟨.polynomial 78,[11, 28, 26],⟨areaIndex (1,4,5),true,(53369/125000)⟩⟩,
   .regular ⟨.polynomial 28,[19, 629, 9],⟨areaIndex (1,4,9),true,(235337/500000)⟩⟩, .regular ⟨.polynomial 65,[30, 63, 613],⟨areaIndex (1,5,7),true,(10443/20000)⟩⟩,
   .regular ⟨.polynomial 79,[0, 631, 25],⟨areaIndex (1,5,9),true,(807401/1000000)⟩⟩, .regular ⟨.polynomial 69,[629, 24, 68],⟨areaIndex (2,3,8),true,(6957/15625)⟩⟩,
   .regular ⟨.polynomial 29,[15, 624, 31],⟨areaIndex (2,4,5),true,(423313/1000000)⟩⟩, .regular ⟨.polynomial 31,[625, 26, 617],⟨areaIndex (2,5,7),true,(70227/200000)⟩⟩,
   .regular ⟨.polynomial 32,[8],⟨areaIndex (1,2,5),true,(71917/200000)⟩⟩, .regular ⟨.polynomial 33,[12],⟨areaIndex (0,2,5),true,(332607/1000000)⟩⟩]

def state49 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(332607/1000000)⟩, ⟨areaIndex (1,2,5),true,(71917/200000)⟩, ⟨areaIndex (2,5,7),true,(70227/200000)⟩,
   ⟨areaIndex (2,4,5),true,(423313/1000000)⟩, ⟨areaIndex (2,3,8),true,(6957/15625)⟩, ⟨areaIndex (1,5,9),true,(807401/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(10443/20000)⟩, ⟨areaIndex (1,4,9),true,(235337/500000)⟩, ⟨areaIndex (1,4,5),true,(53369/125000)⟩,
   ⟨areaIndex (1,3,5),true,(68993/100000)⟩, ⟨areaIndex (1,2,3),true,(71917/200000)⟩, ⟨areaIndex (0,5,9),true,(532441/1000000)⟩] ++ state48

theorem steps49_checked : replay facts clauses state48 steps49 = some state49 := by decide +kernel

def steps50 : List Step :=
  [.regular ⟨.polynomial 35,[47],⟨areaIndex (2,4,5),false,(66471/100000)⟩⟩, .regular ⟨.polynomial 35,[4],⟨areaIndex (2,3,4),false,(576687/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,2,5, false⟩,[619, 639, 649, 27, 2, 3, 603],⟨areaIndex (2,5,7),false,(129249/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,4,5, false⟩,[620, 640, 650, 28, 16, 11, 29],⟨areaIndex (4,5,7),true,(53359/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,5,9, true⟩,[621, 641, 651, 29, 15, 9],⟨areaIndex (5,7,9),true,(24209/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[620, 48, 652, 26, 47, 52, 630],⟨areaIndex (3,4,7),true,(150557/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[621, 49, 653, 27, 20, 64, 36],⟨areaIndex (3,5,7),true,(14447/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[622, 50, 654, 28, 31, 11, 75],⟨areaIndex (3,7,8),true,(190173/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,7,9, false⟩,[622, 44, 46, 32, 655, 632, 3],⟨areaIndex (7,8,9),true,(59027/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[48, 44, 47, 661, 27, 50, 18],⟨areaIndex (1,3,8),true,(176031/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[49, 45, 48, 662, 35, 37, 16],⟨areaIndex (1,7,8),true,(70193/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,2,7, false⟩,[574, 631, 0, 48, 55, 13],⟨areaIndex (2,7,8),true,(84787/500000)⟩⟩]

def state50 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(84787/500000)⟩, ⟨areaIndex (1,7,8),true,(70193/250000)⟩, ⟨areaIndex (1,3,8),true,(176031/500000)⟩,
   ⟨areaIndex (7,8,9),true,(59027/500000)⟩, ⟨areaIndex (3,7,8),true,(190173/1000000)⟩, ⟨areaIndex (3,5,7),true,(14447/50000)⟩,
   ⟨areaIndex (3,4,7),true,(150557/1000000)⟩, ⟨areaIndex (5,7,9),true,(24209/125000)⟩, ⟨areaIndex (4,5,7),true,(53359/250000)⟩,
   ⟨areaIndex (2,5,7),false,(129249/250000)⟩, ⟨areaIndex (2,3,4),false,(576687/1000000)⟩, ⟨areaIndex (2,4,5),false,(66471/100000)⟩] ++ state49

theorem steps50_checked : replay facts clauses state49 steps50 = some state50 := by decide +kernel

def steps51 : List Step :=
  [.regular ⟨.barycentric ⟨(1,7,5), 8,3,9, true⟩,[575, 632, 1, 49, 653, 42, 636],⟨areaIndex (3,8,9),true,(137959/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,4,9, true⟩,[576, 633, 2, 50, 20, 39, 30],⟨areaIndex (4,8,9),true,(36219/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[579, 7, 16, 648, 24, 15],⟨areaIndex (1,2,7),true,(176079/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[580, 8, 17, 649, 580],⟨areaIndex (3,5,7),false,(92573/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,0,5, true⟩,[13, 636, 4, 644, 16, 28],⟨areaIndex (0,5,8),true,(32637/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,1,3, true⟩,[14, 637, 5, 645, 27, 627, 659],⟨areaIndex (1,3,8),false,(552461/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,1,5, true⟩,[15, 638, 6, 646, 19, 24],⟨areaIndex (1,5,8),true,(158611/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[16, 639, 7, 647, 66, 645, 13],⟨areaIndex (3,4,8),true,(73469/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[17, 640, 8, 648, 78, 13],⟨areaIndex (3,5,8),true,(193539/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,4,5, false⟩,[18, 641, 9, 649, 24, 17],⟨areaIndex (4,5,8),true,(114541/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[19, 642, 10, 650, 79, 17],⟨areaIndex (5,8,9),true,(163747/1000000)⟩⟩, .regular ⟨.polynomial 37,[15, 643],⟨areaIndex (2,3,5),true,(790023/1000000)⟩⟩]

def state51 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(790023/1000000)⟩, ⟨areaIndex (5,8,9),true,(163747/1000000)⟩, ⟨areaIndex (4,5,8),true,(114541/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(193539/1000000)⟩, ⟨areaIndex (3,4,8),true,(73469/500000)⟩, ⟨areaIndex (1,5,8),true,(158611/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(552461/1000000)⟩, ⟨areaIndex (0,5,8),true,(32637/250000)⟩, ⟨areaIndex (3,5,7),false,(92573/200000)⟩,
   ⟨areaIndex (1,2,7),true,(176079/1000000)⟩, ⟨areaIndex (4,8,9),true,(36219/200000)⟩, ⟨areaIndex (3,8,9),true,(137959/1000000)⟩] ++ state50

theorem steps51_checked : replay facts clauses state50 steps51 = some state51 := by decide +kernel

def steps52 : List Step :=
  [.regular ⟨.polynomial 38,[644, 15],⟨areaIndex (2,5,9),true,(44869/62500)⟩⟩, .regular ⟨.polynomial 40,[49, 8, 4],⟨areaIndex (0,3,5),true,(54093/100000)⟩⟩,
   .regular ⟨.polynomial 41,[9, 49, 646],⟨areaIndex (0,5,7),true,(98949/250000)⟩⟩, .regular ⟨.polynomial 42,[10, 49, 4],⟨areaIndex (0,5,9),true,(536279/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[13, 670, 662],⟨areaIndex (1,2,3),true,(362079/1000000)⟩⟩, .regular ⟨.polynomial 70,[19, 10, 8],⟨areaIndex (1,3,5),true,(176053/250000)⟩⟩,
   .regular ⟨.polynomial 44,[11, 19, 650],⟨areaIndex (1,5,7),true,(532383/1000000)⟩⟩, .regular ⟨.polynomial 71,[0, 668, 26],⟨areaIndex (1,5,9),true,(163811/200000)⟩⟩,
   .regular ⟨.polynomial 71,[639, 1, 669],⟨areaIndex (5,7,9),false,(345259/1000000)⟩⟩, .regular ⟨.polynomial 80,[22, 670, 24],⟨areaIndex (1,8,9),true,(245913/500000)⟩⟩,
   .regular ⟨.polynomial 45,[668, 665, 28],⟨areaIndex (2,3,4),true,(336557/1000000)⟩⟩, .regular ⟨.polynomial 72,[54, 663, 13],⟨areaIndex (2,4,5),true,(213061/500000)⟩⟩]

def state52 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(213061/500000)⟩, ⟨areaIndex (2,3,4),true,(336557/1000000)⟩, ⟨areaIndex (1,8,9),true,(245913/500000)⟩,
   ⟨areaIndex (5,7,9),false,(345259/1000000)⟩, ⟨areaIndex (1,5,9),true,(163811/200000)⟩, ⟨areaIndex (1,5,7),true,(532383/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(176053/250000)⟩, ⟨areaIndex (1,2,3),true,(362079/1000000)⟩, ⟨areaIndex (0,5,9),true,(536279/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(98949/250000)⟩, ⟨areaIndex (0,3,5),true,(54093/100000)⟩, ⟨areaIndex (2,5,9),true,(44869/62500)⟩] ++ state51

theorem steps52_checked : replay facts clauses state51 steps52 = some state52 := by decide +kernel

def steps53 : List Step :=
  [.regular ⟨.polynomial 47,[664, 24, 656],⟨areaIndex (2,5,7),true,(177787/500000)⟩⟩, .regular ⟨.polynomial 49,[8, 0, 38, 671, 602],⟨areaIndex (1,2,7),true,(178817/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[53, 664, 12, 3, 603],⟨areaIndex (0,3,4),true,(32257/125000)⟩⟩, .regular ⟨.polynomial 50,[10, 665, 9, 4, 604],⟨areaIndex (1,3,4),true,(59687/200000)⟩⟩,
   .regular ⟨.polynomial 5,[16, 665, 673, 666, 38],⟨areaIndex (3,5,9),true,(142401/1000000)⟩⟩, .regular ⟨.polynomial 83,[655, 40, 41, 667, 17],⟨areaIndex (0,4,5),false,(693929/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[42, 662, 15, 670, 39],⟨areaIndex (0,5,8),true,(131029/1000000)⟩⟩, .regular ⟨.polynomial 73,[44, 663, 12, 671, 40],⟨areaIndex (1,5,8),true,(160451/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[20, 664, 672, 37, 41],⟨areaIndex (3,5,8),true,(194089/1000000)⟩⟩, .regular ⟨.polynomial 74,[9, 665, 673, 41, 42],⟨areaIndex (4,5,8),true,(115047/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[674, 41, 21, 666, 43],⟨areaIndex (5,8,9),true,(163979/1000000)⟩⟩, .regular ⟨.polynomial 84,[20, 684, 694, 16, 14],⟨areaIndex (0,1,7),true,(250017/1000000)⟩⟩]

def state53 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(250017/1000000)⟩, ⟨areaIndex (5,8,9),true,(163979/1000000)⟩, ⟨areaIndex (4,5,8),true,(115047/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(194089/1000000)⟩, ⟨areaIndex (1,5,8),true,(160451/1000000)⟩, ⟨areaIndex (0,5,8),true,(131029/1000000)⟩,
   ⟨areaIndex (0,4,5),false,(693929/1000000)⟩, ⟨areaIndex (3,5,9),true,(142401/1000000)⟩, ⟨areaIndex (1,3,4),true,(59687/200000)⟩,
   ⟨areaIndex (0,3,4),true,(32257/125000)⟩, ⟨areaIndex (1,2,7),true,(178817/1000000)⟩, ⟨areaIndex (2,5,7),true,(177787/500000)⟩] ++ state52

theorem steps53_checked : replay facts clauses state52 steps53 = some state53 := by decide +kernel

def steps54 : List Step :=
  [.regular ⟨.polynomial 86,[10, 668, 37, 11, 611],⟨areaIndex (2,7,8),true,(34427/200000)⟩⟩, .regular ⟨.polynomial 87,[683, 44, 12, 673, 33],⟨areaIndex (2,7,9),true,(22071/200000)⟩⟩,
   .regular ⟨.polynomial 54,[66, 9, 22, 691, 657],⟨areaIndex (0,3,9),true,(43367/200000)⟩⟩, .regular ⟨.polynomial 10,[23, 688, 698, 19, 668],⟨areaIndex (5,7,9),true,(195911/1000000)⟩⟩,
   .regular ⟨.polynomial 85,[693, 78, 20, 677, 660],⟨areaIndex (3,5,9),true,(8951/62500)⟩⟩, .regular ⟨.polynomial 14,[23, 700, 0, 5, 694, 26, 660],⟨areaIndex (0,3,7),true,(218129/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[19, 23, 680, 16, 18, 696, 619],⟨areaIndex (1,4,7),true,(259577/1000000)⟩⟩, .regular ⟨.polynomial 81,[681, 21, 2, 75, 680, 11, 37],⟨areaIndex (4,5,9),true,(30171/200000)⟩⟩,
   .regular ⟨.polynomial 56,[17, 684, 36, 56, 708, 32, 55],⟨areaIndex (0,3,8),true,(110081/500000)⟩⟩, .regular ⟨.polynomial 57,[3, 685, 49, 57, 0, 20, 622],⟨areaIndex (0,7,8),true,(35683/200000)⟩⟩,
   .regular ⟨.polynomial 58,[1, 33, 45, 58, 7, 686, 623],⟨areaIndex (0,8,9),true,(49417/200000)⟩⟩, .regular ⟨.polynomial 59,[718, 9, 31, 21, 75, 22, 666],⟨areaIndex (0,2,7),true,(2659/10000)⟩⟩]

def state54 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(2659/10000)⟩, ⟨areaIndex (0,8,9),true,(49417/200000)⟩, ⟨areaIndex (0,7,8),true,(35683/200000)⟩,
   ⟨areaIndex (0,3,8),true,(110081/500000)⟩, ⟨areaIndex (4,5,9),true,(30171/200000)⟩, ⟨areaIndex (1,4,7),true,(259577/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(218129/1000000)⟩, ⟨areaIndex (3,5,9),true,(8951/62500)⟩, ⟨areaIndex (5,7,9),true,(195911/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(43367/200000)⟩, ⟨areaIndex (2,7,9),true,(22071/200000)⟩, ⟨areaIndex (2,7,8),true,(34427/200000)⟩] ++ state53

theorem steps54_checked : replay facts clauses state53 steps54 = some state54 := by decide +kernel

def steps55 : List Step :=
  [.regular ⟨.polynomial 22,[719, 46, 28, 712, 76, 14, 672],⟨areaIndex (1,4,8),true,(20397/125000)⟩⟩, .regular ⟨.polynomial 76,[32, 15, 37, 0, 62, 41, 671],⟨areaIndex (2,4,8),true,(45129/200000)⟩⟩,
   .regular ⟨.polynomial 82,[32, 709, 36, 699, 721, 686, 29],⟨areaIndex (0,1,3),true,(72089/200000)⟩⟩, .regular ⟨.polynomial 23,[15, 710, 700],⟨areaIndex (0,1,9),true,(436017/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[4, 10, 698],⟨areaIndex (0,2,3),true,(577029/1000000)⟩⟩, .regular ⟨.polynomial 26,[8, 22, 20],⟨areaIndex (0,3,5),true,(1704/3125)⟩⟩,
   .regular ⟨.polynomial 62,[718, 23, 20],⟨areaIndex (0,4,5),true,(84769/250000)⟩⟩, .regular ⟨.polynomial 63,[24, 9, 687],⟨areaIndex (0,5,7),true,(100611/250000)⟩⟩,
   .regular ⟨.polynomial 27,[25, 9, 21],⟨areaIndex (0,5,9),true,(542093/1000000)⟩⟩, .regular ⟨.polynomial 64,[31, 711, 703],⟨areaIndex (1,2,3),true,(364817/1000000)⟩⟩,
   .regular ⟨.polynomial 77,[60, 26, 25],⟨areaIndex (1,3,5),true,(353301/500000)⟩⟩, .regular ⟨.polynomial 78,[10, 27, 25],⟨areaIndex (1,4,5),true,(219337/500000)⟩⟩]

def state55 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(219337/500000)⟩, ⟨areaIndex (1,3,5),true,(353301/500000)⟩, ⟨areaIndex (1,2,3),true,(364817/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(542093/1000000)⟩, ⟨areaIndex (0,5,7),true,(100611/250000)⟩, ⟨areaIndex (0,4,5),true,(84769/250000)⟩,
   ⟨areaIndex (0,3,5),true,(1704/3125)⟩, ⟨areaIndex (0,2,3),true,(577029/1000000)⟩, ⟨areaIndex (0,1,9),true,(436017/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(72089/200000)⟩, ⟨areaIndex (2,4,8),true,(45129/200000)⟩, ⟨areaIndex (1,4,8),true,(20397/125000)⟩] ++ state54

theorem steps55_checked : replay facts clauses state54 steps55 = some state55 := by decide +kernel

def steps56 : List Step :=
  [.regular ⟨.polynomial 65,[28, 61, 692],⟨areaIndex (1,5,7),true,(534223/1000000)⟩⟩, .regular ⟨.polynomial 79,[0, 710, 21],⟨areaIndex (1,5,9),true,(411567/500000)⟩⟩,
   .regular ⟨.polynomial 88,[639, 702, 29],⟨areaIndex (2,3,8),false,(619911/1000000)⟩⟩, .regular ⟨.polynomial 69,[709, 26, 67],⟨areaIndex (2,3,8),true,(113827/250000)⟩⟩,
   .regular ⟨.polynomial 29,[14, 704, 30],⟨areaIndex (2,4,5),true,(108423/250000)⟩⟩, .regular ⟨.polynomial 31,[705, 28, 697],⟨areaIndex (2,5,7),true,(71627/200000)⟩⟩,
   .regular ⟨.polynomial 32,[8],⟨areaIndex (1,2,5),true,(364817/1000000)⟩⟩, .regular ⟨.polynomial 33,[12],⟨areaIndex (0,2,5),true,(84769/250000)⟩⟩,
   .regular ⟨.polynomial 35,[45],⟨areaIndex (2,4,5),false,(663443/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,2,5, false⟩,[698, 718, 728, 33, 1, 2, 682],⟨areaIndex (2,5,7),false,(64413/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,4,5, false⟩,[699, 719, 729, 34, 15, 10, 26],⟨areaIndex (4,5,7),true,(43933/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,5,9, true⟩,[700, 720, 730, 35, 14, 9],⟨areaIndex (5,7,9),true,(197341/1000000)⟩⟩]

def state56 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(197341/1000000)⟩, ⟨areaIndex (4,5,7),true,(43933/200000)⟩, ⟨areaIndex (2,5,7),false,(64413/125000)⟩,
   ⟨areaIndex (2,4,5),false,(663443/1000000)⟩, ⟨areaIndex (0,2,5),true,(84769/250000)⟩, ⟨areaIndex (1,2,5),true,(364817/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(71627/200000)⟩, ⟨areaIndex (2,4,5),true,(108423/250000)⟩, ⟨areaIndex (2,3,8),true,(113827/250000)⟩,
   ⟨areaIndex (2,3,8),false,(619911/1000000)⟩, ⟨areaIndex (1,5,9),true,(411567/500000)⟩, ⟨areaIndex (1,5,7),true,(534223/1000000)⟩] ++ state55

theorem steps56_checked : replay facts clauses state55 steps56 = some state56 := by decide +kernel

def steps57 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[699, 34, 731, 24, 45, 49, 709],⟨areaIndex (3,4,7),true,(37971/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[700, 35, 732, 25, 19, 61, 32],⟨areaIndex (3,5,7),true,(11753/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[701, 36, 733, 26, 29, 10, 73],⟨areaIndex (3,7,8),true,(48389/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[45, 41, 44, 739, 24, 47, 16],⟨areaIndex (1,3,8),true,(181709/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[46, 42, 45, 740, 40, 33, 15],⟨areaIndex (1,7,8),true,(289911/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,2,5, false⟩,[652, 709, 0, 45, 10, 7],⟨areaIndex (2,5,8),false,(86763/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,2,7, false⟩,[653, 710, 1, 46, 52, 12],⟨areaIndex (2,7,8),true,(44509/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,3,9, true⟩,[654, 711, 2, 47, 732, 38, 715],⟨areaIndex (3,8,9),true,(140083/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[657, 6, 14, 726, 657],⟨areaIndex (3,5,7),false,(91173/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,2,5, false⟩,[18, 6, 2, 727, 658, 3],⟨areaIndex (2,5,7),false,(513769/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,0,5, true⟩,[0, 714, 3, 722, 14, 26],⟨areaIndex (0,5,8),true,(67113/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,1,5, true⟩,[1, 715, 4, 723, 16, 22],⟨areaIndex (1,5,8),true,(162739/1000000)⟩⟩]

def state57 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(162739/1000000)⟩, ⟨areaIndex (0,5,8),true,(67113/500000)⟩, ⟨areaIndex (2,5,7),false,(513769/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(91173/200000)⟩, ⟨areaIndex (3,8,9),true,(140083/1000000)⟩, ⟨areaIndex (2,7,8),true,(44509/250000)⟩,
   ⟨areaIndex (2,5,8),false,(86763/500000)⟩, ⟨areaIndex (1,7,8),true,(289911/1000000)⟩, ⟨areaIndex (1,3,8),true,(181709/500000)⟩,
   ⟨areaIndex (3,7,8),true,(48389/250000)⟩, ⟨areaIndex (3,5,7),true,(11753/40000)⟩, ⟨areaIndex (3,4,7),true,(37971/250000)⟩] ++ state56

theorem steps57_checked : replay facts clauses state56 steps57 = some state57 := by decide +kernel

def steps58 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[2, 716, 5, 724, 61, 722, 11],⟨areaIndex (3,4,8),true,(73873/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[3, 717, 6, 725, 73, 11],⟨areaIndex (3,5,8),true,(6131/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,4,5, false⟩,[4, 718, 7, 726, 21, 15],⟨areaIndex (4,5,8),true,(118267/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[5, 719, 8, 727, 74, 15],⟨areaIndex (5,8,9),true,(165673/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[13, 720],⟨areaIndex (2,3,5),true,(396703/500000)⟩⟩, .regular ⟨.polynomial 40,[44, 6, 3],⟨areaIndex (0,3,5),true,(27529/50000)⟩⟩,
   .regular ⟨.polynomial 41,[7, 44, 722],⟨areaIndex (0,5,7),true,(405641/1000000)⟩⟩, .regular ⟨.polynomial 42,[8, 44, 3],⟨areaIndex (0,5,9),true,(68373/125000)⟩⟩,
   .regular ⟨.polynomial 70,[16, 8, 6],⟨areaIndex (1,3,5),true,(722349/1000000)⟩⟩, .regular ⟨.polynomial 44,[9, 16, 725],⟨areaIndex (1,5,7),true,(10913/20000)⟩⟩,
   .regular ⟨.polynomial 71,[0, 743, 22],⟨areaIndex (1,5,9),true,(835991/1000000)⟩⟩, .regular ⟨.polynomial 71,[714, 1, 744],⟨areaIndex (5,7,9),false,(41499/125000)⟩⟩]

def state58 : List Endpoint :=
  [⟨areaIndex (5,7,9),false,(41499/125000)⟩, ⟨areaIndex (1,5,9),true,(835991/1000000)⟩, ⟨areaIndex (1,5,7),true,(10913/20000)⟩,
   ⟨areaIndex (1,3,5),true,(722349/1000000)⟩, ⟨areaIndex (0,5,9),true,(68373/125000)⟩, ⟨areaIndex (0,5,7),true,(405641/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(27529/50000)⟩, ⟨areaIndex (2,3,5),true,(396703/500000)⟩, ⟨areaIndex (5,8,9),true,(165673/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(118267/1000000)⟩, ⟨areaIndex (3,5,8),true,(6131/31250)⟩, ⟨areaIndex (3,4,8),true,(73873/500000)⟩] ++ state57

theorem steps58_checked : replay facts clauses state57 steps58 = some state58 := by decide +kernel

def steps59 : List Step :=
  [.regular ⟨.polynomial 45,[742, 739, 23],⟨areaIndex (2,3,4),true,(84471/250000)⟩⟩, .regular ⟨.polynomial 72,[47, 737, 10],⟨areaIndex (2,4,5),true,(27307/62500)⟩⟩,
   .regular ⟨.polynomial 47,[738, 19, 730],⟨areaIndex (2,5,7),true,(91009/250000)⟩⟩, .regular ⟨.polynomial 67,[46, 737, 9, 2, 676],⟨areaIndex (0,3,4),true,(264273/1000000)⟩⟩,
   .regular ⟨.polynomial 83,[726, 31, 32, 738, 11],⟨areaIndex (0,4,5),false,(34441/50000)⟩⟩, .regular ⟨.polynomial 52,[33, 733, 10, 741, 19],⟨areaIndex (0,5,8),true,(26961/200000)⟩⟩,
   .regular ⟨.polynomial 73,[35, 734, 8, 742, 20],⟨areaIndex (1,5,8),true,(20601/125000)⟩⟩, .regular ⟨.polynomial 8,[14, 735, 743, 29, 21],⟨areaIndex (3,5,8),true,(39361/200000)⟩⟩,
   .regular ⟨.polynomial 74,[6, 736, 744, 33, 22],⟨areaIndex (4,5,8),true,(2377/20000)⟩⟩, .regular ⟨.polynomial 84,[14, 754, 764, 11, 9],⟨areaIndex (0,1,7),true,(133241/500000)⟩⟩,
   .regular ⟨.polynomial 89,[760, 7, 12, 752, 25],⟨areaIndex (1,2,7),true,(185583/1000000)⟩⟩, .regular ⟨.polynomial 86,[0, 739, 30, 8, 682],⟨areaIndex (2,7,8),true,(90747/500000)⟩⟩]

def state59 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(90747/500000)⟩, ⟨areaIndex (1,2,7),true,(185583/1000000)⟩, ⟨areaIndex (0,1,7),true,(133241/500000)⟩,
   ⟨areaIndex (4,5,8),true,(2377/20000)⟩, ⟨areaIndex (3,5,8),true,(39361/200000)⟩, ⟨areaIndex (1,5,8),true,(20601/125000)⟩,
   ⟨areaIndex (0,5,8),true,(26961/200000)⟩, ⟨areaIndex (0,4,5),false,(34441/50000)⟩, ⟨areaIndex (0,3,4),true,(264273/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(91009/250000)⟩, ⟨areaIndex (2,4,5),true,(27307/62500)⟩, ⟨areaIndex (2,3,4),true,(84471/250000)⟩] ++ state58

theorem steps59_checked : replay facts clauses state58 steps59 = some state59 := by decide +kernel

def steps60 : List Step :=
  [.regular ⟨.polynomial 87,[754, 36, 9, 744, 27],⟨areaIndex (2,7,9),true,(4581/40000)⟩⟩, .regular ⟨.polynomial 85,[762, 65, 14, 746, 729],⟨areaIndex (3,5,9),true,(73439/500000)⟩⟩,
   .regular ⟨.polynomial 14,[17, 769, 0, 4, 763, 19, 729],⟨areaIndex (0,3,7),true,(226131/1000000)⟩⟩, .regular ⟨.polynomial 18,[14, 17, 749, 4, 13, 765, 688],⟨areaIndex (1,4,7),true,(133549/500000)⟩⟩,
   .regular ⟨.polynomial 56,[12, 752, 27, 44, 776, 23, 43],⟨areaIndex (0,3,8),true,(223773/1000000)⟩⟩, .regular ⟨.polynomial 57,[2, 753, 38, 45, 0, 14, 690],⟨areaIndex (0,7,8),true,(2317/12500)⟩⟩,
   .regular ⟨.polynomial 59,[785, 5, 22, 7, 62, 15, 733],⟨areaIndex (0,2,7),true,(279081/1000000)⟩⟩, .regular ⟨.polynomial 23,[9, 774, 764],⟨areaIndex (0,1,9),true,(226241/500000)⟩⟩,
   .regular ⟨.polynomial 26,[3, 14, 12],⟨areaIndex (0,3,5),true,(555383/1000000)⟩⟩, .regular ⟨.polynomial 62,[781, 15, 12],⟨areaIndex (0,4,5),true,(69331/200000)⟩⟩,
   .regular ⟨.polynomial 63,[16, 4, 750],⟨areaIndex (0,5,7),true,(82633/200000)⟩⟩, .regular ⟨.polynomial 64,[12, 773, 765],⟨areaIndex (1,2,3),true,(371583/1000000)⟩⟩]

def state60 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(371583/1000000)⟩, ⟨areaIndex (0,5,7),true,(82633/200000)⟩, ⟨areaIndex (0,4,5),true,(69331/200000)⟩,
   ⟨areaIndex (0,3,5),true,(555383/1000000)⟩, ⟨areaIndex (0,1,9),true,(226241/500000)⟩, ⟨areaIndex (0,2,7),true,(279081/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(2317/12500)⟩, ⟨areaIndex (0,3,8),true,(223773/1000000)⟩, ⟨areaIndex (1,4,7),true,(133549/500000)⟩,
   ⟨areaIndex (0,3,7),true,(226131/1000000)⟩, ⟨areaIndex (3,5,9),true,(73439/500000)⟩, ⟨areaIndex (2,7,9),true,(4581/40000)⟩] ++ state59

theorem steps60_checked : replay facts clauses state59 steps60 = some state60 := by decide +kernel

def steps61 : List Step :=
  [.regular ⟨.polynomial 65,[17, 43, 752],⟨areaIndex (1,5,7),true,(547719/1000000)⟩⟩, .regular ⟨.polynomial 88,[698, 761, 17],⟨areaIndex (2,3,8),false,(123439/200000)⟩⟩,
   .regular ⟨.polynomial 69,[768, 14, 47],⟨areaIndex (2,3,8),true,(9361/20000)⟩⟩, .regular ⟨.polynomial 31,[763, 15, 755],⟨areaIndex (2,5,7),true,(183747/500000)⟩⟩,
   .regular ⟨.polynomial 32,[4],⟨areaIndex (1,2,5),true,(371583/1000000)⟩⟩, .regular ⟨.polynomial 33,[7],⟨areaIndex (0,2,5),true,(69331/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,2,5, false⟩,[755, 775, 785, 20, 0, 1, 739],⟨areaIndex (2,5,7),false,(513231/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[754, 18, 786, 12, 10, 38, 17],⟨areaIndex (3,5,7),true,(4702/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[755, 19, 787, 13, 15, 5, 48],⟨areaIndex (3,7,8),true,(197843/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[28, 24, 27, 793, 23, 17, 8],⟨areaIndex (1,7,8),true,(304573/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,2,5, false⟩,[705, 762, 0, 27, 5, 3],⟨areaIndex (2,5,8),false,(80287/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,2,7, false⟩,[706, 763, 1, 28, 24, 7],⟨areaIndex (2,7,8),true,(9547/50000)⟩⟩]

def state61 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(9547/50000)⟩, ⟨areaIndex (2,5,8),false,(80287/500000)⟩, ⟨areaIndex (1,7,8),true,(304573/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(197843/1000000)⟩, ⟨areaIndex (3,5,7),true,(4702/15625)⟩, ⟨areaIndex (2,5,7),false,(513231/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(69331/200000)⟩, ⟨areaIndex (1,2,5),true,(371583/1000000)⟩, ⟨areaIndex (2,5,7),true,(183747/500000)⟩,
   ⟨areaIndex (2,3,8),true,(9361/20000)⟩, ⟨areaIndex (2,3,8),false,(123439/200000)⟩, ⟨areaIndex (1,5,7),true,(547719/1000000)⟩] ++ state60

theorem steps61_checked : replay facts clauses state60 steps61 = some state61 := by decide +kernel

def steps62 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[709, 4, 8, 778, 12, 7],⟨areaIndex (1,2,7),true,(11791/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[710, 5, 9, 779, 710],⟨areaIndex (3,5,7),false,(223253/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,2,5, false⟩,[12, 5, 2, 780, 711, 3],⟨areaIndex (2,5,7),false,(503787/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,0,5, true⟩,[0, 767, 3, 775, 9, 16],⟨areaIndex (0,5,8),true,(17533/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,7, false⟩,[1, 768, 4, 776, 782, 2],⟨areaIndex (3,7,8),false,(264487/1000000)⟩⟩]

def state62 : List Endpoint :=
  [⟨areaIndex (3,7,8),false,(264487/1000000)⟩, ⟨areaIndex (0,5,8),true,(17533/125000)⟩, ⟨areaIndex (2,5,7),false,(503787/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(223253/500000)⟩, ⟨areaIndex (1,2,7),true,(11791/62500)⟩] ++ state61

theorem steps62_checked : replay facts clauses state61 steps62 = some state62 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(226241/500000)⟩, ⟨areaIndex (0,3,8),true,(223773/1000000)⟩, ⟨areaIndex (0,5,8),true,(17533/125000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(11791/62500)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,9),true,(279/1000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(9547/50000)⟩,
   ⟨areaIndex (3,7,8),false,(264487/1000000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩]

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
  have hb56 := replay_sound hs hx hr hb55 steps55_checked
  have hb57 := replay_sound hs hx hr hb56 steps56_checked
  have hb58 := replay_sound hs hx hr hb57 steps57_checked
  have hb59 := replay_sound hs hx hr hb58 steps58_checked
  have hb60 := replay_sound hs hx hr hb59 steps59_checked
  have hb61 := replay_sound hs hx hr hb60 steps60_checked
  have hb62 := replay_sound hs hx hr hb61 steps61_checked
  have hb63 := replay_sound hs hx hr hb62 steps62_checked
  have hsub : exported.all (state62.contains) = true := by decide +kernel
  intro e he
  exact hb63 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSHA.RmppmmpmStage0
