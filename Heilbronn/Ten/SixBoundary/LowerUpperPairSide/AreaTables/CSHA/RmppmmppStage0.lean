module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage CS_HA/rmppmmpp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSHA.RmppmmppStage0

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
   Bracket.fact (0,7,9) true, Bracket.fact (1,7,9) true, Bracket.fact (0,4,7) false,
   Bracket.fact (1,4,7) false, Bracket.fact (0,8,9) false, Bracket.fact (1,8,9) false,
   Bracket.fact (1,3,8) true, Bracket.fact (1,4,8) true, Bracket.fact (2,4,8) true]

def seeds : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(867981296071/1000000000000)⟩, ⟨areaIndex (2,5,7),false,(651363861109/1000000000000)⟩, ⟨areaIndex (2,4,9),false,(635841027087/1000000000000)⟩,
   ⟨areaIndex (2,4,5),false,(51236793989/62500000000)⟩, ⟨areaIndex (2,3,5),false,(955361953/1000000000)⟩, ⟨areaIndex (2,3,4),false,(664926041/1000000000)⟩,
   ⟨areaIndex (1,5,9),false,(485320803181/500000000000)⟩, ⟨areaIndex (1,4,5),false,(101709/125000)⟩, ⟨areaIndex (1,3,5),false,(495036683/500000000)⟩,
   ⟨areaIndex (1,2,9),false,(65470869139/125000000000)⟩, ⟨areaIndex (1,2,5),false,(90311/125000)⟩, ⟨areaIndex (1,2,3),false,(81912077/125000000)⟩,
   ⟨areaIndex (0,5,9),false,(174257/200000)⟩, ⟨areaIndex (0,4,5),false,(17723505213/25000000000)⟩, ⟨areaIndex (0,3,5),false,(174257/200000)⟩,
   ⟨areaIndex (0,2,9),false,(347/500)⟩, ⟨areaIndex (0,1,4),false,(257769483/400000000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,5,9),true,(347/500)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(279/1000)⟩,
   ⟨areaIndex (2,4,9),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(40027/125000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,5,8),true,(93/1000)⟩,
   ⟨areaIndex (1,5,7),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(12134933369/20000000000)⟩,
   ⟨areaIndex (1,3,4),true,(898297/4000000)⟩, ⟨areaIndex (1,2,9),true,(279/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩,
   ⟨areaIndex (0,8,9),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(3573777207/15625000000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,3,9),true,(93/1000)⟩,
   ⟨areaIndex (0,2,4),true,(192982911799/500000000000)⟩, ⟨areaIndex (0,2,3),true,(179085440433/500000000000)⟩, ⟨areaIndex (0,1,8),true,(93/1000)⟩,
   ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(13421582077/100000000000)⟩,
   ⟨areaIndex (0,1,3),true,(44935381963/250000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,5,9) false false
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
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (101709/125000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,2,9) true false
      [((1),[2, 13]), ((-1),[1, 13])] (65470869139/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,5) true false
      [((1),[2, 5]), ((-1),[1, 5])] (90311/125000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (257769483/400000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (12134933369/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (898297/4000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,9) false true
      [((1),[4, 13]), ((-1),[0, 4]), ((-1),[12]), ((1),[0, 12])] (3573777207/15625000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (192982911799/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (179085440433/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (13421582077/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (44935381963/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def terms0 : SignedPoly := [((-10137/20000),[]), ((-1),[(2,5,9)]), ((1),[(5,7,8)]), ((1),[(7,8,9)])]

def clause0 : Clause := [(terms0.index facts).getD []]

theorem clause0_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause0).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms0 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 9 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms0,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation1 : Relation := .fan (1,2,9) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (2,3,5) 7

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (2,5,9) 7

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨2,0,1,5,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨2,0,3,5,7⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨2,3,5,7,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨3,1,5,7,9⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨5,1,2,3,9⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨5,2,3,4,9⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .plucker ⟨7,1,2,5,9⟩

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .plucker ⟨9,1,2,5,7⟩

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .plucker ⟨9,2,3,4,5⟩

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 0 4 1 2 7 9

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 0 4 2 5 7 8

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 0 8 1 2 5 9

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 0 8 2 3 4 5

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .six 0 8 2 4 5 9

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .six 1 7 2 4 5 9

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .six 2 5 1 3 7 9

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .six 3 4 1 2 7 9

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .six 3 5 0 1 4 8

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .six 5 8 1 2 3 7

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .six 5 8 1 2 7 9

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .six 5 9 0 2 4 8

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .six 7 9 2 3 4 5

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .affine (0,3,5,8)

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .affine (1,2,3,7)

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .affine (1,4,5,8)

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .affine (2,3,4,7)

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .affine (2,4,5,8)

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .affine (2,5,7,8)

def clause35 : Clause := [(relation35.index facts false).getD []]

def terms36 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause36 : Clause := [(terms36.index facts).getD []]

theorem clause36_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause36).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms36 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms36,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms37 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause37 : Clause := [(terms37.index facts).getD []]

theorem clause37_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause37).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms37 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms37,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms38 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause38 : Clause := [(terms38.index facts).getD []]

theorem clause38_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause38).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms38 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms38,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms39 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause39 : Clause := [(terms39.index facts).getD []]

theorem clause39_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause39).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms39 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms39,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms40 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(3,7,8)]), ((1),[(5,7,8)])]

def clause40 : Clause := [(terms40.index facts).getD []]

theorem clause40_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause40).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms40 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 3 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms40,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation41 : Relation := .fan (0,2,3) 7

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .fan (0,3,5) 8

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .fan (0,5,7) 8

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .fan (1,2,3) 7

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .fan (1,5,7) 8

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .fan (2,3,4) 7

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .fan (2,3,8) 7

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .fan (2,4,5) 8

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .fan (2,5,7) 8

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .plucker ⟨2,0,3,5,8⟩

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .plucker ⟨2,1,5,7,9⟩

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .plucker ⟨3,0,5,7,9⟩

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .plucker ⟨3,1,2,4,5⟩

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .plucker ⟨4,0,2,3,8⟩

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .plucker ⟨5,0,2,7,8⟩

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .plucker ⟨5,1,2,3,8⟩

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .plucker ⟨5,2,4,7,8⟩

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .plucker ⟨8,0,2,3,4⟩

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .six 0 8 1 2 3 5

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .six 1 7 2 3 5 9

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .six 2 5 0 3 4 8

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .six 2 5 0 3 7 8

def clause62 : Clause := [(relation62.index facts false).getD []]

def relation63 : Relation := .six 2 5 0 3 8 9

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .six 2 5 1 3 7 8

def clause64 : Clause := [(relation64.index facts false).getD []]

def relation65 : Relation := .six 3 5 0 2 4 8

def clause65 : Clause := [(relation65.index facts false).getD []]

def relation66 : Relation := .six 7 9 1 2 3 5

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .affine (0,2,3,7)

def clause67 : Clause := [(relation67.index facts true).getD []]

def relation68 : Relation := .affine (0,4,5,8)

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .affine (0,5,7,8)

def clause69 : Clause := [(relation69.index facts false).getD []]

def relation70 : Relation := .affine (1,5,7,8)

def clause70 : Clause := [(relation70.index facts false).getD []]

def relation71 : Relation := .affine (2,3,5,7)

def clause71 : Clause := [(relation71.index facts true).getD []]

def terms72 : SignedPoly := [((1),[(0,8,9),(7,8,9)]), ((1023/1000),[(0,8,9)]), ((1023/1000),[(0,7,8)])]

def clause72 : Clause := [(terms72.index facts).getD []]

theorem clause72_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause72).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms72 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 8) (b := 0) (c := 1) (d := 7) (e := 9) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms72,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation73 : Relation := .fan (1,3,5) 8

def clause73 : Clause := [(relation73.index facts true).getD []]

def relation74 : Relation := .plucker ⟨2,1,3,5,7⟩

def clause74 : Clause := [(relation74.index facts false).getD []]

def relation75 : Relation := .plucker ⟨3,0,2,4,5⟩

def clause75 : Clause := [(relation75.index facts false).getD []]

def relation76 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause76 : Clause := [(relation76.index facts false).getD []]

def relation77 : Relation := .plucker ⟨5,1,2,3,4⟩

def clause77 : Clause := [(relation77.index facts false).getD []]

def relation78 : Relation := .plucker ⟨5,1,2,7,8⟩

def clause78 : Clause := [(relation78.index facts true).getD []]

def relation79 : Relation := .six 1 3 2 5 7 8

def clause79 : Clause := [(relation79.index facts true).getD []]

def relation80 : Relation := .six 2 5 1 3 4 8

def clause80 : Clause := [(relation80.index facts true).getD []]

def relation81 : Relation := .six 2 5 1 3 8 9

def clause81 : Clause := [(relation81.index facts true).getD []]

def relation82 : Relation := .six 4 8 1 2 3 5

def clause82 : Clause := [(relation82.index facts true).getD []]

def relation83 : Relation := .affine (1,3,5,8)

def clause83 : Clause := [(relation83.index facts true).getD []]

def relation84 : Relation := .affine (2,4,7,9)

def clause84 : Clause := [(relation84.index facts true).getD []]

def relation85 : Relation := .fan (1,5,9) 8

def clause85 : Clause := [(relation85.index facts false).getD []]

def relation86 : Relation := .fan (2,4,9) 7

def clause86 : Clause := [(relation86.index facts false).getD []]

def relation87 : Relation := .plucker ⟨2,1,3,5,8⟩

def clause87 : Clause := [(relation87.index facts false).getD []]

def relation88 : Relation := .plucker ⟨7,1,3,5,9⟩

def clause88 : Clause := [(relation88.index facts true).getD []]

def relation89 : Relation := .plucker ⟨7,2,3,5,9⟩

def clause89 : Clause := [(relation89.index facts true).getD []]

def relation90 : Relation := .plucker ⟨8,0,1,2,3⟩

def clause90 : Clause := [(relation90.index facts false).getD []]

def relation91 : Relation := .plucker ⟨8,0,1,3,4⟩

def clause91 : Clause := [(relation91.index facts false).getD []]

def relation92 : Relation := .plucker ⟨8,1,3,4,5⟩

def clause92 : Clause := [(relation92.index facts true).getD []]

def relation93 : Relation := .plucker ⟨9,1,3,5,7⟩

def clause93 : Clause := [(relation93.index facts false).getD []]

def relation94 : Relation := .six 0 3 2 5 7 8

def clause94 : Clause := [(relation94.index facts true).getD []]

def relation95 : Relation := .six 0 8 2 3 5 9

def clause95 : Clause := [(relation95.index facts false).getD []]

def relation96 : Relation := .six 0 8 3 4 5 9

def clause96 : Clause := [(relation96.index facts true).getD []]

def relation97 : Relation := .six 1 8 2 4 5 9

def clause97 : Clause := [(relation97.index facts false).getD []]

def relation98 : Relation := .six 1 8 3 4 5 9

def clause98 : Clause := [(relation98.index facts true).getD []]

def relation99 : Relation := .six 4 8 1 2 5 9

def clause99 : Clause := [(relation99.index facts false).getD []]

def relation100 : Relation := .six 5 9 0 1 4 8

def clause100 : Clause := [(relation100.index facts true).getD []]

def relation101 : Relation := .affine (1,2,5,7)

def clause101 : Clause := [(relation101.index facts false).getD []]

def relation102 : Relation := .affine (1,3,7,8)

def clause102 : Clause := [(relation102.index facts true).getD []]

def relation103 : Relation := .affine (2,3,5,8)

def clause103 : Clause := [(relation103.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90, clause91, clause92, clause93, clause94, clause95, clause96, clause97, clause98, clause99, clause100, clause101, clause102, clause103]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   clause36_holds S hs,
   clause37_holds S hs,
   clause38_holds S hs,
   clause39_holds S hs,
   clause40_holds S hs,
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),
   clause72_holds S hs,
   UpperPairSidePair.equation_clause hs relation73 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation86 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation87 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation88 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation89 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation90 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation91 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation92 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation93 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation94 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation95 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation96 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation97 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation98 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation99 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation100 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation101 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation102 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation103 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[0, 17],⟨areaIndex (7,8,9),false,(67033/250000)⟩⟩, .regular ⟨.polynomial 1,[10, 35, 24],⟨areaIndex (1,2,7),false,(337767/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[6, 33, 28],⟨areaIndex (3,5,7),false,(291681/500000)⟩⟩, .regular ⟨.polynomial 3,[3, 29, 26],⟨areaIndex (5,7,9),false,(247991/500000)⟩⟩,
   .regular ⟨.polynomial 4,[59, 50, 56, 52, 20],⟨areaIndex (0,2,5),true,(23991/250000)⟩⟩, .regular ⟨.polynomial 5,[60, 29, 0, 45, 20],⟨areaIndex (1,2,5),true,(131579/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[55, 32, 1, 37, 10],⟨areaIndex (0,2,7),true,(5697/50000)⟩⟩, .regular ⟨.polynomial 7,[38, 31, 37, 33, 11],⟨areaIndex (2,7,9),true,(23679/250000)⟩⟩,
   .regular ⟨.polynomial 8,[46, 39, 45, 40, 19],⟨areaIndex (3,5,7),true,(92301/500000)⟩⟩, .regular ⟨.polynomial 9,[47, 28, 46, 29, 6],⟨areaIndex (1,3,9),true,(55777/500000)⟩⟩,
   .regular ⟨.polynomial 10,[42, 31, 40, 32, 15],⟨areaIndex (3,5,9),true,(110073/1000000)⟩⟩, .regular ⟨.polynomial 11,[5, 0, 49, 35, 15],⟨areaIndex (1,5,9),true,(113979/250000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,5,9),true,(113979/250000)⟩, ⟨areaIndex (3,5,9),true,(110073/1000000)⟩, ⟨areaIndex (1,3,9),true,(55777/500000)⟩,
   ⟨areaIndex (3,5,7),true,(92301/500000)⟩, ⟨areaIndex (2,7,9),true,(23679/250000)⟩, ⟨areaIndex (0,2,7),true,(5697/50000)⟩,
   ⟨areaIndex (1,2,5),true,(131579/1000000)⟩, ⟨areaIndex (0,2,5),true,(23991/250000)⟩, ⟨areaIndex (5,7,9),false,(247991/500000)⟩,
   ⟨areaIndex (3,5,7),false,(291681/500000)⟩, ⟨areaIndex (1,2,7),false,(337767/1000000)⟩, ⟨areaIndex (7,8,9),false,(67033/250000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[41, 1, 36, 34, 16],⟨areaIndex (4,5,9),true,(104451/1000000)⟩⟩, .regular ⟨.polynomial 13,[45, 30, 38, 4, 14],⟨areaIndex (3,5,8),true,(31361/250000)⟩⟩,
   .regular ⟨.polynomial 14,[50, 6, 48, 40, 10],⟨areaIndex (1,2,7),true,(52797/500000)⟩⟩, .regular ⟨.polynomial 15,[3, 7, 49, 39, 24],⟨areaIndex (5,7,9),true,(25709/125000)⟩⟩,
   .regular ⟨.polynomial 16,[46, 3, 40, 37, 18],⟨areaIndex (3,5,9),true,(116783/1000000)⟩⟩, .regular ⟨.polynomial 17,[2, 61, 9, 70, 51, 65, 26],⟨areaIndex (0,4,7),true,(69457/500000)⟩⟩,
   .regular ⟨.polynomial 18,[44, 63, 35, 66, 43, 0, 31],⟨areaIndex (2,7,8),true,(52727/500000)⟩⟩, .regular ⟨.polynomial 19,[13, 61, 43, 69, 59, 62, 25],⟨areaIndex (0,2,8),true,(13229/125000)⟩⟩,
   .regular ⟨.polynomial 20,[53, 63, 42, 0, 52, 65, 23],⟨areaIndex (0,3,8),true,(61193/500000)⟩⟩, .regular ⟨.polynomial 21,[8, 1, 45, 66, 48, 64, 24],⟨areaIndex (0,8,9),true,(24773/200000)⟩⟩,
   .regular ⟨.polynomial 22,[51, 56, 9, 7, 49, 58, 22],⟨areaIndex (1,4,7),true,(136697/1000000)⟩⟩, .regular ⟨.polynomial 23,[42, 17, 57, 55, 13, 49, 23],⟨areaIndex (1,3,7),true,(62157/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(62157/500000)⟩, ⟨areaIndex (1,4,7),true,(136697/1000000)⟩, ⟨areaIndex (0,8,9),true,(24773/200000)⟩,
   ⟨areaIndex (0,3,8),true,(61193/500000)⟩, ⟨areaIndex (0,2,8),true,(13229/125000)⟩, ⟨areaIndex (2,7,8),true,(52727/500000)⟩,
   ⟨areaIndex (0,4,7),true,(69457/500000)⟩, ⟨areaIndex (3,5,9),true,(116783/1000000)⟩, ⟨areaIndex (5,7,9),true,(25709/125000)⟩,
   ⟨areaIndex (1,2,7),true,(52797/500000)⟩, ⟨areaIndex (3,5,8),true,(31361/250000)⟩, ⟨areaIndex (4,5,9),true,(104451/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[9, 45, 16, 63, 58, 57, 33],⟨areaIndex (3,4,7),true,(108899/1000000)⟩⟩, .regular ⟨.polynomial 25,[78, 11, 70, 63, 75, 47, 39],⟨areaIndex (1,4,8),true,(47007/500000)⟩⟩,
   .regular ⟨.polynomial 26,[67, 43, 57, 61, 2, 51, 24],⟨areaIndex (3,5,8),true,(136653/1000000)⟩⟩, .regular ⟨.polynomial 27,[19, 62, 61, 52, 67, 44, 25],⟨areaIndex (5,8,9),true,(16063/125000)⟩⟩,
   .regular ⟨.polynomial 28,[76, 0, 73, 52, 8, 15, 40],⟨areaIndex (2,4,8),true,(143689/1000000)⟩⟩, .regular ⟨.polynomial 29,[62, 13, 51, 21, 58, 48, 33],⟨areaIndex (4,7,9),true,(20091/200000)⟩⟩,
   .regular ⟨.polynomial 30,[9, 73, 3],⟨areaIndex (0,3,5),true,(352039/1000000)⟩⟩, .regular ⟨.polynomial 31,[16, 7, 62],⟨areaIndex (1,2,3),true,(80727/250000)⟩⟩,
   .regular ⟨.polynomial 32,[6, 67, 50],⟨areaIndex (1,4,5),true,(140007/500000)⟩⟩, .regular ⟨.polynomial 33,[64, 61, 8],⟨areaIndex (2,3,4),true,(294899/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[5, 59, 52],⟨areaIndex (2,4,5),true,(329689/1000000)⟩⟩, .regular ⟨.polynomial 35,[60, 16, 52],⟨areaIndex (2,5,7),true,(145727/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(145727/500000)⟩, ⟨areaIndex (2,4,5),true,(329689/1000000)⟩, ⟨areaIndex (2,3,4),true,(294899/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(140007/500000)⟩, ⟨areaIndex (1,2,3),true,(80727/250000)⟩, ⟨areaIndex (0,3,5),true,(352039/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(20091/200000)⟩, ⟨areaIndex (2,4,8),true,(143689/1000000)⟩, ⟨areaIndex (5,8,9),true,(16063/125000)⟩,
   ⟨areaIndex (3,5,8),true,(136653/1000000)⟩, ⟨areaIndex (1,4,8),true,(47007/500000)⟩, ⟨areaIndex (3,4,7),true,(108899/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 36,[4],⟨areaIndex (1,2,5),true,(80727/250000)⟩⟩, .regular ⟨.polynomial 37,[83],⟨areaIndex (0,2,5),true,(279/1000)⟩⟩,
   .regular ⟨.polynomial 38,[60],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 39,[5],⟨areaIndex (2,4,5),false,(705101/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,2, false⟩,[54, 13, 83, 19, 95, 8, 3],⟨areaIndex (1,2,8),true,(74917/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[54, 59, 84, 86, 95, 80, 79],⟨areaIndex (1,3,8),true,(120819/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[55, 60, 85, 87, 93, 19, 78],⟨areaIndex (1,7,8),true,(30783/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[56, 61, 86, 88, 92, 9, 75],⟨areaIndex (2,3,8),true,(355553/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[57, 62, 87, 89, 37, 72, 8],⟨areaIndex (2,7,8),true,(6089/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[58, 63, 88, 90, 92, 66, 28],⟨areaIndex (3,8,9),true,(96119/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,0,3, true⟩,[55, 38, 80, 31, 100, 95, 93],⟨areaIndex (0,3,7),true,(155769/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,1,5, false⟩,[56, 39, 81, 32, 57, 53],⟨areaIndex (1,5,7),false,(751053/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,5,7),false,(751053/1000000)⟩, ⟨areaIndex (0,3,7),true,(155769/1000000)⟩, ⟨areaIndex (3,8,9),true,(96119/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(6089/50000)⟩, ⟨areaIndex (2,3,8),true,(355553/1000000)⟩, ⟨areaIndex (1,7,8),true,(30783/250000)⟩,
   ⟨areaIndex (1,3,8),true,(120819/500000)⟩, ⟨areaIndex (1,2,8),true,(74917/500000)⟩, ⟨areaIndex (2,4,5),false,(705101/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (0,2,5),true,(279/1000)⟩, ⟨areaIndex (1,2,5),true,(80727/250000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,9), 7,2,5, false⟩,[57, 40, 82, 33, 11, 48],⟨areaIndex (2,5,7),false,(498507/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,4, false⟩,[58, 41, 83, 34, 88, 15, 70],⟨areaIndex (3,4,7),true,(76321/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,3,5, false⟩,[59, 42, 84, 35, 88, 82, 33],⟨areaIndex (3,5,7),true,(76969/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[60, 43, 85, 36, 9, 7, 5],⟨areaIndex (3,7,8),true,(168499/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,4,5, false⟩,[61, 44, 86, 37, 19, 17, 39],⟨areaIndex (4,5,7),true,(2753/15625)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,7,9, false⟩,[61, 26, 88, 11, 87, 72, 37],⟨areaIndex (7,8,9),true,(60249/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,3,9, true⟩,[6, 71, 11, 89, 44, 37, 73],⟨areaIndex (3,8,9),true,(24799/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[60, 5, 83, 86, 17, 24, 101],⟨areaIndex (0,5,7),true,(57843/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[61, 6, 84, 87, 19, 94, 23],⟨areaIndex (1,5,7),true,(335559/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[62, 7, 85, 88, 16, 15, 31],⟨areaIndex (1,7,8),true,(5099/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[19, 7, 22, 89, 113, 112, 110],⟨areaIndex (0,1,7),true,(120873/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[20, 8, 23, 90, 108, 21],⟨areaIndex (0,2,7),true,(143701/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(143701/1000000)⟩, ⟨areaIndex (0,1,7),true,(120873/1000000)⟩, ⟨areaIndex (1,7,8),true,(5099/40000)⟩,
   ⟨areaIndex (1,5,7),true,(335559/1000000)⟩, ⟨areaIndex (0,5,7),true,(57843/200000)⟩, ⟨areaIndex (3,8,9),true,(24799/250000)⟩,
   ⟨areaIndex (7,8,9),true,(60249/500000)⟩, ⟨areaIndex (4,5,7),true,(2753/15625)⟩, ⟨areaIndex (3,7,8),true,(168499/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(76969/250000)⟩, ⟨areaIndex (3,4,7),true,(76321/500000)⟩, ⟨areaIndex (2,5,7),false,(498507/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[21, 9, 24, 91, 28, 23],⟨areaIndex (1,2,7),true,(17109/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,9, false⟩,[22, 10, 25, 92, 91, 85],⟨areaIndex (2,7,9),true,(25261/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[23, 11, 26, 93, 23],⟨areaIndex (3,5,7),false,(261273/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[24, 36, 88, 19, 118, 117, 115],⟨areaIndex (0,1,8),true,(50947/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,2, false⟩,[25, 37, 89, 20, 113, 26],⟨areaIndex (0,2,8),true,(9131/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,8, true⟩,[67, 35, 3, 93, 0, 110, 43],⟨areaIndex (0,7,8),true,(52951/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,0,5, true⟩,[17, 83, 21, 91, 28, 10],⟨areaIndex (0,5,8),true,(26501/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,1,5, true⟩,[18, 84, 22, 92, 30, 10],⟨areaIndex (1,5,8),true,(122841/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,2,4, true⟩,[19, 85, 23, 93, 28, 96],⟨areaIndex (2,4,8),false,(424669/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[20, 86, 24, 94, 35, 91, 19],⟨areaIndex (3,4,8),true,(4431/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[21, 87, 25, 95, 102, 19],⟨areaIndex (3,5,8),true,(186907/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,4,5, false⟩,[22, 88, 26, 96, 36, 18],⟨areaIndex (4,5,8),true,(151/1600)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(151/1600)⟩, ⟨areaIndex (3,5,8),true,(186907/1000000)⟩, ⟨areaIndex (3,4,8),true,(4431/31250)⟩,
   ⟨areaIndex (2,4,8),false,(424669/1000000)⟩, ⟨areaIndex (1,5,8),true,(122841/1000000)⟩, ⟨areaIndex (0,5,8),true,(26501/250000)⟩,
   ⟨areaIndex (0,7,8),true,(52951/500000)⟩, ⟨areaIndex (0,2,8),true,(9131/62500)⟩, ⟨areaIndex (0,1,8),true,(50947/500000)⟩,
   ⟨areaIndex (3,5,7),false,(261273/500000)⟩, ⟨areaIndex (2,7,9),true,(25261/250000)⟩, ⟨areaIndex (1,2,7),true,(17109/125000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 40,[20, 89],⟨areaIndex (2,3,5),true,(768349/1000000)⟩⟩, .regular ⟨.polynomial 0,[90, 19],⟨areaIndex (2,5,9),true,(180087/250000)⟩⟩,
   .regular ⟨.polynomial 41,[14, 27, 105],⟨areaIndex (0,2,3),true,(39247/100000)⟩⟩, .regular ⟨.polynomial 42,[54, 8, 4],⟨areaIndex (0,3,5),true,(415297/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[9, 10, 93],⟨areaIndex (0,5,7),true,(152453/500000)⟩⟩, .regular ⟨.polynomial 44,[16, 53, 108],⟨areaIndex (1,2,3),true,(177093/500000)⟩⟩,
   .regular ⟨.polynomial 1,[17, 112, 16],⟨areaIndex (1,2,9),true,(82729/250000)⟩⟩, .regular ⟨.polynomial 45,[11, 21, 96],⟨areaIndex (1,5,7),true,(85829/250000)⟩⟩,
   .regular ⟨.polynomial 46,[111, 108, 30],⟨areaIndex (2,3,4),true,(169321/500000)⟩⟩, .regular ⟨.polynomial 47,[112, 36, 29],⟨areaIndex (2,3,8),true,(383279/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[53, 107, 10],⟨areaIndex (2,4,5),true,(41383/125000)⟩⟩, .regular ⟨.polynomial 49,[108, 38, 100],⟨areaIndex (2,5,7),true,(15389/50000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(15389/50000)⟩, ⟨areaIndex (2,4,5),true,(41383/125000)⟩, ⟨areaIndex (2,3,8),true,(383279/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(169321/500000)⟩, ⟨areaIndex (1,5,7),true,(85829/250000)⟩, ⟨areaIndex (1,2,9),true,(82729/250000)⟩,
   ⟨areaIndex (1,2,3),true,(177093/500000)⟩, ⟨areaIndex (0,5,7),true,(152453/500000)⟩, ⟨areaIndex (0,3,5),true,(415297/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(39247/100000)⟩, ⟨areaIndex (2,5,9),true,(180087/250000)⟩, ⟨areaIndex (2,3,5),true,(768349/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 6,[9, 0, 46, 115, 45],⟨areaIndex (0,2,7),true,(161787/1000000)⟩⟩, .regular ⟨.polynomial 50,[10, 110, 47, 3, 46],⟨areaIndex (0,2,8),true,(158141/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[49, 24, 7, 2, 86],⟨areaIndex (1,2,7),true,(154931/1000000)⟩⟩, .regular ⟨.polynomial 7,[118, 13, 117, 3, 48],⟨areaIndex (2,7,9),true,(105419/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[12, 107, 41, 71, 25],⟨areaIndex (0,3,9),true,(27181/250000)⟩⟩, .regular ⟨.polynomial 53,[11, 111, 127, 8, 50],⟨areaIndex (1,3,4),true,(131427/500000)⟩⟩,
   .regular ⟨.polynomial 9,[128, 109, 66, 73, 27],⟨areaIndex (1,3,9),true,(16971/125000)⟩⟩, .regular ⟨.polynomial 10,[18, 112, 121, 113, 96],⟨areaIndex (3,5,9),true,(15059/125000)⟩⟩,
   .regular ⟨.polynomial 54,[140, 22, 137, 11, 23],⟨areaIndex (0,3,4),true,(20303/100000)⟩⟩, .regular ⟨.polynomial 55,[55, 110, 16, 118, 44],⟨areaIndex (0,5,8),true,(108931/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[57, 23, 132, 119, 55],⟨areaIndex (1,5,8),true,(25751/200000)⟩⟩, .regular ⟨.polynomial 12,[12, 3, 21, 117, 56],⟨areaIndex (4,5,9),true,(58917/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(58917/500000)⟩, ⟨areaIndex (1,5,8),true,(25751/200000)⟩, ⟨areaIndex (0,5,8),true,(108931/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(20303/100000)⟩, ⟨areaIndex (3,5,9),true,(15059/125000)⟩, ⟨areaIndex (1,3,9),true,(16971/125000)⟩,
   ⟨areaIndex (1,3,4),true,(131427/500000)⟩, ⟨areaIndex (0,3,9),true,(27181/250000)⟩, ⟨areaIndex (2,7,9),true,(105419/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(154931/1000000)⟩, ⟨areaIndex (0,2,8),true,(158141/1000000)⟩, ⟨areaIndex (0,2,7),true,(161787/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 13,[23, 113, 121, 45, 47],⟨areaIndex (3,5,8),true,(200777/1000000)⟩⟩, .regular ⟨.polynomial 57,[14, 114, 122, 44, 48],⟨areaIndex (4,5,8),true,(11829/125000)⟩⟩,
   .regular ⟨.polynomial 58,[12, 28, 143, 16, 29],⟨areaIndex (0,3,8),true,(136737/1000000)⟩⟩, .regular ⟨.polynomial 16,[129, 3, 25, 120, 101],⟨areaIndex (3,5,9),true,(61297/500000)⟩⟩,
   .regular ⟨.polynomial 59,[22, 6, 27, 36, 63, 1, 108],⟨areaIndex (0,2,8),true,(162639/1000000)⟩⟩, .regular ⟨.polynomial 60,[28, 135, 1, 14, 131, 21, 101],⟨areaIndex (1,3,7),true,(2203/15625)⟩⟩,
   .regular ⟨.polynomial 61,[9, 127, 32, 64, 147, 29, 62],⟨areaIndex (0,3,8),true,(92113/500000)⟩⟩, .regular ⟨.polynomial 62,[56, 128, 51, 65, 0, 19, 64],⟨areaIndex (0,7,8),true,(65159/500000)⟩⟩,
   .regular ⟨.polynomial 63,[1, 30, 49, 66, 15, 129, 65],⟨areaIndex (0,8,9),true,(7519/40000)⟩⟩, .regular ⟨.polynomial 64,[3, 130, 53, 68, 63, 21, 66],⟨areaIndex (1,7,8),true,(78221/500000)⟩⟩,
   .regular ⟨.polynomial 23,[125, 69, 140, 33, 15, 22, 106],⟨areaIndex (1,3,7),true,(33013/200000)⟩⟩, .regular ⟨.polynomial 25,[160, 10, 152, 145, 43, 129, 121],⟨areaIndex (1,4,8),true,(106567/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(106567/1000000)⟩, ⟨areaIndex (1,3,7),true,(33013/200000)⟩, ⟨areaIndex (1,7,8),true,(78221/500000)⟩,
   ⟨areaIndex (0,8,9),true,(7519/40000)⟩, ⟨areaIndex (0,7,8),true,(65159/500000)⟩, ⟨areaIndex (0,3,8),true,(92113/500000)⟩,
   ⟨areaIndex (1,3,7),true,(2203/15625)⟩, ⟨areaIndex (0,2,8),true,(162639/1000000)⟩, ⟨areaIndex (3,5,9),true,(61297/500000)⟩,
   ⟨areaIndex (0,3,8),true,(136737/1000000)⟩, ⟨areaIndex (4,5,8),true,(11829/125000)⟩, ⟨areaIndex (3,5,8),true,(200777/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 65,[156, 11, 153, 35, 7, 130, 122],⟨areaIndex (2,4,8),true,(188313/1000000)⟩⟩, .regular ⟨.polynomial 66,[36, 143, 147, 21, 72, 128, 120],⟨areaIndex (5,7,9),true,(789/3125)⟩⟩,
   .regular ⟨.polynomial 67,[25, 63, 141],⟨areaIndex (0,2,3),true,(102639/250000)⟩⟩, .regular ⟨.polynomial 68,[156, 17, 13],⟨areaIndex (0,4,5),true,(296563/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[18, 8, 129],⟨areaIndex (0,5,7),true,(332249/1000000)⟩⟩, .regular ⟨.polynomial 31,[26, 6, 144],⟨areaIndex (1,2,3),true,(103249/250000)⟩⟩,
   .regular ⟨.polynomial 32,[6, 19, 16],⟨areaIndex (1,4,5),true,(164977/500000)⟩⟩, .regular ⟨.polynomial 70,[20, 9, 132],⟨areaIndex (1,5,7),true,(378197/1000000)⟩⟩,
   .regular ⟨.polynomial 71,[77, 147, 32],⟨areaIndex (3,5,7),false,(25311/50000)⟩⟩, .regular ⟨.polynomial 34,[8, 142, 19],⟨areaIndex (2,4,5),true,(75189/200000)⟩⟩,
   .support 72 ⟨areaIndex (0,8,9), areaIndex (7,8,9), areaIndex (0,7,8), (1023/1000)⟩ [13, 117] ⟨areaIndex (0,7,8),true,(69353/500000)⟩, .regular ⟨.polynomial 36,[5],⟨areaIndex (1,2,5),true,(103249/250000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(103249/250000)⟩, ⟨areaIndex (0,7,8),true,(69353/500000)⟩, ⟨areaIndex (2,4,5),true,(75189/200000)⟩,
   ⟨areaIndex (3,5,7),false,(25311/50000)⟩, ⟨areaIndex (1,5,7),true,(378197/1000000)⟩, ⟨areaIndex (1,4,5),true,(164977/500000)⟩,
   ⟨areaIndex (1,2,3),true,(103249/250000)⟩, ⟨areaIndex (0,5,7),true,(332249/1000000)⟩, ⟨areaIndex (0,4,5),true,(296563/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(102639/250000)⟩, ⟨areaIndex (5,7,9),true,(789/3125)⟩, ⟨areaIndex (2,4,8),true,(188313/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 37,[8],⟨areaIndex (0,2,5),true,(296563/1000000)⟩⟩, .regular ⟨.polynomial 39,[40],⟨areaIndex (2,4,5),false,(330679/500000)⟩⟩,
   .regular ⟨.polynomial 39,[4],⟨areaIndex (2,3,4),false,(124811/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[137, 26, 29, 20, 64, 16, 7],⟨areaIndex (1,7,8),true,(180807/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[137, 26, 30, 169, 178, 34, 162],⟨areaIndex (1,3,8),true,(248527/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[138, 27, 31, 170, 40, 153, 41],⟨areaIndex (2,7,8),true,(130357/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,0,3, true⟩,[135, 38, 160, 39, 180, 15, 37],⟨areaIndex (0,3,7),true,(176611/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,1,5, false⟩,[136, 39, 161, 40, 137, 133],⟨areaIndex (1,5,7),false,(365609/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,2,5, false⟩,[137, 40, 162, 41, 8, 128],⟨areaIndex (2,5,7),false,(11401/25000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,4, false⟩,[138, 41, 163, 42, 39, 48, 150],⟨areaIndex (3,4,7),true,(85401/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,3,5, false⟩,[139, 42, 164, 43, 168, 57, 30],⟨areaIndex (3,5,7),true,(334699/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,4,5, false⟩,[140, 43, 165, 44, 16, 13, 35],⟨areaIndex (4,5,7),true,(206357/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(206357/1000000)⟩, ⟨areaIndex (3,5,7),true,(334699/1000000)⟩, ⟨areaIndex (3,4,7),true,(85401/500000)⟩,
   ⟨areaIndex (2,5,7),false,(11401/25000)⟩, ⟨areaIndex (1,5,7),false,(365609/500000)⟩, ⟨areaIndex (0,3,7),true,(176611/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(130357/1000000)⟩, ⟨areaIndex (1,3,8),true,(248527/1000000)⟩, ⟨areaIndex (1,7,8),true,(180807/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(124811/200000)⟩, ⟨areaIndex (2,4,5),false,(330679/500000)⟩, ⟨areaIndex (0,2,5),true,(296563/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 8,7,9, false⟩,[140, 35, 37, 7, 166, 151, 22],⟨areaIndex (7,8,9),true,(16629/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[140, 35, 38, 25, 26, 3, 2],⟨areaIndex (3,7,8),true,(188189/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,3,9, true⟩,[6, 151, 10, 39, 43, 34, 153],⟨areaIndex (3,8,9),true,(105757/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[12, 5, 163, 166, 15, 173, 20],⟨areaIndex (1,5,7),true,(393931/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[97, 5, 52, 167, 191, 190, 188],⟨areaIndex (0,1,7),true,(61217/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[98, 6, 53, 168, 26, 16],⟨areaIndex (0,2,7),true,(6789/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[99, 7, 54, 169, 24, 18],⟨areaIndex (1,2,7),true,(45623/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,5,9, false⟩,[100, 8, 55, 170, 139, 39],⟨areaIndex (5,7,9),false,(221421/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,0,5, true⟩,[11, 157, 14, 165, 19, 27],⟨areaIndex (0,5,8),true,(128233/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,1,5, true⟩,[12, 158, 15, 166, 21, 5],⟨areaIndex (1,5,8),true,(41139/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[13, 159, 16, 167, 61, 164, 12],⟨areaIndex (3,4,8),true,(158959/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[14, 160, 17, 168, 70, 12],⟨areaIndex (3,5,8),true,(14059/62500)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(14059/62500)⟩, ⟨areaIndex (3,4,8),true,(158959/1000000)⟩, ⟨areaIndex (1,5,8),true,(41139/250000)⟩,
   ⟨areaIndex (0,5,8),true,(128233/1000000)⟩, ⟨areaIndex (5,7,9),false,(221421/500000)⟩, ⟨areaIndex (1,2,7),true,(45623/250000)⟩,
   ⟨areaIndex (0,2,7),true,(6789/40000)⟩, ⟨areaIndex (0,1,7),true,(61217/500000)⟩, ⟨areaIndex (1,5,7),true,(393931/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(105757/1000000)⟩, ⟨areaIndex (3,7,8),true,(188189/1000000)⟩, ⟨areaIndex (7,8,9),true,(16629/125000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,5), 8,4,5, false⟩,[15, 161, 18, 169, 26, 12],⟨areaIndex (4,5,8),true,(29687/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,7,9, true⟩,[16, 162, 19, 170, 57, 5],⟨areaIndex (7,8,9),false,(240727/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[12, 163],⟨areaIndex (2,3,5),true,(788039/1000000)⟩⟩, .regular ⟨.polynomial 0,[164, 14],⟨areaIndex (2,5,9),true,(366441/500000)⟩⟩,
   .regular ⟨.polynomial 41,[10, 21, 179],⟨areaIndex (0,2,3),true,(54917/125000)⟩⟩, .regular ⟨.polynomial 42,[46, 8, 5],⟨areaIndex (0,3,5),true,(537403/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[9, 31, 167],⟨areaIndex (0,5,7),true,(359939/1000000)⟩⟩, .regular ⟨.polynomial 44,[12, 44, 182],⟨areaIndex (1,2,3),true,(440557/1000000)⟩⟩,
   .regular ⟨.polynomial 73,[27, 10, 8],⟨areaIndex (1,3,5),true,(638027/1000000)⟩⟩, .regular ⟨.polynomial 45,[11, 29, 170],⟨areaIndex (1,5,7),true,(438363/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[185, 182, 24],⟨areaIndex (2,3,4),true,(178401/500000)⟩⟩, .regular ⟨.polynomial 48,[46, 180, 10],⟨areaIndex (2,4,5),true,(400061/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(400061/1000000)⟩, ⟨areaIndex (2,3,4),true,(178401/500000)⟩, ⟨areaIndex (1,5,7),true,(438363/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(638027/1000000)⟩, ⟨areaIndex (1,2,3),true,(440557/1000000)⟩, ⟨areaIndex (0,5,7),true,(359939/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(537403/1000000)⟩, ⟨areaIndex (0,2,3),true,(54917/125000)⟩, ⟨areaIndex (2,5,9),true,(366441/500000)⟩,
   ⟨areaIndex (2,3,5),true,(788039/1000000)⟩, ⟨areaIndex (7,8,9),false,(240727/1000000)⟩, ⟨areaIndex (4,5,8),true,(29687/250000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 49,[181, 30, 173],⟨areaIndex (2,5,7),true,(316357/1000000)⟩⟩, .regular ⟨.polynomial 6,[8, 0, 36, 188, 118],⟨areaIndex (0,2,7),true,(91823/500000)⟩⟩,
   .regular ⟨.polynomial 74,[6, 1, 38, 189, 119],⟨areaIndex (1,2,7),true,(19601/100000)⟩⟩, .regular ⟨.polynomial 7,[190, 11, 189, 2, 120],⟨areaIndex (2,7,9),true,(1681/15625)⟩⟩,
   .regular ⟨.polynomial 75,[11, 182, 10, 5, 121],⟨areaIndex (0,3,4),true,(51291/200000)⟩⟩, .regular ⟨.polynomial 52,[11, 180, 34, 61, 44],⟨areaIndex (0,3,9),true,(141499/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[10, 184, 9, 7, 123],⟨areaIndex (1,3,4),true,(74041/250000)⟩⟩, .regular ⟨.polynomial 9,[10, 182, 56, 63, 46],⟨areaIndex (1,3,9),true,(157189/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[17, 185, 194, 186, 41],⟨areaIndex (3,5,9),true,(131297/1000000)⟩⟩, .regular ⟨.polynomial 76,[217, 18, 15, 45, 173],⟨areaIndex (0,2,5),true,(18637/62500)⟩⟩,
   .regular ⟨.polynomial 55,[0, 183, 15, 191, 37],⟨areaIndex (0,5,8),true,(33553/250000)⟩⟩, .regular ⟨.polynomial 77,[175, 45, 47, 189, 20],⟨areaIndex (1,4,5),false,(31287/40000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,4,5),false,(31287/40000)⟩, ⟨areaIndex (0,5,8),true,(33553/250000)⟩, ⟨areaIndex (0,2,5),true,(18637/62500)⟩,
   ⟨areaIndex (3,5,9),true,(131297/1000000)⟩, ⟨areaIndex (1,3,9),true,(157189/1000000)⟩, ⟨areaIndex (1,3,4),true,(74041/250000)⟩,
   ⟨areaIndex (0,3,9),true,(141499/1000000)⟩, ⟨areaIndex (0,3,4),true,(51291/200000)⟩, ⟨areaIndex (2,7,9),true,(1681/15625)⟩,
   ⟨areaIndex (1,2,7),true,(19601/100000)⟩, ⟨areaIndex (0,2,7),true,(91823/500000)⟩, ⟨areaIndex (2,5,7),true,(316357/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 78,[48, 185, 14, 193, 39],⟨areaIndex (1,5,8),true,(173617/1000000)⟩⟩, .regular ⟨.polynomial 12,[13, 4, 21, 191, 130],⟨areaIndex (4,5,9),true,(133059/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[23, 187, 195, 39, 41],⟨areaIndex (3,5,8),true,(228959/1000000)⟩⟩, .regular ⟨.polynomial 57,[15, 188, 196, 39, 42],⟨areaIndex (4,5,8),true,(61833/500000)⟩⟩,
   .regular ⟨.polynomial 79,[15, 47, 189, 20, 197, 65, 180],⟨areaIndex (2,7,8),true,(136299/1000000)⟩⟩, .regular ⟨.polynomial 61,[12, 198, 30, 7, 218, 26, 51],⟨areaIndex (0,3,8),true,(218547/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[0, 26, 39, 8, 12, 199, 135],⟨areaIndex (0,8,9),true,(22587/100000)⟩⟩, .regular ⟨.polynomial 80,[12, 200, 32, 55, 67, 28, 53],⟨areaIndex (1,3,8),true,(26789/100000)⟩⟩,
   .regular ⟨.polynomial 64,[69, 201, 42, 56, 0, 19, 137],⟨areaIndex (1,7,8),true,(98027/500000)⟩⟩, .regular ⟨.polynomial 23,[196, 57, 211, 30, 13, 20, 177],⟨areaIndex (1,3,7),true,(23247/125000)⟩⟩,
   .regular ⟨.polynomial 81,[2, 30, 43, 58, 14, 203, 139],⟨areaIndex (1,8,9),true,(8773/31250)⟩⟩, .regular ⟨.polynomial 25,[232, 8, 224, 26, 115, 201, 193],⟨areaIndex (1,4,8),true,(14281/125000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(14281/125000)⟩, ⟨areaIndex (1,8,9),true,(8773/31250)⟩, ⟨areaIndex (1,3,7),true,(23247/125000)⟩,
   ⟨areaIndex (1,7,8),true,(98027/500000)⟩, ⟨areaIndex (1,3,8),true,(26789/100000)⟩, ⟨areaIndex (0,8,9),true,(22587/100000)⟩,
   ⟨areaIndex (0,3,8),true,(218547/1000000)⟩, ⟨areaIndex (2,7,8),true,(136299/1000000)⟩, ⟨areaIndex (4,5,8),true,(61833/500000)⟩,
   ⟨areaIndex (3,5,8),true,(228959/1000000)⟩, ⟨areaIndex (4,5,9),true,(133059/1000000)⟩, ⟨areaIndex (1,5,8),true,(173617/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 82,[28, 8, 33, 0, 60, 37, 188],⟨areaIndex (2,4,8),true,(21227/100000)⟩⟩, .regular ⟨.polynomial 66,[34, 215, 28, 21, 61, 200, 192],⟨areaIndex (5,7,9),true,(172/625)⟩⟩,
   .regular ⟨.polynomial 29,[27, 0, 204, 22, 26, 201, 143],⟨areaIndex (4,7,9),true,(160311/1000000)⟩⟩, .regular ⟨.polynomial 67,[25, 56, 214],⟨areaIndex (0,2,3),true,(453257/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[10, 17, 13],⟨areaIndex (0,3,5),true,(290859/500000)⟩⟩, .regular ⟨.polynomial 68,[230, 18, 13],⟨areaIndex (0,4,5),true,(175439/500000)⟩⟩,
   .regular ⟨.polynomial 31,[27, 8, 217],⟨areaIndex (1,2,3),true,(237493/500000)⟩⟩, .regular ⟨.polynomial 83,[11, 18, 16],⟨areaIndex (1,3,5),true,(335233/500000)⟩⟩,
   .regular ⟨.polynomial 32,[8, 19, 16],⟨areaIndex (1,4,5),true,(411531/1000000)⟩⟩, .regular ⟨.polynomial 70,[20, 12, 206],⟨areaIndex (1,5,7),true,(462671/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[9, 215, 18],⟨areaIndex (2,4,5),true,(53617/125000)⟩⟩, .regular ⟨.polynomial 84,[219, 31, 8],⟨areaIndex (2,4,9),true,(72179/200000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(72179/200000)⟩, ⟨areaIndex (2,4,5),true,(53617/125000)⟩, ⟨areaIndex (1,5,7),true,(462671/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(411531/1000000)⟩, ⟨areaIndex (1,3,5),true,(335233/500000)⟩, ⟨areaIndex (1,2,3),true,(237493/500000)⟩,
   ⟨areaIndex (0,4,5),true,(175439/500000)⟩, ⟨areaIndex (0,3,5),true,(290859/500000)⟩, ⟨areaIndex (0,2,3),true,(453257/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(160311/1000000)⟩, ⟨areaIndex (5,7,9),true,(172/625)⟩, ⟨areaIndex (2,4,8),true,(21227/100000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 35,[217, 19, 209],⟨areaIndex (2,5,7),true,(322299/1000000)⟩⟩, .support 72 ⟨areaIndex (0,8,9), areaIndex (7,8,9), areaIndex (0,7,8), (1023/1000)⟩ [18, 47] ⟨areaIndex (0,7,8),true,(172719/1000000)⟩,
   .regular ⟨.polynomial 36,[7],⟨areaIndex (1,2,5),true,(237493/500000)⟩⟩, .regular ⟨.polynomial 37,[9],⟨areaIndex (0,2,5),true,(175439/500000)⟩⟩,
   .regular ⟨.polynomial 39,[41],⟨areaIndex (2,4,5),false,(321599/500000)⟩⟩, .regular ⟨.polynomial 39,[6],⟨areaIndex (2,3,4),false,(71383/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[212, 27, 31, 24, 61, 20, 8],⟨areaIndex (1,7,8),true,(54391/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,0,3, true⟩,[208, 39, 233, 40, 253, 15, 37],⟨areaIndex (0,3,7),true,(204709/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,1,5, false⟩,[209, 40, 234, 41, 210, 206],⟨areaIndex (1,5,7),false,(363603/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,2,5, false⟩,[210, 41, 235, 42, 6, 201],⟨areaIndex (2,5,7),false,(109503/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,3,4, false⟩,[211, 42, 236, 43, 39, 47, 223],⟨areaIndex (3,4,7),true,(181571/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,5, false⟩,[212, 43, 237, 44, 15, 56, 38],⟨areaIndex (3,5,7),true,(71731/200000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(71731/200000)⟩, ⟨areaIndex (3,4,7),true,(181571/1000000)⟩, ⟨areaIndex (2,5,7),false,(109503/250000)⟩,
   ⟨areaIndex (1,5,7),false,(363603/500000)⟩, ⟨areaIndex (0,3,7),true,(204709/1000000)⟩, ⟨areaIndex (1,7,8),true,(54391/250000)⟩,
   ⟨areaIndex (2,3,4),false,(71383/125000)⟩, ⟨areaIndex (2,4,5),false,(321599/500000)⟩, ⟨areaIndex (0,2,5),true,(175439/500000)⟩,
   ⟨areaIndex (1,2,5),true,(237493/500000)⟩, ⟨areaIndex (0,7,8),true,(172719/1000000)⟩, ⟨areaIndex (2,5,7),true,(322299/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 8,7,9, false⟩,[212, 33, 35, 28, 238, 223, 22],⟨areaIndex (7,8,9),true,(71149/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[37, 33, 36, 25, 46, 233, 12],⟨areaIndex (2,7,8),true,(71389/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[38, 34, 37, 26, 28, 3, 2],⟨areaIndex (3,7,8),true,(208133/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[9, 4, 235, 238, 11, 22, 21],⟨areaIndex (0,5,7),true,(388471/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[10, 5, 236, 239, 13, 20, 19],⟨areaIndex (1,5,7),true,(3791/8000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[170, 5, 16, 240, 264, 263, 261],⟨areaIndex (0,1,7),true,(123823/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[171, 6, 17, 241, 26, 14],⟨areaIndex (0,2,7),true,(2463/12500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[172, 7, 18, 242, 24, 16],⟨areaIndex (1,2,7),true,(217487/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,3, false⟩,[173, 8, 19, 243, 223, 24],⟨areaIndex (1,3,7),false,(143251/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,9, false⟩,[174, 9, 20, 244, 243, 65],⟨areaIndex (2,7,9),true,(108193/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[175, 10, 21, 245, 175],⟨areaIndex (3,5,7),false,(491701/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,5,9, false⟩,[176, 11, 22, 246, 215, 50],⟨areaIndex (5,7,9),false,(423893/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (5,7,9),false,(423893/1000000)⟩, ⟨areaIndex (3,5,7),false,(491701/1000000)⟩, ⟨areaIndex (2,7,9),true,(108193/1000000)⟩,
   ⟨areaIndex (1,3,7),false,(143251/500000)⟩, ⟨areaIndex (1,2,7),true,(217487/1000000)⟩, ⟨areaIndex (0,2,7),true,(2463/12500)⟩,
   ⟨areaIndex (0,1,7),true,(123823/1000000)⟩, ⟨areaIndex (1,5,7),true,(3791/8000)⟩, ⟨areaIndex (0,5,7),true,(388471/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(208133/1000000)⟩, ⟨areaIndex (2,7,8),true,(71389/500000)⟩, ⟨areaIndex (7,8,9),true,(71149/500000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,5), 8,0,3, true⟩,[14, 233, 10, 241, 32, 230, 16],⟨areaIndex (0,3,8),false,(361597/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,0,5, true⟩,[15, 234, 11, 242, 21, 9],⟨areaIndex (0,5,8),true,(7849/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,1,3, true⟩,[16, 235, 12, 243, 31, 226, 40],⟨areaIndex (1,3,8),false,(214653/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,1,5, true⟩,[17, 236, 13, 244, 24, 10],⟨areaIndex (1,5,8),true,(25183/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,2,4, true⟩,[18, 237, 14, 245, 23, 248],⟨areaIndex (2,4,8),false,(350321/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[19, 238, 15, 246, 66, 243, 18],⟨areaIndex (3,4,8),true,(20977/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[20, 239, 16, 247, 75, 18],⟨areaIndex (3,5,8),true,(243469/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,7, false⟩,[21, 240, 17, 248, 254, 8],⟨areaIndex (3,7,8),false,(263157/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,4,9, true⟩,[22, 241, 18, 249, 32, 54, 41],⟨areaIndex (4,8,9),true,(9361/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[23, 242, 19, 250, 77, 43],⟨areaIndex (5,8,9),true,(107019/500000)⟩⟩,
   .regular ⟨.polynomial 40,[19, 243],⟨areaIndex (2,3,5),true,(807983/1000000)⟩⟩, .regular ⟨.polynomial 0,[244, 22],⟨areaIndex (2,5,9),true,(185537/250000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(185537/250000)⟩, ⟨areaIndex (2,3,5),true,(807983/1000000)⟩, ⟨areaIndex (5,8,9),true,(107019/500000)⟩,
   ⟨areaIndex (4,8,9),true,(9361/50000)⟩, ⟨areaIndex (3,7,8),false,(263157/1000000)⟩, ⟨areaIndex (3,5,8),true,(243469/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(20977/125000)⟩, ⟨areaIndex (2,4,8),false,(350321/1000000)⟩, ⟨areaIndex (1,5,8),true,(25183/125000)⟩,
   ⟨areaIndex (1,3,8),false,(214653/500000)⟩, ⟨areaIndex (0,5,8),true,(7849/50000)⟩, ⟨areaIndex (0,3,8),false,(361597/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 41,[17, 28, 259],⟨areaIndex (0,2,3),true,(494749/1000000)⟩⟩, .regular ⟨.polynomial 42,[55, 11, 6],⟨areaIndex (0,3,5),true,(154749/250000)⟩⟩,
   .regular ⟨.polynomial 43,[12, 36, 247],⟨areaIndex (0,5,7),true,(422699/1000000)⟩⟩, .regular ⟨.polynomial 44,[19, 53, 262],⟨areaIndex (1,2,3),true,(496463/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[20, 266, 18],⟨areaIndex (1,2,9),true,(10467/25000)⟩⟩, .regular ⟨.polynomial 1,[242, 267, 19],⟨areaIndex (1,2,7),false,(161287/500000)⟩⟩,
   .regular ⟨.polynomial 73,[58, 14, 11],⟨areaIndex (1,3,5),true,(712823/1000000)⟩⟩, .regular ⟨.polynomial 45,[15, 36, 252],⟨areaIndex (1,5,7),true,(128007/250000)⟩⟩,
   .regular ⟨.polynomial 85,[16, 57, 10],⟨areaIndex (1,5,9),true,(348119/500000)⟩⟩, .regular ⟨.polynomial 46,[268, 265, 34],⟨areaIndex (2,3,4),true,(367571/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[269, 32, 31],⟨areaIndex (2,3,8),true,(443911/1000000)⟩⟩, .regular ⟨.polynomial 86,[267, 25, 56],⟨areaIndex (2,4,9),true,(11297/31250)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(11297/31250)⟩, ⟨areaIndex (2,3,8),true,(443911/1000000)⟩, ⟨areaIndex (2,3,4),true,(367571/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(348119/500000)⟩, ⟨areaIndex (1,5,7),true,(128007/250000)⟩, ⟨areaIndex (1,3,5),true,(712823/1000000)⟩,
   ⟨areaIndex (1,2,7),false,(161287/500000)⟩, ⟨areaIndex (1,2,9),true,(10467/25000)⟩, ⟨areaIndex (1,2,3),true,(496463/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(422699/1000000)⟩, ⟨areaIndex (0,3,5),true,(154749/250000)⟩, ⟨areaIndex (0,2,3),true,(494749/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 49,[265, 34, 257],⟨areaIndex (2,5,7),true,(164389/500000)⟩⟩, .regular ⟨.polynomial 74,[9, 0, 46, 272, 202],⟨areaIndex (1,2,7),true,(45733/200000)⟩⟩,
   .regular ⟨.polynomial 87,[10, 267, 47, 3, 203],⟨areaIndex (1,2,8),true,(17711/62500)⟩⟩, .regular ⟨.polynomial 75,[14, 265, 13, 5, 204],⟨areaIndex (0,3,4),true,(301583/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[12, 266, 9, 6, 205],⟨areaIndex (1,3,4),true,(42473/125000)⟩⟩, .regular ⟨.polynomial 10,[18, 266, 275, 267, 47],⟨areaIndex (3,5,9),true,(18341/125000)⟩⟩,
   .regular ⟨.polynomial 76,[298, 19, 16, 51, 254],⟨areaIndex (0,2,5),true,(186429/500000)⟩⟩, .regular ⟨.polynomial 55,[0, 264, 16, 272, 45],⟨areaIndex (0,5,8),true,(33783/200000)⟩⟩,
   .regular ⟨.polynomial 77,[256, 51, 53, 270, 21],⟨areaIndex (1,4,5),false,(733481/1000000)⟩⟩, .regular ⟨.polynomial 78,[54, 266, 13, 274, 47],⟨areaIndex (1,5,8),true,(41913/200000)⟩⟩,
   .regular ⟨.polynomial 13,[23, 267, 275, 46, 48],⟨areaIndex (3,5,8),true,(30963/125000)⟩⟩, .regular ⟨.polynomial 88,[15, 270, 285, 47, 38],⟨areaIndex (5,7,9),true,(70657/250000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(70657/250000)⟩, ⟨areaIndex (3,5,8),true,(30963/125000)⟩, ⟨areaIndex (1,5,8),true,(41913/200000)⟩,
   ⟨areaIndex (1,4,5),false,(733481/1000000)⟩, ⟨areaIndex (0,5,8),true,(33783/200000)⟩, ⟨areaIndex (0,2,5),true,(186429/500000)⟩,
   ⟨areaIndex (3,5,9),true,(18341/125000)⟩, ⟨areaIndex (1,3,4),true,(42473/125000)⟩, ⟨areaIndex (0,3,4),true,(301583/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(17711/62500)⟩, ⟨areaIndex (1,2,7),true,(45733/200000)⟩, ⟨areaIndex (2,5,7),true,(164389/500000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 89,[283, 0, 11, 271, 37],⟨areaIndex (2,7,9),true,(2891/25000)⟩⟩, .regular ⟨.polynomial 90,[189, 14, 79, 10, 34],⟨areaIndex (0,2,8),true,(124809/500000)⟩⟩,
   .regular ⟨.polynomial 91,[190, 32, 299, 78, 37],⟨areaIndex (1,4,8),true,(116187/1000000)⟩⟩, .regular ⟨.polynomial 58,[1, 33, 300, 16, 34],⟨areaIndex (0,3,8),true,(237421/1000000)⟩⟩,
   .regular ⟨.polynomial 92,[1, 5, 6, 34, 37],⟨areaIndex (4,5,8),true,(148957/1000000)⟩⟩, .regular ⟨.polynomial 93,[20, 276, 291, 11, 41],⟨areaIndex (1,3,9),true,(92471/500000)⟩⟩,
   .regular ⟨.polynomial 94,[17, 2, 275, 29, 283, 58, 272],⟨areaIndex (2,7,8),true,(164249/1000000)⟩⟩, .regular ⟨.polynomial 59,[27, 11, 32, 195, 64, 3, 267],⟨areaIndex (0,2,8),true,(281757/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[22, 12, 282, 0, 33, 305, 63],⟨areaIndex (0,3,8),true,(15881/62500)⟩⟩, .regular ⟨.polynomial 95,[15, 1, 33, 0, 291, 13, 222],⟨areaIndex (0,8,9),true,(270813/1000000)⟩⟩,
   .regular ⟨.polynomial 96,[284, 0, 16, 307, 283, 14, 45],⟨areaIndex (4,5,9),true,(9427/62500)⟩⟩, .regular ⟨.polynomial 97,[0, 20, 35, 8, 23, 13, 66],⟨areaIndex (1,8,9),true,(159149/500000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(159149/500000)⟩, ⟨areaIndex (4,5,9),true,(9427/62500)⟩, ⟨areaIndex (0,8,9),true,(270813/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(15881/62500)⟩, ⟨areaIndex (0,2,8),true,(281757/1000000)⟩, ⟨areaIndex (2,7,8),true,(164249/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(92471/500000)⟩, ⟨areaIndex (4,5,8),true,(148957/1000000)⟩, ⟨areaIndex (0,3,8),true,(237421/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(116187/1000000)⟩, ⟨areaIndex (0,2,8),true,(124809/500000)⟩, ⟨areaIndex (2,7,9),true,(2891/25000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 98,[286, 0, 18, 9, 285, 14, 45],⟨areaIndex (4,5,9),true,(7703/50000)⟩⟩, .regular ⟨.polynomial 61,[21, 290, 43, 18, 310, 38, 68],⟨areaIndex (0,3,8),true,(128857/500000)⟩⟩,
   .regular ⟨.polynomial 80,[21, 291, 44, 71, 11, 39, 69],⟨areaIndex (1,3,8),true,(319011/1000000)⟩⟩, .regular ⟨.polynomial 23,[286, 72, 301, 40, 9, 26, 267],⟨areaIndex (1,3,7),true,(207517/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[321, 17, 313, 33, 204, 290, 282],⟨areaIndex (1,4,8),true,(125119/1000000)⟩⟩, .regular ⟨.polynomial 99,[74, 44, 41, 0, 36, 12, 48],⟨areaIndex (1,5,9),true,(696929/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[38, 287, 301, 20, 2, 295, 36],⟨areaIndex (3,5,8),true,(13169/50000)⟩⟩, .regular ⟨.polynomial 27,[18, 21, 305, 296, 38, 288, 37],⟨areaIndex (5,8,9),true,(222647/1000000)⟩⟩,
   .regular ⟨.polynomial 100,[325, 0, 317, 2, 208, 7, 284],⟨areaIndex (1,4,8),true,(126703/1000000)⟩⟩, .regular ⟨.polynomial 31,[31, 5, 304],⟨areaIndex (1,2,3),true,(264591/500000)⟩⟩,
   .regular ⟨.polynomial 101,[40, 73, 33],⟨areaIndex (1,2,5),false,(360501/500000)⟩⟩, .regular ⟨.polynomial 83,[8, 25, 4],⟨areaIndex (1,3,5),true,(197989/250000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (1,3,5),true,(197989/250000)⟩, ⟨areaIndex (1,2,5),false,(360501/500000)⟩, ⟨areaIndex (1,2,3),true,(264591/500000)⟩,
   ⟨areaIndex (1,4,8),true,(126703/1000000)⟩, ⟨areaIndex (5,8,9),true,(222647/1000000)⟩, ⟨areaIndex (3,5,8),true,(13169/50000)⟩,
   ⟨areaIndex (1,5,9),true,(696929/1000000)⟩, ⟨areaIndex (1,4,8),true,(125119/1000000)⟩, ⟨areaIndex (1,3,7),true,(207517/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(319011/1000000)⟩, ⟨areaIndex (0,3,8),true,(128857/500000)⟩, ⟨areaIndex (4,5,9),true,(7703/50000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 102,[8, 9, 52],⟨areaIndex (1,7,8),true,(263371/1000000)⟩⟩, .regular ⟨.polynomial 70,[27, 0, 294],⟨areaIndex (1,5,7),true,(35371/62500)⟩⟩,
   .regular ⟨.polynomial 103,[239, 303, 7],⟨areaIndex (2,3,8),false,(27531/50000)⟩⟩, .regular ⟨.polynomial 35,[304, 20, 296],⟨areaIndex (2,5,7),true,(350249/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[6],⟨areaIndex (1,2,5),true,(264591/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[295, 10, 33, 15, 71, 13, 3],⟨areaIndex (1,7,8),true,(270819/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,1,5, false⟩,[291, 29, 316, 40, 7, 288],⟨areaIndex (1,5,7),false,(712013/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,2,5, false⟩,[292, 30, 317, 41, 2, 283],⟨areaIndex (2,5,7),false,(40539/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,3,4, false⟩,[293, 31, 318, 42, 39, 46, 305],⟨areaIndex (3,4,7),true,(196239/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,5, false⟩,[294, 32, 319, 43, 9, 58, 39],⟨areaIndex (3,5,7),true,(406597/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[37, 29, 36, 13, 44, 314, 6],⟨areaIndex (2,7,8),true,(41247/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[38, 30, 37, 14, 19, 2, 1],⟨areaIndex (3,7,8),true,(234867/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(234867/1000000)⟩, ⟨areaIndex (2,7,8),true,(41247/250000)⟩, ⟨areaIndex (3,5,7),true,(406597/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(196239/1000000)⟩, ⟨areaIndex (2,5,7),false,(40539/100000)⟩, ⟨areaIndex (1,5,7),false,(712013/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(270819/1000000)⟩, ⟨areaIndex (1,2,5),true,(264591/500000)⟩, ⟨areaIndex (2,5,7),true,(350249/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(27531/50000)⟩, ⟨areaIndex (1,5,7),true,(35371/62500)⟩, ⟨areaIndex (1,7,8),true,(263371/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(1,7,5), 8,2,5, false⟩,[5, 305, 6, 38, 7, 4],⟨areaIndex (2,5,8),false,(16141/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[250, 3, 9, 320, 250],⟨areaIndex (3,5,7),false,(463751/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,2,5, false⟩,[11, 2, 3, 321, 251, 1],⟨areaIndex (2,5,7),false,(388737/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,7, false⟩,[0, 308, 4, 316, 322, 1],⟨areaIndex (3,7,8),false,(21961/100000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (3,7,8),false,(21961/100000)⟩, ⟨areaIndex (2,5,7),false,(388737/1000000)⟩, ⟨areaIndex (3,5,7),false,(463751/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(16141/125000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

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
  exact false_of_endpoints (l := 4) (u := 0)
    (index := areaIndex (3,7,8)) (low := (234867/1000000))
    (high := (21961/100000)) hb25
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSHA.RmppmmppStage0
