module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage CS_HA/rmppmmm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSHA.RmppmmmStage0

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
   Bracket.fact (0,7,9) false, Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false,
   Bracket.fact (0,8,9) false, Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true,
   Bracket.fact (1,4,8) true, Bracket.fact (2,4,8) true, Bracket.fact (1,7,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(867981296071/1000000000000)⟩, ⟨areaIndex (2,5,7),false,(651363861109/1000000000000)⟩, ⟨areaIndex (2,4,9),false,(635841027087/1000000000000)⟩,
   ⟨areaIndex (2,3,4),false,(664926041/1000000000)⟩, ⟨areaIndex (1,8,9),false,(187619410587/250000000000)⟩, ⟨areaIndex (1,5,9),false,(485320803181/500000000000)⟩,
   ⟨areaIndex (1,3,9),false,(15200192823/31250000000)⟩, ⟨areaIndex (1,3,5),false,(495036683/500000000)⟩, ⟨areaIndex (1,2,3),false,(81912077/125000000)⟩,
   ⟨areaIndex (0,5,9),false,(174257/200000)⟩, ⟨areaIndex (0,4,9),false,(99554033561/125000000000)⟩, ⟨areaIndex (0,4,5),false,(17723505213/25000000000)⟩,
   ⟨areaIndex (0,3,9),false,(34033/62500)⟩, ⟨areaIndex (0,3,5),false,(174257/200000)⟩, ⟨areaIndex (0,2,9),false,(347/500)⟩,
   ⟨areaIndex (0,2,7),false,(260985830003/500000000000)⟩, ⟨areaIndex (0,2,5),false,(72249217541/100000000000)⟩, ⟨areaIndex (0,2,3),false,(213150156349/250000000000)⟩,
   ⟨areaIndex (0,1,9),false,(64338259089/100000000000)⟩, ⟨areaIndex (0,1,5),false,(35062425227/100000000000)⟩, ⟨areaIndex (0,1,3),false,(179160979603/250000000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(347/500)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,7),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩,
   ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,5,9),true,(347/500)⟩, ⟨areaIndex (1,5,8),true,(93/1000)⟩,
   ⟨areaIndex (1,5,7),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(12134933369/20000000000)⟩,
   ⟨areaIndex (1,3,4),true,(898297/4000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩,
   ⟨areaIndex (0,8,9),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(347/500)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(279/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(9522127443/62500000000)⟩,
   ⟨areaIndex (0,2,9),true,(218469159123/1000000000000)⟩, ⟨areaIndex (0,2,4),true,(192982911799/500000000000)⟩, ⟨areaIndex (0,2,3),true,(179085440433/500000000000)⟩,
   ⟨areaIndex (0,1,9),true,(65610731343/500000000000)⟩, ⟨areaIndex (0,1,8),true,(93/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(13421582077/100000000000)⟩, ⟨areaIndex (0,1,3),true,(44935381963/250000000000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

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
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (664926041/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,8,9) false false
      [((-1),[10, 13]), ((1),[1, 13]), ((1),[11, 12]), ((-1),[1, 11])] (187619410587/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (99554033561/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (34033/62500) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,7) true false
      [((1),[2, 9]), ((-1),[0, 2]), ((1),[0, 8])] (260985830003/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,5) true false
      [((1),[2, 5]), ((-1),[0, 2])] (72249217541/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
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
   box_seed hbox hs (0,1,5) true false
      [((1),[1, 5]), ((-1),[0, 1])] (35062425227/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (9522127443/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true true
      [((-1),[2, 13]), ((1),[0, 2]), ((-1),[0, 12])] (218469159123/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (179085440433/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true true
      [((-1),[1, 13]), ((1),[0, 1]), ((-1),[0, 12])] (65610731343/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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

def relation0 : Relation := .fan (2,5,9) 8

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .plucker ⟨0,1,2,5,9⟩

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨2,0,1,3,5⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨5,0,3,4,9⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨5,2,7,8,9⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨9,0,2,5,7⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨9,0,3,4,5⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨9,2,5,7,8⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 0 4 1 3 7 9

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 0 4 2 5 7 8

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 0 8 1 2 5 9

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 0 9 1 2 3 7

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 1 3 0 2 7 9

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 1 3 0 4 5 8

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 1 3 0 7 8 9

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 3 5 0 2 4 8

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 3 7 0 1 5 9

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 5 9 0 1 4 8

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (0,1,5,9)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (0,3,7,9)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (0,5,7,8)

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .affine (0,5,7,9)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (0,5,8,9)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (0,7,8,9)

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .affine (1,2,3,7)

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (1,4,5,8)

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (2,4,5,8)

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .affine (2,5,7,8)

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .affine (2,7,8,9)

def clause31 : Clause := [(relation31.index facts false).getD []]

def terms32 : SignedPoly := [((1),[(0,8,9),(0,3,9)]), ((1023/1000),[(0,8,9)]), ((1023/1000),[(0,3,8)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 0) (b := 8) (c := 4) (d := 3) (e := 9) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms33 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms34 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms34 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms34,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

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

def terms37 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(3,7,8)]), ((1),[(5,7,8)])]

def clause37 : Clause := [(terms37.index facts).getD []]

theorem clause37_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause37).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms37 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 3 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms37,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation38 : Relation := .fan (0,4,5) 8

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .fan (0,8,9) 7

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .fan (1,2,3) 7

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .fan (2,3,4) 7

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .fan (2,5,7) 8

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .plucker ⟨2,0,3,5,7⟩

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .plucker ⟨2,1,3,5,7⟩

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .six 0 8 2 3 4 5

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .six 1 7 2 3 4 5

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .six 2 3 5 7 8 9

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .six 5 9 0 1 3 7

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .fan (0,5,7) 8

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .fan (1,5,7) 8

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .fan (2,8,9) 7

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .plucker ⟨4,0,2,3,5⟩

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .plucker ⟨5,2,3,4,9⟩

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .six 2 5 0 3 4 8

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .six 2 7 0 1 5 9

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .six 5 9 0 1 2 3

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .plucker ⟨5,0,1,2,9⟩

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .plucker ⟨5,0,2,8,9⟩

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .six 4 8 0 2 3 5

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .affine (0,4,5,8)

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .fan (0,3,5) 8

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .plucker ⟨3,0,2,4,5⟩

def clause62 : Clause := [(relation62.index facts false).getD []]

def relation63 : Relation := .six 0 9 2 3 4 5

def clause63 : Clause := [(relation63.index facts false).getD []]

def relation64 : Relation := .six 7 9 2 3 4 5

def clause64 : Clause := [(relation64.index facts false).getD []]

def relation65 : Relation := .affine (0,4,7,9)

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .fan (1,3,9) 7

def clause66 : Clause := [(relation66.index facts false).getD []]

def relation67 : Relation := .plucker ⟨3,1,2,4,5⟩

def clause67 : Clause := [(relation67.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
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
   clause37_holds S hs,
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[0, 32, 22],⟨areaIndex (2,8,9),false,(340991/500000)⟩⟩, .regular ⟨.polynomial 1,[67, 51, 64, 58, 19],⟨areaIndex (0,2,5),true,(16487/125000)⟩⟩,
   .regular ⟨.polynomial 2,[68, 39, 0, 49, 19],⟨areaIndex (1,2,5),true,(118861/1000000)⟩⟩, .regular ⟨.polynomial 3,[47, 39, 46, 40, 11],⟨areaIndex (3,5,7),true,(92301/500000)⟩⟩,
   .regular ⟨.polynomial 4,[41, 32, 39, 34, 7],⟨areaIndex (3,5,9),true,(110073/1000000)⟩⟩, .regular ⟨.polynomial 5,[59, 0, 55, 35, 18],⟨areaIndex (4,5,9),true,(27331/250000)⟩⟩,
   .regular ⟨.polynomial 6,[43, 30, 38, 2, 7],⟨areaIndex (3,5,8),true,(31361/250000)⟩⟩, .regular ⟨.polynomial 7,[39, 30, 38, 31, 8],⟨areaIndex (5,8,9),true,(22473/200000)⟩⟩,
   .regular ⟨.polynomial 8,[65, 31, 57, 39, 17],⟨areaIndex (2,7,9),true,(19479/200000)⟩⟩, .regular ⟨.polynomial 9,[64, 3, 59, 37, 19],⟨areaIndex (3,5,9),true,(14917/125000)⟩⟩,
   .regular ⟨.polynomial 10,[41, 31, 1, 2, 9],⟨areaIndex (5,7,9),true,(22137/200000)⟩⟩, .regular ⟨.polynomial 11,[54, 63, 38, 75, 50, 67, 17],⟨areaIndex (0,4,7),true,(21627/200000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(21627/200000)⟩, ⟨areaIndex (5,7,9),true,(22137/200000)⟩, ⟨areaIndex (3,5,9),true,(14917/125000)⟩,
   ⟨areaIndex (2,7,9),true,(19479/200000)⟩, ⟨areaIndex (5,8,9),true,(22473/200000)⟩, ⟨areaIndex (3,5,8),true,(31361/250000)⟩,
   ⟨areaIndex (4,5,9),true,(27331/250000)⟩, ⟨areaIndex (3,5,9),true,(110073/1000000)⟩, ⟨areaIndex (3,5,7),true,(92301/500000)⟩,
   ⟨areaIndex (1,2,5),true,(118861/1000000)⟩, ⟨areaIndex (0,2,5),true,(16487/125000)⟩, ⟨areaIndex (2,8,9),false,(340991/500000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[45, 65, 36, 70, 44, 0, 23],⟨areaIndex (2,7,8),true,(12677/125000)⟩⟩, .regular ⟨.polynomial 13,[10, 61, 44, 74, 59, 64, 18],⟨areaIndex (0,2,8),true,(10957/100000)⟩⟩,
   .regular ⟨.polynomial 14,[61, 63, 50, 74, 57, 71, 26],⟨areaIndex (1,2,7),true,(53687/500000)⟩⟩, .regular ⟨.polynomial 15,[6, 80, 64, 62, 72, 58, 21],⟨areaIndex (0,2,7),true,(26221/200000)⟩⟩,
   .regular ⟨.polynomial 16,[42, 81, 67, 61, 69, 60, 27],⟨areaIndex (1,3,8),true,(16579/125000)⟩⟩, .regular ⟨.polynomial 17,[38, 82, 65, 60, 66, 0, 23],⟨areaIndex (0,7,8),true,(113069/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[76, 11, 71, 55, 4, 48, 31],⟨areaIndex (2,4,8),true,(141341/1000000)⟩⟩, .regular ⟨.polynomial 19,[82, 46, 69, 62, 79, 15, 24],⟨areaIndex (0,3,7),true,(100361/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[84, 12, 73, 60, 81, 14, 29],⟨areaIndex (1,4,8),true,(20611/200000)⟩⟩, .regular ⟨.polynomial 21,[40, 71, 26],⟨areaIndex (0,1,9),false,(313633/500000)⟩⟩,
   .regular ⟨.polynomial 22,[2, 71, 49],⟨areaIndex (0,3,9),true,(286361/1000000)⟩⟩, .regular ⟨.polynomial 23,[74, 5, 47],⟨areaIndex (0,5,7),true,(299069/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(299069/1000000)⟩, ⟨areaIndex (0,3,9),true,(286361/1000000)⟩, ⟨areaIndex (0,1,9),false,(313633/500000)⟩,
   ⟨areaIndex (1,4,8),true,(20611/200000)⟩, ⟨areaIndex (0,3,7),true,(100361/1000000)⟩, ⟨areaIndex (2,4,8),true,(141341/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(113069/1000000)⟩, ⟨areaIndex (1,3,8),true,(16579/125000)⟩, ⟨areaIndex (0,2,7),true,(26221/200000)⟩,
   ⟨areaIndex (1,2,7),true,(53687/500000)⟩, ⟨areaIndex (0,2,8),true,(10957/100000)⟩, ⟨areaIndex (2,7,8),true,(12677/125000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[33, 73, 13],⟨areaIndex (0,5,7),false,(1669/2500)⟩⟩, .regular ⟨.polynomial 25,[76, 34, 17],⟨areaIndex (0,8,9),false,(2081/3125)⟩⟩,
   .regular ⟨.polynomial 26,[8, 75, 47],⟨areaIndex (0,8,9),true,(299069/1000000)⟩⟩, .regular ⟨.polynomial 27,[12, 70, 63],⟨areaIndex (1,2,3),true,(146687/500000)⟩⟩,
   .regular ⟨.polynomial 28,[7, 69, 54],⟨areaIndex (1,4,5),true,(57811/200000)⟩⟩, .regular ⟨.polynomial 29,[10, 61, 55],⟨areaIndex (2,4,5),true,(327341/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[62, 17, 54],⟨areaIndex (2,5,7),true,(35927/125000)⟩⟩, .regular ⟨.polynomial 31,[18, 22, 52],⟨areaIndex (2,8,9),true,(291811/1000000)⟩⟩,
   .support 32 ⟨areaIndex (0,8,9), areaIndex (0,3,9), areaIndex (0,3,8), (1023/1000)⟩ [5, 44] ⟨areaIndex (0,3,8),true,(69939/500000)⟩, .regular ⟨.polynomial 33,[5],⟨areaIndex (1,2,5),true,(146687/500000)⟩⟩,
   .regular ⟨.polynomial 34,[88],⟨areaIndex (0,2,5),true,(279/1000)⟩⟩, .regular ⟨.polynomial 35,[65],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (0,2,5),true,(279/1000)⟩, ⟨areaIndex (1,2,5),true,(146687/500000)⟩,
   ⟨areaIndex (0,3,8),true,(69939/500000)⟩, ⟨areaIndex (2,8,9),true,(291811/1000000)⟩, ⟨areaIndex (2,5,7),true,(35927/125000)⟩,
   ⟨areaIndex (2,4,5),true,(327341/1000000)⟩, ⟨areaIndex (1,4,5),true,(57811/200000)⟩, ⟨areaIndex (1,2,3),true,(146687/500000)⟩,
   ⟨areaIndex (0,8,9),true,(299069/1000000)⟩, ⟨areaIndex (0,8,9),false,(2081/3125)⟩, ⟨areaIndex (0,5,7),false,(1669/2500)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 36,[74],⟨areaIndex (2,4,5),false,(721/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[50, 30, 88, 4, 99, 80, 79],⟨areaIndex (1,7,8),true,(6143/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[50, 65, 87, 18, 104, 10, 84],⟨areaIndex (1,2,7),true,(127221/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[50, 65, 90, 92, 104, 84, 83],⟨areaIndex (1,3,8),true,(120819/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[51, 66, 91, 93, 99, 78, 77],⟨areaIndex (2,3,8),true,(171913/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[52, 67, 92, 94, 25, 75, 10],⟨areaIndex (2,7,8),true,(61751/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[53, 68, 93, 95, 22, 71, 38],⟨areaIndex (3,7,8),true,(52991/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[18, 67, 25, 94, 99, 73, 72],⟨areaIndex (3,4,8),true,(25317/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,1,5, false⟩,[53, 33, 93, 20, 107, 49],⟨areaIndex (1,5,7),false,(182979/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,2,9, false⟩,[54, 34, 94, 21, 102, 76],⟨areaIndex (2,7,9),true,(10183/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[20, 67, 95, 28, 102, 2, 74],⟨areaIndex (3,4,7),true,(102443/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,5,9, true⟩,[21, 68, 96, 29, 97, 39],⟨areaIndex (5,7,9),true,(56307/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(56307/500000)⟩, ⟨areaIndex (3,4,7),true,(102443/1000000)⟩, ⟨areaIndex (2,7,9),true,(10183/100000)⟩,
   ⟨areaIndex (1,5,7),false,(182979/250000)⟩, ⟨areaIndex (3,4,8),true,(25317/250000)⟩, ⟨areaIndex (3,7,8),true,(52991/500000)⟩,
   ⟨areaIndex (2,7,8),true,(61751/500000)⟩, ⟨areaIndex (2,3,8),true,(171913/500000)⟩, ⟨areaIndex (1,3,8),true,(120819/500000)⟩,
   ⟨areaIndex (1,2,7),true,(127221/1000000)⟩, ⟨areaIndex (1,7,8),true,(6143/50000)⟩, ⟨areaIndex (2,4,5),false,(721/1000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[56, 84, 91, 9, 14, 12],⟨areaIndex (2,5,7),false,(607921/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[55, 76, 88, 92, 110, 16, 22],⟨areaIndex (0,7,8),true,(141363/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,9, true⟩,[56, 77, 89, 93, 110, 62],⟨areaIndex (0,7,9),false,(155607/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[6, 75, 13, 92, 96, 81, 4],⟨areaIndex (3,4,8),true,(55459/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[56, 73, 91, 14, 97, 0, 80],⟨areaIndex (3,4,7),true,(4461/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[17, 49, 22, 89, 119, 118, 116],⟨areaIndex (0,1,7),true,(120487/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[18, 47, 86, 13, 120, 119, 117],⟨areaIndex (0,1,8),true,(50947/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,1,5, true⟩,[57, 80, 9, 89, 21, 26, 95],⟨areaIndex (1,5,7),true,(69783/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[7, 80, 14, 88, 94, 86, 3],⟨areaIndex (3,4,8),true,(1942/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[8, 81, 15, 89, 94, 53],⟨areaIndex (3,5,8),true,(16801/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[9, 82, 16, 90, 89, 10],⟨areaIndex (5,8,9),true,(30849/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,0,5, true⟩,[59, 0, 27, 91, 24, 109],⟨areaIndex (0,5,8),true,(57011/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(57011/500000)⟩, ⟨areaIndex (5,8,9),true,(30849/250000)⟩, ⟨areaIndex (3,5,8),true,(16801/125000)⟩,
   ⟨areaIndex (3,4,8),true,(1942/15625)⟩, ⟨areaIndex (1,5,7),true,(69783/200000)⟩, ⟨areaIndex (0,1,8),true,(50947/500000)⟩,
   ⟨areaIndex (0,1,7),true,(120487/1000000)⟩, ⟨areaIndex (3,4,7),true,(4461/40000)⟩, ⟨areaIndex (3,4,8),true,(55459/500000)⟩,
   ⟨areaIndex (0,7,9),false,(155607/500000)⟩, ⟨areaIndex (0,7,8),true,(141363/1000000)⟩, ⟨areaIndex (2,5,7),false,(607921/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,5), 8,2,3, true⟩,[60, 1, 28, 92, 24, 95],⟨areaIndex (2,3,8),false,(10483/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,2,9, true⟩,[61, 2, 29, 93, 61],⟨areaIndex (2,8,9),false,(325793/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[0, 83, 16, 20, 100, 5, 90],⟨areaIndex (3,4,7),true,(124437/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,5, false⟩,[1, 84, 17, 21, 100, 5, 53],⟨areaIndex (3,5,7),true,(3183/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,5,9, true⟩,[2, 85, 18, 22, 95, 5],⟨areaIndex (5,7,9),true,(59169/500000)⟩⟩, .regular ⟨.polynomial 37,[22, 89],⟨areaIndex (2,3,5),true,(88229/125000)⟩⟩,
   .regular ⟨.polynomial 38,[119, 6, 92],⟨areaIndex (0,4,5),true,(150011/500000)⟩⟩, .regular ⟨.polynomial 39,[17, 116, 88],⟨areaIndex (0,8,9),true,(327363/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[29, 111, 104],⟨areaIndex (1,2,3),true,(313221/1000000)⟩⟩, .regular ⟨.polynomial 41,[105, 103, 6],⟨areaIndex (2,3,4),true,(310437/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[102, 28, 94],⟨areaIndex (2,5,7),true,(154751/500000)⟩⟩, .regular ⟨.polynomial 43,[130, 0, 36, 107, 35],⟨areaIndex (0,2,7),true,(37707/250000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(37707/250000)⟩, ⟨areaIndex (2,5,7),true,(154751/500000)⟩, ⟨areaIndex (2,3,4),true,(310437/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(313221/1000000)⟩, ⟨areaIndex (0,8,9),true,(327363/1000000)⟩, ⟨areaIndex (0,4,5),true,(150011/500000)⟩,
   ⟨areaIndex (2,3,5),true,(88229/125000)⟩, ⟨areaIndex (5,7,9),true,(59169/500000)⟩, ⟨areaIndex (3,5,7),true,(3183/15625)⟩,
   ⟨areaIndex (3,4,7),true,(124437/1000000)⟩, ⟨areaIndex (2,8,9),false,(325793/500000)⟩, ⟨areaIndex (2,3,8),false,(10483/15625)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 44,[3, 1, 38, 108, 36],⟨areaIndex (1,2,7),true,(136963/1000000)⟩⟩, .regular ⟨.polynomial 5,[6, 63, 123, 103, 86],⟨areaIndex (4,5,9),true,(115169/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[8, 98, 106, 10, 25],⟨areaIndex (3,5,8),true,(69571/500000)⟩⟩, .regular ⟨.polynomial 7,[107, 10, 106, 99, 26],⟨areaIndex (5,8,9),true,(124271/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[133, 11, 125, 107, 85],⟨areaIndex (2,7,9),true,(103749/1000000)⟩⟩, .regular ⟨.polynomial 9,[54, 3, 127, 105, 87],⟨areaIndex (3,5,9),true,(7653/62500)⟩⟩,
   .regular ⟨.polynomial 13,[44, 10, 109, 23, 124, 18, 83],⟨areaIndex (0,2,8),true,(91361/500000)⟩⟩, .regular ⟨.polynomial 45,[9, 19, 109, 0, 13, 132, 42],⟨areaIndex (0,3,8),true,(81853/500000)⟩⟩,
   .regular ⟨.polynomial 17,[101, 145, 12, 123, 129, 40, 86],⟨areaIndex (0,7,8),true,(71579/500000)⟩⟩, .regular ⟨.polynomial 46,[11, 25, 111, 8, 51, 124, 45],⟨areaIndex (1,4,7),true,(16703/100000)⟩⟩,
   .regular ⟨.polynomial 47,[106, 117, 103, 16, 6, 118, 21],⟨areaIndex (5,7,9),true,(63979/500000)⟩⟩, .regular ⟨.polynomial 18,[141, 8, 136, 17, 4, 113, 96],⟨areaIndex (2,4,8),true,(156481/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(156481/1000000)⟩, ⟨areaIndex (5,7,9),true,(63979/500000)⟩, ⟨areaIndex (1,4,7),true,(16703/100000)⟩,
   ⟨areaIndex (0,7,8),true,(71579/500000)⟩, ⟨areaIndex (0,3,8),true,(81853/500000)⟩, ⟨areaIndex (0,2,8),true,(91361/500000)⟩,
   ⟨areaIndex (3,5,9),true,(7653/62500)⟩, ⟨areaIndex (2,7,9),true,(103749/1000000)⟩, ⟨areaIndex (5,8,9),true,(124271/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(69571/500000)⟩, ⟨areaIndex (4,5,9),true,(115169/1000000)⟩, ⟨areaIndex (1,2,7),true,(136963/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 48,[149, 1, 127, 134, 30, 6, 89],⟨areaIndex (0,3,7),true,(26347/250000)⟩⟩, .regular ⟨.polynomial 22,[0, 134, 112],⟨areaIndex (0,3,9),true,(72847/250000)⟩⟩,
   .regular ⟨.polynomial 23,[26, 5, 110],⟨areaIndex (0,5,7),true,(17509/50000)⟩⟩, .regular ⟨.polynomial 26,[6, 136, 108],⟨areaIndex (0,8,9),true,(164579/500000)⟩⟩,
   .regular ⟨.polynomial 27,[15, 131, 124],⟨areaIndex (1,2,3),true,(322963/1000000)⟩⟩, .regular ⟨.polynomial 29,[5, 121, 115],⟨areaIndex (2,4,5),true,(342481/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[48, 13, 111],⟨areaIndex (2,8,9),true,(320251/1000000)⟩⟩, .regular ⟨.polynomial 33,[2],⟨areaIndex (1,2,5),true,(322963/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[25],⟨areaIndex (0,2,5),true,(150011/500000)⟩⟩, .regular ⟨.polynomial 36,[23],⟨areaIndex (2,4,5),false,(689563/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[105, 120, 34, 147, 40, 12, 38],⟨areaIndex (1,7,8),true,(78969/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[106, 121, 35, 148, 23, 129, 24],⟨areaIndex (2,7,8),true,(128987/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(128987/1000000)⟩, ⟨areaIndex (1,7,8),true,(78969/500000)⟩, ⟨areaIndex (2,4,5),false,(689563/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(150011/500000)⟩, ⟨areaIndex (1,2,5),true,(322963/1000000)⟩, ⟨areaIndex (2,8,9),true,(320251/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(342481/1000000)⟩, ⟨areaIndex (1,2,3),true,(322963/1000000)⟩, ⟨areaIndex (0,8,9),true,(164579/500000)⟩,
   ⟨areaIndex (0,5,7),true,(17509/50000)⟩, ⟨areaIndex (0,3,9),true,(72847/250000)⟩, ⟨areaIndex (0,3,7),true,(26347/250000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[107, 122, 36, 149, 11, 33, 32],⟨areaIndex (3,7,8),true,(2427/20000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,1,9, false⟩,[106, 14, 146, 10, 157, 137],⟨areaIndex (1,7,9),true,(23337/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,2,9, false⟩,[107, 15, 147, 11, 155, 129],⟨areaIndex (2,7,9),true,(106161/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[107, 135, 142, 26, 7, 63],⟨areaIndex (2,5,7),false,(301861/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[106, 127, 2, 143, 45, 20, 12],⟨areaIndex (0,7,8),true,(157209/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[65, 37, 30, 137, 167, 166, 164],⟨areaIndex (0,1,7),true,(122599/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[66, 38, 31, 138, 13, 10],⟨areaIndex (1,2,7),true,(71661/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[3, 127, 7, 135, 33, 133, 40],⟨areaIndex (3,4,8),true,(131337/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[4, 128, 8, 136, 38, 40],⟨areaIndex (3,5,8),true,(14011/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[5, 129, 9, 137, 136, 22],⟨areaIndex (5,8,9),true,(63309/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,0,5, true⟩,[106, 0, 15, 138, 13, 156],⟨areaIndex (0,5,8),true,(29531/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,1,5, true⟩,[107, 1, 16, 139, 15, 147],⟨areaIndex (1,5,8),true,(121471/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(121471/1000000)⟩, ⟨areaIndex (0,5,8),true,(29531/250000)⟩, ⟨areaIndex (5,8,9),true,(63309/500000)⟩,
   ⟨areaIndex (3,5,8),true,(14011/100000)⟩, ⟨areaIndex (3,4,8),true,(131337/1000000)⟩, ⟨areaIndex (1,2,7),true,(71661/500000)⟩,
   ⟨areaIndex (0,1,7),true,(122599/1000000)⟩, ⟨areaIndex (0,7,8),true,(157209/1000000)⟩, ⟨areaIndex (2,5,7),false,(301861/500000)⟩,
   ⟨areaIndex (2,7,9),true,(106161/1000000)⟩, ⟨areaIndex (1,7,9),true,(23337/250000)⟩, ⟨areaIndex (3,7,8),true,(2427/20000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,5), 8,2,3, true⟩,[108, 2, 17, 140, 72, 143],⟨areaIndex (2,3,8),false,(133509/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,2,9, true⟩,[109, 3, 18, 141, 109],⟨areaIndex (2,8,9),false,(162091/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[0, 131, 11, 14, 40, 6, 138],⟨areaIndex (3,4,7),true,(26093/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,5, false⟩,[1, 132, 12, 15, 45, 6, 33],⟨areaIndex (3,5,7),true,(209019/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[15, 136],⟨areaIndex (2,3,5),true,(1803/2500)⟩⟩, .regular ⟨.polynomial 38,[166, 6, 139],⟨areaIndex (0,4,5),true,(76031/250000)⟩⟩,
   .regular ⟨.polynomial 49,[7, 13, 138],⟨areaIndex (0,5,7),true,(368333/1000000)⟩⟩, .regular ⟨.polynomial 39,[14, 164, 136],⟨areaIndex (0,8,9),true,(343209/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[13, 159, 152],⟨areaIndex (1,2,3),true,(164661/500000)⟩⟩, .regular ⟨.polynomial 50,[9, 22, 141],⟨areaIndex (1,5,7),true,(372409/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[154, 152, 7],⟨areaIndex (2,3,4),true,(63293/200000)⟩⟩, .regular ⟨.polynomial 42,[151, 23, 143],⟨areaIndex (2,5,7),true,(314987/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(314987/1000000)⟩, ⟨areaIndex (2,3,4),true,(63293/200000)⟩, ⟨areaIndex (1,5,7),true,(372409/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(164661/500000)⟩, ⟨areaIndex (0,8,9),true,(343209/1000000)⟩, ⟨areaIndex (0,5,7),true,(368333/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(76031/250000)⟩, ⟨areaIndex (2,3,5),true,(1803/2500)⟩, ⟨areaIndex (3,5,7),true,(209019/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(26093/200000)⟩, ⟨areaIndex (2,8,9),false,(162091/250000)⟩, ⟨areaIndex (2,3,8),false,(133509/200000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 51,[24, 21, 141],⟨areaIndex (2,8,9),true,(82037/250000)⟩⟩, .regular ⟨.polynomial 44,[4, 1, 29, 157, 85],⟨areaIndex (1,2,7),true,(147483/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[180, 152, 8, 3, 28],⟨areaIndex (0,3,4),true,(191627/1000000)⟩⟩, .regular ⟨.polynomial 53,[33, 45, 154, 153, 87],⟨areaIndex (4,5,9),true,(23479/200000)⟩⟩,
   .regular ⟨.polynomial 6,[11, 148, 156, 12, 24],⟨areaIndex (3,5,8),true,(28659/200000)⟩⟩, .regular ⟨.polynomial 9,[39, 1, 175, 153, 135],⟨areaIndex (3,5,9),true,(123989/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[34, 10, 157, 71, 172, 19, 131],⟨areaIndex (0,2,8),true,(198367/1000000)⟩⟩, .regular ⟨.polynomial 46,[8, 9, 157, 5, 37, 170, 91],⟨areaIndex (1,4,7),true,(180177/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[152, 163, 149, 15, 22, 164, 19],⟨areaIndex (5,7,9),true,(131071/1000000)⟩⟩, .regular ⟨.polynomial 54,[6, 161, 25, 36, 182, 16, 35],⟨areaIndex (0,3,8),true,(90127/500000)⟩⟩,
   .regular ⟨.polynomial 55,[193, 31, 180, 8, 190, 10, 135],⟨areaIndex (0,2,7),true,(158203/1000000)⟩⟩, .regular ⟨.polynomial 18,[189, 6, 184, 18, 4, 161, 144],⟨areaIndex (2,4,8),true,(161631/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(161631/1000000)⟩, ⟨areaIndex (0,2,7),true,(158203/1000000)⟩, ⟨areaIndex (0,3,8),true,(90127/500000)⟩,
   ⟨areaIndex (5,7,9),true,(131071/1000000)⟩, ⟨areaIndex (1,4,7),true,(180177/1000000)⟩, ⟨areaIndex (0,2,8),true,(198367/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(123989/1000000)⟩, ⟨areaIndex (3,5,8),true,(28659/200000)⟩, ⟨areaIndex (4,5,9),true,(23479/200000)⟩,
   ⟨areaIndex (0,3,4),true,(191627/1000000)⟩, ⟨areaIndex (1,2,7),true,(147483/1000000)⟩, ⟨areaIndex (2,8,9),true,(82037/250000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 56,[198, 6, 15, 182, 197, 163, 137],⟨areaIndex (0,2,3),true,(75171/200000)⟩⟩, .regular ⟨.polynomial 48,[198, 4, 176, 183, 31, 7, 138],⟨areaIndex (0,3,7),true,(53213/500000)⟩⟩,
   .regular ⟨.polynomial 22,[0, 183, 161],⟨areaIndex (0,3,9),true,(146213/500000)⟩⟩, .regular ⟨.polynomial 27,[13, 178, 171],⟨areaIndex (1,2,3),true,(333483/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[4, 168, 162],⟨areaIndex (2,4,5),true,(347631/1000000)⟩⟩, .regular ⟨.polynomial 33,[1],⟨areaIndex (1,2,5),true,(333483/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[24],⟨areaIndex (0,2,5),true,(76031/250000)⟩⟩, .regular ⟨.polynomial 36,[20],⟨areaIndex (2,4,5),false,(136707/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[151, 166, 33, 193, 38, 12, 22],⟨areaIndex (1,7,8),true,(164963/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[152, 167, 34, 194, 10, 175, 21],⟨areaIndex (2,7,8),true,(65337/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[153, 168, 35, 195, 8, 31, 30],⟨areaIndex (3,7,8),true,(123889/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,1,9, false⟩,[152, 14, 192, 28, 203, 183],⟨areaIndex (1,7,9),true,(11727/125000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(11727/125000)⟩, ⟨areaIndex (3,7,8),true,(123889/1000000)⟩, ⟨areaIndex (2,7,8),true,(65337/500000)⟩,
   ⟨areaIndex (1,7,8),true,(164963/1000000)⟩, ⟨areaIndex (2,4,5),false,(136707/200000)⟩, ⟨areaIndex (0,2,5),true,(76031/250000)⟩,
   ⟨areaIndex (1,2,5),true,(333483/1000000)⟩, ⟨areaIndex (2,4,5),true,(347631/1000000)⟩, ⟨areaIndex (1,2,3),true,(333483/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(146213/500000)⟩, ⟨areaIndex (0,3,7),true,(53213/500000)⟩, ⟨areaIndex (0,2,3),true,(75171/200000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,5), 7,2,5, false⟩,[153, 15, 193, 29, 5, 144],⟨areaIndex (2,5,7),false,(59901/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,2,9, false⟩,[154, 16, 194, 30, 202, 176],⟨areaIndex (2,7,9),true,(53471/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[152, 173, 2, 189, 91, 16, 30],⟨areaIndex (0,7,8),true,(81573/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[111, 35, 27, 183, 213, 212, 210],⟨areaIndex (0,1,7),true,(123123/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[112, 36, 28, 184, 12, 10],⟨areaIndex (1,2,7),true,(150007/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[4, 173, 7, 181, 30, 179, 38],⟨areaIndex (3,4,8),true,(13351/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[5, 174, 8, 182, 37, 38],⟨areaIndex (3,5,8),true,(72211/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[6, 175, 9, 183, 182, 22],⟨areaIndex (5,8,9),true,(128097/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,0,5, true⟩,[152, 0, 31, 184, 13, 202],⟨areaIndex (0,5,8),true,(119241/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,1,5, true⟩,[153, 1, 32, 185, 15, 193],⟨areaIndex (1,5,8),true,(61787/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,2,3, true⟩,[154, 2, 33, 186, 118, 189],⟨areaIndex (2,3,8),false,(333/500)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,2,9, true⟩,[155, 3, 34, 187, 155],⟨areaIndex (2,8,9),false,(129377/200000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,8,9),false,(129377/200000)⟩, ⟨areaIndex (2,3,8),false,(333/500)⟩, ⟨areaIndex (1,5,8),true,(61787/500000)⟩,
   ⟨areaIndex (0,5,8),true,(119241/1000000)⟩, ⟨areaIndex (5,8,9),true,(128097/1000000)⟩, ⟨areaIndex (3,5,8),true,(72211/500000)⟩,
   ⟨areaIndex (3,4,8),true,(13351/100000)⟩, ⟨areaIndex (1,2,7),true,(150007/1000000)⟩, ⟨areaIndex (0,1,7),true,(123123/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(81573/500000)⟩, ⟨areaIndex (2,7,9),true,(53471/500000)⟩, ⟨areaIndex (2,5,7),false,(59901/100000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[0, 177, 10, 14, 37, 6, 184],⟨areaIndex (3,4,7),true,(131823/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,5, false⟩,[1, 178, 11, 15, 44, 6, 31],⟨areaIndex (3,5,7),true,(8529/40000)⟩⟩,
   .regular ⟨.polynomial 37,[15, 182],⟨areaIndex (2,3,5),true,(723739/1000000)⟩⟩, .regular ⟨.polynomial 38,[212, 6, 185],⟨areaIndex (0,4,5),true,(305241/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[13, 209, 181],⟨areaIndex (0,8,9),true,(174573/500000)⟩⟩, .regular ⟨.polynomial 40,[12, 204, 197],⟨areaIndex (1,2,3),true,(336007/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[8, 21, 186],⟨areaIndex (1,5,7),true,(381537/1000000)⟩⟩, .regular ⟨.polynomial 41,[199, 197, 6],⟨areaIndex (2,3,4),true,(317823/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[196, 22, 188],⟨areaIndex (2,5,7),true,(158337/500000)⟩⟩, .regular ⟨.polynomial 51,[23, 19, 186],⟨areaIndex (2,8,9),true,(41327/125000)⟩⟩,
   .regular ⟨.polynomial 43,[33, 1, 27, 202, 130],⟨areaIndex (0,2,7),true,(162411/1000000)⟩⟩, .regular ⟨.polynomial 44,[5, 2, 29, 203, 131],⟨areaIndex (1,2,7),true,(37877/250000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(37877/250000)⟩, ⟨areaIndex (0,2,7),true,(162411/1000000)⟩, ⟨areaIndex (2,8,9),true,(41327/125000)⟩,
   ⟨areaIndex (2,5,7),true,(158337/500000)⟩, ⟨areaIndex (2,3,4),true,(317823/1000000)⟩, ⟨areaIndex (1,5,7),true,(381537/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(336007/1000000)⟩, ⟨areaIndex (0,8,9),true,(174573/500000)⟩, ⟨areaIndex (0,4,5),true,(305241/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(723739/1000000)⟩, ⟨areaIndex (3,5,7),true,(8529/40000)⟩, ⟨areaIndex (3,4,7),true,(131823/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 52,[226, 198, 8, 4, 28],⟨areaIndex (0,3,4),true,(194441/1000000)⟩⟩, .regular ⟨.polynomial 57,[232, 200, 219, 31, 174],⟨areaIndex (0,2,5),true,(304931/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[0, 18, 220, 202, 170],⟨areaIndex (0,5,8),true,(373/3125)⟩⟩, .regular ⟨.polynomial 53,[34, 45, 202, 201, 135],⟨areaIndex (4,5,9),true,(118681/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[37, 0, 222, 200, 182],⟨areaIndex (3,5,9),true,(24923/200000)⟩⟩, .regular ⟨.polynomial 46,[9, 10, 203, 5, 36, 216, 137],⟨areaIndex (1,4,7),true,(92437/500000)⟩⟩,
   .regular ⟨.polynomial 47,[198, 209, 195, 15, 22, 210, 19],⟨areaIndex (5,7,9),true,(4123/31250)⟩⟩, .regular ⟨.polynomial 54,[6, 207, 25, 5, 228, 16, 35],⟨areaIndex (0,3,8),true,(36897/200000)⟩⟩,
   .regular ⟨.polynomial 59,[43, 202, 17, 229, 6, 26, 189],⟨areaIndex (2,4,8),true,(32819/200000)⟩⟩, .regular ⟨.polynomial 56,[243, 4, 15, 227, 242, 208, 182],⟨areaIndex (0,2,3),true,(76139/200000)⟩⟩,
   .regular ⟨.polynomial 48,[243, 3, 221, 228, 30, 5, 183],⟨areaIndex (0,3,7),true,(26683/250000)⟩⟩, .regular ⟨.polynomial 22,[0, 228, 206],⟨areaIndex (0,3,9),true,(73183/250000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(73183/250000)⟩, ⟨areaIndex (0,3,7),true,(26683/250000)⟩, ⟨areaIndex (0,2,3),true,(76139/200000)⟩,
   ⟨areaIndex (2,4,8),true,(32819/200000)⟩, ⟨areaIndex (0,3,8),true,(36897/200000)⟩, ⟨areaIndex (5,7,9),true,(4123/31250)⟩,
   ⟨areaIndex (1,4,7),true,(92437/500000)⟩, ⟨areaIndex (3,5,9),true,(24923/200000)⟩, ⟨areaIndex (4,5,9),true,(118681/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(373/3125)⟩, ⟨areaIndex (0,2,5),true,(304931/1000000)⟩, ⟨areaIndex (0,3,4),true,(194441/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 60,[233, 9, 206],⟨areaIndex (0,4,5),true,(3817/12500)⟩⟩, .regular ⟨.polynomial 23,[10, 34, 205],⟨areaIndex (0,5,7),true,(187753/500000)⟩⟩,
   .regular ⟨.polynomial 27,[14, 225, 218],⟨areaIndex (1,2,3),true,(84377/250000)⟩⟩, .regular ⟨.polynomial 29,[6, 215, 209],⟨areaIndex (2,4,5),true,(70019/200000)⟩⟩,
   .regular ⟨.polynomial 33,[1],⟨areaIndex (1,2,5),true,(84377/250000)⟩⟩, .regular ⟨.polynomial 34,[4],⟨areaIndex (0,2,5),true,(3817/12500)⟩⟩,
   .regular ⟨.polynomial 36,[22],⟨areaIndex (2,4,5),false,(682177/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[198, 213, 16, 240, 39, 13, 24],⟨areaIndex (1,7,8),true,(83709/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[199, 214, 17, 241, 21, 222, 23],⟨areaIndex (2,7,8),true,(131447/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[200, 215, 18, 242, 10, 32, 31],⟨areaIndex (3,7,8),true,(62463/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,1,9, false⟩,[199, 15, 239, 8, 250, 230],⟨areaIndex (1,7,9),true,(93947/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,2,5, false⟩,[200, 16, 240, 9, 5, 191],⟨areaIndex (2,5,7),false,(597659/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,5,7),false,(597659/1000000)⟩, ⟨areaIndex (1,7,9),true,(93947/1000000)⟩, ⟨areaIndex (3,7,8),true,(62463/500000)⟩,
   ⟨areaIndex (2,7,8),true,(131447/1000000)⟩, ⟨areaIndex (1,7,8),true,(83709/500000)⟩, ⟨areaIndex (2,4,5),false,(682177/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(3817/12500)⟩, ⟨areaIndex (1,2,5),true,(84377/250000)⟩, ⟨areaIndex (2,4,5),true,(70019/200000)⟩,
   ⟨areaIndex (1,2,3),true,(84377/250000)⟩, ⟨areaIndex (0,5,7),true,(187753/500000)⟩, ⟨areaIndex (0,4,5),true,(3817/12500)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,5), 7,2,9, false⟩,[201, 17, 241, 10, 249, 223],⟨areaIndex (2,7,9),true,(53579/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[199, 220, 2, 236, 138, 17, 32],⟨areaIndex (0,7,8),true,(516/3125)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[158, 36, 29, 230, 260, 259, 257],⟨areaIndex (0,1,7),true,(24657/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[159, 37, 30, 231, 12, 10],⟨areaIndex (1,2,7),true,(30489/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[4, 220, 7, 228, 32, 226, 39],⟨areaIndex (3,4,8),true,(5361/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[5, 221, 8, 229, 38, 39],⟨areaIndex (3,5,8),true,(72899/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[6, 222, 9, 230, 229, 23],⟨areaIndex (5,8,9),true,(128521/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,0,5, true⟩,[199, 0, 33, 231, 13, 249],⟨areaIndex (0,5,8),true,(119573/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,1,5, true⟩,[200, 1, 34, 232, 15, 240],⟨areaIndex (1,5,8),true,(124333/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,2,3, true⟩,[201, 2, 35, 233, 165, 236],⟨areaIndex (2,3,8),false,(665557/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,2,9, true⟩,[202, 3, 36, 234, 202],⟨areaIndex (2,8,9),false,(646461/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[0, 224, 10, 14, 39, 6, 231],⟨areaIndex (3,4,7),true,(132143/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(132143/1000000)⟩, ⟨areaIndex (2,8,9),false,(646461/1000000)⟩, ⟨areaIndex (2,3,8),false,(665557/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(124333/1000000)⟩, ⟨areaIndex (0,5,8),true,(119573/1000000)⟩, ⟨areaIndex (5,8,9),true,(128521/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(72899/500000)⟩, ⟨areaIndex (3,4,8),true,(5361/40000)⟩, ⟨areaIndex (1,2,7),true,(30489/200000)⟩,
   ⟨areaIndex (0,1,7),true,(24657/200000)⟩, ⟨areaIndex (0,7,8),true,(516/3125)⟩, ⟨areaIndex (2,7,9),true,(53579/500000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,8), 7,3,5, false⟩,[1, 225, 11, 15, 45, 6, 31],⟨areaIndex (3,5,7),true,(53579/250000)⟩⟩, .regular ⟨.polynomial 37,[15, 229],⟨areaIndex (2,3,5),true,(90597/125000)⟩⟩,
   .regular ⟨.polynomial 61,[30, 6, 8],⟨areaIndex (0,3,5),true,(7029/15625)⟩⟩, .regular ⟨.polynomial 39,[13, 256, 228],⟨areaIndex (0,8,9),true,(4389/12500)⟩⟩,
   .regular ⟨.polynomial 40,[12, 251, 244],⟨areaIndex (1,2,3),true,(67689/200000)⟩⟩, .regular ⟨.polynomial 50,[8, 21, 233],⟨areaIndex (1,5,7),true,(384751/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[246, 244, 6],⟨areaIndex (2,3,4),true,(318143/1000000)⟩⟩, .regular ⟨.polynomial 42,[243, 22, 235],⟨areaIndex (2,5,7),true,(317447/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[23, 19, 233],⟨areaIndex (2,8,9),true,(66321/200000)⟩⟩, .regular ⟨.polynomial 43,[35, 1, 27, 249, 177],⟨areaIndex (0,2,7),true,(20569/125000)⟩⟩,
   .regular ⟨.polynomial 44,[5, 2, 29, 250, 178],⟨areaIndex (1,2,7),true,(153061/1000000)⟩⟩, .regular ⟨.polynomial 62,[37, 245, 8, 4, 179],⟨areaIndex (0,3,4),true,(49207/250000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(49207/250000)⟩, ⟨areaIndex (1,2,7),true,(153061/1000000)⟩, ⟨areaIndex (0,2,7),true,(20569/125000)⟩,
   ⟨areaIndex (2,8,9),true,(66321/200000)⟩, ⟨areaIndex (2,5,7),true,(317447/1000000)⟩, ⟨areaIndex (2,3,4),true,(318143/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(384751/1000000)⟩, ⟨areaIndex (1,2,3),true,(67689/200000)⟩, ⟨areaIndex (0,8,9),true,(4389/12500)⟩,
   ⟨areaIndex (0,3,5),true,(7029/15625)⟩, ⟨areaIndex (2,3,5),true,(90597/125000)⟩, ⟨areaIndex (3,5,7),true,(53579/250000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 57,[279, 247, 266, 31, 221],⟨areaIndex (0,2,5),true,(307809/1000000)⟩⟩, .regular ⟨.polynomial 58,[0, 18, 267, 249, 217],⟨areaIndex (0,5,8),true,(23987/200000)⟩⟩,
   .regular ⟨.polynomial 53,[34, 45, 249, 248, 182],⟨areaIndex (4,5,9),true,(5963/50000)⟩⟩, .regular ⟨.polynomial 9,[39, 0, 269, 247, 229],⟨areaIndex (3,5,9),true,(124873/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[9, 270, 250, 277, 36, 40, 184],⟨areaIndex (0,4,9),true,(378823/1000000)⟩⟩, .regular ⟨.polynomial 46,[10, 11, 251, 6, 37, 264, 185],⟨areaIndex (1,4,7),true,(46637/250000)⟩⟩,
   .regular ⟨.polynomial 47,[246, 257, 243, 16, 23, 258, 20],⟨areaIndex (5,7,9),true,(33057/250000)⟩⟩, .regular ⟨.polynomial 54,[7, 255, 26, 6, 276, 17, 36],⟨areaIndex (0,3,8),true,(93057/500000)⟩⟩,
   .regular ⟨.polynomial 59,[46, 250, 18, 277, 7, 27, 237],⟨areaIndex (2,4,8),true,(33069/200000)⟩⟩, .regular ⟨.polynomial 56,[291, 5, 16, 275, 290, 256, 230],⟨areaIndex (0,2,3),true,(382463/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[291, 3, 269, 276, 31, 6, 231],⟨areaIndex (0,3,7),true,(2671/25000)⟩⟩, .regular ⟨.polynomial 22,[0, 276, 254],⟨areaIndex (0,3,9),true,(7321/25000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(7321/25000)⟩, ⟨areaIndex (0,3,7),true,(2671/25000)⟩, ⟨areaIndex (0,2,3),true,(382463/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(33069/200000)⟩, ⟨areaIndex (0,3,8),true,(93057/500000)⟩, ⟨areaIndex (5,7,9),true,(33057/250000)⟩,
   ⟨areaIndex (1,4,7),true,(46637/250000)⟩, ⟨areaIndex (0,4,9),true,(378823/1000000)⟩, ⟨areaIndex (3,5,9),true,(124873/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(5963/50000)⟩, ⟨areaIndex (0,5,8),true,(23987/200000)⟩, ⟨areaIndex (0,2,5),true,(307809/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 23,[10, 34, 252],⟨areaIndex (0,5,7),true,(75611/200000)⟩⟩, .regular ⟨.polynomial 27,[14, 272, 265],⟨areaIndex (1,2,3),true,(339061/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[5, 262, 256],⟨areaIndex (2,4,5),true,(70269/200000)⟩⟩, .regular ⟨.polynomial 33,[1],⟨areaIndex (1,2,5),true,(339061/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[21],⟨areaIndex (2,4,5),false,(681857/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[244, 259, 15, 286, 38, 11, 23],⟨areaIndex (1,7,8),true,(168287/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[245, 260, 16, 287, 20, 268, 22],⟨areaIndex (2,7,8),true,(131829/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[246, 261, 17, 288, 8, 31, 30],⟨areaIndex (3,7,8),true,(125219/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,1,9, false⟩,[245, 13, 285, 7, 296, 276],⟨areaIndex (1,7,9),true,(93991/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,2,5, false⟩,[246, 14, 286, 8, 20, 237],⟨areaIndex (2,5,7),false,(298447/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,2,9, false⟩,[247, 15, 287, 9, 295, 269],⟨areaIndex (2,7,9),true,(3351/31250)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,4, true⟩,[245, 266, 2, 282, 303, 23, 18],⟨areaIndex (0,4,7),true,(193083/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(193083/1000000)⟩, ⟨areaIndex (2,7,9),true,(3351/31250)⟩, ⟨areaIndex (2,5,7),false,(298447/500000)⟩,
   ⟨areaIndex (1,7,9),true,(93991/1000000)⟩, ⟨areaIndex (3,7,8),true,(125219/1000000)⟩, ⟨areaIndex (2,7,8),true,(131829/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(168287/1000000)⟩, ⟨areaIndex (2,4,5),false,(681857/1000000)⟩, ⟨areaIndex (1,2,5),true,(339061/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(70269/200000)⟩, ⟨areaIndex (1,2,3),true,(339061/1000000)⟩, ⟨areaIndex (0,5,7),true,(75611/200000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[246, 267, 3, 283, 185, 16, 32],⟨areaIndex (0,7,8),true,(165819/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[205, 36, 29, 277, 307, 306, 304],⟨areaIndex (0,1,7),true,(123359/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[206, 37, 30, 278, 12, 10],⟨areaIndex (1,2,7),true,(38359/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[5, 267, 8, 275, 32, 273, 39],⟨areaIndex (3,4,8),true,(134177/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[6, 268, 9, 276, 38, 39],⟨areaIndex (3,5,8),true,(36579/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[7, 269, 10, 277, 276, 22],⟨areaIndex (5,8,9),true,(128731/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,0,5, true⟩,[246, 0, 33, 278, 29, 296],⟨areaIndex (0,5,8),true,(12001/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,1,5, true⟩,[247, 1, 34, 279, 15, 287],⟨areaIndex (1,5,8),true,(24929/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,2,3, true⟩,[248, 2, 35, 280, 212, 283],⟨areaIndex (2,3,8),false,(665337/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,2,9, true⟩,[249, 3, 36, 281, 249],⟨areaIndex (2,8,9),false,(646251/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[0, 271, 11, 15, 39, 6, 278],⟨areaIndex (3,4,7),true,(16529/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,5, false⟩,[1, 272, 12, 16, 45, 6, 31],⟨areaIndex (3,5,7),true,(214761/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(214761/1000000)⟩, ⟨areaIndex (3,4,7),true,(16529/125000)⟩, ⟨areaIndex (2,8,9),false,(646251/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(665337/1000000)⟩, ⟨areaIndex (1,5,8),true,(24929/200000)⟩, ⟨areaIndex (0,5,8),true,(12001/100000)⟩,
   ⟨areaIndex (5,8,9),true,(128731/1000000)⟩, ⟨areaIndex (3,5,8),true,(36579/250000)⟩, ⟨areaIndex (3,4,8),true,(134177/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(38359/250000)⟩, ⟨areaIndex (0,1,7),true,(123359/1000000)⟩, ⟨areaIndex (0,7,8),true,(165819/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 37,[16, 276],⟨areaIndex (2,3,5),true,(725069/1000000)⟩⟩, .regular ⟨.polynomial 61,[29, 6, 8],⟨areaIndex (0,3,5),true,(11311/25000)⟩⟩,
   .regular ⟨.polynomial 39,[13, 303, 275],⟨areaIndex (0,8,9),true,(351819/1000000)⟩⟩, .regular ⟨.polynomial 40,[12, 298, 291],⟨areaIndex (1,2,3),true,(84859/250000)⟩⟩,
   .regular ⟨.polynomial 50,[8, 22, 280],⟨areaIndex (1,5,7),true,(96483/250000)⟩⟩, .regular ⟨.polynomial 41,[293, 291, 6],⟨areaIndex (2,3,4),true,(39779/125000)⟩⟩,
   .regular ⟨.polynomial 42,[290, 23, 282],⟨areaIndex (2,5,7),true,(317829/1000000)⟩⟩, .regular ⟨.polynomial 51,[24, 20, 280],⟨areaIndex (2,8,9),true,(332061/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[34, 1, 43, 296, 224],⟨areaIndex (0,2,7),true,(165583/1000000)⟩⟩, .regular ⟨.polynomial 44,[5, 2, 29, 297, 225],⟨areaIndex (1,2,7),true,(15371/100000)⟩⟩,
   .regular ⟨.polynomial 62,[36, 292, 8, 4, 226],⟨areaIndex (0,3,4),true,(4949/25000)⟩⟩, .regular ⟨.polynomial 57,[326, 294, 313, 31, 268],⟨areaIndex (0,2,5),true,(308919/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(308919/1000000)⟩, ⟨areaIndex (0,3,4),true,(4949/25000)⟩, ⟨areaIndex (1,2,7),true,(15371/100000)⟩,
   ⟨areaIndex (0,2,7),true,(165583/1000000)⟩, ⟨areaIndex (2,8,9),true,(332061/1000000)⟩, ⟨areaIndex (2,5,7),true,(317829/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(39779/125000)⟩, ⟨areaIndex (1,5,7),true,(96483/250000)⟩, ⟨areaIndex (1,2,3),true,(84859/250000)⟩,
   ⟨areaIndex (0,8,9),true,(351819/1000000)⟩, ⟨areaIndex (0,3,5),true,(11311/25000)⟩, ⟨areaIndex (2,3,5),true,(725069/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 58,[0, 18, 314, 296, 264],⟨areaIndex (0,5,8),true,(60087/500000)⟩⟩, .regular ⟨.polynomial 53,[34, 45, 296, 295, 229],⟨areaIndex (4,5,9),true,(119531/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[38, 0, 316, 294, 276],⟨areaIndex (3,5,9),true,(124989/1000000)⟩⟩, .regular ⟨.polynomial 46,[9, 10, 297, 5, 36, 310, 231],⟨areaIndex (1,4,7),true,(37439/200000)⟩⟩,
   .regular ⟨.polynomial 47,[292, 303, 289, 15, 22, 304, 19],⟨areaIndex (5,7,9),true,(66171/500000)⟩⟩, .regular ⟨.polynomial 54,[6, 301, 25, 5, 322, 16, 36],⟨areaIndex (0,3,8),true,(186683/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[44, 296, 17, 323, 6, 26, 283],⟨areaIndex (2,4,8),true,(165789/1000000)⟩⟩, .regular ⟨.polynomial 56,[337, 4, 15, 321, 336, 302, 276],⟨areaIndex (0,2,3),true,(191591/500000)⟩⟩,
   .regular ⟨.polynomial 48,[337, 3, 315, 322, 30, 5, 277],⟨areaIndex (0,3,7),true,(21377/200000)⟩⟩, .regular ⟨.polynomial 64,[15, 4, 303, 34, 42, 300, 237],⟨areaIndex (4,7,9),true,(46727/500000)⟩⟩,
   .regular ⟨.polynomial 22,[1, 323, 301],⟨areaIndex (0,3,9),true,(58577/200000)⟩⟩, .regular ⟨.polynomial 65,[35, 324, 1],⟨areaIndex (0,4,9),true,(379537/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(379537/1000000)⟩, ⟨areaIndex (0,3,9),true,(58577/200000)⟩, ⟨areaIndex (4,7,9),true,(46727/500000)⟩,
   ⟨areaIndex (0,3,7),true,(21377/200000)⟩, ⟨areaIndex (0,2,3),true,(191591/500000)⟩, ⟨areaIndex (2,4,8),true,(165789/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(186683/1000000)⟩, ⟨areaIndex (5,7,9),true,(66171/500000)⟩, ⟨areaIndex (1,4,7),true,(37439/200000)⟩,
   ⟨areaIndex (3,5,9),true,(124989/1000000)⟩, ⟨areaIndex (4,5,9),true,(119531/1000000)⟩, ⟨areaIndex (0,5,8),true,(60087/500000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 23,[11, 35, 300],⟨areaIndex (0,5,7),true,(378993/1000000)⟩⟩, .regular ⟨.polynomial 27,[15, 320, 313],⟨areaIndex (1,2,3),true,(33971/100000)⟩⟩,
   .regular ⟨.polynomial 29,[7, 310, 304],⟨areaIndex (2,4,5),true,(351789/1000000)⟩⟩, .regular ⟨.polynomial 33,[1],⟨areaIndex (1,2,5),true,(33971/100000)⟩⟩,
   .regular ⟨.polynomial 36,[22],⟨areaIndex (2,4,5),false,(85221/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[292, 307, 16, 334, 39, 13, 24],⟨areaIndex (1,7,8),true,(10539/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[293, 308, 17, 335, 21, 316, 23],⟨areaIndex (2,7,8),true,(26403/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[294, 309, 18, 336, 10, 32, 31],⟨areaIndex (3,7,8),true,(31333/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,1,9, false⟩,[293, 15, 333, 7, 344, 324],⟨areaIndex (1,7,9),true,(11751/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,2,5, false⟩,[294, 16, 334, 8, 21, 285],⟨areaIndex (2,5,7),false,(149143/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,2,9, false⟩,[295, 17, 335, 9, 343, 317],⟨areaIndex (2,7,9),true,(5363/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,4, true⟩,[293, 314, 2, 330, 351, 24, 11],⟨areaIndex (0,4,7),true,(1209/6250)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(1209/6250)⟩, ⟨areaIndex (2,7,9),true,(5363/50000)⟩, ⟨areaIndex (2,5,7),false,(149143/250000)⟩,
   ⟨areaIndex (1,7,9),true,(11751/125000)⟩, ⟨areaIndex (3,7,8),true,(31333/250000)⟩, ⟨areaIndex (2,7,8),true,(26403/200000)⟩,
   ⟨areaIndex (1,7,8),true,(10539/62500)⟩, ⟨areaIndex (2,4,5),false,(85221/125000)⟩, ⟨areaIndex (1,2,5),true,(33971/100000)⟩,
   ⟨areaIndex (2,4,5),true,(351789/1000000)⟩, ⟨areaIndex (1,2,3),true,(33971/100000)⟩, ⟨areaIndex (0,5,7),true,(378993/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[294, 315, 3, 331, 233, 18, 33],⟨areaIndex (0,7,8),true,(83033/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[253, 37, 30, 325, 355, 354, 352],⟨areaIndex (0,1,7),true,(24679/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[254, 38, 31, 326, 12, 10],⟨areaIndex (1,2,7),true,(9617/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[5, 315, 8, 323, 33, 321, 40],⟨areaIndex (3,4,8),true,(134227/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[6, 316, 9, 324, 39, 40],⟨areaIndex (3,5,8),true,(14651/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[7, 317, 10, 325, 324, 24],⟨areaIndex (5,8,9),true,(64409/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,0,5, true⟩,[294, 0, 34, 326, 30, 344],⟨areaIndex (0,5,8),true,(24041/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,1,5, true⟩,[295, 1, 35, 327, 15, 335],⟨areaIndex (1,5,8),true,(4991/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,2,3, true⟩,[296, 2, 36, 328, 260, 331],⟨areaIndex (2,3,8),false,(665247/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,2,9, true⟩,[297, 3, 37, 329, 297],⟨areaIndex (2,8,9),false,(161541/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[0, 319, 11, 15, 40, 6, 326],⟨areaIndex (3,4,7),true,(6613/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,5, false⟩,[1, 320, 12, 16, 46, 6, 32],⟨areaIndex (3,5,7),true,(13433/62500)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(13433/62500)⟩, ⟨areaIndex (3,4,7),true,(6613/50000)⟩, ⟨areaIndex (2,8,9),false,(161541/250000)⟩,
   ⟨areaIndex (2,3,8),false,(665247/1000000)⟩, ⟨areaIndex (1,5,8),true,(4991/40000)⟩, ⟨areaIndex (0,5,8),true,(24041/200000)⟩,
   ⟨areaIndex (5,8,9),true,(64409/500000)⟩, ⟨areaIndex (3,5,8),true,(14651/100000)⟩, ⟨areaIndex (3,4,8),true,(134227/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(9617/62500)⟩, ⟨areaIndex (0,1,7),true,(24679/200000)⟩, ⟨areaIndex (0,7,8),true,(83033/500000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 37,[16, 324],⟨areaIndex (2,3,5),true,(362591/500000)⟩⟩, .regular ⟨.polynomial 61,[31, 6, 8],⟨areaIndex (0,3,5),true,(226699/500000)⟩⟩,
   .regular ⟨.polynomial 39,[13, 351, 323],⟨areaIndex (0,8,9),true,(176033/500000)⟩⟩, .regular ⟨.polynomial 40,[12, 346, 339],⟨areaIndex (1,2,3),true,(10621/31250)⟩⟩,
   .regular ⟨.polynomial 50,[8, 22, 328],⟨areaIndex (1,5,7),true,(386399/1000000)⟩⟩, .regular ⟨.polynomial 41,[341, 339, 6],⟨areaIndex (2,3,4),true,(15913/50000)⟩⟩,
   .regular ⟨.polynomial 42,[338, 23, 330],⟨areaIndex (2,5,7),true,(63603/200000)⟩⟩, .regular ⟨.polynomial 51,[24, 20, 328],⟨areaIndex (2,8,9),true,(13291/40000)⟩⟩,
   .regular ⟨.polynomial 43,[36, 1, 44, 344, 272],⟨areaIndex (0,2,7),true,(166027/1000000)⟩⟩, .regular ⟨.polynomial 44,[5, 2, 29, 345, 273],⟨areaIndex (1,2,7),true,(153999/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[38, 340, 8, 4, 274],⟨areaIndex (0,3,4),true,(12399/62500)⟩⟩, .regular ⟨.polynomial 57,[374, 342, 361, 31, 316],⟨areaIndex (0,2,5),true,(309383/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(309383/1000000)⟩, ⟨areaIndex (0,3,4),true,(12399/62500)⟩, ⟨areaIndex (1,2,7),true,(153999/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(166027/1000000)⟩, ⟨areaIndex (2,8,9),true,(13291/40000)⟩, ⟨areaIndex (2,5,7),true,(63603/200000)⟩,
   ⟨areaIndex (2,3,4),true,(15913/50000)⟩, ⟨areaIndex (1,5,7),true,(386399/1000000)⟩, ⟨areaIndex (1,2,3),true,(10621/31250)⟩,
   ⟨areaIndex (0,8,9),true,(176033/500000)⟩, ⟨areaIndex (0,3,5),true,(226699/500000)⟩, ⟨areaIndex (2,3,5),true,(362591/500000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 58,[0, 18, 362, 344, 312],⟨areaIndex (0,5,8),true,(60137/500000)⟩⟩, .regular ⟨.polynomial 53,[34, 46, 344, 343, 277],⟨areaIndex (4,5,9),true,(59819/500000)⟩⟩,
   .regular ⟨.polynomial 9,[39, 0, 364, 342, 324],⟨areaIndex (3,5,9),true,(25007/200000)⟩⟩, .regular ⟨.polynomial 46,[9, 10, 345, 5, 36, 358, 279],⟨areaIndex (1,4,7),true,(93723/500000)⟩⟩,
   .regular ⟨.polynomial 47,[340, 351, 337, 15, 22, 352, 19],⟨areaIndex (5,7,9),true,(33097/250000)⟩⟩, .regular ⟨.polynomial 54,[6, 349, 25, 5, 370, 16, 36],⟨areaIndex (0,3,8),true,(37379/200000)⟩⟩,
   .regular ⟨.polynomial 59,[46, 344, 17, 371, 6, 26, 331],⟨areaIndex (2,4,8),true,(165967/1000000)⟩⟩, .regular ⟨.polynomial 56,[385, 4, 15, 369, 384, 350, 324],⟨areaIndex (0,2,3),true,(191749/500000)⟩⟩,
   .regular ⟨.polynomial 48,[385, 3, 363, 370, 30, 5, 325],⟨areaIndex (0,3,7),true,(13363/125000)⟩⟩, .regular ⟨.polynomial 64,[15, 4, 351, 34, 42, 348, 285],⟨areaIndex (4,7,9),true,(93523/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[1, 371, 349],⟨areaIndex (0,3,9),true,(36613/125000)⟩⟩, .regular ⟨.polynomial 65,[35, 372, 1],⟨areaIndex (0,4,9),true,(379963/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(379963/1000000)⟩, ⟨areaIndex (0,3,9),true,(36613/125000)⟩, ⟨areaIndex (4,7,9),true,(93523/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(13363/125000)⟩, ⟨areaIndex (0,2,3),true,(191749/500000)⟩, ⟨areaIndex (2,4,8),true,(165967/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(37379/200000)⟩, ⟨areaIndex (5,7,9),true,(33097/250000)⟩, ⟨areaIndex (1,4,7),true,(93723/500000)⟩,
   ⟨areaIndex (3,5,9),true,(25007/200000)⟩, ⟨areaIndex (4,5,9),true,(59819/500000)⟩, ⟨areaIndex (0,5,8),true,(60137/500000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 23,[11, 35, 348],⟨areaIndex (0,5,7),true,(18967/50000)⟩⟩, .regular ⟨.polynomial 27,[15, 368, 361],⟨areaIndex (1,2,3),true,(339999/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[7, 358, 352],⟨areaIndex (2,4,5),true,(351967/1000000)⟩⟩, .regular ⟨.polynomial 33,[1],⟨areaIndex (1,2,5),true,(339999/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[22],⟨areaIndex (2,4,5),false,(34087/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[340, 355, 16, 382, 39, 13, 24],⟨areaIndex (1,7,8),true,(84381/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[341, 356, 17, 383, 21, 364, 23],⟨areaIndex (2,7,8),true,(132097/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[342, 357, 18, 384, 10, 32, 31],⟨areaIndex (3,7,8),true,(1959/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,1,9, false⟩,[341, 15, 381, 7, 392, 372],⟨areaIndex (1,7,9),true,(18803/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,2,5, false⟩,[342, 16, 382, 8, 21, 333],⟨areaIndex (2,5,7),false,(596439/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,2,9, false⟩,[343, 17, 383, 9, 391, 365],⟨areaIndex (2,7,9),true,(13409/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,4, true⟩,[341, 362, 2, 378, 399, 24, 11],⟨areaIndex (0,4,7),true,(48401/250000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(48401/250000)⟩, ⟨areaIndex (2,7,9),true,(13409/125000)⟩, ⟨areaIndex (2,5,7),false,(596439/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(18803/200000)⟩, ⟨areaIndex (3,7,8),true,(1959/15625)⟩, ⟨areaIndex (2,7,8),true,(132097/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(84381/500000)⟩, ⟨areaIndex (2,4,5),false,(34087/50000)⟩, ⟨areaIndex (1,2,5),true,(339999/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(351967/1000000)⟩, ⟨areaIndex (1,2,3),true,(339999/1000000)⟩, ⟨areaIndex (0,5,7),true,(18967/50000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[342, 363, 3, 379, 281, 18, 33],⟨areaIndex (0,7,8),true,(33231/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[301, 37, 30, 373, 403, 402, 400],⟨areaIndex (0,1,7),true,(123413/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[302, 38, 31, 374, 12, 10],⟨areaIndex (1,2,7),true,(154073/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[5, 363, 8, 371, 33, 369, 40],⟨areaIndex (3,4,8),true,(26849/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[6, 364, 9, 372, 39, 40],⟨areaIndex (3,5,8),true,(146587/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[7, 365, 10, 373, 372, 24],⟨areaIndex (5,8,9),true,(64427/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,0,5, true⟩,[342, 0, 34, 374, 30, 392],⟨areaIndex (0,5,8),true,(120287/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,1,5, true⟩,[343, 1, 35, 375, 15, 383],⟨areaIndex (1,5,8),true,(3901/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,2,3, true⟩,[344, 2, 36, 376, 308, 379],⟨areaIndex (2,3,8),false,(665209/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,2,9, true⟩,[345, 3, 37, 377, 345],⟨areaIndex (2,8,9),false,(40383/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[0, 367, 11, 15, 40, 6, 374],⟨areaIndex (3,4,7),true,(13227/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,5, false⟩,[1, 368, 12, 16, 46, 6, 32],⟨areaIndex (3,5,7),true,(107497/500000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(107497/500000)⟩, ⟨areaIndex (3,4,7),true,(13227/100000)⟩, ⟨areaIndex (2,8,9),false,(40383/62500)⟩,
   ⟨areaIndex (2,3,8),false,(665209/1000000)⟩, ⟨areaIndex (1,5,8),true,(3901/31250)⟩, ⟨areaIndex (0,5,8),true,(120287/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(64427/500000)⟩, ⟨areaIndex (3,5,8),true,(146587/1000000)⟩, ⟨areaIndex (3,4,8),true,(26849/200000)⟩,
   ⟨areaIndex (1,2,7),true,(154073/1000000)⟩, ⟨areaIndex (0,1,7),true,(123413/1000000)⟩, ⟨areaIndex (0,7,8),true,(33231/200000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 37,[16, 372],⟨areaIndex (2,3,5),true,(362613/500000)⟩⟩, .regular ⟨.polynomial 61,[31, 6, 8],⟨areaIndex (0,3,5),true,(453769/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[13, 399, 371],⟨areaIndex (0,8,9),true,(70431/200000)⟩⟩, .regular ⟨.polynomial 40,[12, 394, 387],⟨areaIndex (1,2,3),true,(340073/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[8, 22, 376],⟨areaIndex (1,5,7),true,(193297/500000)⟩⟩, .regular ⟨.polynomial 41,[389, 387, 6],⟨areaIndex (2,3,4),true,(31827/100000)⟩⟩,
   .regular ⟨.polynomial 42,[386, 23, 378],⟨areaIndex (2,5,7),true,(318097/1000000)⟩⟩, .regular ⟨.polynomial 51,[24, 20, 376],⟨areaIndex (2,8,9),true,(332369/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[36, 1, 44, 392, 320],⟨areaIndex (0,2,7),true,(8311/50000)⟩⟩, .regular ⟨.polynomial 44,[5, 2, 29, 393, 321],⟨areaIndex (1,2,7),true,(15413/100000)⟩⟩,
   .regular ⟨.polynomial 62,[38, 388, 8, 4, 322],⟨areaIndex (0,3,4),true,(198551/1000000)⟩⟩, .regular ⟨.polynomial 57,[422, 390, 409, 31, 364],⟨areaIndex (0,2,5),true,(30959/100000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(30959/100000)⟩, ⟨areaIndex (0,3,4),true,(198551/1000000)⟩, ⟨areaIndex (1,2,7),true,(15413/100000)⟩,
   ⟨areaIndex (0,2,7),true,(8311/50000)⟩, ⟨areaIndex (2,8,9),true,(332369/1000000)⟩, ⟨areaIndex (2,5,7),true,(318097/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(31827/100000)⟩, ⟨areaIndex (1,5,7),true,(193297/500000)⟩, ⟨areaIndex (1,2,3),true,(340073/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(70431/200000)⟩, ⟨areaIndex (0,3,5),true,(453769/1000000)⟩, ⟨areaIndex (2,3,5),true,(362613/500000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 58,[0, 18, 410, 392, 360],⟨areaIndex (0,5,8),true,(60159/500000)⟩⟩, .regular ⟨.polynomial 53,[34, 46, 392, 391, 325],⟨areaIndex (4,5,9),true,(374/3125)⟩⟩,
   .regular ⟨.polynomial 9,[39, 0, 412, 390, 372],⟨areaIndex (3,5,9),true,(125053/1000000)⟩⟩, .regular ⟨.polynomial 46,[9, 10, 393, 5, 36, 406, 327],⟨areaIndex (1,4,7),true,(3751/20000)⟩⟩,
   .regular ⟨.polynomial 47,[388, 399, 385, 15, 22, 400, 19],⟨areaIndex (5,7,9),true,(132407/1000000)⟩⟩, .regular ⟨.polynomial 54,[6, 397, 25, 5, 418, 16, 36],⟨areaIndex (0,3,8),true,(9349/50000)⟩⟩,
   .regular ⟨.polynomial 59,[46, 392, 17, 419, 6, 26, 379],⟨areaIndex (2,4,8),true,(41511/250000)⟩⟩, .regular ⟨.polynomial 56,[433, 4, 15, 417, 432, 398, 372],⟨areaIndex (0,2,3),true,(95911/250000)⟩⟩,
   .regular ⟨.polynomial 48,[433, 3, 411, 418, 30, 5, 373],⟨areaIndex (0,3,7),true,(3341/31250)⟩⟩, .regular ⟨.polynomial 64,[15, 4, 399, 34, 42, 396, 333],⟨areaIndex (4,7,9),true,(1871/20000)⟩⟩,
   .regular ⟨.polynomial 22,[1, 419, 397],⟨areaIndex (0,3,9),true,(18307/62500)⟩⟩, .regular ⟨.polynomial 65,[35, 420, 1],⟨areaIndex (0,4,9),true,(190077/500000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(190077/500000)⟩, ⟨areaIndex (0,3,9),true,(18307/62500)⟩, ⟨areaIndex (4,7,9),true,(1871/20000)⟩,
   ⟨areaIndex (0,3,7),true,(3341/31250)⟩, ⟨areaIndex (0,2,3),true,(95911/250000)⟩, ⟨areaIndex (2,4,8),true,(41511/250000)⟩,
   ⟨areaIndex (0,3,8),true,(9349/50000)⟩, ⟨areaIndex (5,7,9),true,(132407/1000000)⟩, ⟨areaIndex (1,4,7),true,(3751/20000)⟩,
   ⟨areaIndex (3,5,9),true,(125053/1000000)⟩, ⟨areaIndex (4,5,9),true,(374/3125)⟩, ⟨areaIndex (0,5,8),true,(60159/500000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 23,[11, 35, 396],⟨areaIndex (0,5,7),true,(379473/1000000)⟩⟩, .regular ⟨.polynomial 27,[15, 416, 409],⟨areaIndex (1,2,3),true,(34013/100000)⟩⟩,
   .regular ⟨.polynomial 29,[7, 406, 400],⟨areaIndex (2,4,5),true,(88011/250000)⟩⟩, .regular ⟨.polynomial 33,[1],⟨areaIndex (1,2,5),true,(34013/100000)⟩⟩,
   .regular ⟨.polynomial 36,[22],⟨areaIndex (2,4,5),false,(68173/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[388, 403, 16, 430, 39, 13, 24],⟨areaIndex (1,7,8),true,(84411/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[389, 404, 17, 431, 21, 412, 23],⟨areaIndex (2,7,8),true,(132133/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[390, 405, 18, 432, 10, 32, 31],⟨areaIndex (3,7,8),true,(62697/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,1,9, false⟩,[389, 15, 429, 7, 440, 420],⟨areaIndex (1,7,9),true,(47009/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,2,5, false⟩,[390, 16, 430, 8, 21, 381],⟨areaIndex (2,5,7),false,(298191/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,2,9, false⟩,[391, 17, 431, 9, 439, 413],⟨areaIndex (2,7,9),true,(107277/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,4, true⟩,[389, 410, 2, 426, 447, 24, 11],⟨areaIndex (0,4,7),true,(96837/500000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(96837/500000)⟩, ⟨areaIndex (2,7,9),true,(107277/1000000)⟩, ⟨areaIndex (2,5,7),false,(298191/500000)⟩,
   ⟨areaIndex (1,7,9),true,(47009/500000)⟩, ⟨areaIndex (3,7,8),true,(62697/500000)⟩, ⟨areaIndex (2,7,8),true,(132133/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(84411/500000)⟩, ⟨areaIndex (2,4,5),false,(68173/100000)⟩, ⟨areaIndex (1,2,5),true,(34013/100000)⟩,
   ⟨areaIndex (2,4,5),true,(88011/250000)⟩, ⟨areaIndex (1,2,3),true,(34013/100000)⟩, ⟨areaIndex (0,5,7),true,(379473/1000000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[390, 411, 3, 427, 329, 18, 33],⟨areaIndex (0,7,8),true,(166189/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[349, 37, 30, 421, 451, 450, 448],⟨areaIndex (0,1,7),true,(123421/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[350, 38, 31, 422, 12, 10],⟨areaIndex (1,2,7),true,(154163/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[5, 411, 8, 419, 33, 417, 40],⟨areaIndex (3,4,8),true,(33563/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[6, 412, 9, 420, 39, 40],⟨areaIndex (3,5,8),true,(73309/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[7, 413, 10, 421, 420, 24],⟨areaIndex (5,8,9),true,(12887/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,0,5, true⟩,[390, 0, 34, 422, 30, 440],⟨areaIndex (0,5,8),true,(120323/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,1,5, true⟩,[391, 1, 35, 423, 15, 431],⟨areaIndex (1,5,8),true,(62429/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,2,3, true⟩,[392, 2, 36, 424, 356, 427],⟨areaIndex (2,3,8),false,(83149/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,2,9, true⟩,[393, 3, 37, 425, 393],⟨areaIndex (2,8,9),false,(20191/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[0, 415, 11, 15, 40, 6, 422],⟨areaIndex (3,4,7),true,(66137/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,5, false⟩,[1, 416, 12, 16, 46, 6, 32],⟨areaIndex (3,5,7),true,(215021/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(215021/1000000)⟩, ⟨areaIndex (3,4,7),true,(66137/500000)⟩, ⟨areaIndex (2,8,9),false,(20191/31250)⟩,
   ⟨areaIndex (2,3,8),false,(83149/125000)⟩, ⟨areaIndex (1,5,8),true,(62429/500000)⟩, ⟨areaIndex (0,5,8),true,(120323/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(12887/100000)⟩, ⟨areaIndex (3,5,8),true,(73309/500000)⟩, ⟨areaIndex (3,4,8),true,(33563/250000)⟩,
   ⟨areaIndex (1,2,7),true,(154163/1000000)⟩, ⟨areaIndex (0,1,7),true,(123421/1000000)⟩, ⟨areaIndex (0,7,8),true,(166189/1000000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 37,[16, 420],⟨areaIndex (2,3,5),true,(181311/250000)⟩⟩, .regular ⟨.polynomial 61,[31, 6, 8],⟨areaIndex (0,3,5),true,(453921/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[13, 447, 419],⟨areaIndex (0,8,9),true,(352189/1000000)⟩⟩, .regular ⟨.polynomial 40,[12, 442, 435],⟨areaIndex (1,2,3),true,(340163/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[8, 22, 424],⟨areaIndex (1,5,7),true,(9667/25000)⟩⟩, .regular ⟨.polynomial 41,[437, 435, 6],⟨areaIndex (2,3,4),true,(159137/500000)⟩⟩,
   .regular ⟨.polynomial 42,[434, 23, 426],⟨areaIndex (2,5,7),true,(318133/1000000)⟩⟩, .regular ⟨.polynomial 51,[24, 20, 424],⟨areaIndex (2,8,9),true,(33241/100000)⟩⟩,
   .regular ⟨.polynomial 43,[36, 1, 44, 440, 368],⟨areaIndex (0,2,7),true,(41577/250000)⟩⟩, .regular ⟨.polynomial 44,[5, 2, 29, 441, 369],⟨areaIndex (1,2,7),true,(38547/250000)⟩⟩,
   .regular ⟨.polynomial 62,[38, 436, 8, 4, 370],⟨areaIndex (0,3,4),true,(198621/1000000)⟩⟩, .regular ⟨.polynomial 57,[470, 438, 457, 31, 412],⟨areaIndex (0,2,5),true,(77421/250000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(77421/250000)⟩, ⟨areaIndex (0,3,4),true,(198621/1000000)⟩, ⟨areaIndex (1,2,7),true,(38547/250000)⟩,
   ⟨areaIndex (0,2,7),true,(41577/250000)⟩, ⟨areaIndex (2,8,9),true,(33241/100000)⟩, ⟨areaIndex (2,5,7),true,(318133/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(159137/500000)⟩, ⟨areaIndex (1,5,7),true,(9667/25000)⟩, ⟨areaIndex (1,2,3),true,(340163/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(352189/1000000)⟩, ⟨areaIndex (0,3,5),true,(453921/1000000)⟩, ⟨areaIndex (2,3,5),true,(181311/250000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 58,[0, 18, 458, 440, 408],⟨areaIndex (0,5,8),true,(120337/1000000)⟩⟩, .regular ⟨.polynomial 53,[34, 46, 440, 439, 373],⟨areaIndex (4,5,9),true,(59849/500000)⟩⟩,
   .regular ⟨.polynomial 9,[39, 0, 460, 438, 420],⟨areaIndex (3,5,9),true,(125061/1000000)⟩⟩, .regular ⟨.polynomial 46,[9, 10, 441, 5, 36, 454, 375],⟨areaIndex (1,4,7),true,(46899/250000)⟩⟩,
   .regular ⟨.polynomial 47,[436, 447, 433, 15, 22, 448, 19],⟨areaIndex (5,7,9),true,(26483/200000)⟩⟩, .regular ⟨.polynomial 54,[6, 445, 25, 5, 466, 16, 36],⟨areaIndex (0,3,8),true,(187017/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[46, 440, 17, 467, 6, 26, 427],⟨areaIndex (2,4,8),true,(166079/1000000)⟩⟩, .regular ⟨.polynomial 56,[481, 4, 15, 465, 480, 446, 420],⟨areaIndex (0,2,3),true,(383709/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[481, 3, 459, 466, 30, 5, 421],⟨areaIndex (0,3,7),true,(26729/250000)⟩⟩, .regular ⟨.polynomial 64,[15, 4, 447, 34, 42, 444, 381],⟨areaIndex (4,7,9),true,(46781/500000)⟩⟩,
   .regular ⟨.polynomial 22,[1, 467, 445],⟨areaIndex (0,3,9),true,(73229/250000)⟩⟩, .regular ⟨.polynomial 65,[35, 468, 1],⟨areaIndex (0,4,9),true,(95059/250000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(95059/250000)⟩, ⟨areaIndex (0,3,9),true,(73229/250000)⟩, ⟨areaIndex (4,7,9),true,(46781/500000)⟩,
   ⟨areaIndex (0,3,7),true,(26729/250000)⟩, ⟨areaIndex (0,2,3),true,(383709/1000000)⟩, ⟨areaIndex (2,4,8),true,(166079/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(187017/1000000)⟩, ⟨areaIndex (5,7,9),true,(26483/200000)⟩, ⟨areaIndex (1,4,7),true,(46899/250000)⟩,
   ⟨areaIndex (3,5,9),true,(125061/1000000)⟩, ⟨areaIndex (4,5,9),true,(59849/500000)⟩, ⟨areaIndex (0,5,8),true,(120337/1000000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 23,[11, 35, 444],⟨areaIndex (0,5,7),true,(189763/500000)⟩⟩, .regular ⟨.polynomial 27,[15, 464, 457],⟨areaIndex (1,2,3),true,(85047/250000)⟩⟩,
   .regular ⟨.polynomial 29,[7, 454, 448],⟨areaIndex (2,4,5),true,(352079/1000000)⟩⟩, .regular ⟨.polynomial 33,[1],⟨areaIndex (1,2,5),true,(85047/250000)⟩⟩,
   .regular ⟨.polynomial 36,[22],⟨areaIndex (2,4,5),false,(340863/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[436, 451, 16, 478, 39, 13, 24],⟨areaIndex (1,7,8),true,(10553/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[437, 452, 17, 479, 21, 460, 23],⟨areaIndex (2,7,8),true,(2643/20000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[438, 453, 18, 480, 10, 32, 31],⟨areaIndex (3,7,8),true,(125401/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,1,9, false⟩,[437, 15, 477, 7, 488, 468],⟨areaIndex (1,7,9),true,(94019/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,2,5, false⟩,[438, 16, 478, 8, 21, 429],⟨areaIndex (2,5,7),false,(596357/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,2,9, false⟩,[439, 17, 479, 9, 487, 461],⟨areaIndex (2,7,9),true,(107279/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,4, true⟩,[437, 458, 2, 474, 495, 24, 11],⟨areaIndex (0,4,7),true,(193703/1000000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(193703/1000000)⟩, ⟨areaIndex (2,7,9),true,(107279/1000000)⟩, ⟨areaIndex (2,5,7),false,(596357/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(94019/1000000)⟩, ⟨areaIndex (3,7,8),true,(125401/1000000)⟩, ⟨areaIndex (2,7,8),true,(2643/20000)⟩,
   ⟨areaIndex (1,7,8),true,(10553/62500)⟩, ⟨areaIndex (2,4,5),false,(340863/500000)⟩, ⟨areaIndex (1,2,5),true,(85047/250000)⟩,
   ⟨areaIndex (2,4,5),true,(352079/1000000)⟩, ⟨areaIndex (1,2,3),true,(85047/250000)⟩, ⟨areaIndex (0,5,7),true,(189763/500000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[438, 459, 3, 475, 377, 18, 33],⟨areaIndex (0,7,8),true,(166203/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[397, 37, 30, 469, 499, 498, 496],⟨areaIndex (0,1,7),true,(3857/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[398, 38, 31, 470, 12, 10],⟨areaIndex (1,2,7),true,(154203/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,0,9, true⟩,[5, 459, 8, 467, 492, 444, 384],⟨areaIndex (0,8,9),false,(307/500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[6, 460, 9, 468, 34, 466, 41],⟨areaIndex (3,4,8),true,(26851/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[7, 461, 10, 469, 40, 41],⟨areaIndex (3,5,8),true,(146631/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[8, 462, 11, 470, 469, 25],⟨areaIndex (5,8,9),true,(32219/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,0,5, true⟩,[439, 0, 35, 471, 31, 489],⟨areaIndex (0,5,8),true,(120339/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,1,5, true⟩,[440, 1, 36, 472, 16, 480],⟨areaIndex (1,5,8),true,(124869/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,2,3, true⟩,[441, 2, 37, 473, 405, 476],⟨areaIndex (2,3,8),false,(332593/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,2,9, true⟩,[442, 3, 38, 474, 442],⟨areaIndex (2,8,9),false,(323053/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[0, 464, 12, 16, 41, 6, 471],⟨areaIndex (3,4,7),true,(5291/40000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(5291/40000)⟩, ⟨areaIndex (2,8,9),false,(323053/500000)⟩, ⟨areaIndex (2,3,8),false,(332593/500000)⟩,
   ⟨areaIndex (1,5,8),true,(124869/1000000)⟩, ⟨areaIndex (0,5,8),true,(120339/1000000)⟩, ⟨areaIndex (5,8,9),true,(32219/250000)⟩,
   ⟨areaIndex (3,5,8),true,(146631/1000000)⟩, ⟨areaIndex (3,4,8),true,(26851/200000)⟩, ⟨areaIndex (0,8,9),false,(307/500)⟩,
   ⟨areaIndex (1,2,7),true,(154203/1000000)⟩, ⟨areaIndex (0,1,7),true,(3857/31250)⟩, ⟨areaIndex (0,7,8),true,(166203/1000000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,8), 7,3,5, false⟩,[1, 465, 13, 17, 47, 6, 33],⟨areaIndex (3,5,7),true,(26879/125000)⟩⟩, .regular ⟨.polynomial 37,[17, 469],⟨areaIndex (2,3,5),true,(725251/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[32, 6, 8],⟨areaIndex (0,3,5),true,(453987/1000000)⟩⟩, .regular ⟨.polynomial 39,[14, 496, 468],⟨areaIndex (0,8,9),true,(352203/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[13, 491, 484],⟨areaIndex (1,2,3),true,(340203/1000000)⟩⟩, .regular ⟨.polynomial 66,[492, 20, 476],⟨areaIndex (1,3,9),true,(280019/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[9, 24, 474],⟨areaIndex (1,5,7),true,(386717/1000000)⟩⟩, .regular ⟨.polynomial 41,[487, 485, 7],⟨areaIndex (2,3,4),true,(12731/40000)⟩⟩,
   .regular ⟨.polynomial 42,[484, 25, 476],⟨areaIndex (2,5,7),true,(6363/20000)⟩⟩, .regular ⟨.polynomial 51,[26, 22, 474],⟨areaIndex (2,8,9),true,(332429/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[38, 1, 46, 490, 418],⟨areaIndex (0,2,7),true,(166347/1000000)⟩⟩, .regular ⟨.polynomial 44,[6, 2, 31, 491, 419],⟨areaIndex (1,2,7),true,(30843/200000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(30843/200000)⟩, ⟨areaIndex (0,2,7),true,(166347/1000000)⟩, ⟨areaIndex (2,8,9),true,(332429/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(6363/20000)⟩, ⟨areaIndex (2,3,4),true,(12731/40000)⟩, ⟨areaIndex (1,5,7),true,(386717/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(280019/1000000)⟩, ⟨areaIndex (1,2,3),true,(340203/1000000)⟩, ⟨areaIndex (0,8,9),true,(352203/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(453987/1000000)⟩, ⟨areaIndex (2,3,5),true,(725251/1000000)⟩, ⟨areaIndex (3,5,7),true,(26879/125000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 62,[40, 486, 9, 4, 420],⟨areaIndex (0,3,4),true,(49663/250000)⟩⟩, .regular ⟨.polynomial 67,[8, 487, 501, 5, 421],⟨areaIndex (1,3,4),true,(61949/250000)⟩⟩,
   .regular ⟨.polynomial 57,[521, 489, 508, 34, 463],⟨areaIndex (0,2,5),true,(12389/40000)⟩⟩, .regular ⟨.polynomial 58,[0, 20, 509, 491, 459],⟨areaIndex (0,5,8),true,(60173/500000)⟩⟩,
   .regular ⟨.polynomial 53,[37, 49, 491, 490, 424],⟨areaIndex (4,5,9),true,(59853/500000)⟩⟩, .regular ⟨.polynomial 6,[15, 485, 493, 16, 31],⟨areaIndex (3,5,8),true,(73317/500000)⟩⟩,
   .regular ⟨.polynomial 9,[43, 1, 512, 490, 472],⟨areaIndex (3,5,9),true,(25013/200000)⟩⟩, .regular ⟨.polynomial 47,[487, 498, 484, 17, 24, 499, 21],⟨areaIndex (5,7,9),true,(66209/500000)⟩⟩,
   .regular ⟨.polynomial 54,[7, 496, 27, 5, 517, 18, 39],⟨areaIndex (0,3,8),true,(23379/125000)⟩⟩, .regular ⟨.polynomial 59,[49, 491, 19, 518, 6, 28, 478],⟨areaIndex (2,4,8),true,(83047/500000)⟩⟩,
   .regular ⟨.polynomial 56,[532, 3, 17, 516, 531, 497, 471],⟨areaIndex (0,2,3),true,(191869/500000)⟩⟩, .regular ⟨.polynomial 48,[532, 3, 510, 517, 33, 4, 472],⟨areaIndex (0,3,7),true,(106917/1000000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(106917/1000000)⟩, ⟨areaIndex (0,2,3),true,(191869/500000)⟩, ⟨areaIndex (2,4,8),true,(83047/500000)⟩,
   ⟨areaIndex (0,3,8),true,(23379/125000)⟩, ⟨areaIndex (5,7,9),true,(66209/500000)⟩, ⟨areaIndex (3,5,9),true,(25013/200000)⟩,
   ⟨areaIndex (3,5,8),true,(73317/500000)⟩, ⟨areaIndex (4,5,9),true,(59853/500000)⟩, ⟨areaIndex (0,5,8),true,(60173/500000)⟩,
   ⟨areaIndex (0,2,5),true,(12389/40000)⟩, ⟨areaIndex (1,3,4),true,(61949/250000)⟩, ⟨areaIndex (0,3,4),true,(49663/250000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 20,[532, 29, 521, 508, 413, 7, 477],⟨areaIndex (1,4,8),true,(13491/125000)⟩⟩, .regular ⟨.polynomial 64,[17, 5, 499, 38, 46, 496, 433],⟨areaIndex (4,7,9),true,(93567/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[523, 10, 496],⟨areaIndex (0,4,5),true,(153173/500000)⟩⟩, .regular ⟨.polynomial 65,[39, 520, 1],⟨areaIndex (0,4,9),true,(38027/100000)⟩⟩,
   .regular ⟨.polynomial 23,[12, 39, 496],⟨areaIndex (0,5,7),true,(379549/1000000)⟩⟩, .regular ⟨.polynomial 24,[482, 522, 9],⟨areaIndex (0,5,7),false,(645867/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[14, 483, 26],⟨areaIndex (5,8,9),false,(24921/62500)⟩⟩, .regular ⟨.polynomial 27,[19, 518, 511],⟨areaIndex (1,2,3),true,(68043/200000)⟩⟩,
   .regular ⟨.polynomial 28,[7, 35, 502],⟨areaIndex (1,4,5),true,(325797/1000000)⟩⟩, .regular ⟨.polynomial 29,[11, 509, 503],⟨areaIndex (2,4,5),true,(176047/500000)⟩⟩,
   .regular ⟨.polynomial 35,[32],⟨areaIndex (3,4,5),false,(274749/1000000)⟩⟩, .regular ⟨.polynomial 36,[27],⟨areaIndex (2,4,5),false,(27269/40000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(27269/40000)⟩, ⟨areaIndex (3,4,5),false,(274749/1000000)⟩, ⟨areaIndex (2,4,5),true,(176047/500000)⟩,
   ⟨areaIndex (1,4,5),true,(325797/1000000)⟩, ⟨areaIndex (1,2,3),true,(68043/200000)⟩, ⟨areaIndex (5,8,9),false,(24921/62500)⟩,
   ⟨areaIndex (0,5,7),false,(645867/1000000)⟩, ⟨areaIndex (0,5,7),true,(379549/1000000)⟩, ⟨areaIndex (0,4,9),true,(38027/100000)⟩,
   ⟨areaIndex (0,4,5),true,(153173/500000)⟩, ⟨areaIndex (4,7,9),true,(93567/1000000)⟩, ⟨areaIndex (1,4,8),true,(13491/125000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 36,[2],⟨areaIndex (2,3,4),false,(323953/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[492, 507, 21, 534, 546, 23, 525],⟨areaIndex (1,3,8),true,(247309/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[493, 508, 22, 535, 15, 30, 36],⟨areaIndex (2,3,8),true,(1521/4000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[494, 509, 23, 536, 28, 517, 30],⟨areaIndex (2,7,8),true,(132157/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,2,5, false⟩,[10, 508, 51, 24, 25, 54],⟨areaIndex (2,5,8),false,(156213/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,1,5, false⟩,[494, 21, 534, 12, 548, 490],⟨areaIndex (1,5,7),false,(141077/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,2,5, false⟩,[495, 22, 535, 13, 27, 486],⟨areaIndex (2,5,7),false,(298173/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,0,4, false⟩,[51, 508, 536, 54, 540, 497],⟨areaIndex (0,4,7),false,(270541/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,2,4, false⟩,[52, 509, 537, 55, 546, 22, 490],⟨areaIndex (2,4,7),false,(359607/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[497, 525, 532, 33, 12, 11, 519],⟨areaIndex (4,5,7),true,(162809/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[498, 526, 533, 34, 21, 24, 53],⟨areaIndex (4,7,8),true,(61189/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,4, true⟩,[497, 518, 62, 534, 555, 34, 19],⟨areaIndex (0,4,7),true,(48429/250000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(48429/250000)⟩, ⟨areaIndex (4,7,8),true,(61189/500000)⟩, ⟨areaIndex (4,5,7),true,(162809/1000000)⟩,
   ⟨areaIndex (2,4,7),false,(359607/1000000)⟩, ⟨areaIndex (0,4,7),false,(270541/500000)⟩, ⟨areaIndex (2,5,7),false,(298173/500000)⟩,
   ⟨areaIndex (1,5,7),false,(141077/200000)⟩, ⟨areaIndex (2,5,8),false,(156213/500000)⟩, ⟨areaIndex (2,7,8),true,(132157/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(1521/4000)⟩, ⟨areaIndex (1,3,8),true,(247309/1000000)⟩, ⟨areaIndex (2,3,4),false,(323953/500000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[498, 519, 63, 535, 437, 27, 44],⟨areaIndex (0,7,8),true,(166209/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[457, 48, 40, 529, 26, 34],⟨areaIndex (0,2,7),true,(83181/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[458, 49, 41, 530, 13, 15],⟨areaIndex (3,4,7),false,(382377/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,4,5, true⟩,[459, 50, 42, 531, 15, 16],⟨areaIndex (4,5,7),false,(469069/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,3,5, true⟩,[460, 34, 528, 13, 460],⟨areaIndex (3,5,8),false,(347/800)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,0,2, true⟩,[10, 521, 13, 529, 513, 512],⟨areaIndex (0,2,8),false,(578549/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,0,3, true⟩,[11, 522, 14, 530, 31, 511, 30],⟨areaIndex (0,3,8),false,(104603/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,0,4, true⟩,[12, 523, 15, 531, 557, 510, 7],⟨areaIndex (0,4,8),false,(397421/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,0,7, true⟩,[13, 524, 16, 532, 6, 26],⟨areaIndex (0,7,8),false,(209239/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,0,9, true⟩,[14, 525, 17, 533, 558, 510, 450],⟨areaIndex (0,8,9),false,(153499/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,1,3, true⟩,[15, 526, 18, 534, 26, 509, 545],⟨areaIndex (1,3,8),false,(613711/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[16, 527, 19, 535, 51, 533, 59],⟨areaIndex (3,4,8),true,(8391/62500)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(8391/62500)⟩, ⟨areaIndex (1,3,8),false,(613711/1000000)⟩, ⟨areaIndex (0,8,9),false,(153499/250000)⟩,
   ⟨areaIndex (0,7,8),false,(209239/500000)⟩, ⟨areaIndex (0,4,8),false,(397421/1000000)⟩, ⟨areaIndex (0,3,8),false,(104603/200000)⟩,
   ⟨areaIndex (0,2,8),false,(578549/1000000)⟩, ⟨areaIndex (3,5,8),false,(347/800)⟩, ⟨areaIndex (4,5,7),false,(469069/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(382377/1000000)⟩, ⟨areaIndex (0,2,7),true,(83181/500000)⟩, ⟨areaIndex (0,7,8),true,(166209/1000000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[17, 528, 20, 536, 58, 59],⟨areaIndex (3,5,8),true,(36659/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,4,7, false⟩,[18, 529, 21, 537, 16, 9],⟨areaIndex (4,7,8),false,(11839/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[19, 530, 22, 538, 537, 42],⟨areaIndex (5,8,9),true,(128879/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,0,5, true⟩,[507, 0, 53, 539, 48, 557],⟨areaIndex (0,5,8),true,(120347/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,2,3, true⟩,[508, 1, 54, 540, 472, 543],⟨areaIndex (2,3,8),false,(665183/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,2,9, true⟩,[509, 2, 55, 541, 509],⟨areaIndex (2,8,9),false,(646103/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[0, 531, 79, 26, 58, 6, 538],⟨areaIndex (3,4,7),true,(33069/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,5, false⟩,[1, 532, 80, 27, 65, 6, 48],⟨areaIndex (3,5,7),true,(215037/1000000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(215037/1000000)⟩, ⟨areaIndex (3,4,7),true,(33069/250000)⟩, ⟨areaIndex (2,8,9),false,(646103/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(665183/1000000)⟩, ⟨areaIndex (0,5,8),true,(120347/1000000)⟩, ⟨areaIndex (5,8,9),true,(128879/1000000)⟩,
   ⟨areaIndex (4,7,8),false,(11839/31250)⟩, ⟨areaIndex (3,5,8),true,(36659/250000)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(44935381963/250000000000)⟩, ⟨areaIndex (0,1,3),false,(179160979603/250000000000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,8),true,(50947/500000)⟩, ⟨areaIndex (0,1,9),false,(313633/500000)⟩,
   ⟨areaIndex (0,2,3),true,(191869/500000)⟩, ⟨areaIndex (0,2,4),true,(192982911799/500000000000)⟩, ⟨areaIndex (0,2,5),true,(12389/40000)⟩,
   ⟨areaIndex (0,2,5),false,(72249217541/100000000000)⟩, ⟨areaIndex (0,2,8),false,(578549/1000000)⟩, ⟨areaIndex (0,2,9),true,(218469159123/1000000000000)⟩,
   ⟨areaIndex (0,2,9),false,(347/500)⟩, ⟨areaIndex (0,3,8),true,(23379/125000)⟩, ⟨areaIndex (0,3,8),false,(104603/200000)⟩,
   ⟨areaIndex (0,4,5),true,(153173/500000)⟩, ⟨areaIndex (0,4,5),false,(17723505213/25000000000)⟩, ⟨areaIndex (0,4,7),true,(48429/250000)⟩,
   ⟨areaIndex (0,4,7),false,(270541/500000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,8),false,(397421/1000000)⟩,
   ⟨areaIndex (0,5,7),false,(645867/1000000)⟩, ⟨areaIndex (0,5,8),true,(120347/1000000)⟩, ⟨areaIndex (0,5,9),true,(347/500)⟩,
   ⟨areaIndex (0,5,9),false,(174257/200000)⟩, ⟨areaIndex (0,7,8),true,(166209/1000000)⟩, ⟨areaIndex (0,7,8),false,(209239/500000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,8,9),true,(352203/1000000)⟩, ⟨areaIndex (0,8,9),false,(153499/250000)⟩,
   ⟨areaIndex (1,2,3),true,(68043/200000)⟩, ⟨areaIndex (1,3,5),true,(12134933369/20000000000)⟩, ⟨areaIndex (1,3,5),false,(495036683/500000000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,8),true,(247309/1000000)⟩, ⟨areaIndex (1,3,8),false,(613711/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(280019/1000000)⟩, ⟨areaIndex (1,3,9),false,(15200192823/31250000000)⟩, ⟨areaIndex (1,5,7),true,(386717/1000000)⟩,
   ⟨areaIndex (1,5,7),false,(141077/200000)⟩, ⟨areaIndex (1,5,9),false,(485320803181/500000000000)⟩, ⟨areaIndex (2,3,5),true,(725251/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,8),false,(665183/1000000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(176047/500000)⟩, ⟨areaIndex (2,4,5),false,(27269/40000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,7),false,(359607/1000000)⟩, ⟨areaIndex (2,5,7),true,(6363/20000)⟩,
   ⟨areaIndex (2,5,7),false,(298173/500000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,8),false,(156213/500000)⟩,
   ⟨areaIndex (2,5,9),true,(347/500)⟩, ⟨areaIndex (2,7,8),true,(132157/1000000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(33069/250000)⟩, ⟨areaIndex (3,4,7),false,(382377/1000000)⟩, ⟨areaIndex (3,5,7),true,(215037/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(36659/250000)⟩, ⟨areaIndex (3,5,8),false,(347/800)⟩, ⟨areaIndex (4,5,7),true,(162809/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(469069/1000000)⟩, ⟨areaIndex (4,7,8),true,(61189/500000)⟩, ⟨areaIndex (4,7,8),false,(11839/31250)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(66209/500000)⟩, ⟨areaIndex (5,8,9),true,(128879/1000000)⟩,
   ⟨areaIndex (5,8,9),false,(24921/62500)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩]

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
  have hsub : exported.all (state42.contains) = true := by decide +kernel
  intro e he
  exact hb43 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSHA.RmppmmmStage0
