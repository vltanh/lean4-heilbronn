module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage AB_EF/rmppmpmpmp-2 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmppmpmpmpStage2

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(82701/125000)), ((21139/200000),(589857/1000000)), ((93/250),(881577/1000000)), ((83193/200000),(907/1000)), ((21139/200000),(135963/200000)), ((91651/200000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((105659/1000000),(557817/1000000)), ((212863/1000000),(135519/200000)), ((14699/50000),(907/1000)), ((52357/125000),(879669/1000000)), ((71/100),(1)), ((119863/1000000),(27081/50000))]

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
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) true, Bracket.fact (5,7,8) true,
   Bracket.fact (1,3,7) true, Bracket.fact (1,3,8) true, Bracket.fact (0,4,7) false,
   Bracket.fact (0,4,8) false, Bracket.fact (1,7,9) false, Bracket.fact (1,8,9) false,
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (2,4,7) true,
   Bracket.fact (2,4,8) false, Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) false,
   Bracket.fact (1,4,7) true, Bracket.fact (4,8,9) false, Bracket.fact (5,7,9) true,
   Bracket.fact (0,2,8) true, Bracket.fact (1,5,8) false, Bracket.fact (0,8,9) false,
   Bracket.fact (0,2,7) true, Bracket.fact (3,5,7) true, Bracket.fact (1,5,7) false,
   Bracket.fact (1,4,8) false, Bracket.fact (4,7,9) true, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(814107/1000000)⟩, ⟨areaIndex (3,4,9),false,(347/500)⟩, ⟨areaIndex (2,5,9),false,(10368533/12500000)⟩,
   ⟨areaIndex (2,4,5),false,(78911855469/100000000000)⟩, ⟨areaIndex (2,3,9),false,(123580509/250000000)⟩, ⟨areaIndex (2,3,5),false,(241351/250000)⟩,
   ⟨areaIndex (2,3,4),false,(173907727/200000000)⟩, ⟨areaIndex (1,4,5),false,(135963/200000)⟩, ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩,
   ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,3,4),false,(178861/200000)⟩, ⟨areaIndex (0,5,9),false,(880137/1000000)⟩,
   ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩,
   ⟨areaIndex (0,2,9),false,(38560779/62500000)⟩, ⟨areaIndex (0,2,4),false,(428696600697/500000000000)⟩, ⟨areaIndex (0,2,3),false,(54871246449/62500000000)⟩,
   ⟨areaIndex (0,1,8),false,(728703263277/1000000000000)⟩, ⟨areaIndex (0,1,5),false,(519154970409/1000000000000)⟩, ⟨areaIndex (0,1,4),false,(40585870779/62500000000)⟩,
   ⟨areaIndex (0,1,3),false,(50397136809/62500000000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,9),true,(279/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(279/1000)⟩,
   ⟨areaIndex (3,4,9),true,(279/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(279/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (1,8,9),true,(93/1000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,5,9),true,(279/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩,
   ⟨areaIndex (1,4,5),true,(279/1000)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩,
   ⟨areaIndex (1,3,4),true,(164275547/500000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(93/1000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,5),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),true,(93/1000)⟩, ⟨areaIndex (0,8,9),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(279/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(279/1000)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩,
   ⟨areaIndex (0,2,8),true,(279/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,3),true,(279/1000)⟩,
   ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(279/1000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (814107/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (3,4,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.2
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (10368533/12500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (78911855469/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,9) false false
      [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3])] (123580509/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (241351/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (173907727/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (135963/200000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (38560779/62500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (428696600697/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (54871246449/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,8) true false
      [((1),[1, 11]), ((-1),[0, 1]), ((1),[0, 10])] (728703263277/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,5) true false
      [((1),[1, 5]), ((-1),[0, 1])] (519154970409/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (40585870779/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (50397136809/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (164275547/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .plucker ⟨1,3,4,5,9⟩

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨3,0,2,5,8⟩

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨3,1,2,5,9⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨5,1,2,3,7⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .six 0 3 1 4 5 7

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .six 1 4 0 3 7 9

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .six 1 4 2 3 5 7

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .six 2 5 1 3 4 7

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .six 4 7 1 2 3 5

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 4 8 1 3 5 9

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 4 8 2 3 5 9

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 8 9 2 3 4 5

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .affine (0,2,3,7)

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .affine (0,3,7,9)

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (1,4,5,7)

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (1,5,7,9)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (2,3,4,8)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (2,4,5,7)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (3,5,8,9)

def clause18 : Clause := [(relation18.index facts false).getD []]

def terms19 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause19 : Clause := [(terms19.index facts).getD []]

theorem clause19_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause19).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms19 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms19,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms20 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause20 : Clause := [(terms20.index facts).getD []]

theorem clause20_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause20).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms20 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms20,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms21 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((1),[(1,7,8)]), ((1),[(3,7,8)])]

def clause21 : Clause := [(terms21.index facts).getD []]

theorem clause21_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause21).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms21 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 1 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms21,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms22 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation23 : Relation := .fan (0,3,5) 8

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .fan (0,3,9) 7

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .fan (0,8,9) 7

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .fan (1,3,4) 8

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .fan (1,5,9) 7

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .fan (2,3,4) 8

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .fan (2,4,5) 7

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .fan (2,5,8) 7

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .fan (2,5,9) 7

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .fan (3,4,7) 8

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .fan (3,5,7) 8

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .plucker ⟨3,2,5,7,8⟩

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .six 1 7 2 3 4 5

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .six 1 7 2 3 5 9

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .six 3 5 1 2 4 7

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .six 4 7 2 3 5 9

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .six 4 8 0 3 5 9

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .affine (0,1,3,7)

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .affine (0,3,4,8)

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .affine (0,4,7,9)

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .plucker ⟨3,1,5,7,8⟩

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .six 2 5 0 3 4 7

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .six 3 5 0 4 8 9

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .plucker ⟨5,0,2,3,8⟩

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .affine (0,3,5,8)

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .fan (0,1,3) 7

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .fan (2,3,5) 8

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .plucker ⟨7,1,2,3,4⟩

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .six 2 7 0 1 3 5

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .affine (0,2,4,7)

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .affine (0,2,7,8)

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .affine (1,2,4,7)

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .affine (1,3,4,8)

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .affine (2,3,5,7)

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .affine (2,3,5,8)

def clause60 : Clause := [(relation60.index facts true).getD []]

def terms61 : SignedPoly := [((1),[(1,2,3),(1,2,7)]), ((-1156/625),[(1,2,3)]), ((1156/625),[(2,3,7)])]

def clause61 : Clause := [(terms61.index facts).getD []]

theorem clause61_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause61).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms61 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 2) (b := 3)
        (c := 4) (d := 7) (e := 1) (by decide +kernel)
      have he0 := UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((66/125) : ℝ)^2 ≤ sarea (W 2) (W 3) (W 4) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (3,4,7) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((66/125) : ℝ)^2 ≤ sarea (W 3) (W 4) (W 7) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := UpperPairSidePair.cost_seed S.domain hs (1,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (1,4,7) true hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((38/125) : ℝ)^2 ≤ sarea (W 4) (W 7) (W 1) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (66/125)) (v := (66/125))
        (w := (38/125)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms61,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   clause19_holds S hs,
   clause20_holds S hs,
   clause21_holds S hs,
   clause22_holds S hs,
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   clause61_holds S hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[48, 43, 46, 45, 9],⟨areaIndex (1,4,9),true,(5939/50000)⟩⟩, .regular ⟨.polynomial 1,[72, 29, 65, 40, 15],⟨areaIndex (2,3,8),true,(25703/250000)⟩⟩,
   .regular ⟨.polynomial 2,[56, 29, 49, 40, 7],⟨areaIndex (1,3,9),true,(93731/1000000)⟩⟩, .regular ⟨.polynomial 3,[55, 32, 50, 39, 8],⟨areaIndex (1,5,7),true,(93731/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[49, 69, 0, 71, 48, 70, 25],⟨areaIndex (4,5,7),true,(96787/1000000)⟩⟩, .regular ⟨.polynomial 5,[70, 4, 61, 53, 68, 49, 25],⟨areaIndex (3,7,9),true,(104021/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[45, 50, 35, 59, 42, 54, 13],⟨areaIndex (2,3,7),true,(89027/500000)⟩⟩, .regular ⟨.polynomial 7,[55, 43, 39, 59, 51, 46, 10],⟨areaIndex (1,3,7),true,(153391/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[62, 3, 47, 52, 60, 40, 17],⟨areaIndex (2,4,7),true,(100477/1000000)⟩⟩, .regular ⟨.polynomial 9,[56, 32, 52, 40, 6, 33, 9],⟨areaIndex (1,4,8),true,(60929/500000)⟩⟩,
   .regular ⟨.polynomial 10,[49, 33, 45, 41, 48, 34, 10],⟨areaIndex (2,4,8),true,(4871/40000)⟩⟩, .regular ⟨.polynomial 11,[44, 45, 48, 36, 50, 34, 17],⟨areaIndex (5,8,9),true,(28503/250000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(28503/250000)⟩, ⟨areaIndex (2,4,8),true,(4871/40000)⟩, ⟨areaIndex (1,4,8),true,(60929/500000)⟩,
   ⟨areaIndex (2,4,7),true,(100477/1000000)⟩, ⟨areaIndex (1,3,7),true,(153391/1000000)⟩, ⟨areaIndex (2,3,7),true,(89027/500000)⟩,
   ⟨areaIndex (3,7,9),true,(104021/1000000)⟩, ⟨areaIndex (4,5,7),true,(96787/1000000)⟩, ⟨areaIndex (1,5,7),true,(93731/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(93731/1000000)⟩, ⟨areaIndex (2,3,8),true,(25703/250000)⟩, ⟨areaIndex (1,4,9),true,(5939/50000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[82, 77, 5],⟨areaIndex (0,2,3),true,(182027/500000)⟩⟩, .regular ⟨.polynomial 13,[78, 69, 7],⟨areaIndex (0,3,9),true,(290021/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[58, 10, 9],⟨areaIndex (1,4,5),true,(141759/500000)⟩⟩, .regular ⟨.polynomial 15,[11, 56, 37],⟨areaIndex (1,5,9),true,(279731/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[14, 5, 47],⟨areaIndex (2,3,4),true,(317587/1000000)⟩⟩, .regular ⟨.polynomial 17,[8, 53, 12],⟨areaIndex (2,4,5),true,(36283/125000)⟩⟩,
   .regular ⟨.polynomial 18,[46, 43, 6],⟨areaIndex (3,5,9),true,(75003/250000)⟩⟩, .regular ⟨.polynomial 19,[52],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 20,[3],⟨areaIndex (2,4,5),false,(682413/1000000)⟩⟩, .regular ⟨.polynomial 20,[3],⟨areaIndex (2,3,4),false,(88717/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,8, false⟩,[42, 66, 83, 94, 91, 72, 11],⟨areaIndex (2,7,8),true,(61879/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,3,9, true⟩,[43, 67, 84, 95, 9, 20, 53],⟨areaIndex (3,7,9),true,(1187/8000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(1187/8000)⟩, ⟨areaIndex (2,7,8),true,(61879/500000)⟩, ⟨areaIndex (2,3,4),false,(88717/125000)⟩,
   ⟨areaIndex (2,4,5),false,(682413/1000000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (3,5,9),true,(75003/250000)⟩,
   ⟨areaIndex (2,4,5),true,(36283/125000)⟩, ⟨areaIndex (2,3,4),true,(317587/1000000)⟩, ⟨areaIndex (1,5,9),true,(279731/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(141759/500000)⟩, ⟨areaIndex (0,3,9),true,(290021/1000000)⟩, ⟨areaIndex (0,2,3),true,(182027/500000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 7,8,9, true⟩,[44, 68, 85, 96, 79, 64, 47],⟨areaIndex (7,8,9),true,(119637/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,4,5, false⟩,[43, 67, 82, 97, 87, 10, 49],⟨areaIndex (4,5,7),true,(58657/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,0,1, true⟩,[40, 54, 85, 90, 47, 45],⟨areaIndex (0,1,8),false,(172701/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,3, false⟩,[41, 55, 86, 91, 14, 66],⟨areaIndex (2,3,8),true,(111799/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,4,9, false⟩,[41, 4, 84, 93, 40, 58],⟨areaIndex (4,7,9),false,(319599/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[38, 58, 25, 21, 78, 67, 64],⟨areaIndex (2,7,9),true,(121813/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[37, 4, 26, 74, 84, 13, 69],⟨areaIndex (2,3,7),true,(206183/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[9, 62, 20, 3, 82, 23, 75],⟨areaIndex (1,7,8),true,(103361/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[12, 61, 68, 1, 84, 79],⟨areaIndex (1,5,7),true,(99767/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[13, 62, 69, 2, 13],⟨areaIndex (3,5,7),false,(607817/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[13, 8, 70, 25, 109, 108, 107],⟨areaIndex (0,1,7),true,(29587/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[14, 9, 71, 26, 73, 65, 16],⟨areaIndex (3,7,9),true,(37207/250000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(37207/250000)⟩, ⟨areaIndex (0,1,7),true,(29587/250000)⟩, ⟨areaIndex (3,5,7),false,(607817/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(99767/1000000)⟩, ⟨areaIndex (1,7,8),true,(103361/1000000)⟩, ⟨areaIndex (2,3,7),true,(206183/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(121813/1000000)⟩, ⟨areaIndex (4,7,9),false,(319599/500000)⟩, ⟨areaIndex (2,3,8),true,(111799/1000000)⟩,
   ⟨areaIndex (0,1,8),false,(172701/250000)⟩, ⟨areaIndex (4,5,7),true,(58657/500000)⟩, ⟨areaIndex (7,8,9),true,(119637/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,5), 7,4,8, true⟩,[38, 58, 6, 72, 25, 60, 59],⟨areaIndex (4,7,8),true,(48113/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,0,5, true⟩,[38, 60, 62, 68, 103, 99, 95],⟨areaIndex (0,5,8),true,(2857/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[39, 61, 63, 69, 67, 12, 60],⟨areaIndex (5,7,8),true,(121183/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,3, false⟩,[5, 0, 65, 67, 86, 31],⟨areaIndex (1,3,8),true,(16207/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,9, false⟩,[6, 1, 66, 68, 37, 24, 81],⟨areaIndex (1,8,9),true,(30429/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[7, 2, 67, 69, 80, 10],⟨areaIndex (2,3,8),true,(137733/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[8, 3, 68, 70, 80, 77, 12],⟨areaIndex (2,8,9),true,(125867/1000000)⟩⟩, .regular ⟨.polynomial 21,[11, 69],⟨areaIndex (1,3,5),true,(703211/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[21, 70],⟨areaIndex (2,3,5),true,(90451/125000)⟩⟩, .regular ⟨.polynomial 23,[109, 7, 73],⟨areaIndex (0,3,5),true,(6577/20000)⟩⟩,
   .regular ⟨.polynomial 24,[111, 102, 10],⟨areaIndex (0,3,9),true,(83707/250000)⟩⟩, .regular ⟨.polynomial 25,[104, 103, 22],⟨areaIndex (0,8,9),true,(305637/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(305637/1000000)⟩, ⟨areaIndex (0,3,9),true,(83707/250000)⟩, ⟨areaIndex (0,3,5),true,(6577/20000)⟩,
   ⟨areaIndex (2,3,5),true,(90451/125000)⟩, ⟨areaIndex (1,3,5),true,(703211/1000000)⟩, ⟨areaIndex (2,8,9),true,(125867/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(137733/1000000)⟩, ⟨areaIndex (1,8,9),true,(30429/250000)⟩, ⟨areaIndex (1,3,8),true,(16207/125000)⟩,
   ⟨areaIndex (5,7,8),true,(121183/1000000)⟩, ⟨areaIndex (0,5,8),true,(2857/20000)⟩, ⟨areaIndex (4,7,8),true,(48113/500000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 26,[8, 38, 79],⟨areaIndex (1,3,4),true,(172257/500000)⟩⟩, .regular ⟨.polynomial 27,[16, 90, 71],⟨areaIndex (1,5,9),true,(285767/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[8, 39, 81],⟨areaIndex (2,3,4),true,(88127/250000)⟩⟩, .regular ⟨.polynomial 29,[42, 87, 25],⟨areaIndex (2,4,5),true,(310791/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[88, 29, 13],⟨areaIndex (2,5,8),true,(337941/1000000)⟩⟩, .regular ⟨.polynomial 31,[89, 23, 75],⟨areaIndex (2,5,9),true,(307813/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[85, 80, 17],⟨areaIndex (3,4,7),true,(141113/500000)⟩⟩, .regular ⟨.polynomial 33,[83, 81, 16],⟨areaIndex (3,5,7),true,(307183/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[110, 37, 12, 94, 36],⟨areaIndex (1,3,9),true,(51433/500000)⟩⟩, .regular ⟨.polynomial 34,[12, 83, 26, 85, 23],⟨areaIndex (2,3,8),true,(17783/125000)⟩⟩,
   .regular ⟨.polynomial 3,[110, 2, 14, 94, 38],⟨areaIndex (1,5,7),true,(103601/1000000)⟩⟩, .regular ⟨.polynomial 35,[8, 0, 92, 110, 14, 103, 38],⟨areaIndex (1,3,7),true,(41201/250000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(41201/250000)⟩, ⟨areaIndex (1,5,7),true,(103601/1000000)⟩, ⟨areaIndex (2,3,8),true,(17783/125000)⟩,
   ⟨areaIndex (1,3,9),true,(51433/500000)⟩, ⟨areaIndex (3,5,7),true,(307183/1000000)⟩, ⟨areaIndex (3,4,7),true,(141113/500000)⟩,
   ⟨areaIndex (2,5,9),true,(307813/1000000)⟩, ⟨areaIndex (2,5,8),true,(337941/1000000)⟩, ⟨areaIndex (2,4,5),true,(310791/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(88127/250000)⟩, ⟨areaIndex (1,5,9),true,(285767/1000000)⟩, ⟨areaIndex (1,3,4),true,(172257/500000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 36,[41, 111, 6, 0, 98, 1, 40],⟨areaIndex (1,7,9),true,(19463/200000)⟩⟩, .regular ⟨.polynomial 7,[12, 97, 6, 113, 105, 16, 40],⟨areaIndex (1,3,7),true,(92013/500000)⟩⟩,
   .regular ⟨.polynomial 37,[115, 6, 106, 17, 113, 95, 71],⟨areaIndex (2,4,7),true,(2111/20000)⟩⟩, .regular ⟨.polynomial 38,[44, 0, 9, 8, 101, 37, 43],⟨areaIndex (4,7,9),true,(71361/500000)⟩⟩,
   .regular ⟨.polynomial 39,[18, 87, 122, 95, 17, 88, 64],⟨areaIndex (0,4,8),true,(107687/1000000)⟩⟩, .regular ⟨.polynomial 9,[21, 88, 15, 96, 8, 89, 65],⟨areaIndex (1,4,8),true,(124727/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[21, 89, 12, 97, 104, 90, 66],⟨areaIndex (2,4,8),true,(2007/15625)⟩⟩, .regular ⟨.polynomial 11,[100, 24, 15, 92, 22, 90, 45],⟨areaIndex (5,8,9),true,(30407/200000)⟩⟩,
   .regular ⟨.polynomial 40,[33, 133, 6],⟨areaIndex (0,1,3),true,(197687/500000)⟩⟩, .regular ⟨.polynomial 41,[133, 4, 100],⟨areaIndex (0,3,4),true,(293687/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[131, 126, 6],⟨areaIndex (0,4,9),true,(164361/500000)⟩⟩, .regular ⟨.polynomial 14,[115, 12, 45],⟨areaIndex (1,4,5),true,(62783/200000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(62783/200000)⟩, ⟨areaIndex (0,4,9),true,(164361/500000)⟩, ⟨areaIndex (0,3,4),true,(293687/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(197687/500000)⟩, ⟨areaIndex (5,8,9),true,(30407/200000)⟩, ⟨areaIndex (2,4,8),true,(2007/15625)⟩,
   ⟨areaIndex (1,4,8),true,(124727/1000000)⟩, ⟨areaIndex (0,4,8),true,(107687/1000000)⟩, ⟨areaIndex (4,7,9),true,(71361/500000)⟩,
   ⟨areaIndex (2,4,7),true,(2111/20000)⟩, ⟨areaIndex (1,3,7),true,(92013/500000)⟩, ⟨areaIndex (1,7,9),true,(19463/200000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 15,[13, 11, 94],⟨areaIndex (1,5,9),true,(73479/250000)⟩⟩, .regular ⟨.polynomial 16,[15, 6, 104],⟨areaIndex (2,3,4),true,(5683/15625)⟩⟩,
   .regular ⟨.polynomial 17,[11, 110, 48],⟨areaIndex (2,4,5),true,(39483/125000)⟩⟩, .regular ⟨.polynomial 18,[103, 100, 7],⟨areaIndex (3,5,9),true,(67607/200000)⟩⟩,
   .regular ⟨.polynomial 20,[2],⟨areaIndex (2,4,5),false,(9942/15625)⟩⟩, .regular ⟨.polynomial 20,[2],⟨areaIndex (2,3,4),false,(85517/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,3,9, true⟩,[98, 122, 139, 43, 31, 21, 108],⟨areaIndex (3,7,9),true,(84093/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,8,9, true⟩,[99, 123, 140, 44, 31, 38, 102],⟨areaIndex (7,8,9),true,(25513/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,4,5, false⟩,[53, 48, 137, 45, 142, 8, 104],⟨areaIndex (4,5,7),true,(6137/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[90, 25, 22, 19, 130, 119, 27],⟨areaIndex (2,7,9),true,(132923/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[89, 1, 23, 126, 136, 8, 37],⟨areaIndex (2,3,7),true,(220523/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,8, false⟩,[90, 2, 24, 127, 133, 16, 30],⟨areaIndex (2,7,8),true,(13191/100000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(13191/100000)⟩, ⟨areaIndex (2,3,7),true,(220523/1000000)⟩, ⟨areaIndex (2,7,9),true,(132923/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(6137/50000)⟩, ⟨areaIndex (7,8,9),true,(25513/200000)⟩, ⟨areaIndex (3,7,9),true,(84093/500000)⟩,
   ⟨areaIndex (2,3,4),false,(85517/125000)⟩, ⟨areaIndex (2,4,5),false,(9942/15625)⟩, ⟨areaIndex (3,5,9),true,(67607/200000)⟩,
   ⟨areaIndex (2,4,5),true,(39483/125000)⟩, ⟨areaIndex (2,3,4),true,(5683/15625)⟩, ⟨areaIndex (1,5,9),true,(73479/250000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[6, 115, 17, 26, 135, 22, 128],⟨areaIndex (1,7,8),true,(11009/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[65, 29, 121, 2, 160, 16, 158],⟨areaIndex (0,1,7),true,(31001/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[66, 30, 122, 3, 66],⟨areaIndex (3,5,7),false,(593477/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,4,8, true⟩,[89, 109, 5, 123, 20, 111, 110],⟨areaIndex (4,7,8),true,(48487/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,0,5, true⟩,[89, 111, 113, 119, 42, 150, 146],⟨areaIndex (0,5,8),true,(14953/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,1,5, true⟩,[90, 112, 114, 120, 45, 17, 16],⟨areaIndex (1,5,8),true,(351443/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[91, 113, 115, 121, 45, 15, 36],⟨areaIndex (2,5,8),true,(36461/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[92, 114, 116, 122, 35, 10, 113],⟨areaIndex (5,7,8),true,(125687/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,3, false⟩,[5, 0, 118, 120, 48, 30],⟨areaIndex (1,3,8),true,(139033/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,9, false⟩,[6, 1, 119, 121, 36, 20, 32],⟨areaIndex (1,8,9),true,(64649/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[7, 2, 120, 122, 132, 40, 12],⟨areaIndex (2,8,9),true,(66459/500000)⟩⟩, .regular ⟨.polynomial 21,[10, 121],⟨areaIndex (1,3,5),true,(35497/50000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,3,5),true,(35497/50000)⟩, ⟨areaIndex (2,8,9),true,(66459/500000)⟩, ⟨areaIndex (1,8,9),true,(64649/500000)⟩,
   ⟨areaIndex (1,3,8),true,(139033/1000000)⟩, ⟨areaIndex (5,7,8),true,(125687/1000000)⟩, ⟨areaIndex (2,5,8),true,(36461/100000)⟩,
   ⟨areaIndex (1,5,8),true,(351443/1000000)⟩, ⟨areaIndex (0,5,8),true,(14953/100000)⟩, ⟨areaIndex (4,7,8),true,(48487/500000)⟩,
   ⟨areaIndex (3,5,7),false,(593477/1000000)⟩, ⟨areaIndex (0,1,7),true,(31001/250000)⟩, ⟨areaIndex (1,7,8),true,(11009/100000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 22,[12, 122],⟨areaIndex (2,3,5),true,(9147/12500)⟩⟩, .regular ⟨.polynomial 23,[161, 8, 125],⟨areaIndex (0,3,5),true,(33553/100000)⟩⟩,
   .regular ⟨.polynomial 24,[163, 154, 19],⟨areaIndex (0,3,9),true,(177093/500000)⟩⟩, .regular ⟨.polynomial 25,[156, 155, 19],⟨areaIndex (0,8,9),true,(62713/200000)⟩⟩,
   .regular ⟨.polynomial 26,[7, 34, 131],⟨areaIndex (1,3,4),true,(8919/25000)⟩⟩, .regular ⟨.polynomial 29,[38, 137, 20],⟨areaIndex (2,4,5),true,(32129/100000)⟩⟩,
   .regular ⟨.polynomial 31,[138, 20, 124],⟨areaIndex (2,5,9),true,(318923/1000000)⟩⟩, .regular ⟨.polynomial 32,[134, 129, 15],⟨areaIndex (3,4,7),true,(141487/500000)⟩⟩,
   .regular ⟨.polynomial 33,[132, 130, 12],⟨areaIndex (3,5,7),true,(311687/1000000)⟩⟩, .regular ⟨.polynomial 2,[159, 29, 9, 143, 85],⟨areaIndex (1,3,9),true,(53727/500000)⟩⟩,
   .regular ⟨.polynomial 43,[10, 132, 44, 134, 19],⟨areaIndex (1,3,8),true,(140087/1000000)⟩⟩, .regular ⟨.polynomial 34,[10, 133, 24, 135, 20],⟨areaIndex (2,3,8),true,(74613/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(74613/500000)⟩, ⟨areaIndex (1,3,8),true,(140087/1000000)⟩, ⟨areaIndex (1,3,9),true,(53727/500000)⟩,
   ⟨areaIndex (3,5,7),true,(311687/1000000)⟩, ⟨areaIndex (3,4,7),true,(141487/500000)⟩, ⟨areaIndex (2,5,9),true,(318923/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(32129/100000)⟩, ⟨areaIndex (1,3,4),true,(8919/25000)⟩, ⟨areaIndex (0,8,9),true,(62713/200000)⟩,
   ⟨areaIndex (0,3,9),true,(177093/500000)⟩, ⟨areaIndex (0,3,5),true,(33553/100000)⟩, ⟨areaIndex (2,3,5),true,(9147/12500)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 44,[181, 11, 10, 160, 117],⟨areaIndex (0,2,5),true,(100243/1000000)⟩⟩, .regular ⟨.polynomial 3,[161, 4, 13, 145, 89],⟨areaIndex (1,5,7),true,(104753/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[34, 161, 7, 48, 148, 0, 90],⟨areaIndex (1,7,9),true,(110109/1000000)⟩⟩, .regular ⟨.polynomial 45,[41, 147, 7, 2, 176, 9, 91],⟨areaIndex (0,4,7),true,(94331/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[11, 148, 8, 164, 156, 15, 35],⟨areaIndex (1,3,7),true,(200457/1000000)⟩⟩, .regular ⟨.polynomial 46,[136, 15, 13, 146, 42, 141, 113],⟨areaIndex (0,4,8),true,(111701/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[168, 33, 17, 158, 166, 10, 123],⟨areaIndex (2,4,7),true,(21367/200000)⟩⟩, .regular ⟨.polynomial 38,[39, 0, 12, 11, 153, 34, 95],⟨areaIndex (4,7,9),true,(75951/500000)⟩⟩,
   .regular ⟨.polynomial 9,[20, 139, 43, 147, 10, 140, 116],⟨areaIndex (1,4,8),true,(126951/1000000)⟩⟩, .regular ⟨.polynomial 10,[20, 140, 14, 148, 155, 141, 117],⟨areaIndex (2,4,8),true,(130649/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[151, 23, 16, 143, 21, 141, 40],⟨areaIndex (5,8,9),true,(161217/1000000)⟩⟩, .regular ⟨.polynomial 40,[33, 184, 6],⟨areaIndex (0,1,3),true,(417461/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(417461/1000000)⟩, ⟨areaIndex (5,8,9),true,(161217/1000000)⟩, ⟨areaIndex (2,4,8),true,(130649/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(126951/1000000)⟩, ⟨areaIndex (4,7,9),true,(75951/500000)⟩, ⟨areaIndex (2,4,7),true,(21367/200000)⟩,
   ⟨areaIndex (0,4,8),true,(111701/1000000)⟩, ⟨areaIndex (1,3,7),true,(200457/1000000)⟩, ⟨areaIndex (0,4,7),true,(94331/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(110109/1000000)⟩, ⟨areaIndex (1,5,7),true,(104753/1000000)⟩, ⟨areaIndex (0,2,5),true,(100243/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 41,[184, 6, 151],⟨areaIndex (0,3,4),true,(297701/1000000)⟩⟩, .regular ⟨.polynomial 42,[9, 177, 5],⟨areaIndex (0,4,9),true,(339233/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[166, 12, 41],⟨areaIndex (1,4,5),true,(320493/1000000)⟩⟩, .regular ⟨.polynomial 15,[13, 12, 145],⟨areaIndex (1,5,9),true,(153931/500000)⟩⟩,
   .regular ⟨.polynomial 16,[16, 6, 155],⟨areaIndex (2,3,4),true,(2983/8000)⟩⟩, .regular ⟨.polynomial 17,[10, 161, 44],⟨areaIndex (2,4,5),true,(12903/40000)⟩⟩,
   .regular ⟨.polynomial 18,[154, 151, 7],⟨areaIndex (3,5,9),true,(347217/1000000)⟩⟩, .regular ⟨.polynomial 20,[2],⟨areaIndex (2,4,5),false,(5017/8000)⟩⟩,
   .regular ⟨.polynomial 20,[2],⟨areaIndex (2,3,4),false,(27097/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,3,9, true⟩,[149, 173, 17, 43, 30, 23, 159],⟨areaIndex (3,7,9),true,(175547/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,8,9, true⟩,[150, 174, 18, 44, 30, 36, 153],⟨areaIndex (7,8,9),true,(6493/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,4,5, false⟩,[104, 46, 188, 45, 193, 8, 155],⟨areaIndex (4,5,7),true,(61813/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(61813/500000)⟩, ⟨areaIndex (7,8,9),true,(6493/50000)⟩, ⟨areaIndex (3,7,9),true,(175547/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(27097/40000)⟩, ⟨areaIndex (2,4,5),false,(5017/8000)⟩, ⟨areaIndex (3,5,9),true,(347217/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(12903/40000)⟩, ⟨areaIndex (2,3,4),true,(2983/8000)⟩, ⟨areaIndex (1,5,9),true,(153931/500000)⟩,
   ⟨areaIndex (1,4,5),true,(320493/1000000)⟩, ⟨areaIndex (0,4,9),true,(339233/1000000)⟩, ⟨areaIndex (0,3,4),true,(297701/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[141, 27, 22, 19, 181, 170, 29],⟨areaIndex (2,7,9),true,(138737/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,0,1, true⟩,[142, 161, 43, 26, 154, 152],⟨areaIndex (0,1,8),false,(689987/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[141, 2, 24, 178, 188, 9, 37],⟨areaIndex (2,3,7),true,(223509/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,8, false⟩,[142, 3, 25, 179, 185, 17, 44],⟨areaIndex (2,7,8),true,(67979/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[7, 167, 18, 28, 187, 23, 180],⟨areaIndex (1,7,8),true,(28431/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[117, 32, 173, 2, 212, 17, 210],⟨areaIndex (0,1,7),true,(31567/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[118, 33, 174, 3, 118],⟨areaIndex (3,5,7),false,(590491/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,4,8, true⟩,[141, 161, 6, 175, 21, 163, 162],⟨areaIndex (4,7,8),true,(97221/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,0,5, true⟩,[141, 163, 165, 171, 42, 202, 198],⟨areaIndex (0,5,8),true,(6017/40000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,1,5, true⟩,[142, 164, 166, 172, 45, 18, 17],⟨areaIndex (1,5,8),true,(72687/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[143, 165, 167, 173, 45, 16, 39],⟨areaIndex (2,5,8),true,(187367/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[144, 166, 168, 174, 38, 11, 165],⟨areaIndex (5,7,8),true,(126409/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(126409/1000000)⟩, ⟨areaIndex (2,5,8),true,(187367/500000)⟩, ⟨areaIndex (1,5,8),true,(72687/200000)⟩,
   ⟨areaIndex (0,5,8),true,(6017/40000)⟩, ⟨areaIndex (4,7,8),true,(97221/1000000)⟩, ⟨areaIndex (3,5,7),false,(590491/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(31567/250000)⟩, ⟨areaIndex (1,7,8),true,(28431/250000)⟩, ⟨areaIndex (2,7,8),true,(67979/500000)⟩,
   ⟨areaIndex (2,3,7),true,(223509/1000000)⟩, ⟨areaIndex (0,1,8),false,(689987/1000000)⟩, ⟨areaIndex (2,7,9),true,(138737/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,1,3, false⟩,[5, 0, 170, 172, 48, 31],⟨areaIndex (1,3,8),true,(143383/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,9, false⟩,[6, 1, 171, 173, 39, 21, 34],⟨areaIndex (1,8,9),true,(27887/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[7, 2, 172, 174, 184, 43, 13],⟨areaIndex (2,8,9),true,(27157/200000)⟩⟩, .regular ⟨.polynomial 21,[10, 173],⟨areaIndex (1,3,5),true,(356787/500000)⟩⟩,
   .regular ⟨.polynomial 22,[12, 174],⟨areaIndex (2,3,5),true,(11497/15625)⟩⟩, .regular ⟨.polynomial 23,[213, 8, 177],⟨areaIndex (0,3,5),true,(13457/40000)⟩⟩,
   .regular ⟨.polynomial 24,[215, 206, 20],⟨areaIndex (0,3,9),true,(361547/1000000)⟩⟩, .regular ⟨.polynomial 25,[208, 207, 20],⟨areaIndex (0,8,9),true,(15793/50000)⟩⟩,
   .regular ⟨.polynomial 26,[7, 35, 183],⟨areaIndex (1,3,4),true,(181667/500000)⟩⟩, .regular ⟨.polynomial 29,[38, 189, 21],⟨areaIndex (2,4,5),true,(323461/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[190, 21, 176],⟨areaIndex (2,5,9),true,(324737/1000000)⟩⟩, .regular ⟨.polynomial 32,[186, 181, 15],⟨areaIndex (3,4,7),true,(283221/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(283221/1000000)⟩, ⟨areaIndex (2,5,9),true,(324737/1000000)⟩, ⟨areaIndex (2,4,5),true,(323461/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(181667/500000)⟩, ⟨areaIndex (0,8,9),true,(15793/50000)⟩, ⟨areaIndex (0,3,9),true,(361547/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(13457/40000)⟩, ⟨areaIndex (2,3,5),true,(11497/15625)⟩, ⟨areaIndex (1,3,5),true,(356787/500000)⟩,
   ⟨areaIndex (2,8,9),true,(27157/200000)⟩, ⟨areaIndex (1,8,9),true,(27887/200000)⟩, ⟨areaIndex (1,3,8),true,(143383/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 33,[184, 182, 12],⟨areaIndex (3,5,7),true,(312409/1000000)⟩⟩, .regular ⟨.polynomial 47,[232, 9, 230, 211, 178],⟨areaIndex (1,2,5),true,(3721/40000)⟩⟩,
   .regular ⟨.polynomial 2,[212, 31, 10, 196, 138],⟨areaIndex (1,3,9),true,(108769/1000000)⟩⟩, .regular ⟨.polynomial 43,[11, 185, 46, 187, 20],⟨areaIndex (1,3,8),true,(35989/250000)⟩⟩,
   .regular ⟨.polynomial 34,[11, 186, 25, 188, 21],⟨areaIndex (2,3,8),true,(9443/62500)⟩⟩, .regular ⟨.polynomial 44,[234, 12, 11, 3, 170],⟨areaIndex (0,2,5),true,(25179/250000)⟩⟩,
   .regular ⟨.polynomial 3,[4, 5, 14, 198, 142],⟨areaIndex (1,5,7),true,(13151/125000)⟩⟩, .regular ⟨.polynomial 36,[36, 214, 8, 50, 201, 0, 143],⟨areaIndex (1,7,9),true,(1477/12500)⟩⟩,
   .regular ⟨.polynomial 45,[43, 200, 8, 2, 229, 10, 144],⟨areaIndex (0,4,7),true,(95141/1000000)⟩⟩, .regular ⟨.polynomial 7,[12, 201, 9, 7, 209, 16, 37],⟨areaIndex (1,3,7),true,(205009/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[189, 16, 14, 199, 44, 194, 166],⟨areaIndex (0,4,8),true,(56633/500000)⟩⟩, .regular ⟨.polynomial 8,[221, 35, 18, 211, 9, 11, 176],⟨areaIndex (2,4,7),true,(107329/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(107329/1000000)⟩, ⟨areaIndex (0,4,8),true,(56633/500000)⟩, ⟨areaIndex (1,3,7),true,(205009/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(95141/1000000)⟩, ⟨areaIndex (1,7,9),true,(1477/12500)⟩, ⟨areaIndex (1,5,7),true,(13151/125000)⟩,
   ⟨areaIndex (0,2,5),true,(25179/250000)⟩, ⟨areaIndex (2,3,8),true,(9443/62500)⟩, ⟨areaIndex (1,3,8),true,(35989/250000)⟩,
   ⟨areaIndex (1,3,9),true,(108769/1000000)⟩, ⟨areaIndex (1,2,5),true,(3721/40000)⟩, ⟨areaIndex (3,5,7),true,(312409/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 38,[41, 0, 13, 12, 206, 36, 148],⟨areaIndex (4,7,9),true,(77583/500000)⟩⟩, .regular ⟨.polynomial 9,[21, 192, 45, 200, 10, 193, 169],⟨areaIndex (1,4,8),true,(129109/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[21, 193, 15, 201, 208, 194, 170],⟨areaIndex (2,4,8),true,(5271/40000)⟩⟩, .regular ⟨.polynomial 11,[204, 24, 17, 196, 22, 194, 42],⟨areaIndex (5,8,9),true,(82031/500000)⟩⟩,
   .regular ⟨.polynomial 40,[34, 237, 6],⟨areaIndex (0,1,3),true,(424277/1000000)⟩⟩, .regular ⟨.polynomial 41,[237, 6, 204],⟨areaIndex (0,3,4),true,(149633/500000)⟩⟩,
   .regular ⟨.polynomial 42,[9, 230, 5],⟨areaIndex (0,4,9),true,(343307/1000000)⟩⟩, .regular ⟨.polynomial 14,[219, 12, 43],⟨areaIndex (1,4,5),true,(160917/500000)⟩⟩,
   .regular ⟨.polynomial 15,[13, 12, 198],⟨areaIndex (1,5,9),true,(19773/62500)⟩⟩, .regular ⟨.polynomial 16,[16, 6, 208],⟨areaIndex (2,3,4),true,(375863/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[10, 214, 46],⟨areaIndex (2,4,5),true,(64791/200000)⟩⟩, .regular ⟨.polynomial 18,[207, 204, 7],⟨areaIndex (3,5,9),true,(175031/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(175031/500000)⟩, ⟨areaIndex (2,4,5),true,(64791/200000)⟩, ⟨areaIndex (2,3,4),true,(375863/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(19773/62500)⟩, ⟨areaIndex (1,4,5),true,(160917/500000)⟩, ⟨areaIndex (0,4,9),true,(343307/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(149633/500000)⟩, ⟨areaIndex (0,1,3),true,(424277/1000000)⟩, ⟨areaIndex (5,8,9),true,(82031/500000)⟩,
   ⟨areaIndex (2,4,8),true,(5271/40000)⟩, ⟨areaIndex (1,4,8),true,(129109/1000000)⟩, ⟨areaIndex (4,7,9),true,(77583/500000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 20,[2],⟨areaIndex (2,4,5),false,(624137/1000000)⟩⟩, .regular ⟨.polynomial 20,[2],⟨areaIndex (2,3,4),false,(135209/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,3,9, true⟩,[202, 226, 17, 44, 31, 23, 212],⟨areaIndex (3,7,9),true,(178071/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,8,9, true⟩,[203, 227, 18, 45, 31, 37, 206],⟨areaIndex (7,8,9),true,(3293/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,4,5, false⟩,[50, 47, 241, 46, 246, 8, 208],⟨areaIndex (4,5,7),true,(123843/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,2, false⟩,[199, 213, 44, 249, 260, 239, 27],⟨areaIndex (1,2,8),true,(46501/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,1,2, false⟩,[197, 208, 242, 246, 261, 28, 235],⟨areaIndex (1,2,7),true,(46501/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[196, 30, 24, 21, 236, 225, 32],⟨areaIndex (2,7,9),true,(140979/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,0,1, true⟩,[197, 216, 46, 28, 209, 207],⟨areaIndex (0,1,8),false,(137773/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[196, 4, 26, 233, 243, 11, 40],⟨areaIndex (2,3,7),true,(224713/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,8, false⟩,[197, 5, 27, 234, 4, 19, 47],⟨areaIndex (2,7,8),true,(137543/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[9, 222, 20, 30, 4, 25, 235],⟨areaIndex (1,7,8),true,(114833/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(114833/1000000)⟩, ⟨areaIndex (2,7,8),true,(137543/1000000)⟩, ⟨areaIndex (2,3,7),true,(224713/1000000)⟩,
   ⟨areaIndex (0,1,8),false,(137773/200000)⟩, ⟨areaIndex (2,7,9),true,(140979/1000000)⟩, ⟨areaIndex (1,2,7),true,(46501/500000)⟩,
   ⟨areaIndex (1,2,8),true,(46501/500000)⟩, ⟨areaIndex (4,5,7),true,(123843/1000000)⟩, ⟨areaIndex (7,8,9),true,(3293/25000)⟩,
   ⟨areaIndex (3,7,9),true,(178071/1000000)⟩, ⟨areaIndex (2,3,4),false,(135209/200000)⟩, ⟨areaIndex (2,4,5),false,(624137/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[172, 35, 228, 2, 267, 19, 265],⟨areaIndex (0,1,7),true,(126967/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[173, 36, 229, 3, 173],⟨areaIndex (3,5,7),false,(589287/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,4,8, true⟩,[196, 216, 6, 230, 23, 218, 217],⟨areaIndex (4,7,8),true,(97347/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,0,5, true⟩,[196, 218, 220, 226, 45, 257, 253],⟨areaIndex (0,5,8),true,(30109/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,1,5, true⟩,[197, 219, 221, 227, 48, 20, 19],⟨areaIndex (1,5,8),true,(46291/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[198, 220, 222, 228, 48, 18, 42],⟨areaIndex (2,5,8),true,(1517/4000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[199, 221, 223, 229, 41, 13, 220],⟨areaIndex (5,7,8),true,(25307/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,3, false⟩,[5, 0, 225, 227, 51, 33],⟨areaIndex (1,3,8),true,(18121/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,9, false⟩,[6, 1, 226, 228, 41, 23, 36],⟨areaIndex (1,8,9),true,(143013/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[7, 2, 227, 229, 239, 46, 13],⟨areaIndex (2,8,9),true,(17143/125000)⟩⟩,
   .regular ⟨.polynomial 21,[10, 228],⟨areaIndex (1,3,5),true,(714683/1000000)⟩⟩, .regular ⟨.polynomial 22,[12, 229],⟨areaIndex (2,3,5),true,(737393/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(737393/1000000)⟩, ⟨areaIndex (1,3,5),true,(714683/1000000)⟩, ⟨areaIndex (2,8,9),true,(17143/125000)⟩,
   ⟨areaIndex (1,8,9),true,(143013/1000000)⟩, ⟨areaIndex (1,3,8),true,(18121/125000)⟩, ⟨areaIndex (5,7,8),true,(25307/200000)⟩,
   ⟨areaIndex (2,5,8),true,(1517/4000)⟩, ⟨areaIndex (1,5,8),true,(46291/125000)⟩, ⟨areaIndex (0,5,8),true,(30109/200000)⟩,
   ⟨areaIndex (4,7,8),true,(97347/1000000)⟩, ⟨areaIndex (3,5,7),false,(589287/1000000)⟩, ⟨areaIndex (0,1,7),true,(126967/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 23,[268, 8, 232],⟨areaIndex (0,3,5),true,(67309/200000)⟩⟩, .regular ⟨.polynomial 24,[270, 261, 22],⟨areaIndex (0,3,9),true,(364071/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[263, 262, 22],⟨areaIndex (0,8,9),true,(7943/25000)⟩⟩, .regular ⟨.polynomial 26,[7, 37, 238],⟨areaIndex (1,3,4),true,(367077/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[40, 244, 23],⟨areaIndex (2,4,5),true,(81043/250000)⟩⟩, .regular ⟨.polynomial 31,[245, 21, 231],⟨areaIndex (2,5,9),true,(326979/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[241, 236, 15],⟨areaIndex (3,4,7),true,(283347/1000000)⟩⟩, .regular ⟨.polynomial 33,[239, 237, 12],⟨areaIndex (3,5,7),true,(62507/200000)⟩⟩,
   .regular ⟨.polynomial 47,[287, 9, 285, 266, 233],⟨areaIndex (1,2,5),true,(93153/1000000)⟩⟩, .regular ⟨.polynomial 48,[0, 251, 262, 9, 215],⟨areaIndex (1,2,3),true,(93119/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[0, 34, 11, 252, 194],⟨areaIndex (1,3,9),true,(5461/50000)⟩⟩, .regular ⟨.polynomial 43,[12, 241, 49, 243, 21],⟨areaIndex (1,3,8),true,(145143/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(145143/1000000)⟩, ⟨areaIndex (1,3,9),true,(5461/50000)⟩, ⟨areaIndex (1,2,3),true,(93119/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(93153/1000000)⟩, ⟨areaIndex (3,5,7),true,(62507/200000)⟩, ⟨areaIndex (3,4,7),true,(283347/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(326979/1000000)⟩, ⟨areaIndex (2,4,5),true,(81043/250000)⟩, ⟨areaIndex (1,3,4),true,(367077/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(7943/25000)⟩, ⟨areaIndex (0,3,9),true,(364071/1000000)⟩, ⟨areaIndex (0,3,5),true,(67309/200000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 34,[12, 242, 26, 244, 22],⟨areaIndex (2,3,8),true,(151837/1000000)⟩⟩, .regular ⟨.polynomial 44,[290, 13, 12, 4, 226],⟨areaIndex (0,2,5),true,(100919/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[0, 246, 13, 20, 198],⟨areaIndex (0,5,8),true,(151069/1000000)⟩⟩, .regular ⟨.polynomial 3,[6, 7, 16, 255, 199],⟨areaIndex (1,5,7),true,(105379/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[40, 33, 10, 54, 258, 0, 200],⟨areaIndex (1,7,9),true,(60303/500000)⟩⟩, .regular ⟨.polynomial 45,[47, 257, 10, 3, 286, 12, 201],⟨areaIndex (0,4,7),true,(95451/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[14, 258, 11, 9, 266, 18, 41],⟨areaIndex (1,3,7),true,(103431/500000)⟩⟩, .regular ⟨.polynomial 46,[246, 18, 16, 256, 48, 251, 223],⟨areaIndex (0,4,8),true,(56979/500000)⟩⟩,
   .regular ⟨.polynomial 8,[10, 39, 20, 268, 11, 13, 233],⟨areaIndex (2,4,7),true,(107561/1000000)⟩⟩, .regular ⟨.polynomial 38,[45, 0, 15, 14, 263, 40, 205],⟨areaIndex (4,7,9),true,(3909/25000)⟩⟩,
   .regular ⟨.polynomial 9,[23, 249, 49, 257, 11, 250, 226],⟨areaIndex (1,4,8),true,(130259/1000000)⟩⟩, .regular ⟨.polynomial 10,[23, 250, 17, 258, 265, 251, 227],⟨areaIndex (2,4,8),true,(132213/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(132213/1000000)⟩, ⟨areaIndex (1,4,8),true,(130259/1000000)⟩, ⟨areaIndex (4,7,9),true,(3909/25000)⟩,
   ⟨areaIndex (2,4,7),true,(107561/1000000)⟩, ⟨areaIndex (0,4,8),true,(56979/500000)⟩, ⟨areaIndex (1,3,7),true,(103431/500000)⟩,
   ⟨areaIndex (0,4,7),true,(95451/1000000)⟩, ⟨areaIndex (1,7,9),true,(60303/500000)⟩, ⟨areaIndex (1,5,7),true,(105379/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(151069/1000000)⟩, ⟨areaIndex (0,2,5),true,(100919/1000000)⟩, ⟨areaIndex (2,3,8),true,(151837/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 11,[261, 26, 19, 253, 24, 251, 46],⟨areaIndex (5,8,9),true,(1649/10000)⟩⟩, .regular ⟨.polynomial 40,[36, 294, 6],⟨areaIndex (0,1,3),true,(426829/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[294, 6, 261],⟨areaIndex (0,3,4),true,(149979/500000)⟩⟩, .regular ⟨.polynomial 50,[295, 12, 259],⟨areaIndex (0,3,5),true,(337069/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[10, 288, 6],⟨areaIndex (0,4,9),true,(344811/1000000)⟩⟩, .regular ⟨.polynomial 14,[277, 13, 48],⟨areaIndex (1,4,5),true,(161111/500000)⟩⟩,
   .regular ⟨.polynomial 15,[14, 13, 256],⟨areaIndex (1,5,9),true,(63797/200000)⟩⟩, .regular ⟨.polynomial 16,[18, 7, 266],⟨areaIndex (2,3,4),true,(7541/20000)⟩⟩,
   .regular ⟨.polynomial 17,[11, 272, 51],⟨areaIndex (2,4,5),true,(81101/250000)⟩⟩, .regular ⟨.polynomial 18,[265, 262, 8],⟨areaIndex (3,5,9),true,(3509/10000)⟩⟩,
   .regular ⟨.polynomial 20,[2],⟨areaIndex (2,4,5),false,(12459/20000)⟩⟩, .regular ⟨.polynomial 20,[2],⟨areaIndex (2,3,4),false,(168899/250000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(168899/250000)⟩, ⟨areaIndex (2,4,5),false,(12459/20000)⟩, ⟨areaIndex (3,5,9),true,(3509/10000)⟩,
   ⟨areaIndex (2,4,5),true,(81101/250000)⟩, ⟨areaIndex (2,3,4),true,(7541/20000)⟩, ⟨areaIndex (1,5,9),true,(63797/200000)⟩,
   ⟨areaIndex (1,4,5),true,(161111/500000)⟩, ⟨areaIndex (0,4,9),true,(344811/1000000)⟩, ⟨areaIndex (0,3,5),true,(337069/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(149979/500000)⟩, ⟨areaIndex (0,1,3),true,(426829/1000000)⟩, ⟨areaIndex (5,8,9),true,(1649/10000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 7,3,9, true⟩,[260, 284, 18, 47, 34, 25, 270],⟨areaIndex (3,7,9),true,(89457/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,8,9, true⟩,[261, 285, 19, 48, 34, 40, 264],⟨areaIndex (7,8,9),true,(66267/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,4,5, false⟩,[53, 50, 299, 49, 304, 8, 266],⟨areaIndex (4,5,7),true,(61973/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,2, false⟩,[257, 271, 24, 307, 318, 29, 30],⟨areaIndex (1,2,8),true,(23259/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,1,2, false⟩,[255, 266, 300, 304, 319, 31, 293],⟨areaIndex (1,2,7),true,(11627/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[254, 33, 25, 22, 294, 283, 35],⟨areaIndex (2,7,9),true,(141881/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,0,1, true⟩,[255, 274, 49, 30, 267, 265],⟨areaIndex (0,1,8),false,(688521/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[254, 4, 27, 291, 33, 11, 43],⟨areaIndex (2,3,7),true,(225269/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,8, false⟩,[255, 5, 28, 292, 4, 20, 50],⟨areaIndex (2,7,8),true,(138263/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[9, 280, 21, 32, 4, 26, 293],⟨areaIndex (1,7,8),true,(28821/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[230, 38, 286, 2, 325, 20, 323],⟨areaIndex (0,1,7),true,(127229/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[231, 39, 287, 3, 231],⟨areaIndex (3,5,7),false,(588731/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(588731/1000000)⟩, ⟨areaIndex (0,1,7),true,(127229/1000000)⟩, ⟨areaIndex (1,7,8),true,(28821/250000)⟩,
   ⟨areaIndex (2,7,8),true,(138263/1000000)⟩, ⟨areaIndex (2,3,7),true,(225269/1000000)⟩, ⟨areaIndex (0,1,8),false,(688521/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(141881/1000000)⟩, ⟨areaIndex (1,2,7),true,(11627/125000)⟩, ⟨areaIndex (1,2,8),true,(23259/250000)⟩,
   ⟨areaIndex (4,5,7),true,(61973/500000)⟩, ⟨areaIndex (7,8,9),true,(66267/500000)⟩, ⟨areaIndex (3,7,9),true,(89457/500000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[232, 280, 54, 35, 34, 20],⟨areaIndex (0,5,8),true,(18911/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,4,8, true⟩,[255, 275, 7, 289, 25, 277, 276],⟨areaIndex (4,7,8),true,(24349/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,1,5, true⟩,[255, 277, 279, 285, 51, 20, 19],⟨areaIndex (1,5,8),true,(93111/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[256, 278, 280, 286, 51, 18, 45],⟨areaIndex (2,5,8),true,(380091/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[257, 279, 281, 287, 44, 13, 278],⟨areaIndex (5,7,8),true,(25313/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[5, 0, 283, 285, 43, 44, 12],⟨areaIndex (1,2,8),true,(93059/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,3, false⟩,[6, 1, 284, 286, 55, 35],⟨areaIndex (1,3,8),true,(145573/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,9, false⟩,[7, 2, 285, 287, 44, 24, 38],⟨areaIndex (1,8,9),true,(72077/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[8, 3, 286, 288, 298, 50, 14],⟨areaIndex (2,8,9),true,(68841/500000)⟩⟩, .regular ⟨.polynomial 21,[11, 287],⟨areaIndex (1,3,5),true,(357567/500000)⟩⟩,
   .regular ⟨.polynomial 22,[13, 288],⟨areaIndex (2,3,5),true,(738113/1000000)⟩⟩, .regular ⟨.polynomial 23,[327, 10, 291],⟨areaIndex (0,3,5),true,(42161/125000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(42161/125000)⟩, ⟨areaIndex (2,3,5),true,(738113/1000000)⟩, ⟨areaIndex (1,3,5),true,(357567/500000)⟩,
   ⟨areaIndex (2,8,9),true,(68841/500000)⟩, ⟨areaIndex (1,8,9),true,(72077/500000)⟩, ⟨areaIndex (1,3,8),true,(145573/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(93059/1000000)⟩, ⟨areaIndex (5,7,8),true,(25313/200000)⟩, ⟨areaIndex (2,5,8),true,(380091/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(93111/250000)⟩, ⟨areaIndex (4,7,8),true,(24349/250000)⟩, ⟨areaIndex (0,5,8),true,(18911/125000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 24,[329, 320, 23],⟨areaIndex (0,3,9),true,(182457/500000)⟩⟩, .regular ⟨.polynomial 25,[322, 321, 23],⟨areaIndex (0,8,9),true,(159267/500000)⟩⟩,
   .regular ⟨.polynomial 26,[7, 39, 297],⟨areaIndex (1,3,4),true,(5763/15625)⟩⟩, .regular ⟨.polynomial 29,[42, 303, 24],⟨areaIndex (2,4,5),true,(324507/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[304, 22, 290],⟨areaIndex (2,5,9),true,(327881/1000000)⟩⟩, .regular ⟨.polynomial 32,[300, 295, 15],⟨areaIndex (3,4,7),true,(70849/250000)⟩⟩,
   .regular ⟨.polynomial 33,[298, 296, 13],⟨areaIndex (3,5,7),true,(62513/200000)⟩⟩, .regular ⟨.polynomial 47,[346, 9, 344, 57, 292],⟨areaIndex (1,2,5),true,(46609/500000)⟩⟩,
   .regular ⟨.polynomial 48,[0, 310, 321, 9, 274],⟨areaIndex (1,2,3),true,(93207/1000000)⟩⟩, .regular ⟨.polynomial 2,[0, 35, 11, 311, 253],⟨areaIndex (1,3,9),true,(54693/500000)⟩⟩,
   .regular ⟨.polynomial 43,[12, 300, 51, 302, 22],⟨areaIndex (1,3,8),true,(36411/250000)⟩⟩, .regular ⟨.polynomial 34,[12, 301, 27, 303, 23],⟨areaIndex (2,3,8),true,(76091/500000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(76091/500000)⟩, ⟨areaIndex (1,3,8),true,(36411/250000)⟩, ⟨areaIndex (1,3,9),true,(54693/500000)⟩,
   ⟨areaIndex (1,2,3),true,(93207/1000000)⟩, ⟨areaIndex (1,2,5),true,(46609/500000)⟩, ⟨areaIndex (3,5,7),true,(62513/200000)⟩,
   ⟨areaIndex (3,4,7),true,(70849/250000)⟩, ⟨areaIndex (2,5,9),true,(327881/1000000)⟩, ⟨areaIndex (2,4,5),true,(324507/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(5763/15625)⟩, ⟨areaIndex (0,8,9),true,(159267/500000)⟩, ⟨areaIndex (0,3,9),true,(182457/500000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 44,[349, 13, 12, 4, 285],⟨areaIndex (0,2,5),true,(101079/1000000)⟩⟩, .regular ⟨.polynomial 49,[0, 305, 13, 21, 257],⟨areaIndex (0,5,8),true,(151709/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[6, 7, 16, 314, 258],⟨areaIndex (1,5,7),true,(105451/1000000)⟩⟩, .regular ⟨.polynomial 36,[41, 34, 10, 56, 317, 0, 259],⟨areaIndex (1,7,9),true,(121579/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[49, 316, 10, 3, 345, 12, 260],⟨areaIndex (0,4,7),true,(23903/250000)⟩⟩, .regular ⟨.polynomial 7,[14, 317, 11, 9, 325, 18, 42],⟨areaIndex (1,3,7),true,(103831/500000)⟩⟩,
   .regular ⟨.polynomial 46,[305, 18, 16, 315, 49, 310, 282],⟨areaIndex (0,4,8),true,(114307/1000000)⟩⟩, .regular ⟨.polynomial 8,[10, 40, 20, 327, 11, 13, 292],⟨areaIndex (2,4,7),true,(107673/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[46, 0, 15, 14, 322, 41, 264],⟨areaIndex (4,7,9),true,(156813/1000000)⟩⟩, .regular ⟨.polynomial 9,[23, 308, 50, 316, 11, 309, 285],⟨areaIndex (1,4,8),true,(32657/250000)⟩⟩,
   .regular ⟨.polynomial 10,[23, 309, 17, 317, 324, 310, 286],⟨areaIndex (2,4,8),true,(66199/500000)⟩⟩, .regular ⟨.polynomial 11,[320, 26, 19, 312, 24, 310, 47],⟨areaIndex (5,8,9),true,(165229/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(165229/1000000)⟩, ⟨areaIndex (2,4,8),true,(66199/500000)⟩, ⟨areaIndex (1,4,8),true,(32657/250000)⟩,
   ⟨areaIndex (4,7,9),true,(156813/1000000)⟩, ⟨areaIndex (2,4,7),true,(107673/1000000)⟩, ⟨areaIndex (0,4,8),true,(114307/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(103831/500000)⟩, ⟨areaIndex (0,4,7),true,(23903/250000)⟩, ⟨areaIndex (1,7,9),true,(121579/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(105451/1000000)⟩, ⟨areaIndex (0,5,8),true,(151709/1000000)⟩, ⟨areaIndex (0,2,5),true,(101079/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 40,[37, 353, 6],⟨areaIndex (0,1,3),true,(427891/1000000)⟩⟩, .regular ⟨.polynomial 41,[353, 6, 320],⟨areaIndex (0,3,4),true,(300307/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[354, 12, 318],⟨areaIndex (0,3,5),true,(337709/1000000)⟩⟩, .regular ⟨.polynomial 42,[10, 347, 6],⟨areaIndex (0,4,9),true,(13817/40000)⟩⟩,
   .regular ⟨.polynomial 14,[336, 13, 49],⟨areaIndex (1,4,5),true,(322397/1000000)⟩⟩, .regular ⟨.polynomial 15,[14, 13, 315],⟨areaIndex (1,5,9),true,(32003/100000)⟩⟩,
   .regular ⟨.polynomial 16,[18, 7, 325],⟨areaIndex (2,3,4),true,(18879/50000)⟩⟩, .regular ⟨.polynomial 17,[11, 331, 52],⟨areaIndex (2,4,5),true,(324619/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[324, 321, 8],⟨areaIndex (3,5,9),true,(351229/1000000)⟩⟩, .regular ⟨.polynomial 20,[2],⟨areaIndex (2,4,5),false,(31121/50000)⟩⟩,
   .regular ⟨.polynomial 20,[2],⟨areaIndex (2,3,4),false,(675381/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,3,9, true⟩,[319, 343, 18, 48, 34, 25, 329],⟨areaIndex (3,7,9),true,(179213/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(179213/1000000)⟩, ⟨areaIndex (2,3,4),false,(675381/1000000)⟩, ⟨areaIndex (2,4,5),false,(31121/50000)⟩,
   ⟨areaIndex (3,5,9),true,(351229/1000000)⟩, ⟨areaIndex (2,4,5),true,(324619/1000000)⟩, ⟨areaIndex (2,3,4),true,(18879/50000)⟩,
   ⟨areaIndex (1,5,9),true,(32003/100000)⟩, ⟨areaIndex (1,4,5),true,(322397/1000000)⟩, ⟨areaIndex (0,4,9),true,(13817/40000)⟩,
   ⟨areaIndex (0,3,5),true,(337709/1000000)⟩, ⟨areaIndex (0,3,4),true,(300307/1000000)⟩, ⟨areaIndex (0,1,3),true,(427891/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 7,8,9, true⟩,[320, 344, 19, 49, 34, 40, 323],⟨areaIndex (7,8,9),true,(132831/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,4,5, false⟩,[54, 51, 358, 50, 363, 8, 325],⟨areaIndex (4,5,7),true,(24797/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[315, 2, 358, 367, 377, 29, 351],⟨areaIndex (1,2,7),true,(2907/31250)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[312, 32, 24, 21, 352, 341, 34],⟨areaIndex (2,7,9),true,(7113/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,0,1, true⟩,[313, 332, 49, 29, 325, 323],⟨areaIndex (0,1,8),false,(5507/8000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[312, 3, 26, 349, 32, 10, 42],⟨areaIndex (2,3,7),true,(112771/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,8, false⟩,[313, 4, 27, 350, 48, 19, 50],⟨areaIndex (2,7,8),true,(138427/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[8, 338, 20, 31, 4, 25, 351],⟨areaIndex (1,7,8),true,(115481/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[288, 37, 344, 2, 383, 19, 381],⟨areaIndex (0,1,7),true,(63669/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[289, 38, 345, 3, 289],⟨areaIndex (3,5,7),false,(294229/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[290, 338, 54, 34, 33, 19],⟨areaIndex (0,5,8),true,(30377/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,4,8, true⟩,[313, 333, 7, 347, 24, 335, 334],⟨areaIndex (4,7,8),true,(97417/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(97417/1000000)⟩, ⟨areaIndex (0,5,8),true,(30377/200000)⟩, ⟨areaIndex (3,5,7),false,(294229/500000)⟩,
   ⟨areaIndex (0,1,7),true,(63669/500000)⟩, ⟨areaIndex (1,7,8),true,(115481/1000000)⟩, ⟨areaIndex (2,7,8),true,(138427/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(112771/500000)⟩, ⟨areaIndex (0,1,8),false,(5507/8000)⟩, ⟨areaIndex (2,7,9),true,(7113/50000)⟩,
   ⟨areaIndex (1,2,7),true,(2907/31250)⟩, ⟨areaIndex (4,5,7),true,(24797/200000)⟩, ⟨areaIndex (7,8,9),true,(132831/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 8,1,5, true⟩,[313, 335, 337, 343, 50, 19, 18],⟨areaIndex (1,5,8),true,(373293/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[314, 336, 338, 344, 50, 17, 44],⟨areaIndex (2,5,8),true,(190233/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[315, 337, 339, 345, 43, 12, 336],⟨areaIndex (5,7,8),true,(5063/40000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[5, 0, 341, 343, 42, 43, 12],⟨areaIndex (1,2,8),true,(46547/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,3, false⟩,[6, 1, 342, 344, 54, 34],⟨areaIndex (1,3,8),true,(72919/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,9, false⟩,[7, 2, 343, 345, 43, 23, 37],⟨areaIndex (1,8,9),true,(144603/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[8, 3, 344, 346, 356, 49, 14],⟨areaIndex (2,8,9),true,(27581/200000)⟩⟩, .regular ⟨.polynomial 21,[11, 345],⟨areaIndex (1,3,5),true,(715331/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[13, 346],⟨areaIndex (2,3,5),true,(738277/1000000)⟩⟩, .regular ⟨.polynomial 23,[385, 10, 349],⟨areaIndex (0,3,5),true,(67577/200000)⟩⟩,
   .regular ⟨.polynomial 24,[387, 378, 22],⟨areaIndex (0,3,9),true,(365213/1000000)⟩⟩, .regular ⟨.polynomial 25,[380, 379, 22],⟨areaIndex (0,8,9),true,(318831/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(318831/1000000)⟩, ⟨areaIndex (0,3,9),true,(365213/1000000)⟩, ⟨areaIndex (0,3,5),true,(67577/200000)⟩,
   ⟨areaIndex (2,3,5),true,(738277/1000000)⟩, ⟨areaIndex (1,3,5),true,(715331/1000000)⟩, ⟨areaIndex (2,8,9),true,(27581/200000)⟩,
   ⟨areaIndex (1,8,9),true,(144603/1000000)⟩, ⟨areaIndex (1,3,8),true,(72919/500000)⟩, ⟨areaIndex (1,2,8),true,(46547/500000)⟩,
   ⟨areaIndex (5,7,8),true,(5063/40000)⟩, ⟨areaIndex (2,5,8),true,(190233/500000)⟩, ⟨areaIndex (1,5,8),true,(373293/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 26,[7, 38, 355],⟨areaIndex (1,3,4),true,(184733/500000)⟩⟩, .regular ⟨.polynomial 29,[41, 361, 23],⟨areaIndex (2,4,5),true,(162329/500000)⟩⟩,
   .regular ⟨.polynomial 31,[362, 22, 348],⟨areaIndex (2,5,9),true,(16413/50000)⟩⟩, .regular ⟨.polynomial 32,[358, 353, 15],⟨areaIndex (3,4,7),true,(283417/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[356, 354, 13],⟨areaIndex (3,5,7),true,(12503/40000)⟩⟩, .regular ⟨.polynomial 47,[404, 9, 402, 56, 350],⟨areaIndex (1,2,5),true,(93251/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[0, 368, 379, 9, 332],⟨areaIndex (1,2,3),true,(93229/1000000)⟩⟩, .regular ⟨.polynomial 2,[0, 34, 11, 369, 311],⟨areaIndex (1,3,9),true,(109449/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[12, 358, 50, 360, 22],⟨areaIndex (1,3,8),true,(145869/1000000)⟩⟩, .regular ⟨.polynomial 34,[12, 359, 27, 361, 23],⟨areaIndex (2,3,8),true,(76161/500000)⟩⟩,
   .regular ⟨.polynomial 44,[407, 13, 12, 4, 343],⟨areaIndex (0,2,5),true,(50581/500000)⟩⟩, .regular ⟨.polynomial 49,[0, 363, 13, 21, 315],⟨areaIndex (0,5,8),true,(152107/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(152107/1000000)⟩, ⟨areaIndex (0,2,5),true,(50581/500000)⟩, ⟨areaIndex (2,3,8),true,(76161/500000)⟩,
   ⟨areaIndex (1,3,8),true,(145869/1000000)⟩, ⟨areaIndex (1,3,9),true,(109449/1000000)⟩, ⟨areaIndex (1,2,3),true,(93229/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(93251/1000000)⟩, ⟨areaIndex (3,5,7),true,(12503/40000)⟩, ⟨areaIndex (3,4,7),true,(283417/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(16413/50000)⟩, ⟨areaIndex (2,4,5),true,(162329/500000)⟩, ⟨areaIndex (1,3,4),true,(184733/500000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 3,[6, 7, 16, 372, 316],⟨areaIndex (1,5,7),true,(105483/1000000)⟩⟩, .regular ⟨.polynomial 36,[40, 34, 10, 55, 375, 0, 317],⟨areaIndex (1,7,9),true,(24399/200000)⟩⟩,
   .regular ⟨.polynomial 45,[48, 374, 10, 3, 403, 12, 318],⟨areaIndex (0,4,7),true,(23923/250000)⟩⟩, .regular ⟨.polynomial 7,[14, 375, 11, 9, 383, 18, 41],⟨areaIndex (1,3,7),true,(25997/125000)⟩⟩,
   .regular ⟨.polynomial 46,[363, 18, 16, 373, 48, 368, 340],⟨areaIndex (0,4,8),true,(1431/12500)⟩⟩, .regular ⟨.polynomial 8,[10, 39, 20, 385, 11, 13, 350],⟨areaIndex (2,4,7),true,(53853/500000)⟩⟩,
   .regular ⟨.polynomial 38,[45, 0, 15, 14, 380, 40, 322],⟨areaIndex (4,7,9),true,(31399/200000)⟩⟩, .regular ⟨.polynomial 9,[23, 366, 49, 374, 11, 367, 343],⟨areaIndex (1,4,8),true,(65389/500000)⟩⟩,
   .regular ⟨.polynomial 10,[23, 367, 17, 375, 382, 368, 344],⟨areaIndex (2,4,8),true,(6623/50000)⟩⟩, .regular ⟨.polynomial 11,[378, 26, 19, 370, 24, 368, 46],⟨areaIndex (5,8,9),true,(33071/200000)⟩⟩,
   .regular ⟨.polynomial 40,[37, 411, 6],⟨areaIndex (0,1,3),true,(214157/500000)⟩⟩, .regular ⟨.polynomial 41,[411, 6, 378],⟨areaIndex (0,3,4),true,(939/3125)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(939/3125)⟩, ⟨areaIndex (0,1,3),true,(214157/500000)⟩, ⟨areaIndex (5,8,9),true,(33071/200000)⟩,
   ⟨areaIndex (2,4,8),true,(6623/50000)⟩, ⟨areaIndex (1,4,8),true,(65389/500000)⟩, ⟨areaIndex (4,7,9),true,(31399/200000)⟩,
   ⟨areaIndex (2,4,7),true,(53853/500000)⟩, ⟨areaIndex (0,4,8),true,(1431/12500)⟩, ⟨areaIndex (1,3,7),true,(25997/125000)⟩,
   ⟨areaIndex (0,4,7),true,(23923/250000)⟩, ⟨areaIndex (1,7,9),true,(24399/200000)⟩, ⟨areaIndex (1,5,7),true,(105483/1000000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 50,[412, 12, 376],⟨areaIndex (0,3,5),true,(338107/1000000)⟩⟩, .regular ⟨.polynomial 42,[10, 405, 6],⟨areaIndex (0,4,9),true,(345687/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[394, 13, 48],⟨areaIndex (1,4,5),true,(80617/250000)⟩⟩, .regular ⟨.polynomial 15,[14, 13, 373],⟨areaIndex (1,5,9),true,(160239/500000)⟩⟩,
   .regular ⟨.polynomial 16,[18, 7, 383],⟨areaIndex (2,3,4),true,(188891/500000)⟩⟩, .regular ⟨.polynomial 17,[11, 389, 51],⟨areaIndex (2,4,5),true,(324691/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[382, 379, 8],⟨areaIndex (3,5,9),true,(70271/200000)⟩⟩, .regular ⟨.polynomial 20,[2],⟨areaIndex (2,4,5),false,(311109/500000)⟩⟩,
   .regular ⟨.polynomial 20,[2],⟨areaIndex (2,3,4),false,(675309/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,3,9, true⟩,[377, 401, 18, 48, 34, 25, 387],⟨areaIndex (3,7,9),true,(89663/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,8,9, true⟩,[378, 402, 19, 49, 34, 40, 381],⟨areaIndex (7,8,9),true,(66473/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,4,5, false⟩,[54, 51, 416, 50, 421, 8, 383],⟨areaIndex (4,5,7),true,(124001/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(124001/1000000)⟩, ⟨areaIndex (7,8,9),true,(66473/500000)⟩, ⟨areaIndex (3,7,9),true,(89663/500000)⟩,
   ⟨areaIndex (2,3,4),false,(675309/1000000)⟩, ⟨areaIndex (2,4,5),false,(311109/500000)⟩, ⟨areaIndex (3,5,9),true,(70271/200000)⟩,
   ⟨areaIndex (2,4,5),true,(324691/1000000)⟩, ⟨areaIndex (2,3,4),true,(188891/500000)⟩, ⟨areaIndex (1,5,9),true,(160239/500000)⟩,
   ⟨areaIndex (1,4,5),true,(80617/250000)⟩, ⟨areaIndex (0,4,9),true,(345687/1000000)⟩, ⟨areaIndex (0,3,5),true,(338107/1000000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[373, 2, 416, 425, 435, 29, 409],⟨areaIndex (1,2,7),true,(93027/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[370, 32, 24, 21, 410, 399, 34],⟨areaIndex (2,7,9),true,(71207/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,0,1, true⟩,[371, 390, 49, 29, 383, 381],⟨areaIndex (0,1,8),false,(68831/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[370, 3, 26, 407, 32, 10, 42],⟨areaIndex (2,3,7),true,(361/1600)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,8, false⟩,[371, 4, 27, 408, 48, 19, 50],⟨areaIndex (2,7,8),true,(27703/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[8, 396, 20, 31, 4, 25, 409],⟨areaIndex (1,7,8),true,(23111/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[346, 37, 402, 2, 441, 19, 439],⟨areaIndex (0,1,7),true,(127381/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[347, 38, 403, 3, 347],⟨areaIndex (3,5,7),false,(4707/8000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[348, 396, 54, 34, 33, 19],⟨areaIndex (0,5,8),true,(761/5000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,4,8, true⟩,[371, 391, 7, 405, 24, 393, 392],⟨areaIndex (4,7,8),true,(6089/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,1,5, true⟩,[371, 393, 395, 401, 50, 19, 18],⟨areaIndex (1,5,8),true,(373657/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[372, 394, 396, 402, 50, 17, 44],⟨areaIndex (2,5,8),true,(23787/62500)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(23787/62500)⟩, ⟨areaIndex (1,5,8),true,(373657/1000000)⟩, ⟨areaIndex (4,7,8),true,(6089/62500)⟩,
   ⟨areaIndex (0,5,8),true,(761/5000)⟩, ⟨areaIndex (3,5,7),false,(4707/8000)⟩, ⟨areaIndex (0,1,7),true,(127381/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(23111/200000)⟩, ⟨areaIndex (2,7,8),true,(27703/200000)⟩, ⟨areaIndex (2,3,7),true,(361/1600)⟩,
   ⟨areaIndex (0,1,8),false,(68831/100000)⟩, ⟨areaIndex (2,7,9),true,(71207/500000)⟩, ⟨areaIndex (1,2,7),true,(93027/1000000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[373, 395, 397, 403, 43, 12, 394],⟨areaIndex (5,7,8),true,(63289/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[5, 0, 399, 401, 42, 43, 12],⟨areaIndex (1,2,8),true,(18621/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,3, false⟩,[6, 1, 400, 402, 54, 34],⟨areaIndex (1,3,8),true,(7297/50000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,9, false⟩,[7, 2, 401, 403, 43, 23, 37],⟨areaIndex (1,8,9),true,(144787/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[8, 3, 402, 404, 414, 49, 14],⟨areaIndex (2,8,9),true,(34499/250000)⟩⟩, .regular ⟨.polynomial 21,[11, 403],⟨areaIndex (1,3,5),true,(143081/200000)⟩⟩,
   .regular ⟨.polynomial 22,[13, 404],⟨areaIndex (2,3,5),true,(147673/200000)⟩⟩, .regular ⟨.polynomial 23,[443, 10, 407],⟨areaIndex (0,3,5),true,(1691/5000)⟩⟩,
   .regular ⟨.polynomial 24,[445, 436, 22],⟨areaIndex (0,3,9),true,(182663/500000)⟩⟩, .regular ⟨.polynomial 25,[438, 437, 22],⟨areaIndex (0,8,9),true,(159473/500000)⟩⟩,
   .regular ⟨.polynomial 26,[7, 38, 413],⟨areaIndex (1,3,4),true,(184859/500000)⟩⟩, .regular ⟨.polynomial 29,[41, 419, 23],⟨areaIndex (2,4,5),true,(324707/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(324707/1000000)⟩, ⟨areaIndex (1,3,4),true,(184859/500000)⟩, ⟨areaIndex (0,8,9),true,(159473/500000)⟩,
   ⟨areaIndex (0,3,9),true,(182663/500000)⟩, ⟨areaIndex (0,3,5),true,(1691/5000)⟩, ⟨areaIndex (2,3,5),true,(147673/200000)⟩,
   ⟨areaIndex (1,3,5),true,(143081/200000)⟩, ⟨areaIndex (2,8,9),true,(34499/250000)⟩, ⟨areaIndex (1,8,9),true,(144787/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(7297/50000)⟩, ⟨areaIndex (1,2,8),true,(18621/200000)⟩, ⟨areaIndex (5,7,8),true,(63289/500000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 31,[420, 22, 406],⟨areaIndex (2,5,9),true,(164207/500000)⟩⟩, .regular ⟨.polynomial 32,[416, 411, 15],⟨areaIndex (3,4,7),true,(8857/31250)⟩⟩,
   .regular ⟨.polynomial 33,[414, 412, 13],⟨areaIndex (3,5,7),true,(156289/500000)⟩⟩, .regular ⟨.polynomial 47,[462, 9, 460, 56, 408],⟨areaIndex (1,2,5),true,(46631/500000)⟩⟩,
   .regular ⟨.polynomial 48,[0, 426, 437, 9, 390],⟨areaIndex (1,2,3),true,(2331/25000)⟩⟩, .regular ⟨.polynomial 2,[0, 34, 11, 427, 369],⟨areaIndex (1,3,9),true,(54737/500000)⟩⟩,
   .regular ⟨.polynomial 43,[12, 416, 50, 418, 22],⟨areaIndex (1,3,8),true,(145951/1000000)⟩⟩, .regular ⟨.polynomial 34,[12, 417, 27, 419, 23],⟨areaIndex (2,3,8),true,(15237/100000)⟩⟩,
   .regular ⟨.polynomial 44,[465, 13, 12, 4, 401],⟨areaIndex (0,2,5),true,(101203/1000000)⟩⟩, .regular ⟨.polynomial 49,[0, 421, 13, 21, 373],⟨areaIndex (0,5,8),true,(152291/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[6, 7, 16, 430, 374],⟨areaIndex (1,5,7),true,(21099/200000)⟩⟩, .regular ⟨.polynomial 36,[40, 34, 10, 55, 433, 0, 375],⟨areaIndex (1,7,9),true,(122159/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(122159/1000000)⟩, ⟨areaIndex (1,5,7),true,(21099/200000)⟩, ⟨areaIndex (0,5,8),true,(152291/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(101203/1000000)⟩, ⟨areaIndex (2,3,8),true,(15237/100000)⟩, ⟨areaIndex (1,3,8),true,(145951/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(54737/500000)⟩, ⟨areaIndex (1,2,3),true,(2331/25000)⟩, ⟨areaIndex (1,2,5),true,(46631/500000)⟩,
   ⟨areaIndex (3,5,7),true,(156289/500000)⟩, ⟨areaIndex (3,4,7),true,(8857/31250)⟩, ⟨areaIndex (2,5,9),true,(164207/500000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 45,[48, 432, 10, 3, 461, 12, 376],⟨areaIndex (0,4,7),true,(5983/62500)⟩⟩, .regular ⟨.polynomial 7,[14, 433, 11, 9, 441, 18, 41],⟨areaIndex (1,3,7),true,(208101/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[421, 18, 16, 431, 48, 426, 398],⟨areaIndex (0,4,8),true,(114559/1000000)⟩⟩, .regular ⟨.polynomial 8,[10, 39, 20, 443, 11, 13, 408],⟨areaIndex (2,4,7),true,(107721/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[45, 0, 15, 14, 438, 40, 380],⟨areaIndex (4,7,9),true,(39267/250000)⟩⟩, .regular ⟨.polynomial 9,[23, 424, 49, 432, 11, 425, 401],⟨areaIndex (1,4,8),true,(3271/25000)⟩⟩,
   .regular ⟨.polynomial 10,[23, 425, 17, 433, 440, 426, 402],⟨areaIndex (2,4,8),true,(16561/125000)⟩⟩, .regular ⟨.polynomial 11,[436, 26, 19, 428, 24, 426, 46],⟨areaIndex (5,8,9),true,(41351/250000)⟩⟩,
   .regular ⟨.polynomial 40,[37, 469, 6],⟨areaIndex (0,1,3),true,(214241/500000)⟩⟩, .regular ⟨.polynomial 41,[469, 6, 436],⟨areaIndex (0,3,4),true,(300559/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[470, 12, 434],⟨areaIndex (0,3,5),true,(338291/1000000)⟩⟩, .regular ⟨.polynomial 42,[10, 463, 6],⟨areaIndex (0,4,9),true,(86449/250000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(86449/250000)⟩, ⟨areaIndex (0,3,5),true,(338291/1000000)⟩, ⟨areaIndex (0,3,4),true,(300559/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(214241/500000)⟩, ⟨areaIndex (5,8,9),true,(41351/250000)⟩, ⟨areaIndex (2,4,8),true,(16561/125000)⟩,
   ⟨areaIndex (1,4,8),true,(3271/25000)⟩, ⟨areaIndex (4,7,9),true,(39267/250000)⟩, ⟨areaIndex (2,4,7),true,(107721/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(114559/1000000)⟩, ⟨areaIndex (1,3,7),true,(208101/1000000)⟩, ⟨areaIndex (0,4,7),true,(5983/62500)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 14,[452, 13, 48],⟨areaIndex (1,4,5),true,(5039/15625)⟩⟩, .regular ⟨.polynomial 15,[14, 13, 431],⟨areaIndex (1,5,9),true,(160327/500000)⟩⟩,
   .regular ⟨.polynomial 16,[18, 7, 441],⟨areaIndex (2,3,4),true,(188929/500000)⟩⟩, .regular ⟨.polynomial 17,[11, 447, 51],⟨areaIndex (2,4,5),true,(162361/500000)⟩⟩,
   .regular ⟨.polynomial 18,[440, 437, 8],⟨areaIndex (3,5,9),true,(87851/250000)⟩⟩, .regular ⟨.polynomial 20,[2],⟨areaIndex (2,4,5),false,(311071/500000)⟩⟩,
   .regular ⟨.polynomial 20,[2],⟨areaIndex (2,3,4),false,(337639/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,3,9, true⟩,[435, 459, 18, 48, 34, 25, 445],⟨areaIndex (3,7,9),true,(179369/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,8,9, true⟩,[436, 460, 19, 49, 34, 40, 439],⟨areaIndex (7,8,9),true,(132993/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,4,5, false⟩,[54, 51, 474, 50, 479, 8, 441],⟨areaIndex (4,5,7),true,(15501/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[431, 2, 474, 483, 493, 29, 467],⟨areaIndex (1,2,7),true,(23257/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[428, 32, 24, 21, 468, 457, 34],⟨areaIndex (2,7,9),true,(35619/250000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(35619/250000)⟩, ⟨areaIndex (1,2,7),true,(23257/250000)⟩, ⟨areaIndex (4,5,7),true,(15501/125000)⟩,
   ⟨areaIndex (7,8,9),true,(132993/1000000)⟩, ⟨areaIndex (3,7,9),true,(179369/1000000)⟩, ⟨areaIndex (2,3,4),false,(337639/500000)⟩,
   ⟨areaIndex (2,4,5),false,(311071/500000)⟩, ⟨areaIndex (3,5,9),true,(87851/250000)⟩, ⟨areaIndex (2,4,5),true,(162361/500000)⟩,
   ⟨areaIndex (2,3,4),true,(188929/500000)⟩, ⟨areaIndex (1,5,9),true,(160327/500000)⟩, ⟨areaIndex (1,4,5),true,(5039/15625)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 8,0,1, true⟩,[429, 448, 49, 29, 441, 439],⟨areaIndex (0,1,8),false,(344143/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[428, 3, 26, 465, 32, 10, 42],⟨areaIndex (2,3,7),true,(225661/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,8, false⟩,[429, 4, 27, 466, 48, 19, 50],⟨areaIndex (2,7,8),true,(27709/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[8, 454, 20, 31, 4, 25, 467],⟨areaIndex (1,7,8),true,(57793/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[404, 37, 460, 2, 499, 19, 497],⟨areaIndex (0,1,7),true,(63699/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[405, 38, 461, 3, 405],⟨areaIndex (3,5,7),false,(588339/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[406, 454, 54, 34, 33, 19],⟨areaIndex (0,5,8),true,(152329/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,4,8, true⟩,[429, 449, 7, 463, 24, 451, 450],⟨areaIndex (4,7,8),true,(97427/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,1,5, true⟩,[429, 451, 453, 459, 50, 19, 18],⟨areaIndex (1,5,8),true,(373799/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[430, 452, 454, 460, 50, 17, 44],⟨areaIndex (2,5,8),true,(380647/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[431, 453, 455, 461, 43, 12, 452],⟨areaIndex (5,7,8),true,(126579/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[5, 0, 457, 459, 42, 43, 12],⟨areaIndex (1,2,8),true,(9311/100000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(9311/100000)⟩, ⟨areaIndex (5,7,8),true,(126579/1000000)⟩, ⟨areaIndex (2,5,8),true,(380647/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(373799/1000000)⟩, ⟨areaIndex (4,7,8),true,(97427/1000000)⟩, ⟨areaIndex (0,5,8),true,(152329/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(588339/1000000)⟩, ⟨areaIndex (0,1,7),true,(63699/500000)⟩, ⟨areaIndex (1,7,8),true,(57793/500000)⟩,
   ⟨areaIndex (2,7,8),true,(27709/200000)⟩, ⟨areaIndex (2,3,7),true,(225661/1000000)⟩, ⟨areaIndex (0,1,8),false,(344143/500000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,1,3, false⟩,[6, 1, 458, 460, 54, 34],⟨areaIndex (1,3,8),true,(7299/50000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,9, false⟩,[7, 2, 459, 461, 43, 23, 37],⟨areaIndex (1,8,9),true,(7243/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[8, 3, 460, 462, 472, 49, 14],⟨areaIndex (2,8,9),true,(138033/1000000)⟩⟩, .regular ⟨.polynomial 21,[11, 461],⟨areaIndex (1,3,5),true,(178859/250000)⟩⟩,
   .regular ⟨.polynomial 22,[13, 462],⟨areaIndex (2,3,5),true,(147679/200000)⟩⟩, .regular ⟨.polynomial 23,[501, 10, 465],⟨areaIndex (0,3,5),true,(338329/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[503, 494, 22],⟨areaIndex (0,3,9),true,(365369/1000000)⟩⟩, .regular ⟨.polynomial 25,[496, 495, 22],⟨areaIndex (0,8,9),true,(318993/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[7, 38, 471],⟨areaIndex (1,3,4),true,(18491/50000)⟩⟩, .regular ⟨.polynomial 29,[41, 477, 23],⟨areaIndex (2,4,5),true,(324729/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[478, 22, 464],⟨areaIndex (2,5,9),true,(82119/250000)⟩⟩, .regular ⟨.polynomial 32,[474, 469, 15],⟨areaIndex (3,4,7),true,(283427/1000000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(283427/1000000)⟩, ⟨areaIndex (2,5,9),true,(82119/250000)⟩, ⟨areaIndex (2,4,5),true,(324729/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(18491/50000)⟩, ⟨areaIndex (0,8,9),true,(318993/1000000)⟩, ⟨areaIndex (0,3,9),true,(365369/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(338329/1000000)⟩, ⟨areaIndex (2,3,5),true,(147679/200000)⟩, ⟨areaIndex (1,3,5),true,(178859/250000)⟩,
   ⟨areaIndex (2,8,9),true,(138033/1000000)⟩, ⟨areaIndex (1,8,9),true,(7243/50000)⟩, ⟨areaIndex (1,3,8),true,(7299/50000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 33,[472, 470, 13],⟨areaIndex (3,5,7),true,(312579/1000000)⟩⟩, .regular ⟨.polynomial 47,[520, 9, 518, 56, 466],⟨areaIndex (1,2,5),true,(93267/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[0, 484, 495, 9, 448],⟨areaIndex (1,2,3),true,(23311/250000)⟩⟩, .regular ⟨.polynomial 2,[0, 34, 11, 485, 427],⟨areaIndex (1,3,9),true,(109483/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[12, 474, 50, 476, 22],⟨areaIndex (1,3,8),true,(29197/200000)⟩⟩, .regular ⟨.polynomial 34,[12, 475, 27, 477, 23],⟨areaIndex (2,3,8),true,(15239/100000)⟩⟩,
   .regular ⟨.polynomial 44,[523, 13, 12, 4, 459],⟨areaIndex (0,2,5),true,(5061/50000)⟩⟩, .regular ⟨.polynomial 49,[0, 479, 13, 21, 431],⟨areaIndex (0,5,8),true,(152367/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[6, 7, 16, 488, 432],⟨areaIndex (1,5,7),true,(211/2000)⟩⟩, .regular ⟨.polynomial 36,[40, 34, 10, 55, 491, 0, 433],⟨areaIndex (1,7,9),true,(4889/40000)⟩⟩,
   .regular ⟨.polynomial 45,[48, 490, 10, 3, 519, 12, 434],⟨areaIndex (0,4,7),true,(1496/15625)⟩⟩, .regular ⟨.polynomial 7,[14, 491, 11, 9, 499, 18, 41],⟨areaIndex (1,3,7),true,(208149/1000000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(208149/1000000)⟩, ⟨areaIndex (0,4,7),true,(1496/15625)⟩, ⟨areaIndex (1,7,9),true,(4889/40000)⟩,
   ⟨areaIndex (1,5,7),true,(211/2000)⟩, ⟨areaIndex (0,5,8),true,(152367/1000000)⟩, ⟨areaIndex (0,2,5),true,(5061/50000)⟩,
   ⟨areaIndex (2,3,8),true,(15239/100000)⟩, ⟨areaIndex (1,3,8),true,(29197/200000)⟩, ⟨areaIndex (1,3,9),true,(109483/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(23311/250000)⟩, ⟨areaIndex (1,2,5),true,(93267/1000000)⟩, ⟨areaIndex (3,5,7),true,(312579/1000000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 46,[479, 18, 16, 489, 48, 484, 456],⟨areaIndex (0,4,8),true,(114591/1000000)⟩⟩, .regular ⟨.polynomial 8,[10, 39, 20, 501, 11, 13, 466],⟨areaIndex (2,4,7),true,(107727/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[45, 0, 15, 14, 496, 40, 438],⟨areaIndex (4,7,9),true,(157097/1000000)⟩⟩, .regular ⟨.polynomial 9,[23, 482, 49, 490, 11, 483, 459],⟨areaIndex (1,4,8),true,(26173/200000)⟩⟩,
   .regular ⟨.polynomial 10,[23, 483, 17, 491, 498, 484, 460],⟨areaIndex (2,4,8),true,(66249/500000)⟩⟩, .regular ⟨.polynomial 11,[494, 26, 19, 486, 24, 484, 46],⟨areaIndex (5,8,9),true,(10339/62500)⟩⟩,
   .regular ⟨.polynomial 40,[37, 527, 6],⟨areaIndex (0,1,3),true,(428547/1000000)⟩⟩, .regular ⟨.polynomial 41,[527, 6, 494],⟨areaIndex (0,3,4),true,(300591/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[528, 12, 492],⟨areaIndex (0,3,5),true,(338367/1000000)⟩⟩, .regular ⟨.polynomial 42,[10, 521, 6],⟨areaIndex (0,4,9),true,(345841/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[510, 13, 48],⟨areaIndex (1,4,5),true,(80627/250000)⟩⟩, .regular ⟨.polynomial 15,[14, 13, 489],⟨areaIndex (1,5,9),true,(12829/40000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (1,5,9),true,(12829/40000)⟩, ⟨areaIndex (1,4,5),true,(80627/250000)⟩, ⟨areaIndex (0,4,9),true,(345841/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(338367/1000000)⟩, ⟨areaIndex (0,3,4),true,(300591/1000000)⟩, ⟨areaIndex (0,1,3),true,(428547/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(10339/62500)⟩, ⟨areaIndex (2,4,8),true,(66249/500000)⟩, ⟨areaIndex (1,4,8),true,(26173/200000)⟩,
   ⟨areaIndex (4,7,9),true,(157097/1000000)⟩, ⟨areaIndex (2,4,7),true,(107727/1000000)⟩, ⟨areaIndex (0,4,8),true,(114591/1000000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 16,[18, 7, 499],⟨areaIndex (2,3,4),true,(11809/31250)⟩⟩, .regular ⟨.polynomial 17,[11, 505, 51],⟨areaIndex (2,4,5),true,(64947/200000)⟩⟩,
   .regular ⟨.polynomial 18,[498, 495, 8],⟨areaIndex (3,5,9),true,(5491/15625)⟩⟩, .regular ⟨.polynomial 20,[2],⟨areaIndex (2,4,5),false,(19441/31250)⟩⟩,
   .regular ⟨.polynomial 20,[2],⟨areaIndex (2,3,4),false,(135053/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,3,9, true⟩,[493, 517, 18, 48, 34, 25, 503],⟨areaIndex (3,7,9),true,(89693/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,8,9, true⟩,[494, 518, 19, 49, 34, 40, 497],⟨areaIndex (7,8,9),true,(133011/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,4,5, false⟩,[54, 51, 532, 50, 537, 8, 499],⟨areaIndex (4,5,7),true,(12401/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[485, 31, 23, 20, 525, 514, 33],⟨areaIndex (2,7,9),true,(57/400)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,0,1, true⟩,[486, 505, 48, 28, 498, 496],⟨areaIndex (0,1,8),false,(172069/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[485, 2, 25, 522, 31, 9, 41],⟨areaIndex (2,3,7),true,(9027/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,8, false⟩,[486, 3, 26, 523, 47, 18, 49],⟨areaIndex (2,7,8),true,(69279/500000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(69279/500000)⟩, ⟨areaIndex (2,3,7),true,(9027/40000)⟩, ⟨areaIndex (0,1,8),false,(172069/250000)⟩,
   ⟨areaIndex (2,7,9),true,(57/400)⟩, ⟨areaIndex (4,5,7),true,(12401/100000)⟩, ⟨areaIndex (7,8,9),true,(133011/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(89693/500000)⟩, ⟨areaIndex (2,3,4),false,(135053/200000)⟩, ⟨areaIndex (2,4,5),false,(19441/31250)⟩,
   ⟨areaIndex (3,5,9),true,(5491/15625)⟩, ⟨areaIndex (2,4,5),true,(64947/200000)⟩, ⟨areaIndex (2,3,4),true,(11809/31250)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[7, 511, 19, 30, 61, 24, 524],⟨areaIndex (1,7,8),true,(115597/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[461, 36, 517, 2, 556, 18, 554],⟨areaIndex (0,1,7),true,(25481/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,3, true⟩,[462, 37, 518, 3, 35, 491],⟨areaIndex (1,3,7),false,(257633/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,4, true⟩,[463, 38, 519, 4, 14, 11],⟨areaIndex (2,4,7),false,(152589/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[464, 39, 520, 5, 464],⟨areaIndex (3,5,7),false,(23533/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[465, 513, 55, 35, 34, 20],⟨areaIndex (0,5,8),true,(152383/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,4,8, true⟩,[488, 508, 9, 522, 25, 510, 509],⟨areaIndex (4,7,8),true,(24357/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[488, 510, 512, 518, 50, 17, 44],⟨areaIndex (2,5,8),true,(380669/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[489, 511, 513, 519, 43, 12, 510],⟨areaIndex (5,7,8),true,(6329/50000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,3, false⟩,[4, 0, 515, 517, 53, 33],⟨areaIndex (1,3,8),true,(36499/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[5, 1, 516, 518, 528, 47, 13],⟨areaIndex (2,8,9),true,(138047/1000000)⟩⟩, .regular ⟨.polynomial 21,[10, 517],⟨areaIndex (1,3,5),true,(715447/1000000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (1,3,5),true,(715447/1000000)⟩, ⟨areaIndex (2,8,9),true,(138047/1000000)⟩, ⟨areaIndex (1,3,8),true,(36499/250000)⟩,
   ⟨areaIndex (5,7,8),true,(6329/50000)⟩, ⟨areaIndex (2,5,8),true,(380669/1000000)⟩, ⟨areaIndex (4,7,8),true,(24357/250000)⟩,
   ⟨areaIndex (0,5,8),true,(152383/1000000)⟩, ⟨areaIndex (3,5,7),false,(23533/40000)⟩, ⟨areaIndex (2,4,7),false,(152589/500000)⟩,
   ⟨areaIndex (1,3,7),false,(257633/500000)⟩, ⟨areaIndex (0,1,7),true,(25481/200000)⟩, ⟨areaIndex (1,7,8),true,(115597/1000000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 22,[12, 518],⟨areaIndex (2,3,5),true,(92301/125000)⟩⟩, .regular ⟨.polynomial 51,[11, 558, 37],⟨areaIndex (0,1,3),true,(214277/500000)⟩⟩,
   .regular ⟨.polynomial 23,[558, 8, 522],⟨areaIndex (0,3,5),true,(338383/1000000)⟩⟩, .regular ⟨.polynomial 24,[560, 551, 21],⟨areaIndex (0,3,9),true,(182693/500000)⟩⟩,
   .regular ⟨.polynomial 25,[553, 552, 21],⟨areaIndex (0,8,9),true,(319011/1000000)⟩⟩, .regular ⟨.polynomial 26,[7, 37, 528],⟨areaIndex (1,3,4),true,(369861/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[478, 10, 526],⟨areaIndex (2,3,8),false,(433331/1000000)⟩⟩, .regular ⟨.polynomial 29,[41, 535, 23],⟨areaIndex (2,4,5),true,(324737/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[536, 23, 522],⟨areaIndex (2,5,9),true,(657/2000)⟩⟩, .regular ⟨.polynomial 32,[532, 527, 14],⟨areaIndex (3,4,7),true,(70857/250000)⟩⟩,
   .regular ⟨.polynomial 33,[530, 528, 13],⟨areaIndex (3,5,7),true,(15629/50000)⟩⟩, .regular ⟨.polynomial 47,[578, 11, 576, 56, 524],⟨areaIndex (1,2,5),true,(93269/1000000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(93269/1000000)⟩, ⟨areaIndex (3,5,7),true,(15629/50000)⟩, ⟨areaIndex (3,4,7),true,(70857/250000)⟩,
   ⟨areaIndex (2,5,9),true,(657/2000)⟩, ⟨areaIndex (2,4,5),true,(324737/1000000)⟩, ⟨areaIndex (2,3,8),false,(433331/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(369861/1000000)⟩, ⟨areaIndex (0,8,9),true,(319011/1000000)⟩, ⟨areaIndex (0,3,9),true,(182693/500000)⟩,
   ⟨areaIndex (0,3,5),true,(338383/1000000)⟩, ⟨areaIndex (0,1,3),true,(214277/500000)⟩, ⟨areaIndex (2,3,5),true,(92301/125000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.polynomial 48,[0, 542, 553, 11, 506],⟨areaIndex (1,2,3),true,(46623/500000)⟩⟩, .regular ⟨.polynomial 2,[0, 34, 13, 543, 485],⟨areaIndex (1,3,9),true,(109487/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[14, 532, 50, 534, 21],⟨areaIndex (1,3,8),true,(72999/500000)⟩⟩, .regular ⟨.polynomial 34,[14, 533, 28, 535, 22],⟨areaIndex (2,3,8),true,(76199/500000)⟩⟩,
   .regular ⟨.polynomial 44,[581, 15, 13, 4, 517],⟨areaIndex (0,2,5),true,(101227/1000000)⟩⟩, .regular ⟨.polynomial 49,[0, 537, 14, 21, 489],⟨areaIndex (0,5,8),true,(152399/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[6, 7, 18, 546, 490],⟨areaIndex (1,5,7),true,(52751/500000)⟩⟩, .regular ⟨.polynomial 53,[28, 27, 555, 32, 9],⟨areaIndex (1,2,7),false,(240379/500000)⟩⟩,
   .regular ⟨.polynomial 36,[41, 93, 11, 56, 550, 1, 492],⟨areaIndex (1,7,9),true,(489/4000)⟩⟩, .regular ⟨.polynomial 45,[49, 549, 11, 4, 578, 13, 493],⟨areaIndex (0,4,7),true,(383/4000)⟩⟩,
   .regular ⟨.polynomial 7,[16, 550, 12, 10, 558, 21, 42],⟨areaIndex (1,3,7),true,(26021/125000)⟩⟩, .regular ⟨.polynomial 54,[21, 551, 20, 96, 588, 36, 524],⟨areaIndex (0,2,7),true,(46619/500000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(46619/500000)⟩, ⟨areaIndex (1,3,7),true,(26021/125000)⟩, ⟨areaIndex (0,4,7),true,(383/4000)⟩,
   ⟨areaIndex (1,7,9),true,(489/4000)⟩, ⟨areaIndex (1,2,7),false,(240379/500000)⟩, ⟨areaIndex (1,5,7),true,(52751/500000)⟩,
   ⟨areaIndex (0,5,8),true,(152399/1000000)⟩, ⟨areaIndex (0,2,5),true,(101227/1000000)⟩, ⟨areaIndex (2,3,8),true,(76199/500000)⟩,
   ⟨areaIndex (1,3,8),true,(72999/500000)⟩, ⟨areaIndex (1,3,9),true,(109487/1000000)⟩, ⟨areaIndex (1,2,3),true,(46623/500000)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.polynomial 46,[539, 21, 19, 549, 50, 544, 516],⟨areaIndex (0,4,8),true,(22921/200000)⟩⟩, .regular ⟨.polynomial 8,[12, 41, 24, 561, 13, 15, 526],⟨areaIndex (2,4,7),true,(107729/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[47, 0, 17, 16, 556, 42, 498],⟨areaIndex (4,7,9),true,(39277/250000)⟩⟩, .regular ⟨.polynomial 9,[27, 542, 51, 550, 13, 543, 519],⟨areaIndex (1,4,8),true,(1047/8000)⟩⟩,
   .regular ⟨.polynomial 10,[27, 543, 19, 551, 558, 544, 520],⟨areaIndex (2,4,8),true,(66251/500000)⟩⟩, .regular ⟨.polynomial 11,[554, 30, 21, 546, 28, 544, 48],⟨areaIndex (5,8,9),true,(20679/125000)⟩⟩,
   .regular ⟨.polynomial 12,[6, 587, 43],⟨areaIndex (0,2,3),true,(411913/1000000)⟩⟩, .regular ⟨.polynomial 55,[7, 9, 5],⟨areaIndex (0,2,4),true,(296717/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[8, 581, 44],⟨areaIndex (0,2,8),true,(81199/250000)⟩⟩, .regular ⟨.polynomial 41,[589, 8, 556],⟨areaIndex (0,3,4),true,(60121/200000)⟩⟩,
   .regular ⟨.polynomial 50,[590, 16, 554],⟨areaIndex (0,3,5),true,(338399/1000000)⟩⟩, .regular ⟨.polynomial 57,[15, 571, 43],⟨areaIndex (1,2,4),false,(86617/125000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (1,2,4),false,(86617/125000)⟩, ⟨areaIndex (0,3,5),true,(338399/1000000)⟩, ⟨areaIndex (0,3,4),true,(60121/200000)⟩,
   ⟨areaIndex (0,2,8),true,(81199/250000)⟩, ⟨areaIndex (0,2,4),true,(296717/1000000)⟩, ⟨areaIndex (0,2,3),true,(411913/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(20679/125000)⟩, ⟨areaIndex (2,4,8),true,(66251/500000)⟩, ⟨areaIndex (1,4,8),true,(1047/8000)⟩,
   ⟨areaIndex (4,7,9),true,(39277/250000)⟩, ⟨areaIndex (2,4,7),true,(107729/1000000)⟩, ⟨areaIndex (0,4,8),true,(22921/200000)⟩] ++ state42

theorem steps43_checked : replay facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.polynomial 58,[21, 8, 559],⟨areaIndex (1,3,4),true,(369873/1000000)⟩⟩, .regular ⟨.polynomial 14,[573, 18, 53],⟨areaIndex (1,4,5),true,(20157/62500)⟩⟩,
   .regular ⟨.polynomial 16,[22, 9, 561],⟨areaIndex (2,3,4),true,(3779/10000)⟩⟩, .regular ⟨.polynomial 59,[511, 567, 28],⟨areaIndex (2,3,7),false,(25071/50000)⟩⟩,
   .regular ⟨.polynomial 60,[512, 24, 560],⟨areaIndex (2,5,8),false,(330801/500000)⟩⟩, .regular ⟨.polynomial 17,[15, 569, 57],⟨areaIndex (2,4,5),true,(324739/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[562, 559, 12],⟨areaIndex (3,5,9),true,(43929/125000)⟩⟩, .regular ⟨.polynomial 19,[42],⟨areaIndex (3,4,5),false,(32699/125000)⟩⟩,
   .regular ⟨.polynomial 20,[5],⟨areaIndex (2,4,5),false,(6221/10000)⟩⟩, .regular ⟨.polynomial 20,[3],⟨areaIndex (2,3,4),false,(675261/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,3,9, true⟩,[558, 582, 24, 56, 42, 32, 568],⟨areaIndex (3,7,9),true,(179393/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,4,5, false⟩,[61, 58, 596, 57, 601, 9, 563],⟨areaIndex (4,5,7),true,(124011/1000000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(124011/1000000)⟩, ⟨areaIndex (3,7,9),true,(179393/1000000)⟩, ⟨areaIndex (2,3,4),false,(675261/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(6221/10000)⟩, ⟨areaIndex (3,4,5),false,(32699/125000)⟩, ⟨areaIndex (3,5,9),true,(43929/125000)⟩,
   ⟨areaIndex (2,4,5),true,(324739/1000000)⟩, ⟨areaIndex (2,5,8),false,(330801/500000)⟩, ⟨areaIndex (2,3,7),false,(25071/50000)⟩,
   ⟨areaIndex (2,3,4),true,(3779/10000)⟩, ⟨areaIndex (1,4,5),true,(20157/62500)⟩, ⟨areaIndex (1,3,4),true,(369873/1000000)⟩] ++ state43

theorem steps44_checked : replay facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[553, 1, 596, 605, 615, 35, 589],⟨areaIndex (1,2,7),true,(93029/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[550, 38, 30, 26, 590, 579, 40],⟨areaIndex (2,7,9),true,(14251/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[549, 2, 31, 586, 37, 11, 49],⟨areaIndex (2,3,7),true,(225681/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,2, true⟩,[5, 574, 22, 35, 560, 559],⟨areaIndex (0,2,8),false,(752389/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,3, true⟩,[524, 41, 580, 1, 39, 553],⟨areaIndex (1,3,7),false,(8051/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,9, true⟩,[525, 42, 581, 2, 549, 547],⟨areaIndex (2,7,9),false,(127313/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[526, 43, 582, 3, 526],⟨areaIndex (3,5,7),false,(588319/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,9, false⟩,[527, 575, 59, 39, 551, 547],⟨areaIndex (3,8,9),false,(109909/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[11, 8, 584, 30, 11],⟨areaIndex (4,5,7),false,(421371/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[550, 572, 574, 580, 56, 15, 48],⟨areaIndex (2,5,8),true,(380677/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,4, false⟩,[3, 61, 576, 578, 12, 16, 32],⟨areaIndex (2,4,8),false,(393411/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,5,7, true⟩,[4, 62, 577, 579, 4],⟨areaIndex (5,7,8),false,(402319/1000000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (5,7,8),false,(402319/1000000)⟩, ⟨areaIndex (2,4,8),false,(393411/1000000)⟩, ⟨areaIndex (2,5,8),true,(380677/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(421371/1000000)⟩, ⟨areaIndex (3,8,9),false,(109909/250000)⟩, ⟨areaIndex (3,5,7),false,(588319/1000000)⟩,
   ⟨areaIndex (2,7,9),false,(127313/250000)⟩, ⟨areaIndex (1,3,7),false,(8051/15625)⟩, ⟨areaIndex (0,2,8),false,(752389/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(225681/1000000)⟩, ⟨areaIndex (2,7,9),true,(14251/100000)⟩, ⟨areaIndex (1,2,7),true,(93029/1000000)⟩] ++ state44

theorem steps45_checked : replay facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step :=
  [.support 61 ⟨areaIndex (1,2,3), areaIndex (1,2,7), areaIndex (2,3,7), (1156/625)⟩ [20, 40] ⟨areaIndex (1,2,3),false,(677527/1000000)⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (1,2,3),false,(677527/1000000)⟩] ++ state45

theorem steps46_checked : replay facts clauses state45 steps46 = some state46 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,3),false,(50397136809/62500000000)⟩, ⟨areaIndex (0,2,3),true,(411913/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(296717/1000000)⟩, ⟨areaIndex (0,2,4),false,(428696600697/500000000000)⟩, ⟨areaIndex (0,2,8),true,(81199/250000)⟩,
   ⟨areaIndex (0,2,8),false,(752389/1000000)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,9),false,(38560779/62500000)⟩,
   ⟨areaIndex (0,3,4),true,(60121/200000)⟩, ⟨areaIndex (0,3,5),true,(338399/1000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(22921/200000)⟩,
   ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(46623/500000)⟩,
   ⟨areaIndex (1,2,3),false,(677527/1000000)⟩, ⟨areaIndex (1,2,4),true,(93/1000)⟩, ⟨areaIndex (1,2,4),false,(86617/125000)⟩,
   ⟨areaIndex (1,2,5),true,(93269/1000000)⟩, ⟨areaIndex (1,2,7),true,(93029/1000000)⟩, ⟨areaIndex (1,2,7),false,(240379/500000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,3,4),true,(369873/1000000)⟩, ⟨areaIndex (1,3,4),false,(178861/200000)⟩,
   ⟨areaIndex (1,3,5),true,(715447/1000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,3,7),true,(26021/125000)⟩,
   ⟨areaIndex (1,3,7),false,(8051/15625)⟩, ⟨areaIndex (1,3,9),true,(109487/1000000)⟩, ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩,
   ⟨areaIndex (1,4,5),true,(20157/62500)⟩, ⟨areaIndex (1,4,5),false,(135963/200000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩,
   ⟨areaIndex (1,5,7),true,(52751/500000)⟩, ⟨areaIndex (1,7,9),true,(489/4000)⟩, ⟨areaIndex (2,3,4),true,(3779/10000)⟩,
   ⟨areaIndex (2,3,4),false,(675261/1000000)⟩, ⟨areaIndex (2,3,5),true,(92301/125000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (2,3,7),true,(225681/1000000)⟩, ⟨areaIndex (2,3,7),false,(25071/50000)⟩, ⟨areaIndex (2,3,8),false,(433331/1000000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,9),false,(123580509/250000000)⟩, ⟨areaIndex (2,4,5),false,(6221/10000)⟩,
   ⟨areaIndex (2,4,7),true,(107729/1000000)⟩, ⟨areaIndex (2,4,8),true,(66251/500000)⟩, ⟨areaIndex (2,4,8),false,(393411/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(380677/1000000)⟩, ⟨areaIndex (2,5,8),false,(330801/500000)⟩,
   ⟨areaIndex (2,5,9),true,(657/2000)⟩, ⟨areaIndex (2,7,9),true,(14251/100000)⟩, ⟨areaIndex (2,7,9),false,(127313/250000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (3,4,5),false,(32699/125000)⟩, ⟨areaIndex (3,4,7),true,(70857/250000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(15629/50000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,9),true,(43929/125000)⟩, ⟨areaIndex (3,5,9),false,(814107/1000000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,8,9),false,(109909/250000)⟩, ⟨areaIndex (4,5,7),true,(124011/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(421371/1000000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(39277/250000)⟩,
   ⟨areaIndex (4,7,9),false,(319599/500000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(6329/50000)⟩,
   ⟨areaIndex (5,7,8),false,(402319/1000000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩]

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
  have hsub : exported.all (state46.contains) = true := by decide +kernel
  intro e he
  exact hb47 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmppmpmpmpStage2
