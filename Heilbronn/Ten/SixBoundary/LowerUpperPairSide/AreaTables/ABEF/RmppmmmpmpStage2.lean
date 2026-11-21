module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage AB_EF/rmppmmmpmp-2 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmppmmmpmpStage2

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(721/1000)), ((21139/200000),(589857/1000000)), ((93/250),(881577/1000000)), ((83193/200000),(907/1000)), ((21139/200000),(135963/200000)), ((83193/200000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((105659/1000000),(562769/1000000)), ((212863/1000000),(183169/250000)), ((137607/500000),(907/1000)), ((101793/200000),(907/1000)), ((71/100),(1)), ((119863/1000000),(554451/1000000))]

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
   Bracket.fact (2,4,8) false, Bracket.fact (3,5,8) false, Bracket.fact (0,7,9) false,
   Bracket.fact (1,4,7) true, Bracket.fact (4,8,9) false, Bracket.fact (5,7,9) true,
   Bracket.fact (0,2,8) true, Bracket.fact (1,5,8) false, Bracket.fact (0,8,9) false,
   Bracket.fact (0,2,7) true, Bracket.fact (3,5,7) true, Bracket.fact (1,5,7) false,
   Bracket.fact (1,4,8) false, Bracket.fact (4,7,9) true, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(78532958113/100000000000)⟩, ⟨areaIndex (3,5,9),false,(814107/1000000)⟩, ⟨areaIndex (3,4,9),false,(347/500)⟩,
   ⟨areaIndex (3,4,5),false,(116807/200000)⟩, ⟨areaIndex (2,5,9),false,(208563943/250000000)⟩, ⟨areaIndex (2,4,5),false,(79765106967/100000000000)⟩,
   ⟨areaIndex (2,3,9),false,(123580509/250000000)⟩, ⟨areaIndex (2,3,5),false,(241351/250000)⟩, ⟨areaIndex (2,3,4),false,(173907727/200000000)⟩,
   ⟨areaIndex (1,5,9),false,(190581539689/200000000000)⟩, ⟨areaIndex (1,4,5),false,(135963/200000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (1,3,4),false,(178861/200000)⟩, ⟨areaIndex (1,2,5),false,(387941/500000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩,
   ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,2,3),false,(442486661/500000000)⟩, ⟨areaIndex (0,1,5),false,(519154970409/1000000000000)⟩,
   ⟨areaIndex (0,1,4),false,(327358359/500000000)⟩, ⟨areaIndex (0,1,3),false,(415356701/500000000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(279/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(279/1000)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(83193/200000)⟩,
   ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,5,9),true,(279/1000)⟩,
   ⟨areaIndex (1,5,8),true,(279/1000)⟩, ⟨areaIndex (1,5,7),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩,
   ⟨areaIndex (1,4,5),true,(279/1000)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(83193/200000)⟩,
   ⟨areaIndex (1,3,4),true,(164275547/500000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(93/1000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,5),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(279/1000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,4),true,(279/1000)⟩, ⟨areaIndex (0,2,8),true,(279/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩,
   ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,1,8),true,(279/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (78532958113/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,9) true false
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
   box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (116807/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (208563943/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (79765106967/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (190581539689/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,2,5) true false
      [((1),[2, 5]), ((-1),[1, 5])] (387941/500000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (442486661/500000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (327358359/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (415356701/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (83193/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (83193/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (3,4,5) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨1,3,4,5,9⟩

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨3,2,4,5,8⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨5,0,3,4,9⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨5,2,3,4,9⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨9,2,3,4,5⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .six 1 4 0 3 7 9

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .six 2 5 1 3 4 7

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .affine (0,3,7,9)

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .affine (2,3,4,8)

def clause10 : Clause := [(relation10.index facts true).getD []]

def terms11 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause11 : Clause := [(terms11.index facts).getD []]

theorem clause11_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause11).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms11 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms11,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms12 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause12 : Clause := [(terms12.index facts).getD []]

theorem clause12_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause12).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms12 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms12,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms13 : SignedPoly := [((1),[(0,5,9),(0,3,9)]), ((1156/625),[(0,5,9)]), ((1156/625),[(0,3,5)])]

def clause13 : Clause := [(terms13.index facts).getD []]

theorem clause13_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause13).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms13 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 9) (b := 3)
        (c := 4) (d := 5) (e := 0) (by decide +kernel)
      have he0 := UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (3,4,9) true hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((66/125) : ℝ)^2 ≤ sarea (W 9) (W 3) (W 4) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((66/125) : ℝ)^2 ≤ sarea (W 3) (W 4) (W 5) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (0,4,5) true hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((38/125) : ℝ)^2 ≤ sarea (W 4) (W 5) (W 0) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (66/125)) (v := (66/125))
        (w := (38/125)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms13,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms14 : SignedPoly := [((-1),[(2,5,9),(2,4,5)]), ((1156/625),[(2,5,9)]), ((-1156/625),[(2,4,9)])]

def clause14 : Clause := [(terms14.index facts).getD []]

theorem clause14_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause14).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms14 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 2) (b := 9)
        (c := 3) (d := 4) (e := 5) (by decide +kernel)
      have he0 := UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (2,3,9) false hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((38/125) : ℝ)^2 ≤ sarea (W 2) (W 9) (W 3) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (3,4,9) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((66/125) : ℝ)^2 ≤ sarea (W 9) (W 3) (W 4) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((66/125) : ℝ)^2 ≤ sarea (W 3) (W 4) (W 5) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (38/125)) (v := (66/125))
        (w := (66/125)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms14,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation15 : Relation := .fan (0,1,8) 7

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .fan (0,2,3) 7

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .fan (0,3,9) 7

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .fan (1,4,5) 7

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .fan (2,3,4) 8

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .fan (2,4,5) 7

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .fan (2,5,8) 7

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .fan (2,5,9) 7

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .six 0 7 2 3 4 5

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .six 4 8 2 3 5 9

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .six 1 7 2 3 5 9

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .six 5 8 2 3 4 9

def clause26 : Clause := [(relation26.index facts false).getD []]

def terms27 : SignedPoly := [((1),[(3,4,7),(2,3,4)]), ((-1023/1000),[(3,4,7)]), ((1023/1000),[(2,4,7)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 4) (b := 7) (c := 1) (d := 2) (e := 3) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms27,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation28 : Relation := .six 1 7 2 5 8 9

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .fan (0,1,3) 7

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .fan (0,1,4) 7

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .plucker ⟨4,2,3,5,9⟩

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .six 2 5 1 3 4 9

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .six 3 7 0 4 5 9

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .six 4 7 2 3 5 9

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .affine (0,1,4,7)

def clause35 : Clause := [(relation35.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   clause11_holds S hs,
   clause12_holds S hs,
   clause13_holds S hs,
   clause14_holds S hs,
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   clause27_holds S hs,
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[3, 26, 24],⟨areaIndex (4,5,8),false,(79607/200000)⟩⟩, .regular ⟨.polynomial 1,[46, 39, 44, 43, 12],⟨areaIndex (1,4,9),true,(5939/50000)⟩⟩,
   .regular ⟨.polynomial 2,[38, 26, 37, 28, 5],⟨areaIndex (2,3,8),true,(13833/125000)⟩⟩, .regular ⟨.polynomial 3,[38, 28, 37, 31, 11],⟨areaIndex (3,5,9),true,(81653/500000)⟩⟩,
   .regular ⟨.polynomial 4,[61, 0, 57, 32, 4],⟨areaIndex (0,3,5),true,(118457/1000000)⟩⟩, .regular ⟨.polynomial 5,[38, 1, 34, 33, 12],⟨areaIndex (4,5,9),true,(5113/40000)⟩⟩,
   .regular ⟨.polynomial 6,[40, 0, 35, 31, 7],⟨areaIndex (2,4,9),true,(110217/1000000)⟩⟩, .regular ⟨.polynomial 7,[66, 5, 58, 52, 65, 48, 25],⟨areaIndex (3,7,9),true,(25793/250000)⟩⟩,
   .regular ⟨.polynomial 8,[53, 38, 35, 57, 49, 43, 13],⟨areaIndex (1,3,7),true,(59667/500000)⟩⟩, .regular ⟨.polynomial 9,[68, 60, 1],⟨areaIndex (0,3,9),true,(72293/250000)⟩⟩,
   .regular ⟨.polynomial 10,[7, 41, 36],⟨areaIndex (2,3,4),true,(37083/125000)⟩⟩, .regular ⟨.polynomial 11,[39],⟨areaIndex (2,3,5),false,(721/1000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(721/1000)⟩, ⟨areaIndex (2,3,4),true,(37083/125000)⟩, ⟨areaIndex (0,3,9),true,(72293/250000)⟩,
   ⟨areaIndex (1,3,7),true,(59667/500000)⟩, ⟨areaIndex (3,7,9),true,(25793/250000)⟩, ⟨areaIndex (2,4,9),true,(110217/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(5113/40000)⟩, ⟨areaIndex (0,3,5),true,(118457/1000000)⟩, ⟨areaIndex (3,5,9),true,(81653/500000)⟩,
   ⟨areaIndex (2,3,8),true,(13833/125000)⟩, ⟨areaIndex (1,4,9),true,(5939/50000)⟩, ⟨areaIndex (4,5,8),false,(79607/200000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[1],⟨areaIndex (2,4,5),false,(87917/125000)⟩⟩, .regular ⟨.polynomial 12,[46],⟨areaIndex (2,3,4),false,(721/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[33, 5, 73, 79, 71, 56, 42],⟨areaIndex (4,5,7),true,(67323/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,5,8, true⟩,[34, 6, 74, 80, 69, 54, 39],⟨areaIndex (5,7,8),true,(113823/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,8, false⟩,[34, 57, 72, 81, 77, 63, 47],⟨areaIndex (2,7,8),true,(5971/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,3,9, true⟩,[35, 58, 73, 82, 7, 60, 42],⟨areaIndex (3,7,9),true,(73643/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[28, 3, 58, 59, 68, 7, 53],⟨areaIndex (2,3,7),true,(165043/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,9, false⟩,[29, 4, 59, 60, 65, 12, 48],⟨areaIndex (2,7,9),true,(151/1250)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,3,4, false⟩,[29, 40, 57, 60, 65, 48, 45],⟨areaIndex (3,4,7),true,(56767/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,2,5, false⟩,[7, 47, 52, 18, 9, 8],⟨areaIndex (2,5,8),false,(625289/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[0, 6, 5, 52, 89, 88, 86],⟨areaIndex (0,1,7),true,(15083/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, false⟩,[26, 45, 47, 49, 12, 58],⟨areaIndex (2,3,8),true,(28369/250000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(28369/250000)⟩, ⟨areaIndex (0,1,7),true,(15083/125000)⟩, ⟨areaIndex (2,5,8),false,(625289/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(56767/200000)⟩, ⟨areaIndex (2,7,9),true,(151/1250)⟩, ⟨areaIndex (2,3,7),true,(165043/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(73643/500000)⟩, ⟨areaIndex (2,7,8),true,(5971/50000)⟩, ⟨areaIndex (5,7,8),true,(113823/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(67323/500000)⟩, ⟨areaIndex (2,3,4),false,(721/1000)⟩, ⟨areaIndex (2,4,5),false,(87917/125000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[27, 46, 48, 50, 12, 11],⟨areaIndex (2,5,8),false,(301689/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,0,5, true⟩,[27, 46, 48, 51, 20, 82, 78],⟨areaIndex (0,5,8),true,(15167/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,1,7, true⟩,[28, 47, 49, 52, 17, 67, 63],⟨areaIndex (1,7,8),true,(6033/62500)⟩⟩, .support 13 ⟨areaIndex (0,5,9), areaIndex (0,3,9), areaIndex (0,3,5), (1156/625)⟩ [80, 42] ⟨areaIndex (0,3,5),true,(32053/200000)⟩,
   .support 14 ⟨areaIndex (2,5,9), areaIndex (2,4,5), areaIndex (2,4,9), (1156/625)⟩ [57, 15] ⟨areaIndex (2,4,9),true,(86453/500000)⟩, .regular ⟨.polynomial 15,[6, 81, 2],⟨areaIndex (0,1,8),true,(19387/62500)⟩⟩,
   .regular ⟨.polynomial 16,[92, 89, 11],⟨areaIndex (0,2,3),true,(351043/1000000)⟩⟩, .regular ⟨.polynomial 17,[90, 82, 13],⟨areaIndex (0,3,9),true,(166643/500000)⟩⟩,
   .regular ⟨.polynomial 18,[73, 72, 17],⟨areaIndex (1,4,5),true,(160323/500000)⟩⟩, .regular ⟨.polynomial 19,[9, 64, 59],⟨areaIndex (2,3,4),true,(74869/250000)⟩⟩,
   .regular ⟨.polynomial 20,[66, 64, 19],⟨areaIndex (2,4,5),true,(160323/500000)⟩⟩, .regular ⟨.polynomial 21,[65, 18, 19],⟨areaIndex (2,5,8),true,(326243/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(326243/1000000)⟩, ⟨areaIndex (2,4,5),true,(160323/500000)⟩, ⟨areaIndex (2,3,4),true,(74869/250000)⟩,
   ⟨areaIndex (1,4,5),true,(160323/500000)⟩, ⟨areaIndex (0,3,9),true,(166643/500000)⟩, ⟨areaIndex (0,2,3),true,(351043/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(19387/62500)⟩, ⟨areaIndex (2,4,9),true,(86453/500000)⟩, ⟨areaIndex (0,3,5),true,(32053/200000)⟩,
   ⟨areaIndex (1,7,8),true,(6033/62500)⟩, ⟨areaIndex (0,5,8),true,(15167/125000)⟩, ⟨areaIndex (2,5,8),false,(301689/500000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 22,[66, 16, 56],⟨areaIndex (2,5,9),true,(767/2500)⟩⟩, .regular ⟨.polynomial 2,[3, 61, 72, 63, 40],⟨areaIndex (2,3,8),true,(28481/250000)⟩⟩,
   .regular ⟨.polynomial 23,[4, 93, 66, 100, 3, 97, 26],⟨areaIndex (0,4,7),true,(4639/40000)⟩⟩, .regular ⟨.polynomial 8,[84, 69, 18, 88, 80, 74, 26],⟨areaIndex (1,3,7),true,(5439/40000)⟩⟩,
   .regular ⟨.polynomial 24,[75, 61, 3, 66, 74, 62, 41],⟨areaIndex (2,4,8),true,(93189/1000000)⟩⟩, .regular ⟨.polynomial 10,[3, 0, 67],⟨areaIndex (2,3,4),true,(300113/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[0],⟨areaIndex (2,4,5),false,(699887/1000000)⟩⟩, .regular ⟨.polynomial 12,[8],⟨areaIndex (2,3,4),false,(339677/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[63, 4, 103, 21, 101, 11, 72],⟨areaIndex (4,5,7),true,(72751/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,3, false⟩,[63, 86, 6, 22, 14, 95, 3],⟨areaIndex (2,3,7),true,(10489/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,3,9, true⟩,[64, 87, 7, 23, 14, 89, 71],⟨areaIndex (3,7,9),true,(161411/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[63, 1, 106, 109, 21, 11, 71],⟨areaIndex (5,7,8),true,(30721/250000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(30721/250000)⟩, ⟨areaIndex (3,7,9),true,(161411/1000000)⟩, ⟨areaIndex (2,3,7),true,(10489/62500)⟩,
   ⟨areaIndex (4,5,7),true,(72751/500000)⟩, ⟨areaIndex (2,3,4),false,(339677/500000)⟩, ⟨areaIndex (2,4,5),false,(699887/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(300113/1000000)⟩, ⟨areaIndex (2,4,8),true,(93189/1000000)⟩, ⟨areaIndex (1,3,7),true,(5439/40000)⟩,
   ⟨areaIndex (0,4,7),true,(4639/40000)⟩, ⟨areaIndex (2,3,8),true,(28481/250000)⟩, ⟨areaIndex (2,5,9),true,(767/2500)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 7,2,8, false⟩,[58, 3, 88, 89, 95, 7, 12],⟨areaIndex (2,7,8),true,(124933/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,9, false⟩,[59, 4, 89, 90, 95, 20, 12],⟨areaIndex (2,7,9),true,(133179/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[6, 76, 9, 12, 98, 10, 91],⟨areaIndex (1,7,8),true,(19779/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[26, 3, 2, 81, 118, 117, 21],⟨areaIndex (0,1,7),true,(31619/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[55, 74, 76, 78, 111, 13, 107],⟨areaIndex (0,7,8),true,(48329/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, false⟩,[56, 75, 77, 79, 11, 88],⟨areaIndex (2,3,8),true,(57013/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[57, 76, 78, 80, 42, 11],⟨areaIndex (2,5,8),false,(602829/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,0,5, true⟩,[57, 76, 78, 81, 27, 112, 108],⟨areaIndex (0,5,8),true,(63469/500000)⟩⟩,
   .support 14 ⟨areaIndex (2,5,9), areaIndex (2,4,5), areaIndex (2,4,9), (1156/625)⟩ [19, 13] ⟨areaIndex (2,4,9),true,(190707/1000000)⟩, .regular ⟨.polynomial 15,[5, 4, 6],⟨areaIndex (0,1,8),true,(322029/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[120, 117, 12],⟨areaIndex (0,2,3),true,(11057/31250)⟩⟩, .regular ⟨.polynomial 17,[118, 110, 12],⟨areaIndex (0,3,9),true,(347411/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(347411/1000000)⟩, ⟨areaIndex (0,2,3),true,(11057/31250)⟩, ⟨areaIndex (0,1,8),true,(322029/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(190707/1000000)⟩, ⟨areaIndex (0,5,8),true,(63469/500000)⟩, ⟨areaIndex (2,5,8),false,(602829/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(57013/500000)⟩, ⟨areaIndex (0,7,8),true,(48329/500000)⟩, ⟨areaIndex (0,1,7),true,(31619/250000)⟩,
   ⟨areaIndex (1,7,8),true,(19779/200000)⟩, ⟨areaIndex (2,7,9),true,(133179/1000000)⟩, ⟨areaIndex (2,7,8),true,(124933/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 18,[101, 100, 15],⟨areaIndex (1,4,5),true,(165751/500000)⟩⟩, .regular ⟨.polynomial 19,[7, 20, 87],⟨areaIndex (2,3,4),true,(60043/200000)⟩⟩,
   .regular ⟨.polynomial 20,[94, 92, 17],⟨areaIndex (2,4,5),true,(165751/500000)⟩⟩, .regular ⟨.polynomial 21,[93, 14, 15],⟨areaIndex (2,5,8),true,(340817/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[94, 14, 84],⟨areaIndex (2,5,9),true,(319179/1000000)⟩⟩, .regular ⟨.polynomial 2,[3, 89, 100, 91, 68],⟨areaIndex (2,3,8),true,(57021/500000)⟩⟩,
   .regular ⟨.polynomial 3,[101, 91, 100, 94, 22],⟨areaIndex (3,5,9),true,(209023/1000000)⟩⟩, .regular ⟨.polynomial 23,[5, 122, 95, 129, 4, 126, 55],⟨areaIndex (0,4,7),true,(117471/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[1, 116, 3, 28, 102, 108, 56],⟨areaIndex (1,7,9),true,(99151/1000000)⟩⟩, .regular ⟨.polynomial 8,[114, 99, 48, 118, 110, 104, 26],⟨areaIndex (1,3,7),true,(27329/200000)⟩⟩,
   .regular ⟨.polynomial 24,[105, 91, 5, 96, 104, 92, 71],⟨areaIndex (2,4,8),true,(94603/1000000)⟩⟩, .regular ⟨.polynomial 26,[96, 7, 14, 95, 105, 93, 27],⟨areaIndex (5,8,9),true,(89403/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(89403/500000)⟩, ⟨areaIndex (2,4,8),true,(94603/1000000)⟩, ⟨areaIndex (1,3,7),true,(27329/200000)⟩,
   ⟨areaIndex (1,7,9),true,(99151/1000000)⟩, ⟨areaIndex (0,4,7),true,(117471/1000000)⟩, ⟨areaIndex (3,5,9),true,(209023/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(57021/500000)⟩, ⟨areaIndex (2,5,9),true,(319179/1000000)⟩, ⟨areaIndex (2,5,8),true,(340817/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(165751/500000)⟩, ⟨areaIndex (2,3,4),true,(60043/200000)⟩, ⟨areaIndex (1,4,5),true,(165751/500000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 10,[6, 1, 98],⟨areaIndex (2,3,4),true,(60329/200000)⟩⟩, .support 27 ⟨areaIndex (3,4,7), areaIndex (2,3,4), areaIndex (2,4,7), (1023/1000)⟩ [52, 29] ⟨areaIndex (2,4,7),true,(19069/200000)⟩,
   .regular ⟨.polynomial 12,[1],⟨areaIndex (2,4,5),false,(139671/200000)⟩⟩, .regular ⟨.polynomial 12,[12],⟨areaIndex (2,3,4),false,(334249/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[95, 6, 135, 24, 133, 15, 104],⟨areaIndex (4,5,7),true,(148019/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,3, false⟩,[95, 118, 9, 25, 18, 127, 4],⟨areaIndex (2,3,7),true,(85177/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,3,9, true⟩,[96, 119, 10, 26, 18, 121, 103],⟨areaIndex (3,7,9),true,(41267/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[95, 1, 138, 141, 23, 15, 103],⟨areaIndex (5,7,8),true,(5023/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,8, false⟩,[90, 3, 120, 121, 127, 9, 16],⟨areaIndex (2,7,8),true,(127121/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,9, false⟩,[91, 4, 121, 122, 127, 24, 16],⟨areaIndex (2,7,9),true,(34327/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[27, 2, 1, 112, 149, 148, 24],⟨areaIndex (0,1,7),true,(32083/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[86, 105, 107, 109, 142, 15, 138],⟨areaIndex (0,7,8),true,(1514/15625)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(1514/15625)⟩, ⟨areaIndex (0,1,7),true,(32083/250000)⟩, ⟨areaIndex (2,7,9),true,(34327/250000)⟩,
   ⟨areaIndex (2,7,8),true,(127121/1000000)⟩, ⟨areaIndex (5,7,8),true,(5023/40000)⟩, ⟨areaIndex (3,7,9),true,(41267/250000)⟩,
   ⟨areaIndex (2,3,7),true,(85177/500000)⟩, ⟨areaIndex (4,5,7),true,(148019/1000000)⟩, ⟨areaIndex (2,3,4),false,(334249/500000)⟩,
   ⟨areaIndex (2,4,5),false,(139671/200000)⟩, ⟨areaIndex (2,4,7),true,(19069/200000)⟩, ⟨areaIndex (2,3,4),true,(60329/200000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,2,3, false⟩,[87, 106, 108, 110, 11, 119],⟨areaIndex (2,3,8),true,(11427/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[88, 107, 109, 111, 73, 10],⟨areaIndex (2,5,8),false,(120517/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,9, false⟩,[89, 108, 110, 112, 120, 29, 21],⟨areaIndex (2,8,9),true,(72287/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,1,7, true⟩,[89, 108, 110, 113, 17, 128, 18],⟨areaIndex (1,7,8),true,(12459/125000)⟩⟩,
   .support 14 ⟨areaIndex (2,5,9), areaIndex (2,4,5), areaIndex (2,4,9), (1156/625)⟩ [23, 13] ⟨areaIndex (2,4,9),true,(99333/500000)⟩, .regular ⟨.polynomial 15,[6, 5, 1],⟨areaIndex (0,1,8),true,(3249/10000)⟩⟩,
   .regular ⟨.polynomial 16,[152, 149, 12],⟨areaIndex (0,2,3),true,(178177/500000)⟩⟩, .regular ⟨.polynomial 17,[150, 142, 12],⟨areaIndex (0,3,9),true,(87767/250000)⟩⟩,
   .regular ⟨.polynomial 18,[133, 132, 15],⟨areaIndex (1,4,5),true,(334019/1000000)⟩⟩, .regular ⟨.polynomial 19,[8, 22, 119],⟨areaIndex (2,3,4),true,(301873/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[20, 124, 17],⟨areaIndex (2,4,5),true,(84091/250000)⟩⟩, .regular ⟨.polynomial 21,[125, 14, 15],⟨areaIndex (2,5,8),true,(10803/31250)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(10803/31250)⟩, ⟨areaIndex (2,4,5),true,(84091/250000)⟩, ⟨areaIndex (2,3,4),true,(301873/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(334019/1000000)⟩, ⟨areaIndex (0,3,9),true,(87767/250000)⟩, ⟨areaIndex (0,2,3),true,(178177/500000)⟩,
   ⟨areaIndex (0,1,8),true,(3249/10000)⟩, ⟨areaIndex (2,4,9),true,(99333/500000)⟩, ⟨areaIndex (1,7,8),true,(12459/125000)⟩,
   ⟨areaIndex (2,8,9),true,(72287/500000)⟩, ⟨areaIndex (2,5,8),false,(120517/200000)⟩, ⟨areaIndex (2,3,8),true,(11427/100000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 22,[126, 14, 116],⟨areaIndex (2,5,9),true,(80827/250000)⟩⟩, .regular ⟨.polynomial 2,[3, 121, 132, 123, 100],⟨areaIndex (2,3,8),true,(57153/500000)⟩⟩,
   .regular ⟨.polynomial 23,[4, 153, 126, 160, 3, 157, 86],⟨areaIndex (0,4,7),true,(14789/125000)⟩⟩, .regular ⟨.polynomial 28,[27, 147, 12, 139, 2, 11, 13],⟨areaIndex (1,7,9),true,(51693/500000)⟩⟩,
   .regular ⟨.polynomial 8,[145, 130, 79, 149, 141, 135, 25],⟨areaIndex (1,3,7),true,(27389/200000)⟩⟩, .regular ⟨.polynomial 24,[136, 122, 4, 127, 135, 123, 102],⟨areaIndex (2,4,8),true,(3803/40000)⟩⟩,
   .regular ⟨.polynomial 26,[127, 6, 13, 126, 136, 124, 26],⟨areaIndex (5,8,9),true,(184853/1000000)⟩⟩, .regular ⟨.polynomial 10,[5, 1, 129],⟨areaIndex (2,3,4),true,(302381/1000000)⟩⟩,
   .support 27 ⟨areaIndex (3,4,7), areaIndex (2,3,4), areaIndex (2,4,7), (1023/1000)⟩ [83, 28] ⟨areaIndex (2,4,7),true,(98357/1000000)⟩, .regular ⟨.polynomial 12,[1],⟨areaIndex (2,4,5),false,(697619/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[11],⟨areaIndex (2,3,4),false,(165909/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[126, 6, 166, 24, 164, 14, 135],⟨areaIndex (4,5,7),true,(37179/250000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(37179/250000)⟩, ⟨areaIndex (2,3,4),false,(165909/250000)⟩, ⟨areaIndex (2,4,5),false,(697619/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(98357/1000000)⟩, ⟨areaIndex (2,3,4),true,(302381/1000000)⟩, ⟨areaIndex (5,8,9),true,(184853/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(3803/40000)⟩, ⟨areaIndex (1,3,7),true,(27389/200000)⟩, ⟨areaIndex (1,7,9),true,(51693/500000)⟩,
   ⟨areaIndex (0,4,7),true,(14789/125000)⟩, ⟨areaIndex (2,3,8),true,(57153/500000)⟩, ⟨areaIndex (2,5,9),true,(80827/250000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 7,2,3, false⟩,[126, 149, 9, 25, 17, 158, 4],⟨areaIndex (2,3,7),true,(171449/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,3,9, true⟩,[127, 150, 10, 26, 17, 152, 134],⟨areaIndex (3,7,9),true,(33223/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[126, 1, 169, 172, 54, 14, 134],⟨areaIndex (5,7,8),true,(12613/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,8, false⟩,[121, 3, 151, 152, 158, 9, 15],⟨areaIndex (2,7,8),true,(127853/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,9, false⟩,[122, 4, 152, 153, 158, 23, 15],⟨areaIndex (2,7,9),true,(138961/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[27, 2, 1, 143, 180, 179, 23],⟨areaIndex (0,1,7),true,(12879/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[117, 136, 138, 140, 173, 15, 169],⟨areaIndex (0,7,8),true,(9703/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, false⟩,[118, 137, 139, 141, 11, 150],⟨areaIndex (2,3,8),true,(114387/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[119, 138, 140, 142, 104, 10],⟨areaIndex (2,5,8),false,(602467/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,9, false⟩,[120, 139, 141, 143, 151, 28, 20],⟨areaIndex (2,8,9),true,(146499/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,1,7, true⟩,[120, 139, 141, 144, 17, 159, 18],⟨areaIndex (1,7,8),true,(2507/25000)⟩⟩, .support 14 ⟨areaIndex (2,5,9), areaIndex (2,4,5), areaIndex (2,4,9), (1156/625)⟩ [22, 13] ⟨areaIndex (2,4,9),true,(50341/250000)⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(50341/250000)⟩, ⟨areaIndex (1,7,8),true,(2507/25000)⟩, ⟨areaIndex (2,8,9),true,(146499/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(602467/1000000)⟩, ⟨areaIndex (2,3,8),true,(114387/1000000)⟩, ⟨areaIndex (0,7,8),true,(9703/100000)⟩,
   ⟨areaIndex (0,1,7),true,(12879/100000)⟩, ⟨areaIndex (2,7,9),true,(138961/1000000)⟩, ⟨areaIndex (2,7,8),true,(127853/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(12613/100000)⟩, ⟨areaIndex (3,7,9),true,(33223/200000)⟩, ⟨areaIndex (2,3,7),true,(171449/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 15,[6, 5, 1],⟨areaIndex (0,1,8),true,(3261/10000)⟩⟩, .regular ⟨.polynomial 16,[183, 180, 12],⟨areaIndex (0,2,3),true,(357449/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[181, 173, 12],⟨areaIndex (0,3,9),true,(70423/200000)⟩⟩, .regular ⟨.polynomial 18,[164, 163, 15],⟨areaIndex (1,4,5),true,(83679/250000)⟩⟩,
   .regular ⟨.polynomial 19,[8, 22, 150],⟨areaIndex (2,3,4),true,(151231/500000)⟩⟩, .regular ⟨.polynomial 20,[20, 155, 17],⟨areaIndex (2,4,5),true,(340073/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[156, 14, 15],⟨areaIndex (2,5,8),true,(346983/1000000)⟩⟩, .regular ⟨.polynomial 22,[157, 14, 147],⟨areaIndex (2,5,9),true,(324961/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[3, 152, 163, 154, 131],⟨areaIndex (2,3,8),true,(143/1250)⟩⟩, .regular ⟨.polynomial 23,[4, 184, 157, 191, 3, 188, 117],⟨areaIndex (0,4,7),true,(59433/500000)⟩⟩,
   .regular ⟨.polynomial 28,[27, 178, 12, 170, 2, 11, 13],⟨areaIndex (1,7,9),true,(52619/500000)⟩⟩, .regular ⟨.polynomial 8,[176, 161, 110, 180, 172, 166, 25],⟨areaIndex (1,3,7),true,(13709/100000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(13709/100000)⟩, ⟨areaIndex (1,7,9),true,(52619/500000)⟩, ⟨areaIndex (0,4,7),true,(59433/500000)⟩,
   ⟨areaIndex (2,3,8),true,(143/1250)⟩, ⟨areaIndex (2,5,9),true,(324961/1000000)⟩, ⟨areaIndex (2,5,8),true,(346983/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(340073/1000000)⟩, ⟨areaIndex (2,3,4),true,(151231/500000)⟩, ⟨areaIndex (1,4,5),true,(83679/250000)⟩,
   ⟨areaIndex (0,3,9),true,(70423/200000)⟩, ⟨areaIndex (0,2,3),true,(357449/1000000)⟩, ⟨areaIndex (0,1,8),true,(3261/10000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 24,[167, 153, 4, 158, 166, 154, 133],⟨areaIndex (2,4,8),true,(2977/31250)⟩⟩, .regular ⟨.polynomial 26,[158, 6, 13, 157, 167, 155, 26],⟨areaIndex (5,8,9),true,(93563/500000)⟩⟩,
   .regular ⟨.polynomial 10,[5, 1, 160],⟨areaIndex (2,3,4),true,(37833/125000)⟩⟩, .support 27 ⟨areaIndex (3,4,7), areaIndex (2,3,4), areaIndex (2,4,7), (1023/1000)⟩ [114, 28] ⟨areaIndex (2,4,7),true,(49853/500000)⟩,
   .regular ⟨.polynomial 12,[1],⟨areaIndex (2,4,5),false,(87167/125000)⟩⟩, .regular ⟨.polynomial 12,[11],⟨areaIndex (2,3,4),false,(659927/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[157, 6, 197, 24, 195, 14, 166],⟨areaIndex (4,5,7),true,(148897/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,3, false⟩,[157, 180, 9, 25, 17, 189, 4],⟨areaIndex (2,3,7),true,(171807/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,3,9, true⟩,[158, 181, 10, 26, 17, 183, 165],⟨areaIndex (3,7,9),true,(83197/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[157, 1, 200, 203, 85, 14, 165],⟨areaIndex (5,7,8),true,(126279/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,8, false⟩,[152, 3, 182, 183, 189, 9, 15],⟨areaIndex (2,7,8),true,(25611/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,9, false⟩,[153, 4, 183, 184, 189, 23, 15],⟨areaIndex (2,7,9),true,(139557/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(139557/1000000)⟩, ⟨areaIndex (2,7,8),true,(25611/200000)⟩, ⟨areaIndex (5,7,8),true,(126279/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(83197/500000)⟩, ⟨areaIndex (2,3,7),true,(171807/1000000)⟩, ⟨areaIndex (4,5,7),true,(148897/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(659927/1000000)⟩, ⟨areaIndex (2,4,5),false,(87167/125000)⟩, ⟨areaIndex (2,4,7),true,(49853/500000)⟩,
   ⟨areaIndex (2,3,4),true,(37833/125000)⟩, ⟨areaIndex (5,8,9),true,(93563/500000)⟩, ⟨areaIndex (2,4,8),true,(2977/31250)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[27, 2, 1, 174, 211, 210, 23],⟨areaIndex (0,1,7),true,(64491/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[148, 167, 169, 171, 204, 15, 200],⟨areaIndex (0,7,8),true,(48559/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, false⟩,[149, 168, 170, 172, 11, 181],⟨areaIndex (2,3,8),true,(1788/15625)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[150, 169, 171, 173, 135, 10],⟨areaIndex (2,5,8),false,(301211/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,9, false⟩,[151, 170, 172, 174, 182, 28, 20],⟨areaIndex (2,8,9),true,(18399/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,1,7, true⟩,[151, 170, 172, 175, 17, 190, 18],⟨areaIndex (1,7,8),true,(25137/250000)⟩⟩,
   .support 14 ⟨areaIndex (2,5,9), areaIndex (2,4,5), areaIndex (2,4,9), (1156/625)⟩ [22, 13] ⟨areaIndex (2,4,9),true,(50611/250000)⟩, .regular ⟨.polynomial 15,[6, 5, 1],⟨areaIndex (0,1,8),true,(40831/125000)⟩⟩,
   .regular ⟨.polynomial 16,[214, 211, 12],⟨areaIndex (0,2,3),true,(357807/1000000)⟩⟩, .regular ⟨.polynomial 17,[212, 204, 12],⟨areaIndex (0,3,9),true,(176197/500000)⟩⟩,
   .regular ⟨.polynomial 18,[195, 194, 15],⟨areaIndex (1,4,5),true,(334897/1000000)⟩⟩, .regular ⟨.polynomial 19,[8, 22, 181],⟨areaIndex (2,3,4),true,(37837/125000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(37837/125000)⟩, ⟨areaIndex (1,4,5),true,(334897/1000000)⟩, ⟨areaIndex (0,3,9),true,(176197/500000)⟩,
   ⟨areaIndex (0,2,3),true,(357807/1000000)⟩, ⟨areaIndex (0,1,8),true,(40831/125000)⟩, ⟨areaIndex (2,4,9),true,(50611/250000)⟩,
   ⟨areaIndex (1,7,8),true,(25137/250000)⟩, ⟨areaIndex (2,8,9),true,(18399/125000)⟩, ⟨areaIndex (2,5,8),false,(301211/500000)⟩,
   ⟨areaIndex (2,3,8),true,(1788/15625)⟩, ⟨areaIndex (0,7,8),true,(48559/500000)⟩, ⟨areaIndex (0,1,7),true,(64491/500000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 20,[20, 186, 17],⟨areaIndex (2,4,5),true,(341603/1000000)⟩⟩, .regular ⟨.polynomial 21,[187, 14, 15],⟨areaIndex (2,5,8),true,(173667/500000)⟩⟩,
   .regular ⟨.polynomial 22,[188, 14, 178],⟨areaIndex (2,5,9),true,(325557/1000000)⟩⟩, .regular ⟨.polynomial 2,[3, 183, 194, 185, 162],⟨areaIndex (2,3,8),true,(114437/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[4, 215, 188, 222, 3, 219, 148],⟨areaIndex (0,4,7),true,(59547/500000)⟩⟩, .regular ⟨.polynomial 28,[27, 209, 12, 201, 2, 11, 13],⟨areaIndex (1,7,9),true,(26487/250000)⟩⟩,
   .regular ⟨.polynomial 8,[207, 192, 141, 211, 203, 197, 25],⟨areaIndex (1,3,7),true,(27429/200000)⟩⟩, .regular ⟨.polynomial 24,[198, 184, 4, 189, 197, 185, 164],⟨areaIndex (2,4,8),true,(23833/250000)⟩⟩,
   .regular ⟨.polynomial 26,[189, 6, 13, 188, 198, 186, 26],⟨areaIndex (5,8,9),true,(188479/1000000)⟩⟩, .regular ⟨.polynomial 10,[5, 1, 191],⟨areaIndex (2,3,4),true,(302769/1000000)⟩⟩,
   .support 27 ⟨areaIndex (3,4,7), areaIndex (2,3,4), areaIndex (2,4,7), (1023/1000)⟩ [145, 28] ⟨areaIndex (2,4,7),true,(20147/200000)⟩, .regular ⟨.polynomial 12,[1],⟨areaIndex (2,4,5),false,(697231/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(697231/1000000)⟩, ⟨areaIndex (2,4,7),true,(20147/200000)⟩, ⟨areaIndex (2,3,4),true,(302769/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(188479/1000000)⟩, ⟨areaIndex (2,4,8),true,(23833/250000)⟩, ⟨areaIndex (1,3,7),true,(27429/200000)⟩,
   ⟨areaIndex (1,7,9),true,(26487/250000)⟩, ⟨areaIndex (0,4,7),true,(59547/500000)⟩, ⟨areaIndex (2,3,8),true,(114437/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(325557/1000000)⟩, ⟨areaIndex (2,5,8),true,(173667/500000)⟩, ⟨areaIndex (2,4,5),true,(341603/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 12,[11],⟨areaIndex (2,3,4),false,(658397/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[188, 6, 228, 24, 226, 14, 197],⟨areaIndex (4,5,7),true,(931/6250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,3, false⟩,[188, 211, 9, 25, 17, 220, 4],⟨areaIndex (2,3,7),true,(8597/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,3,9, true⟩,[189, 212, 10, 26, 17, 214, 196],⟨areaIndex (3,7,9),true,(20811/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[188, 1, 231, 234, 116, 14, 196],⟨areaIndex (5,7,8),true,(126321/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,8, false⟩,[183, 3, 213, 214, 220, 9, 15],⟨areaIndex (2,7,8),true,(8007/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,9, false⟩,[184, 4, 214, 215, 220, 23, 15],⟨areaIndex (2,7,9),true,(69893/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[27, 2, 1, 205, 242, 241, 23],⟨areaIndex (0,1,7),true,(129069/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[179, 198, 200, 202, 235, 15, 231],⟨areaIndex (0,7,8),true,(19431/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, false⟩,[180, 199, 201, 203, 11, 212],⟨areaIndex (2,3,8),true,(114449/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[181, 200, 202, 204, 166, 10],⟨areaIndex (2,5,8),false,(301203/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,9, false⟩,[182, 201, 203, 205, 213, 28, 20],⟨areaIndex (2,8,9),true,(147459/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(147459/1000000)⟩, ⟨areaIndex (2,5,8),false,(301203/500000)⟩, ⟨areaIndex (2,3,8),true,(114449/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(19431/200000)⟩, ⟨areaIndex (0,1,7),true,(129069/1000000)⟩, ⟨areaIndex (2,7,9),true,(69893/500000)⟩,
   ⟨areaIndex (2,7,8),true,(8007/62500)⟩, ⟨areaIndex (5,7,8),true,(126321/1000000)⟩, ⟨areaIndex (3,7,9),true,(20811/125000)⟩,
   ⟨areaIndex (2,3,7),true,(8597/50000)⟩, ⟨areaIndex (4,5,7),true,(931/6250)⟩, ⟨areaIndex (2,3,4),false,(658397/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 8,1,7, true⟩,[182, 201, 203, 206, 17, 221, 18],⟨areaIndex (1,7,8),true,(2013/20000)⟩⟩, .support 14 ⟨areaIndex (2,5,9), areaIndex (2,4,5), areaIndex (2,4,9), (1156/625)⟩ [22, 13] ⟨areaIndex (2,4,9),true,(101417/500000)⟩,
   .regular ⟨.polynomial 15,[6, 5, 1],⟨areaIndex (0,1,8),true,(163437/500000)⟩⟩, .regular ⟨.polynomial 16,[245, 242, 12],⟨areaIndex (0,2,3),true,(17897/50000)⟩⟩,
   .regular ⟨.polynomial 17,[243, 235, 12],⟨areaIndex (0,3,9),true,(44061/125000)⟩⟩, .regular ⟨.polynomial 18,[226, 225, 15],⟨areaIndex (1,4,5),true,(4187/12500)⟩⟩,
   .regular ⟨.polynomial 19,[8, 22, 212],⟨areaIndex (2,3,4),true,(302781/1000000)⟩⟩, .regular ⟨.polynomial 20,[20, 217, 17],⟨areaIndex (2,4,5),true,(68539/200000)⟩⟩,
   .regular ⟨.polynomial 21,[218, 14, 15],⟨areaIndex (2,5,8),true,(347433/1000000)⟩⟩, .regular ⟨.polynomial 22,[219, 14, 209],⟨areaIndex (2,5,9),true,(162893/500000)⟩⟩,
   .regular ⟨.polynomial 2,[3, 214, 225, 216, 193],⟨areaIndex (2,3,8),true,(2289/20000)⟩⟩, .regular ⟨.polynomial 23,[4, 246, 219, 253, 3, 250, 179],⟨areaIndex (0,4,7),true,(23849/200000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(23849/200000)⟩, ⟨areaIndex (2,3,8),true,(2289/20000)⟩, ⟨areaIndex (2,5,9),true,(162893/500000)⟩,
   ⟨areaIndex (2,5,8),true,(347433/1000000)⟩, ⟨areaIndex (2,4,5),true,(68539/200000)⟩, ⟨areaIndex (2,3,4),true,(302781/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(4187/12500)⟩, ⟨areaIndex (0,3,9),true,(44061/125000)⟩, ⟨areaIndex (0,2,3),true,(17897/50000)⟩,
   ⟨areaIndex (0,1,8),true,(163437/500000)⟩, ⟨areaIndex (2,4,9),true,(101417/500000)⟩, ⟨areaIndex (1,7,8),true,(2013/20000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 28,[27, 240, 12, 232, 2, 11, 13],⟨areaIndex (1,7,9),true,(53147/500000)⟩⟩, .regular ⟨.polynomial 8,[238, 223, 172, 242, 234, 228, 25],⟨areaIndex (1,3,7),true,(68583/500000)⟩⟩,
   .regular ⟨.polynomial 24,[229, 215, 4, 220, 228, 216, 195],⟨areaIndex (2,4,8),true,(47679/500000)⟩⟩, .regular ⟨.polynomial 26,[220, 6, 13, 219, 229, 217, 26],⟨areaIndex (5,8,9),true,(94507/500000)⟩⟩,
   .regular ⟨.polynomial 10,[5, 1, 222],⟨areaIndex (2,3,4),true,(37851/125000)⟩⟩, .support 27 ⟨areaIndex (3,4,7), areaIndex (2,3,4), areaIndex (2,4,7), (1023/1000)⟩ [176, 28] ⟨areaIndex (2,4,7),true,(2529/25000)⟩,
   .regular ⟨.polynomial 12,[1],⟨areaIndex (2,4,5),false,(87149/125000)⟩⟩, .regular ⟨.polynomial 12,[11],⟨areaIndex (2,3,4),false,(131461/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[219, 6, 259, 24, 257, 14, 228],⟨areaIndex (4,5,7),true,(74493/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,3, false⟩,[219, 242, 9, 25, 17, 251, 4],⟨areaIndex (2,3,7),true,(85997/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,3,9, true⟩,[220, 243, 10, 26, 17, 245, 227],⟨areaIndex (3,7,9),true,(83263/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[219, 1, 262, 265, 147, 14, 227],⟨areaIndex (5,7,8),true,(126333/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(126333/1000000)⟩, ⟨areaIndex (3,7,9),true,(83263/500000)⟩, ⟨areaIndex (2,3,7),true,(85997/500000)⟩,
   ⟨areaIndex (4,5,7),true,(74493/500000)⟩, ⟨areaIndex (2,3,4),false,(131461/200000)⟩, ⟨areaIndex (2,4,5),false,(87149/125000)⟩,
   ⟨areaIndex (2,4,7),true,(2529/25000)⟩, ⟨areaIndex (2,3,4),true,(37851/125000)⟩, ⟨areaIndex (5,8,9),true,(94507/500000)⟩,
   ⟨areaIndex (2,4,8),true,(47679/500000)⟩, ⟨areaIndex (1,3,7),true,(68583/500000)⟩, ⟨areaIndex (1,7,9),true,(53147/500000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 7,2,8, false⟩,[214, 3, 244, 245, 251, 9, 15],⟨areaIndex (2,7,8),true,(128129/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,9, false⟩,[215, 4, 245, 246, 251, 23, 15],⟨areaIndex (2,7,9),true,(139871/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[27, 2, 1, 236, 273, 272, 23],⟨areaIndex (0,1,7),true,(25821/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[210, 229, 231, 233, 266, 15, 262],⟨areaIndex (0,7,8),true,(97179/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, false⟩,[211, 230, 232, 234, 11, 243],⟨areaIndex (2,3,8),true,(22891/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[212, 231, 233, 235, 197, 10],⟨areaIndex (2,5,8),false,(602399/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,9, false⟩,[213, 232, 234, 236, 244, 28, 20],⟨areaIndex (2,8,9),true,(147557/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,1,7, true⟩,[213, 232, 234, 237, 17, 252, 18],⟨areaIndex (1,7,8),true,(100699/1000000)⟩⟩,
   .support 14 ⟨areaIndex (2,5,9), areaIndex (2,4,5), areaIndex (2,4,9), (1156/625)⟩ [22, 13] ⟨areaIndex (2,4,9),true,(202983/1000000)⟩, .regular ⟨.polynomial 15,[6, 5, 1],⟨areaIndex (0,1,8),true,(326983/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[276, 273, 12],⟨areaIndex (0,2,3),true,(178997/500000)⟩⟩, .regular ⟨.polynomial 17,[274, 266, 12],⟨areaIndex (0,3,9),true,(176263/500000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(176263/500000)⟩, ⟨areaIndex (0,2,3),true,(178997/500000)⟩, ⟨areaIndex (0,1,8),true,(326983/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(202983/1000000)⟩, ⟨areaIndex (1,7,8),true,(100699/1000000)⟩, ⟨areaIndex (2,8,9),true,(147557/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(602399/1000000)⟩, ⟨areaIndex (2,3,8),true,(22891/200000)⟩, ⟨areaIndex (0,7,8),true,(97179/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(25821/200000)⟩, ⟨areaIndex (2,7,9),true,(139871/1000000)⟩, ⟨areaIndex (2,7,8),true,(128129/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 18,[257, 256, 15],⟨areaIndex (1,4,5),true,(167493/500000)⟩⟩, .regular ⟨.polynomial 19,[8, 22, 243],⟨areaIndex (2,3,4),true,(302813/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[20, 248, 17],⟨areaIndex (2,4,5),true,(171573/500000)⟩⟩, .regular ⟨.polynomial 21,[249, 14, 15],⟨areaIndex (2,5,8),true,(173731/500000)⟩⟩,
   .regular ⟨.polynomial 22,[250, 14, 240],⟨areaIndex (2,5,9),true,(325871/1000000)⟩⟩, .regular ⟨.polynomial 2,[3, 245, 256, 247, 224],⟨areaIndex (2,3,8),true,(14307/125000)⟩⟩,
   .regular ⟨.polynomial 23,[4, 277, 250, 284, 3, 281, 210],⟨areaIndex (0,4,7),true,(29827/250000)⟩⟩, .regular ⟨.polynomial 28,[27, 271, 12, 263, 2, 11, 13],⟨areaIndex (1,7,9),true,(53217/500000)⟩⟩,
   .regular ⟨.polynomial 8,[269, 254, 203, 273, 265, 259, 25],⟨areaIndex (1,3,7),true,(68587/500000)⟩⟩, .regular ⟨.polynomial 24,[260, 246, 4, 251, 259, 247, 226],⟨areaIndex (2,4,8),true,(95367/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[251, 6, 13, 250, 260, 248, 26],⟨areaIndex (5,8,9),true,(189361/1000000)⟩⟩, .regular ⟨.polynomial 10,[5, 1, 253],⟨areaIndex (2,3,4),true,(302823/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(302823/1000000)⟩, ⟨areaIndex (5,8,9),true,(189361/1000000)⟩, ⟨areaIndex (2,4,8),true,(95367/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(68587/500000)⟩, ⟨areaIndex (1,7,9),true,(53217/500000)⟩, ⟨areaIndex (0,4,7),true,(29827/250000)⟩,
   ⟨areaIndex (2,3,8),true,(14307/125000)⟩, ⟨areaIndex (2,5,9),true,(325871/1000000)⟩, ⟨areaIndex (2,5,8),true,(173731/500000)⟩,
   ⟨areaIndex (2,4,5),true,(171573/500000)⟩, ⟨areaIndex (2,3,4),true,(302813/1000000)⟩, ⟨areaIndex (1,4,5),true,(167493/500000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.support 27 ⟨areaIndex (3,4,7), areaIndex (2,3,4), areaIndex (2,4,7), (1023/1000)⟩ [207, 28] ⟨areaIndex (2,4,7),true,(101463/1000000)⟩, .regular ⟨.polynomial 12,[1],⟨areaIndex (2,4,5),false,(697177/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[11],⟨areaIndex (2,3,4),false,(328427/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[250, 6, 290, 24, 288, 14, 259],⟨areaIndex (4,5,7),true,(148997/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,3, false⟩,[250, 273, 9, 25, 17, 282, 4],⟨areaIndex (2,3,7),true,(10751/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,3,9, true⟩,[251, 274, 10, 26, 17, 276, 258],⟨areaIndex (3,7,9),true,(83271/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[250, 1, 293, 296, 178, 14, 258],⟨areaIndex (5,7,8),true,(126337/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,8, false⟩,[245, 3, 275, 276, 282, 9, 15],⟨areaIndex (2,7,8),true,(64067/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,9, false⟩,[246, 4, 276, 277, 282, 23, 15],⟨areaIndex (2,7,9),true,(139903/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[27, 2, 1, 267, 304, 303, 23],⟨areaIndex (0,1,7),true,(64561/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[241, 260, 262, 264, 297, 15, 293],⟨areaIndex (0,7,8),true,(97189/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, false⟩,[242, 261, 263, 265, 11, 274],⟨areaIndex (2,3,8),true,(114457/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(114457/1000000)⟩, ⟨areaIndex (0,7,8),true,(97189/1000000)⟩, ⟨areaIndex (0,1,7),true,(64561/500000)⟩,
   ⟨areaIndex (2,7,9),true,(139903/1000000)⟩, ⟨areaIndex (2,7,8),true,(64067/500000)⟩, ⟨areaIndex (5,7,8),true,(126337/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(83271/500000)⟩, ⟨areaIndex (2,3,7),true,(10751/62500)⟩, ⟨areaIndex (4,5,7),true,(148997/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(328427/500000)⟩, ⟨areaIndex (2,4,5),false,(697177/1000000)⟩, ⟨areaIndex (2,4,7),true,(101463/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[243, 262, 264, 266, 228, 10],⟨areaIndex (2,5,8),false,(602397/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,9, false⟩,[244, 263, 265, 267, 275, 28, 20],⟨areaIndex (2,8,9),true,(29519/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,1,7, true⟩,[244, 263, 265, 268, 17, 283, 18],⟨areaIndex (1,7,8),true,(100719/1000000)⟩⟩, .support 14 ⟨areaIndex (2,5,9), areaIndex (2,4,5), areaIndex (2,4,9), (1156/625)⟩ [22, 13] ⟨areaIndex (2,4,9),true,(203039/1000000)⟩,
   .regular ⟨.polynomial 15,[6, 5, 1],⟨areaIndex (0,1,8),true,(32703/100000)⟩⟩, .regular ⟨.polynomial 16,[307, 304, 12],⟨areaIndex (0,2,3),true,(5594/15625)⟩⟩,
   .regular ⟨.polynomial 17,[305, 297, 12],⟨areaIndex (0,3,9),true,(176271/500000)⟩⟩, .regular ⟨.polynomial 18,[288, 287, 15],⟨areaIndex (1,4,5),true,(334997/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[8, 22, 274],⟨areaIndex (2,3,4),true,(37853/125000)⟩⟩, .regular ⟨.polynomial 20,[20, 279, 17],⟨areaIndex (2,4,5),true,(17173/50000)⟩⟩,
   .regular ⟨.polynomial 21,[280, 14, 15],⟨areaIndex (2,5,8),true,(347471/1000000)⟩⟩, .regular ⟨.polynomial 22,[281, 14, 271],⟨areaIndex (2,5,9),true,(325903/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(325903/1000000)⟩, ⟨areaIndex (2,5,8),true,(347471/1000000)⟩, ⟨areaIndex (2,4,5),true,(17173/50000)⟩,
   ⟨areaIndex (2,3,4),true,(37853/125000)⟩, ⟨areaIndex (1,4,5),true,(334997/1000000)⟩, ⟨areaIndex (0,3,9),true,(176271/500000)⟩,
   ⟨areaIndex (0,2,3),true,(5594/15625)⟩, ⟨areaIndex (0,1,8),true,(32703/100000)⟩, ⟨areaIndex (2,4,9),true,(203039/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(100719/1000000)⟩, ⟨areaIndex (2,8,9),true,(29519/200000)⟩, ⟨areaIndex (2,5,8),false,(602397/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 23,[3, 307, 280, 314, 2, 311, 240],⟨areaIndex (0,4,7),true,(2387/20000)⟩⟩, .regular ⟨.polynomial 28,[26, 301, 11, 293, 1, 10, 12],⟨areaIndex (1,7,9),true,(10651/100000)⟩⟩,
   .regular ⟨.polynomial 8,[299, 284, 233, 303, 295, 289, 24],⟨areaIndex (1,3,7),true,(137177/1000000)⟩⟩, .regular ⟨.polynomial 24,[290, 276, 3, 281, 289, 277, 256],⟨areaIndex (2,4,8),true,(95371/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[16, 0, 282],⟨areaIndex (2,3,4),true,(75707/250000)⟩⟩, .support 27 ⟨areaIndex (3,4,7), areaIndex (2,3,4), areaIndex (2,4,7), (1023/1000)⟩ [236, 26] ⟨areaIndex (2,4,7),true,(25397/250000)⟩,
   .regular ⟨.polynomial 12,[1],⟨areaIndex (2,4,5),false,(174293/250000)⟩⟩, .regular ⟨.polynomial 12,[9],⟨areaIndex (2,3,4),false,(32827/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[279, 5, 319, 22, 317, 12, 288],⟨areaIndex (4,5,7),true,(74501/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,3, false⟩,[279, 302, 8, 23, 15, 311, 4],⟨areaIndex (2,3,7),true,(86013/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,3,9, true⟩,[280, 303, 9, 24, 15, 305, 287],⟨areaIndex (3,7,9),true,(166549/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[279, 1, 322, 325, 207, 12, 287],⟨areaIndex (5,7,8),true,(63169/500000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(63169/500000)⟩, ⟨areaIndex (3,7,9),true,(166549/1000000)⟩, ⟨areaIndex (2,3,7),true,(86013/500000)⟩,
   ⟨areaIndex (4,5,7),true,(74501/500000)⟩, ⟨areaIndex (2,3,4),false,(32827/50000)⟩, ⟨areaIndex (2,4,5),false,(174293/250000)⟩,
   ⟨areaIndex (2,4,7),true,(25397/250000)⟩, ⟨areaIndex (2,3,4),true,(75707/250000)⟩, ⟨areaIndex (2,4,8),true,(95371/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(137177/1000000)⟩, ⟨areaIndex (1,7,9),true,(10651/100000)⟩, ⟨areaIndex (0,4,7),true,(2387/20000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 7,2,8, false⟩,[274, 3, 304, 305, 311, 8, 13],⟨areaIndex (2,7,8),true,(16017/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,9, false⟩,[275, 4, 305, 306, 311, 21, 13],⟨areaIndex (2,7,9),true,(27983/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[25, 2, 1, 296, 333, 332, 21],⟨areaIndex (0,1,7),true,(12913/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[270, 289, 291, 293, 326, 14, 322],⟨areaIndex (0,7,8),true,(19439/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, false⟩,[271, 290, 292, 294, 11, 303],⟨areaIndex (2,3,8),true,(57229/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[272, 291, 293, 295, 257, 10],⟨areaIndex (2,5,8),false,(150599/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,1,7, true⟩,[272, 291, 293, 296, 15, 311, 16],⟨areaIndex (1,7,8),true,(10073/100000)⟩⟩, .support 14 ⟨areaIndex (2,5,9), areaIndex (2,4,5), areaIndex (2,4,9), (1156/625)⟩ [19, 12] ⟨areaIndex (2,4,9),true,(203059/1000000)⟩,
   .regular ⟨.polynomial 29,[291, 5, 331],⟨areaIndex (1,3,7),false,(76073/125000)⟩⟩, .regular ⟨.polynomial 30,[291, 6, 314],⟨areaIndex (0,4,7),false,(432587/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[7, 6, 3],⟨areaIndex (0,1,8),true,(65411/200000)⟩⟩, .regular ⟨.polynomial 16,[337, 334, 13],⟨areaIndex (0,2,3),true,(179013/500000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(179013/500000)⟩, ⟨areaIndex (0,1,8),true,(65411/200000)⟩, ⟨areaIndex (0,4,7),false,(432587/1000000)⟩,
   ⟨areaIndex (1,3,7),false,(76073/125000)⟩, ⟨areaIndex (2,4,9),true,(203059/1000000)⟩, ⟨areaIndex (1,7,8),true,(10073/100000)⟩,
   ⟨areaIndex (2,5,8),false,(150599/250000)⟩, ⟨areaIndex (2,3,8),true,(57229/500000)⟩, ⟨areaIndex (0,7,8),true,(19439/200000)⟩,
   ⟨areaIndex (0,1,7),true,(12913/100000)⟩, ⟨areaIndex (2,7,9),true,(27983/200000)⟩, ⟨areaIndex (2,7,8),true,(16017/125000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 18,[317, 316, 15],⟨areaIndex (1,4,5),true,(167501/500000)⟩⟩, .regular ⟨.polynomial 19,[8, 21, 303],⟨areaIndex (2,3,4),true,(302829/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[20, 308, 17],⟨areaIndex (2,4,5),true,(34359/100000)⟩⟩, .regular ⟨.polynomial 21,[309, 14, 15],⟨areaIndex (2,5,8),true,(173737/500000)⟩⟩,
   .regular ⟨.polynomial 22,[310, 14, 300],⟨areaIndex (2,5,9),true,(65183/200000)⟩⟩, .regular ⟨.polynomial 3,[316, 306, 315, 309, 21],⟨areaIndex (3,5,9),true,(216287/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[3, 307, 10, 310, 22],⟨areaIndex (4,5,9),true,(232301/1000000)⟩⟩, .regular ⟨.polynomial 23,[5, 338, 311, 345, 4, 342, 271],⟨areaIndex (0,4,7),true,(119367/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[329, 3, 309, 333, 327, 5, 272],⟨areaIndex (1,4,9),true,(228821/1000000)⟩⟩, .regular ⟨.polynomial 33,[342, 22, 2, 344, 338, 264, 299],⟨areaIndex (3,5,7),true,(132119/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[4, 28, 5, 265, 320, 25, 274],⟨areaIndex (4,7,9),true,(44499/250000)⟩⟩, .regular ⟨.polynomial 24,[322, 308, 6, 313, 321, 309, 288],⟨areaIndex (2,4,8),true,(95373/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(95373/1000000)⟩, ⟨areaIndex (4,7,9),true,(44499/250000)⟩, ⟨areaIndex (3,5,7),true,(132119/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(228821/1000000)⟩, ⟨areaIndex (0,4,7),true,(119367/1000000)⟩, ⟨areaIndex (4,5,9),true,(232301/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(216287/1000000)⟩, ⟨areaIndex (2,5,9),true,(65183/200000)⟩, ⟨areaIndex (2,5,8),true,(173737/500000)⟩,
   ⟨areaIndex (2,4,5),true,(34359/100000)⟩, ⟨areaIndex (2,3,4),true,(302829/1000000)⟩, ⟨areaIndex (1,4,5),true,(167501/500000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 26,[313, 8, 16, 312, 322, 310, 28],⟨areaIndex (5,8,9),true,(94799/500000)⟩⟩, .regular ⟨.polynomial 35,[22, 5, 330],⟨areaIndex (0,1,4),true,(341497/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[21, 2, 316],⟨areaIndex (2,3,4),true,(302831/1000000)⟩⟩, .support 27 ⟨areaIndex (3,4,7), areaIndex (2,3,4), areaIndex (2,4,7), (1023/1000)⟩ [270, 31] ⟨areaIndex (2,4,7),true,(4067/40000)⟩,
   .regular ⟨.polynomial 12,[1],⟨areaIndex (2,4,5),false,(697169/1000000)⟩⟩, .regular ⟨.polynomial 12,[14],⟨areaIndex (2,3,4),false,(65641/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[313, 39, 353, 27, 351, 17, 322],⟨areaIndex (4,5,7),true,(29801/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,3, false⟩,[313, 336, 11, 28, 19, 345, 4],⟨areaIndex (2,3,7),true,(17203/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[312, 0, 355, 358, 240, 16, 320],⟨areaIndex (5,7,8),true,(126339/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,1,5, false⟩,[307, 2, 337, 338, 307],⟨areaIndex (1,5,7),false,(43781/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,8, false⟩,[308, 3, 338, 339, 345, 10, 18],⟨areaIndex (2,7,8),true,(128137/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[29, 2, 0, 329, 366, 365, 24],⟨areaIndex (0,1,7),true,(64567/500000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(64567/500000)⟩, ⟨areaIndex (2,7,8),true,(128137/1000000)⟩, ⟨areaIndex (1,5,7),false,(43781/100000)⟩,
   ⟨areaIndex (5,7,8),true,(126339/1000000)⟩, ⟨areaIndex (2,3,7),true,(17203/100000)⟩, ⟨areaIndex (4,5,7),true,(29801/200000)⟩,
   ⟨areaIndex (2,3,4),false,(65641/100000)⟩, ⟨areaIndex (2,4,5),false,(697169/1000000)⟩, ⟨areaIndex (2,4,7),true,(4067/40000)⟩,
   ⟨areaIndex (2,3,4),true,(302831/1000000)⟩, ⟨areaIndex (0,1,4),true,(341497/1000000)⟩, ⟨areaIndex (5,8,9),true,(94799/500000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,3,5, true⟩,[30, 3, 1, 330, 288, 324],⟨areaIndex (3,5,7),false,(441967/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,4, false⟩,[304, 323, 325, 327, 7, 22],⟨areaIndex (2,4,8),false,(392649/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,3, true⟩,[304, 323, 325, 328, 8, 336],⟨areaIndex (2,3,8),false,(468023/1000000)⟩⟩, .support 14 ⟨areaIndex (2,5,9), areaIndex (2,4,5), areaIndex (2,4,9), (1156/625)⟩ [22, 10] ⟨areaIndex (2,4,9),true,(203067/1000000)⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(203067/1000000)⟩, ⟨areaIndex (2,3,8),false,(468023/1000000)⟩, ⟨areaIndex (2,4,8),false,(392649/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(441967/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(341497/1000000)⟩, ⟨areaIndex (0,1,4),false,(327358359/500000000)⟩, ⟨areaIndex (0,1,5),false,(519154970409/1000000000000)⟩,
   ⟨areaIndex (0,1,7),true,(64567/500000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(279/1000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(119367/1000000)⟩, ⟨areaIndex (0,4,7),false,(432587/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (1,2,5),true,(93/1000)⟩,
   ⟨areaIndex (1,2,5),false,(387941/500000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,3,4),true,(164275547/500000000)⟩,
   ⟨areaIndex (1,3,4),false,(178861/200000)⟩, ⟨areaIndex (1,3,5),true,(83193/200000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (1,3,7),true,(137177/1000000)⟩, ⟨areaIndex (1,3,7),false,(76073/125000)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩,
   ⟨areaIndex (1,4,5),true,(167501/500000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,4,9),true,(228821/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(93/1000)⟩, ⟨areaIndex (1,5,7),false,(43781/100000)⟩, ⟨areaIndex (2,3,4),true,(302831/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(65641/100000)⟩, ⟨areaIndex (2,3,5),true,(83193/200000)⟩, ⟨areaIndex (2,3,5),false,(721/1000)⟩,
   ⟨areaIndex (2,3,8),true,(57229/500000)⟩, ⟨areaIndex (2,3,8),false,(468023/1000000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,9),false,(123580509/250000000)⟩, ⟨areaIndex (2,4,5),true,(34359/100000)⟩, ⟨areaIndex (2,4,5),false,(697169/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(4067/40000)⟩, ⟨areaIndex (2,4,8),true,(95373/1000000)⟩, ⟨areaIndex (2,4,8),false,(392649/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(203067/1000000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(65183/200000)⟩,
   ⟨areaIndex (2,5,9),false,(208563943/250000000)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩, ⟨areaIndex (3,4,5),false,(116807/200000)⟩,
   ⟨areaIndex (3,4,7),true,(56767/200000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(279/1000)⟩,
   ⟨areaIndex (3,4,9),false,(347/500)⟩, ⟨areaIndex (3,5,7),true,(132119/1000000)⟩, ⟨areaIndex (3,5,7),false,(441967/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(216287/1000000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,5,7),true,(29801/200000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),false,(79607/200000)⟩,
   ⟨areaIndex (4,5,9),false,(78532958113/100000000000)⟩, ⟨areaIndex (4,7,9),true,(44499/250000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(94799/500000)⟩]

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
  have hsub : exported.all (state25.contains) = true := by decide +kernel
  intro e he
  exact hb26 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmppmmmpmpStage2
