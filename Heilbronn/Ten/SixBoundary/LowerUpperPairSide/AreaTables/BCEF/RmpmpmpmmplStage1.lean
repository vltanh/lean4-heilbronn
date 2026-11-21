module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage BC_EF/rmpmpmpmmpL-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmpmpmmplStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(158793/250000)), ((21139/200000),(201211/500000)), ((262367/500000),(881577/1000000)), ((606061/1000000),(907/1000)), ((21139/200000),(115187/250000)), ((606061/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((209057/500000),(174439/250000)), ((212863/1000000),(19859/40000)), ((9187/31250),(150123/250000)), ((129149/250000),(879663/1000000)), ((71/100),(1)), ((119863/1000000),(520151/1000000))]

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
   Bracket.fact (2,4,7) true, Bracket.fact (2,4,8) false, Bracket.fact (3,5,8) true,
   Bracket.fact (0,7,9) false, Bracket.fact (4,8,9) false, Bracket.fact (5,7,9) true,
   Bracket.fact (3,5,7) true, Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true,
   Bracket.fact (0,2,8) true, Bracket.fact (0,8,9) false, Bracket.fact (1,7,9) false,
   Bracket.fact (0,2,7) true, Bracket.fact (4,7,9) true, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,8),false,(17361127363/62500000000)⟩, ⟨areaIndex (3,5,9),false,(814107/1000000)⟩, ⟨areaIndex (3,4,9),false,(347/500)⟩,
   ⟨areaIndex (2,4,5),false,(626528955431/1000000000000)⟩, ⟨areaIndex (2,3,7),false,(19166199997/40000000000)⟩, ⟨areaIndex (2,3,5),false,(475599869/500000000)⟩,
   ⟨areaIndex (2,3,4),false,(855334373/1000000000)⟩, ⟨areaIndex (1,5,9),false,(189856471989/200000000000)⟩, ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩,
   ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩,
   ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,3,4),false,(82874830239/100000000000)⟩,
   ⟨areaIndex (0,2,4),false,(831135173573/1000000000000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(279/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(279/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(279/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,5,8),true,(279/1000)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(22101001067/125000000000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,4),true,(373471044569/1000000000000)⟩, ⟨areaIndex (1,8,9),true,(279/1000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,5,7),true,(47585531699/500000000000)⟩, ⟨areaIndex (1,3,9),true,(279/1000)⟩, ⟨areaIndex (1,3,8),true,(93/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(606061/1000000)⟩, ⟨areaIndex (1,3,4),true,(272338159/500000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (0,8,9),true,(279/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(279/1000)⟩, ⟨areaIndex (0,4,7),true,(167199273807/1000000000000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩,
   ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,8),true,(279/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩,
   ⟨areaIndex (0,1,9),true,(93/1000)⟩, ⟨areaIndex (0,1,8),true,(93/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(21139/200000)⟩, ⟨areaIndex (0,1,3),true,(17125169761/100000000000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,8) true false
      [((-1),[4, 11]), ((-1),[5, 10]), ((1),[4, 5]), ((1),[10])] (17361127363/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (626528955431/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,7) true false
      [((1),[9]), ((-1),[2, 9]), ((-1),[3, 8]), ((1),[2, 3])] (19166199997/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (475599869/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (855334373/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (189856471989/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (82874830239/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (831135173573/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,8) true true
      [((-1),[11]), ((1),[2, 11]), ((1),[3, 10]), ((-1),[2, 3])] (22101001067/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (373471044569/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,5,7) false true
      [((-1),[1, 9]), ((-1),[5, 8]), ((1),[1, 5])] (47585531699/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (606061/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (272338159/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,7) false true
      [((1),[4, 9]), ((-1),[0, 4]), ((-1),[8]), ((1),[0, 8])] (167199273807/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (21139/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (17125169761/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,2,4) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,4,9) 7

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .fan (1,5,9) 7

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .six 0 9 1 3 4 7

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .six 1 3 0 5 7 9

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .six 1 3 2 4 5 7

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .six 1 3 2 4 7 9

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 1 3 2 5 7 8

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 2 4 0 1 3 7

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 2 7 3 4 5 9

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 3 5 0 4 8 9

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 3 9 2 4 5 7

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 4 8 1 3 5 9

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 4 8 2 3 5 9

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 4 9 0 3 5 8

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 8 9 2 3 4 5

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .affine (0,3,4,8)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (0,3,5,8)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (0,3,7,9)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (0,5,7,9)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (1,2,3,7)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (1,2,4,7)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (2,3,4,8)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (2,4,5,7)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (2,5,7,8)

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (3,5,7,8)

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (3,5,8,9)

def clause28 : Clause := [(relation28.index facts false).getD []]

def terms29 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms30 : SignedPoly := [((1),[(4,5,7),(4,5,8)]), ((-1023/1000),[(4,5,7)]), ((1023/1000),[(5,7,8)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 7) (c := 9) (d := 8) (e := 4) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms31 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause31 : Clause := [(terms31.index facts).getD []]

theorem clause31_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause31).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms31 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms31,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms32 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms33 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms34 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms34 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms34,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation35 : Relation := .fan (0,3,5) 8

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .fan (0,8,9) 7

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .fan (1,2,4) 7

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .fan (1,8,9) 7

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .fan (3,4,7) 8

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .fan (3,4,9) 8

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .fan (3,5,7) 8

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .plucker ⟨3,2,4,8,9⟩

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .plucker ⟨4,1,2,3,8⟩

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .plucker ⟨5,1,2,3,7⟩

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .six 2 4 0 3 5 8

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .six 2 5 1 3 4 7

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .six 4 7 2 3 5 9

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .affine (3,4,8,9)

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .fan (3,5,9) 8

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .fan (1,2,3) 7

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .fan (1,3,9) 7

def clause52 : Clause := [(relation52.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   clause29_holds S hbox hs,
   clause30_holds S hs,
   clause31_holds S hs,
   clause32_holds S hs,
   clause33_holds S hs,
   clause34_holds S hs,
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[59, 53, 34],⟨areaIndex (0,2,4),true,(353199/1000000)⟩⟩, .regular ⟨.polynomial 1,[54, 52, 19],⟨areaIndex (0,4,9),true,(353199/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[44, 43, 18],⟨areaIndex (1,5,9),true,(281171/1000000)⟩⟩, .regular ⟨.polynomial 3,[42, 36, 41, 37, 6],⟨areaIndex (2,3,7),true,(39613/250000)⟩⟩,
   .regular ⟨.polynomial 4,[43, 35, 40, 39, 9],⟨areaIndex (2,4,9),true,(68411/500000)⟩⟩, .regular ⟨.polynomial 5,[52, 56, 31, 65, 50, 3, 17],⟨areaIndex (1,4,7),true,(139047/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[22, 71, 57, 52, 58, 51, 14],⟨areaIndex (0,5,7),true,(139553/1000000)⟩⟩, .regular ⟨.polynomial 7,[42, 52, 40, 54, 41, 53, 17],⟨areaIndex (4,5,7),true,(191593/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[42, 51, 37, 55, 3, 53, 18],⟨areaIndex (4,7,9),true,(16089/125000)⟩⟩, .regular ⟨.polynomial 9,[42, 53, 39, 55, 41, 54, 19],⟨areaIndex (5,7,8),true,(26213/200000)⟩⟩,
   .regular ⟨.polynomial 10,[75, 44, 55, 9, 72, 49, 19],⟨areaIndex (0,3,7),true,(26907/250000)⟩⟩, .regular ⟨.polynomial 11,[38, 40, 33, 45, 35, 44, 15],⟨areaIndex (4,5,9),true,(126353/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(126353/1000000)⟩, ⟨areaIndex (0,3,7),true,(26907/250000)⟩, ⟨areaIndex (5,7,8),true,(26213/200000)⟩,
   ⟨areaIndex (4,7,9),true,(16089/125000)⟩, ⟨areaIndex (4,5,7),true,(191593/1000000)⟩, ⟨areaIndex (0,5,7),true,(139553/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(139047/1000000)⟩, ⟨areaIndex (2,4,9),true,(68411/500000)⟩, ⟨areaIndex (2,3,7),true,(39613/250000)⟩,
   ⟨areaIndex (1,5,9),true,(281171/1000000)⟩, ⟨areaIndex (0,4,9),true,(353199/1000000)⟩, ⟨areaIndex (0,2,4),true,(353199/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[29, 68, 62, 39, 10, 35, 13],⟨areaIndex (0,4,8),true,(104091/1000000)⟩⟩, .regular ⟨.polynomial 13,[5, 49, 46, 37, 47, 35, 16],⟨areaIndex (3,7,9),true,(111267/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[60, 31, 11, 39, 57, 33, 15],⟨areaIndex (1,4,8),true,(5329/40000)⟩⟩, .regular ⟨.polynomial 15,[53, 32, 46, 40, 51, 34, 16],⟨areaIndex (2,4,8),true,(4871/40000)⟩⟩,
   .regular ⟨.polynomial 16,[72, 33, 39, 14, 71, 4, 18],⟨areaIndex (0,5,8),true,(2033/20000)⟩⟩, .regular ⟨.polynomial 17,[44, 45, 52, 37, 55, 34, 23],⟨areaIndex (5,8,9),true,(23181/200000)⟩⟩,
   .regular ⟨.polynomial 18,[73, 5, 43],⟨areaIndex (0,3,4),true,(290091/1000000)⟩⟩, .regular ⟨.polynomial 19,[74, 2, 42],⟨areaIndex (0,3,5),true,(5753/20000)⟩⟩,
   .regular ⟨.polynomial 20,[9, 71, 6],⟨areaIndex (0,3,9),true,(62379/200000)⟩⟩, .regular ⟨.polynomial 21,[14, 72, 37],⟨areaIndex (0,5,9),true,(325553/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[71, 67, 18],⟨areaIndex (1,2,3),true,(86113/250000)⟩⟩, .regular ⟨.polynomial 23,[72, 17, 57],⟨areaIndex (1,2,4),true,(325047/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(325047/1000000)⟩, ⟨areaIndex (1,2,3),true,(86113/250000)⟩, ⟨areaIndex (0,5,9),true,(325553/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(62379/200000)⟩, ⟨areaIndex (0,3,5),true,(5753/20000)⟩, ⟨areaIndex (0,3,4),true,(290091/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(23181/200000)⟩, ⟨areaIndex (0,5,8),true,(2033/20000)⟩, ⟨areaIndex (2,4,8),true,(4871/40000)⟩,
   ⟨areaIndex (1,4,8),true,(5329/40000)⟩, ⟨areaIndex (3,7,9),true,(111267/1000000)⟩, ⟨areaIndex (0,4,8),true,(104091/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[61, 8, 49],⟨areaIndex (2,3,4),true,(391583/1000000)⟩⟩, .regular ⟨.polynomial 25,[59, 58, 17],⟨areaIndex (2,4,5),true,(377593/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[59, 56, 16],⟨areaIndex (2,5,8),true,(63413/200000)⟩⟩, .regular ⟨.polynomial 27,[50, 48, 17],⟨areaIndex (3,5,7),true,(63413/200000)⟩⟩,
   .regular ⟨.polynomial 28,[51, 48, 10],⟨areaIndex (3,5,9),true,(60381/200000)⟩⟩, .regular ⟨.polynomial 29,[56],⟨areaIndex (3,5,9),false,(787137/1000000)⟩⟩,
   .support 30 ⟨areaIndex (4,5,7), areaIndex (4,5,8), areaIndex (5,7,8), (1023/1000)⟩ [22, 30] ⟨areaIndex (5,7,8),true,(139569/1000000)⟩, .regular ⟨.polynomial 31,[8],⟨areaIndex (1,2,5),true,(86113/250000)⟩⟩,
   .regular ⟨.polynomial 32,[59],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 33,[8],⟨areaIndex (2,4,5),false,(608417/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[8],⟨areaIndex (2,3,4),false,(622407/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[50, 69, 88, 94, 14, 71, 59],⟨areaIndex (3,7,9),true,(27661/200000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(27661/200000)⟩, ⟨areaIndex (2,3,4),false,(622407/1000000)⟩, ⟨areaIndex (2,4,5),false,(608417/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(86113/250000)⟩, ⟨areaIndex (5,7,8),true,(139569/1000000)⟩,
   ⟨areaIndex (3,5,9),false,(787137/1000000)⟩, ⟨areaIndex (3,5,9),true,(60381/200000)⟩, ⟨areaIndex (3,5,7),true,(63413/200000)⟩,
   ⟨areaIndex (2,5,8),true,(63413/200000)⟩, ⟨areaIndex (2,4,5),true,(377593/1000000)⟩, ⟨areaIndex (2,3,4),true,(391583/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[50, 61, 23, 91, 98, 81, 30],⟨areaIndex (1,7,8),true,(98167/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[50, 60, 20, 92, 94, 73, 68],⟨areaIndex (2,8,9),true,(112653/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[50, 2, 89, 27, 104, 15, 86],⟨areaIndex (1,2,7),true,(30677/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[49, 35, 84, 0, 103, 38, 20],⟨areaIndex (0,4,7),true,(34293/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[50, 36, 85, 1, 101, 98, 95],⟨areaIndex (0,7,8),true,(4717/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,1,4, true⟩,[51, 37, 86, 2, 17, 88],⟨areaIndex (1,4,7),true,(139863/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,1,5, true⟩,[52, 38, 87, 3, 10, 88],⟨areaIndex (1,5,7),true,(153317/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,8,9, true⟩,[52, 77, 1, 4, 83, 5, 60],⟨areaIndex (7,8,9),true,(118837/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[51, 60, 85, 1, 29, 63, 61],⟨areaIndex (4,7,8),true,(4847/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,3,9, true⟩,[10, 70, 29, 82, 81, 69],⟨areaIndex (3,8,9),true,(93151/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[13, 18, 79, 42, 112, 111, 109],⟨areaIndex (0,1,7),true,(101023/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[14, 70, 20, 84, 113, 112, 110],⟨areaIndex (0,1,8),true,(60177/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(60177/500000)⟩, ⟨areaIndex (0,1,7),true,(101023/1000000)⟩, ⟨areaIndex (3,8,9),true,(93151/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(4847/50000)⟩, ⟨areaIndex (7,8,9),true,(118837/1000000)⟩, ⟨areaIndex (1,5,7),true,(153317/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(139863/1000000)⟩, ⟨areaIndex (0,7,8),true,(4717/40000)⟩, ⟨areaIndex (0,4,7),true,(34293/200000)⟩,
   ⟨areaIndex (1,2,7),true,(30677/250000)⟩, ⟨areaIndex (2,8,9),true,(112653/1000000)⟩, ⟨areaIndex (1,7,8),true,(98167/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[14, 40, 81, 82, 23, 86],⟨areaIndex (2,3,7),true,(165937/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[15, 41, 82, 83, 16, 76],⟨areaIndex (3,5,7),false,(123101/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[16, 42, 83, 84, 86, 74, 21],⟨areaIndex (3,7,9),true,(153363/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,0,5, true⟩,[53, 68, 5, 76, 31, 105, 29],⟨areaIndex (0,5,8),true,(150247/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[54, 69, 6, 77, 90, 26, 83],⟨areaIndex (2,5,8),true,(69569/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[55, 70, 7, 78, 4, 87, 82],⟨areaIndex (2,7,8),true,(102773/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[4, 23, 75, 77, 90, 85, 83],⟨areaIndex (2,8,9),true,(121103/1000000)⟩⟩, .regular ⟨.polynomial 34,[1, 76],⟨areaIndex (2,3,5),true,(702623/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[115, 16, 90],⟨areaIndex (0,2,4),true,(71493/200000)⟩⟩, .regular ⟨.polynomial 35,[112, 5, 80],⟨areaIndex (0,3,5),true,(336247/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[18, 109, 49],⟨areaIndex (0,4,9),true,(393177/1000000)⟩⟩, .regular ⟨.polynomial 36,[18, 110, 15],⟨areaIndex (0,8,9),true,(164881/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(164881/500000)⟩, ⟨areaIndex (0,4,9),true,(393177/1000000)⟩, ⟨areaIndex (0,3,5),true,(336247/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(71493/200000)⟩, ⟨areaIndex (2,3,5),true,(702623/1000000)⟩, ⟨areaIndex (2,8,9),true,(121103/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(102773/1000000)⟩, ⟨areaIndex (2,5,8),true,(69569/200000)⟩, ⟨areaIndex (0,5,8),true,(150247/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(153363/1000000)⟩, ⟨areaIndex (3,5,7),false,(123101/200000)⟩, ⟨areaIndex (2,3,7),true,(165937/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 37,[21, 18, 94],⟨areaIndex (1,2,4),true,(355571/1000000)⟩⟩, .regular ⟨.polynomial 38,[24, 102, 17],⟨areaIndex (1,8,9),true,(77501/250000)⟩⟩,
   .regular ⟨.polynomial 39,[87, 83, 17],⟨areaIndex (3,4,7),true,(14147/50000)⟩⟩, .regular ⟨.polynomial 40,[88, 17, 80],⟨areaIndex (3,4,9),true,(279151/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[87, 85, 33],⟨areaIndex (3,5,7),true,(325569/1000000)⟩⟩, .regular ⟨.polynomial 3,[40, 98, 9, 99, 31],⟨areaIndex (2,3,7),true,(33451/200000)⟩⟩,
   .regular ⟨.polynomial 42,[10, 2, 102, 93, 31],⟨areaIndex (3,5,9),true,(5141/15625)⟩⟩, .regular ⟨.polynomial 42,[32, 37, 103, 94, 11],⟨areaIndex (3,4,9),false,(684963/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[105, 4, 104, 93, 33],⟨areaIndex (3,8,9),true,(46597/500000)⟩⟩, .regular ⟨.polynomial 44,[8, 94, 116, 53, 34],⟨areaIndex (1,4,8),true,(9981/62500)⟩⟩,
   .regular ⟨.polynomial 45,[38, 5, 116, 103, 37],⟨areaIndex (1,5,7),true,(23223/125000)⟩⟩, .regular ⟨.polynomial 7,[45, 116, 104, 118, 105, 117, 81],⟨areaIndex (4,5,7),true,(40961/200000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(40961/200000)⟩, ⟨areaIndex (1,5,7),true,(23223/125000)⟩, ⟨areaIndex (1,4,8),true,(9981/62500)⟩,
   ⟨areaIndex (3,8,9),true,(46597/500000)⟩, ⟨areaIndex (3,4,9),false,(684963/1000000)⟩, ⟨areaIndex (3,5,9),true,(5141/15625)⟩,
   ⟨areaIndex (2,3,7),true,(33451/200000)⟩, ⟨areaIndex (3,5,7),true,(325569/1000000)⟩, ⟨areaIndex (3,4,9),true,(279151/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(14147/50000)⟩, ⟨areaIndex (1,8,9),true,(77501/250000)⟩, ⟨areaIndex (1,2,4),true,(355571/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 46,[14, 56, 95, 15, 127, 46, 37],⟨areaIndex (0,5,8),true,(175619/1000000)⟩⟩, .regular ⟨.polynomial 47,[120, 106, 10, 41, 118, 47, 40],⟨areaIndex (1,4,7),true,(202017/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[91, 16, 14, 101, 15, 97, 44],⟨areaIndex (0,4,8),true,(62571/500000)⟩⟩, .regular ⟨.polynomial 48,[8, 109, 106, 12, 111, 3, 42],⟨areaIndex (4,7,9),true,(141771/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[20, 93, 107, 101, 112, 95, 46],⟨areaIndex (2,4,8),true,(63483/500000)⟩⟩, .regular ⟨.polynomial 17,[104, 22, 51, 8, 21, 94, 42],⟨areaIndex (5,8,9),true,(89809/500000)⟩⟩,
   .regular ⟨.polynomial 18,[133, 3, 103],⟨areaIndex (0,3,4),true,(155571/500000)⟩⟩, .regular ⟨.polynomial 19,[134, 6, 102],⟨areaIndex (0,3,5),true,(361619/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[41, 125, 14],⟨areaIndex (1,2,3),true,(382963/1000000)⟩⟩, .regular ⟨.polynomial 23,[42, 7, 115],⟨areaIndex (1,2,4),true,(16709/40000)⟩⟩,
   .regular ⟨.polynomial 24,[119, 5, 107],⟨areaIndex (2,3,4),true,(198387/500000)⟩⟩, .regular ⟨.polynomial 25,[117, 116, 11],⟨areaIndex (2,4,5),true,(78161/200000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(78161/200000)⟩, ⟨areaIndex (2,3,4),true,(198387/500000)⟩, ⟨areaIndex (1,2,4),true,(16709/40000)⟩,
   ⟨areaIndex (1,2,3),true,(382963/1000000)⟩, ⟨areaIndex (0,3,5),true,(361619/1000000)⟩, ⟨areaIndex (0,3,4),true,(155571/500000)⟩,
   ⟨areaIndex (5,8,9),true,(89809/500000)⟩, ⟨areaIndex (2,4,8),true,(63483/500000)⟩, ⟨areaIndex (4,7,9),true,(141771/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(62571/500000)⟩, ⟨areaIndex (1,4,7),true,(202017/1000000)⟩, ⟨areaIndex (0,5,8),true,(175619/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 49,[109, 15, 101],⟨areaIndex (3,4,9),true,(139597/500000)⟩⟩, .regular ⟨.polynomial 28,[108, 16, 7],⟨areaIndex (3,5,9),true,(91453/250000)⟩⟩,
   .support 30 ⟨areaIndex (4,5,7), areaIndex (4,5,8), areaIndex (5,7,8), (1023/1000)⟩ [14, 86] ⟨areaIndex (5,7,8),true,(149193/1000000)⟩, .regular ⟨.polynomial 31,[6],⟨areaIndex (1,2,5),true,(382963/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[5],⟨areaIndex (2,4,5),false,(301613/500000)⟩⟩, .regular ⟨.polynomial 33,[5],⟨areaIndex (2,3,4),false,(121839/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[104, 115, 15, 145, 43, 135, 16],⟨areaIndex (1,7,8),true,(106133/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[102, 15, 142, 51, 157, 9, 139],⟨areaIndex (1,2,7),true,(7957/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[102, 26, 137, 0, 156, 35, 13],⟨areaIndex (0,4,7),true,(88561/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,8,9, true⟩,[102, 127, 19, 1, 31, 38, 110],⟨areaIndex (7,8,9),true,(15791/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[102, 43, 135, 139, 46, 149, 34],⟨areaIndex (0,7,8),true,(65119/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[102, 111, 136, 24, 25, 114, 112],⟨areaIndex (4,7,8),true,(49767/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(49767/500000)⟩, ⟨areaIndex (0,7,8),true,(65119/500000)⟩, ⟨areaIndex (7,8,9),true,(15791/125000)⟩,
   ⟨areaIndex (0,4,7),true,(88561/500000)⟩, ⟨areaIndex (1,2,7),true,(7957/62500)⟩, ⟨areaIndex (1,7,8),true,(106133/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(121839/200000)⟩, ⟨areaIndex (2,4,5),false,(301613/500000)⟩, ⟨areaIndex (1,2,5),true,(382963/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(149193/1000000)⟩, ⟨areaIndex (3,5,9),true,(91453/250000)⟩, ⟨areaIndex (3,4,9),true,(139597/500000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,3,9, true⟩,[6, 121, 19, 133, 132, 11],⟨areaIndex (3,8,9),true,(23807/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[64, 120, 44, 134, 163, 162, 160],⟨areaIndex (0,1,8),true,(12301/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[9, 26, 131, 132, 15, 42],⟨areaIndex (2,3,7),true,(33899/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[10, 27, 132, 133, 66, 126],⟨areaIndex (3,5,7),false,(153249/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[11, 28, 133, 134, 136, 15, 14],⟨areaIndex (3,7,9),true,(32753/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[33, 118, 4, 126, 45, 17, 132],⟨areaIndex (2,5,8),true,(17603/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[34, 119, 5, 127, 3, 136, 131],⟨areaIndex (2,7,8),true,(51693/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[3, 16, 124, 126, 139, 134, 132],⟨areaIndex (2,8,9),true,(60609/500000)⟩⟩,
   .regular ⟨.polynomial 34,[1, 125],⟨areaIndex (2,3,5),true,(175809/250000)⟩⟩, .regular ⟨.polynomial 0,[164, 12, 139],⟨areaIndex (0,2,4),true,(181561/500000)⟩⟩,
   .regular ⟨.polynomial 1,[13, 157, 30],⟨areaIndex (0,4,9),true,(411893/1000000)⟩⟩, .regular ⟨.polynomial 36,[12, 158, 13],⟨areaIndex (0,8,9),true,(174783/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(174783/500000)⟩, ⟨areaIndex (0,4,9),true,(411893/1000000)⟩, ⟨areaIndex (0,2,4),true,(181561/500000)⟩,
   ⟨areaIndex (2,3,5),true,(175809/250000)⟩, ⟨areaIndex (2,8,9),true,(60609/500000)⟩, ⟨areaIndex (2,7,8),true,(51693/500000)⟩,
   ⟨areaIndex (2,5,8),true,(17603/50000)⟩, ⟨areaIndex (3,7,9),true,(32753/200000)⟩, ⟨areaIndex (3,5,7),false,(153249/250000)⟩,
   ⟨areaIndex (2,3,7),true,(33899/200000)⟩, ⟨areaIndex (0,1,8),true,(12301/100000)⟩, ⟨areaIndex (3,8,9),true,(23807/250000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 37,[16, 34, 142],⟨areaIndex (1,2,4),true,(422329/1000000)⟩⟩, .regular ⟨.polynomial 38,[18, 150, 15],⟨areaIndex (1,8,9),true,(325461/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[135, 131, 14],⟨areaIndex (3,4,7),true,(142767/500000)⟩⟩, .regular ⟨.polynomial 40,[136, 14, 128],⟨areaIndex (3,4,9),true,(70307/250000)⟩⟩,
   .regular ⟨.polynomial 41,[135, 133, 25],⟨areaIndex (3,5,7),true,(335193/1000000)⟩⟩, .regular ⟨.polynomial 50,[136, 16, 35],⟨areaIndex (3,5,9),true,(183923/500000)⟩⟩,
   .regular ⟨.polynomial 3,[31, 147, 9, 148, 25],⟨areaIndex (2,3,7),true,(169589/1000000)⟩⟩, .regular ⟨.polynomial 42,[25, 85, 151, 142, 10],⟨areaIndex (3,4,9),false,(334789/500000)⟩⟩,
   .regular ⟨.polynomial 43,[153, 4, 152, 141, 26],⟨areaIndex (3,8,9),true,(47909/500000)⟩⟩, .regular ⟨.polynomial 44,[8, 142, 164, 40, 27],⟨areaIndex (1,4,8),true,(22249/125000)⟩⟩,
   .regular ⟨.polynomial 45,[30, 5, 164, 151, 85],⟨areaIndex (1,5,7),true,(203671/1000000)⟩⟩, .regular ⟨.polynomial 7,[35, 164, 152, 166, 153, 165, 129],⟨areaIndex (4,5,7),true,(8263/40000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(8263/40000)⟩, ⟨areaIndex (1,5,7),true,(203671/1000000)⟩, ⟨areaIndex (1,4,8),true,(22249/125000)⟩,
   ⟨areaIndex (3,8,9),true,(47909/500000)⟩, ⟨areaIndex (3,4,9),false,(334789/500000)⟩, ⟨areaIndex (2,3,7),true,(169589/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(183923/500000)⟩, ⟨areaIndex (3,5,7),true,(335193/1000000)⟩, ⟨areaIndex (3,4,9),true,(70307/250000)⟩,
   ⟨areaIndex (3,4,7),true,(142767/500000)⟩, ⟨areaIndex (1,8,9),true,(325461/1000000)⟩, ⟨areaIndex (1,2,4),true,(422329/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 46,[40, 43, 143, 14, 175, 36, 30],⟨areaIndex (0,5,8),true,(95231/500000)⟩⟩, .regular ⟨.polynomial 47,[168, 154, 10, 33, 166, 37, 88],⟨areaIndex (1,4,7),true,(216481/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[139, 42, 14, 149, 15, 145, 92],⟨areaIndex (0,4,8),true,(132691/1000000)⟩⟩, .regular ⟨.polynomial 48,[9, 157, 154, 12, 159, 3, 90],⟨areaIndex (4,7,9),true,(146731/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[19, 141, 155, 149, 160, 143, 94],⟨areaIndex (2,4,8),true,(63519/500000)⟩⟩, .regular ⟨.polynomial 17,[152, 21, 41, 8, 20, 142, 35],⟨areaIndex (5,8,9),true,(187329/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[181, 3, 151],⟨areaIndex (0,3,4),true,(318691/1000000)⟩⟩, .regular ⟨.polynomial 19,[182, 6, 150],⟨areaIndex (0,3,5),true,(188231/500000)⟩⟩,
   .regular ⟨.polynomial 22,[36, 173, 13],⟨areaIndex (1,2,3),true,(389901/1000000)⟩⟩, .regular ⟨.polynomial 23,[37, 7, 163],⟨areaIndex (1,2,4),true,(436793/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[167, 5, 155],⟨areaIndex (2,3,4),true,(198423/500000)⟩⟩, .regular ⟨.polynomial 25,[165, 164, 11],⟨areaIndex (2,4,5),true,(15703/40000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(15703/40000)⟩, ⟨areaIndex (2,3,4),true,(198423/500000)⟩, ⟨areaIndex (1,2,4),true,(436793/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(389901/1000000)⟩, ⟨areaIndex (0,3,5),true,(188231/500000)⟩, ⟨areaIndex (0,3,4),true,(318691/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(187329/1000000)⟩, ⟨areaIndex (2,4,8),true,(63519/500000)⟩, ⟨areaIndex (4,7,9),true,(146731/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(132691/1000000)⟩, ⟨areaIndex (1,4,7),true,(216481/1000000)⟩, ⟨areaIndex (0,5,8),true,(95231/500000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 49,[157, 15, 149],⟨areaIndex (3,4,9),true,(140909/500000)⟩⟩, .regular ⟨.polynomial 28,[156, 16, 7],⟨areaIndex (3,5,9),true,(376147/1000000)⟩⟩,
   .support 30 ⟨areaIndex (4,5,7), areaIndex (4,5,8), areaIndex (5,7,8), (1023/1000)⟩ [14, 134] ⟨areaIndex (5,7,8),true,(150483/1000000)⟩, .regular ⟨.polynomial 31,[6],⟨areaIndex (1,2,5),true,(389901/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[5],⟨areaIndex (2,4,5),false,(301577/500000)⟩⟩, .regular ⟨.polynomial 33,[5],⟨areaIndex (2,3,4),false,(24297/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[152, 163, 15, 193, 91, 183, 16],⟨areaIndex (1,7,8),true,(107757/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[150, 15, 190, 46, 205, 9, 187],⟨areaIndex (1,2,7),true,(129327/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[150, 25, 185, 0, 204, 34, 13],⟨areaIndex (0,4,7),true,(179883/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,8,9, true⟩,[150, 175, 19, 1, 31, 37, 158],⟨areaIndex (7,8,9),true,(4023/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[150, 41, 183, 187, 44, 197, 34],⟨areaIndex (0,7,8),true,(133877/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[150, 159, 184, 24, 25, 162, 160],⟨areaIndex (4,7,8),true,(50663/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(50663/500000)⟩, ⟨areaIndex (0,7,8),true,(133877/1000000)⟩, ⟨areaIndex (7,8,9),true,(4023/31250)⟩,
   ⟨areaIndex (0,4,7),true,(179883/1000000)⟩, ⟨areaIndex (1,2,7),true,(129327/1000000)⟩, ⟨areaIndex (1,7,8),true,(107757/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(24297/40000)⟩, ⟨areaIndex (2,4,5),false,(301577/500000)⟩, ⟨areaIndex (1,2,5),true,(389901/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(150483/1000000)⟩, ⟨areaIndex (3,5,9),true,(376147/1000000)⟩, ⟨areaIndex (3,4,9),true,(140909/500000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,3,9, true⟩,[6, 169, 19, 181, 180, 11],⟨areaIndex (3,8,9),true,(96269/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[112, 168, 43, 182, 211, 210, 208],⟨areaIndex (0,1,8),true,(61687/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[9, 26, 179, 180, 15, 41],⟨areaIndex (2,3,7),true,(169621/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[10, 27, 180, 181, 114, 174],⟨areaIndex (3,5,7),false,(612961/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[11, 28, 181, 182, 184, 15, 14],⟨areaIndex (3,7,9),true,(41443/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[33, 166, 4, 174, 44, 17, 180],⟨areaIndex (2,5,8),true,(88563/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[34, 167, 5, 175, 3, 184, 179],⟨areaIndex (2,7,8),true,(51821/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[3, 16, 172, 174, 187, 182, 180],⟨areaIndex (2,8,9),true,(6061/50000)⟩⟩,
   .regular ⟨.polynomial 34,[1, 173],⟨areaIndex (2,3,5),true,(175873/250000)⟩⟩, .regular ⟨.polynomial 0,[212, 12, 187],⟨areaIndex (0,2,4),true,(365883/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[13, 205, 30],⟨areaIndex (0,4,9),true,(209807/500000)⟩⟩, .regular ⟨.polynomial 36,[12, 206, 13],⟨areaIndex (0,8,9),true,(355613/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(355613/1000000)⟩, ⟨areaIndex (0,4,9),true,(209807/500000)⟩, ⟨areaIndex (0,2,4),true,(365883/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(175873/250000)⟩, ⟨areaIndex (2,8,9),true,(6061/50000)⟩, ⟨areaIndex (2,7,8),true,(51821/500000)⟩,
   ⟨areaIndex (2,5,8),true,(88563/250000)⟩, ⟨areaIndex (3,7,9),true,(41443/250000)⟩, ⟨areaIndex (3,5,7),false,(612961/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(169621/1000000)⟩, ⟨areaIndex (0,1,8),true,(61687/500000)⟩, ⟨areaIndex (3,8,9),true,(96269/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 37,[16, 34, 190],⟨areaIndex (1,2,4),true,(54851/125000)⟩⟩, .regular ⟨.polynomial 38,[18, 198, 15],⟨areaIndex (1,8,9),true,(329493/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[183, 179, 14],⟨areaIndex (3,4,7),true,(143663/500000)⟩⟩, .regular ⟨.polynomial 40,[184, 14, 176],⟨areaIndex (3,4,9),true,(282269/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[183, 181, 25],⟨areaIndex (3,5,7),true,(336483/1000000)⟩⟩, .regular ⟨.polynomial 50,[184, 16, 35],⟨areaIndex (3,5,9),true,(188299/500000)⟩⟩,
   .regular ⟨.polynomial 3,[31, 195, 9, 196, 25],⟨areaIndex (2,3,7),true,(8483/50000)⟩⟩, .regular ⟨.polynomial 42,[25, 133, 199, 190, 10],⟨areaIndex (3,4,9),false,(333677/500000)⟩⟩,
   .regular ⟨.polynomial 43,[201, 4, 200, 189, 26],⟨areaIndex (3,8,9),true,(96401/1000000)⟩⟩, .regular ⟨.polynomial 44,[8, 190, 212, 40, 27],⟨areaIndex (1,4,8),true,(90549/500000)⟩⟩,
   .regular ⟨.polynomial 45,[30, 5, 212, 199, 133],⟨areaIndex (1,5,7),true,(20679/100000)⟩⟩, .regular ⟨.polynomial 7,[35, 212, 200, 214, 201, 213, 177],⟨areaIndex (4,5,7),true,(51703/250000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(51703/250000)⟩, ⟨areaIndex (1,5,7),true,(20679/100000)⟩, ⟨areaIndex (1,4,8),true,(90549/500000)⟩,
   ⟨areaIndex (3,8,9),true,(96401/1000000)⟩, ⟨areaIndex (3,4,9),false,(333677/500000)⟩, ⟨areaIndex (2,3,7),true,(8483/50000)⟩,
   ⟨areaIndex (3,5,9),true,(188299/500000)⟩, ⟨areaIndex (3,5,7),true,(336483/1000000)⟩, ⟨areaIndex (3,4,9),true,(282269/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(143663/500000)⟩, ⟨areaIndex (1,8,9),true,(329493/1000000)⟩, ⟨areaIndex (1,2,4),true,(54851/125000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 46,[40, 43, 191, 14, 223, 36, 30],⟨areaIndex (0,5,8),true,(194857/1000000)⟩⟩, .regular ⟨.polynomial 47,[216, 202, 10, 33, 214, 37, 136],⟨areaIndex (1,4,7),true,(219617/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[187, 42, 14, 197, 15, 193, 140],⟨areaIndex (0,4,8),true,(136071/1000000)⟩⟩, .regular ⟨.polynomial 48,[9, 205, 202, 12, 207, 3, 138],⟨areaIndex (4,7,9),true,(37051/250000)⟩⟩,
   .regular ⟨.polynomial 15,[19, 189, 203, 197, 208, 191, 142],⟨areaIndex (2,4,8),true,(127069/1000000)⟩⟩, .regular ⟨.polynomial 17,[200, 21, 41, 8, 20, 190, 35],⟨areaIndex (5,8,9),true,(188571/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[229, 3, 199],⟨areaIndex (0,3,4),true,(322071/1000000)⟩⟩, .regular ⟨.polynomial 19,[230, 6, 198],⟨areaIndex (0,3,5),true,(380857/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[36, 221, 13],⟨areaIndex (1,2,3),true,(391987/1000000)⟩⟩, .regular ⟨.polynomial 23,[37, 7, 211],⟨areaIndex (1,2,4),true,(55243/125000)⟩⟩,
   .regular ⟨.polynomial 24,[215, 5, 203],⟨areaIndex (2,3,4),true,(396877/1000000)⟩⟩, .regular ⟨.polynomial 25,[213, 212, 11],⟨areaIndex (2,4,5),true,(98203/250000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(98203/250000)⟩, ⟨areaIndex (2,3,4),true,(396877/1000000)⟩, ⟨areaIndex (1,2,4),true,(55243/125000)⟩,
   ⟨areaIndex (1,2,3),true,(391987/1000000)⟩, ⟨areaIndex (0,3,5),true,(380857/1000000)⟩, ⟨areaIndex (0,3,4),true,(322071/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(188571/1000000)⟩, ⟨areaIndex (2,4,8),true,(127069/1000000)⟩, ⟨areaIndex (4,7,9),true,(37051/250000)⟩,
   ⟨areaIndex (0,4,8),true,(136071/1000000)⟩, ⟨areaIndex (1,4,7),true,(219617/1000000)⟩, ⟨areaIndex (0,5,8),true,(194857/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 49,[205, 15, 197],⟨areaIndex (3,4,9),true,(282401/1000000)⟩⟩, .regular ⟨.polynomial 28,[204, 16, 7],⟨areaIndex (3,5,9),true,(94493/250000)⟩⟩,
   .support 30 ⟨areaIndex (4,5,7), areaIndex (4,5,8), areaIndex (5,7,8), (1023/1000)⟩ [14, 182] ⟨areaIndex (5,7,8),true,(30131/200000)⟩, .regular ⟨.polynomial 31,[6],⟨areaIndex (1,2,5),true,(391987/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[5],⟨areaIndex (2,4,5),false,(603123/1000000)⟩⟩, .regular ⟨.polynomial 33,[5],⟨areaIndex (2,3,4),false,(151797/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[200, 211, 15, 241, 139, 231, 16],⟨areaIndex (1,7,8),true,(27027/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[198, 15, 238, 46, 253, 9, 235],⟨areaIndex (1,2,7),true,(129871/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[198, 25, 233, 0, 252, 34, 13],⟨areaIndex (0,4,7),true,(45263/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,8,9, true⟩,[198, 223, 19, 1, 31, 37, 206],⟨areaIndex (7,8,9),true,(64667/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[198, 41, 231, 235, 44, 245, 34],⟨areaIndex (0,7,8),true,(134847/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[198, 207, 232, 24, 25, 210, 208],⟨areaIndex (4,7,8),true,(10163/100000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(10163/100000)⟩, ⟨areaIndex (0,7,8),true,(134847/1000000)⟩, ⟨areaIndex (7,8,9),true,(64667/500000)⟩,
   ⟨areaIndex (0,4,7),true,(45263/250000)⟩, ⟨areaIndex (1,2,7),true,(129871/1000000)⟩, ⟨areaIndex (1,7,8),true,(27027/250000)⟩,
   ⟨areaIndex (2,3,4),false,(151797/250000)⟩, ⟨areaIndex (2,4,5),false,(603123/1000000)⟩, ⟨areaIndex (1,2,5),true,(391987/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(30131/200000)⟩, ⟨areaIndex (3,5,9),true,(94493/250000)⟩, ⟨areaIndex (3,4,9),true,(282401/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,3,9, true⟩,[6, 217, 19, 229, 228, 11],⟨areaIndex (3,8,9),true,(96477/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[160, 216, 43, 230, 259, 258, 256],⟨areaIndex (0,1,8),true,(123563/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[9, 26, 227, 228, 15, 41],⟨areaIndex (2,3,7),true,(84837/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[10, 27, 228, 229, 162, 222],⟨areaIndex (3,5,7),false,(306473/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[11, 28, 229, 230, 232, 15, 14],⟨areaIndex (3,7,9),true,(166147/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[33, 214, 4, 222, 44, 17, 228],⟨areaIndex (2,5,8),true,(354609/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[34, 215, 5, 223, 3, 232, 227],⟨areaIndex (2,7,8),true,(20737/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[3, 16, 220, 222, 235, 230, 228],⟨areaIndex (2,8,9),true,(121221/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[1, 221],⟨areaIndex (2,3,5),true,(140707/200000)⟩⟩, .regular ⟨.polynomial 0,[260, 12, 235],⟨areaIndex (0,2,4),true,(91763/250000)⟩⟩,
   .regular ⟨.polynomial 1,[13, 253, 30],⟨areaIndex (0,4,9),true,(26391/62500)⟩⟩, .regular ⟨.polynomial 36,[12, 254, 13],⟨areaIndex (0,8,9),true,(357181/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(357181/1000000)⟩, ⟨areaIndex (0,4,9),true,(26391/62500)⟩, ⟨areaIndex (0,2,4),true,(91763/250000)⟩,
   ⟨areaIndex (2,3,5),true,(140707/200000)⟩, ⟨areaIndex (2,8,9),true,(121221/1000000)⟩, ⟨areaIndex (2,7,8),true,(20737/200000)⟩,
   ⟨areaIndex (2,5,8),true,(354609/1000000)⟩, ⟨areaIndex (3,7,9),true,(166147/1000000)⟩, ⟨areaIndex (3,5,7),false,(306473/500000)⟩,
   ⟨areaIndex (2,3,7),true,(84837/500000)⟩, ⟨areaIndex (0,1,8),true,(123563/1000000)⟩, ⟨areaIndex (3,8,9),true,(96477/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 37,[16, 34, 238],⟨areaIndex (1,2,4),true,(55311/125000)⟩⟩, .regular ⟨.polynomial 38,[18, 246, 15],⟨areaIndex (1,8,9),true,(165221/500000)⟩⟩,
   .regular ⟨.polynomial 39,[231, 227, 14],⟨areaIndex (3,4,7),true,(28763/100000)⟩⟩, .regular ⟨.polynomial 40,[232, 14, 224],⟨areaIndex (3,4,9),true,(282477/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[231, 229, 25],⟨areaIndex (3,5,7),true,(67331/200000)⟩⟩, .regular ⟨.polynomial 50,[232, 16, 35],⟨areaIndex (3,5,9),true,(5907/15625)⟩⟩,
   .regular ⟨.polynomial 3,[31, 243, 9, 244, 25],⟨areaIndex (2,3,7),true,(2121/12500)⟩⟩, .regular ⟨.polynomial 42,[25, 181, 247, 238, 10],⟨areaIndex (3,4,9),false,(83381/125000)⟩⟩,
   .regular ⟨.polynomial 43,[249, 4, 248, 237, 26],⟨areaIndex (3,8,9),true,(96499/1000000)⟩⟩, .regular ⟨.polynomial 44,[8, 238, 260, 40, 27],⟨areaIndex (1,4,8),true,(568/3125)⟩⟩,
   .regular ⟨.polynomial 45,[30, 5, 260, 247, 181],⟨areaIndex (1,5,7),true,(103819/500000)⟩⟩, .regular ⟨.polynomial 7,[35, 260, 248, 262, 249, 261, 225],⟨areaIndex (4,5,7),true,(51711/250000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(51711/250000)⟩, ⟨areaIndex (1,5,7),true,(103819/500000)⟩, ⟨areaIndex (1,4,8),true,(568/3125)⟩,
   ⟨areaIndex (3,8,9),true,(96499/1000000)⟩, ⟨areaIndex (3,4,9),false,(83381/125000)⟩, ⟨areaIndex (2,3,7),true,(2121/12500)⟩,
   ⟨areaIndex (3,5,9),true,(5907/15625)⟩, ⟨areaIndex (3,5,7),true,(67331/200000)⟩, ⟨areaIndex (3,4,9),true,(282477/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(28763/100000)⟩, ⟨areaIndex (1,8,9),true,(165221/500000)⟩, ⟨areaIndex (1,2,4),true,(55311/125000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 46,[40, 43, 239, 14, 271, 36, 30],⟨areaIndex (0,5,8),true,(24511/125000)⟩⟩, .regular ⟨.polynomial 47,[264, 250, 10, 33, 262, 37, 184],⟨areaIndex (1,4,7),true,(220433/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[235, 42, 14, 245, 15, 241, 188],⟨areaIndex (0,4,8),true,(2142/15625)⟩⟩, .regular ⟨.polynomial 48,[9, 253, 250, 12, 255, 3, 186],⟨areaIndex (4,7,9),true,(148449/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[19, 237, 251, 245, 256, 239, 190],⟨areaIndex (2,4,8),true,(63537/500000)⟩⟩, .regular ⟨.polynomial 17,[248, 21, 41, 8, 20, 238, 35],⟨areaIndex (5,8,9),true,(11797/62500)⟩⟩,
   .regular ⟨.polynomial 18,[277, 3, 247],⟨areaIndex (0,3,4),true,(20193/62500)⟩⟩, .regular ⟨.polynomial 19,[278, 6, 246],⟨areaIndex (0,3,5),true,(47761/125000)⟩⟩,
   .regular ⟨.polynomial 22,[36, 269, 13],⟨areaIndex (1,2,3),true,(392551/1000000)⟩⟩, .regular ⟨.polynomial 23,[37, 7, 259],⟨areaIndex (1,2,4),true,(55413/125000)⟩⟩,
   .regular ⟨.polynomial 24,[263, 5, 251],⟨areaIndex (2,3,4),true,(198441/500000)⟩⟩, .regular ⟨.polynomial 25,[261, 260, 11],⟨areaIndex (2,4,5),true,(98211/250000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(98211/250000)⟩, ⟨areaIndex (2,3,4),true,(198441/500000)⟩, ⟨areaIndex (1,2,4),true,(55413/125000)⟩,
   ⟨areaIndex (1,2,3),true,(392551/1000000)⟩, ⟨areaIndex (0,3,5),true,(47761/125000)⟩, ⟨areaIndex (0,3,4),true,(20193/62500)⟩,
   ⟨areaIndex (5,8,9),true,(11797/62500)⟩, ⟨areaIndex (2,4,8),true,(63537/500000)⟩, ⟨areaIndex (4,7,9),true,(148449/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(2142/15625)⟩, ⟨areaIndex (1,4,7),true,(220433/1000000)⟩, ⟨areaIndex (0,5,8),true,(24511/125000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 49,[253, 15, 245],⟨areaIndex (3,4,9),true,(282499/1000000)⟩⟩, .regular ⟨.polynomial 28,[252, 16, 7],⟨areaIndex (3,5,9),true,(378251/1000000)⟩⟩,
   .support 30 ⟨areaIndex (4,5,7), areaIndex (4,5,8), areaIndex (5,7,8), (1023/1000)⟩ [14, 230] ⟨areaIndex (5,7,8),true,(150679/1000000)⟩, .regular ⟨.polynomial 31,[6],⟨areaIndex (1,2,5),true,(392551/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[5],⟨areaIndex (2,4,5),false,(301559/500000)⟩⟩, .regular ⟨.polynomial 33,[5],⟨areaIndex (2,3,4),false,(151789/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[248, 259, 15, 289, 187, 279, 16],⟨areaIndex (1,7,8),true,(541/5000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[246, 15, 286, 46, 301, 9, 283],⟨areaIndex (1,2,7),true,(26003/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[246, 25, 281, 0, 300, 34, 13],⟨areaIndex (0,4,7),true,(36289/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,8,9, true⟩,[246, 271, 19, 1, 31, 37, 254],⟨areaIndex (7,8,9),true,(64739/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[246, 41, 279, 283, 44, 293, 34],⟨areaIndex (0,7,8),true,(27023/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[246, 255, 280, 24, 25, 258, 256],⟨areaIndex (4,7,8),true,(20339/200000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(20339/200000)⟩, ⟨areaIndex (0,7,8),true,(27023/200000)⟩, ⟨areaIndex (7,8,9),true,(64739/500000)⟩,
   ⟨areaIndex (0,4,7),true,(36289/200000)⟩, ⟨areaIndex (1,2,7),true,(26003/200000)⟩, ⟨areaIndex (1,7,8),true,(541/5000)⟩,
   ⟨areaIndex (2,3,4),false,(151789/250000)⟩, ⟨areaIndex (2,4,5),false,(301559/500000)⟩, ⟨areaIndex (1,2,5),true,(392551/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(150679/1000000)⟩, ⟨areaIndex (3,5,9),true,(378251/1000000)⟩, ⟨areaIndex (3,4,9),true,(282499/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,3,9, true⟩,[6, 265, 19, 277, 276, 11],⟨areaIndex (3,8,9),true,(9651/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[208, 264, 43, 278, 307, 306, 304],⟨areaIndex (0,1,8),true,(123593/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[9, 26, 275, 276, 15, 41],⟨areaIndex (2,3,7),true,(84841/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[10, 27, 276, 277, 279, 14, 13],⟨areaIndex (3,7,9),true,(33241/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[32, 261, 3, 269, 43, 16, 275],⟨areaIndex (2,5,8),true,(354659/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[33, 262, 4, 270, 2, 279, 274],⟨areaIndex (2,7,8),true,(103691/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[0, 267],⟨areaIndex (2,3,5),true,(703541/1000000)⟩⟩, .regular ⟨.polynomial 0,[306, 10, 281],⟨areaIndex (0,2,4),true,(73489/200000)⟩⟩,
   .regular ⟨.polynomial 1,[11, 299, 28],⟨areaIndex (0,4,9),true,(211447/500000)⟩⟩, .regular ⟨.polynomial 36,[10, 300, 11],⟨areaIndex (0,8,9),true,(357593/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[14, 32, 284],⟨areaIndex (1,2,4),true,(55431/125000)⟩⟩, .regular ⟨.polynomial 38,[16, 292, 13],⟨areaIndex (1,8,9),true,(165339/500000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(165339/500000)⟩, ⟨areaIndex (1,2,4),true,(55431/125000)⟩, ⟨areaIndex (0,8,9),true,(357593/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(211447/500000)⟩, ⟨areaIndex (0,2,4),true,(73489/200000)⟩, ⟨areaIndex (2,3,5),true,(703541/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(103691/1000000)⟩, ⟨areaIndex (2,5,8),true,(354659/1000000)⟩, ⟨areaIndex (3,7,9),true,(33241/200000)⟩,
   ⟨areaIndex (2,3,7),true,(84841/500000)⟩, ⟨areaIndex (0,1,8),true,(123593/1000000)⟩, ⟨areaIndex (3,8,9),true,(9651/100000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 39,[277, 273, 12],⟨areaIndex (3,4,7),true,(57539/200000)⟩⟩, .regular ⟨.polynomial 40,[278, 12, 270],⟨areaIndex (3,4,9),true,(28251/100000)⟩⟩,
   .regular ⟨.polynomial 41,[277, 275, 23],⟨areaIndex (3,5,7),true,(336679/1000000)⟩⟩, .regular ⟨.polynomial 50,[278, 14, 33],⟨areaIndex (3,5,9),true,(189131/500000)⟩⟩,
   .regular ⟨.polynomial 3,[29, 289, 9, 290, 23],⟨areaIndex (2,3,7),true,(169683/1000000)⟩⟩, .regular ⟨.polynomial 42,[23, 227, 293, 284, 10],⟨areaIndex (3,4,9),false,(333503/500000)⟩⟩,
   .regular ⟨.polynomial 43,[295, 4, 294, 283, 24],⟨areaIndex (3,8,9),true,(96513/1000000)⟩⟩, .regular ⟨.polynomial 44,[8, 284, 306, 38, 25],⟨areaIndex (1,4,8),true,(181921/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[28, 5, 306, 293, 227],⟨areaIndex (1,5,7),true,(103929/500000)⟩⟩, .regular ⟨.polynomial 7,[33, 306, 294, 308, 295, 307, 271],⟨areaIndex (4,5,7),true,(3232/15625)⟩⟩,
   .regular ⟨.polynomial 46,[38, 41, 285, 14, 317, 34, 28],⟨areaIndex (0,5,8),true,(24553/125000)⟩⟩, .regular ⟨.polynomial 47,[310, 296, 10, 31, 308, 35, 230],⟨areaIndex (1,4,7),true,(55161/250000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(55161/250000)⟩, ⟨areaIndex (0,5,8),true,(24553/125000)⟩, ⟨areaIndex (4,5,7),true,(3232/15625)⟩,
   ⟨areaIndex (1,5,7),true,(103929/500000)⟩, ⟨areaIndex (1,4,8),true,(181921/1000000)⟩, ⟨areaIndex (3,8,9),true,(96513/1000000)⟩,
   ⟨areaIndex (3,4,9),false,(333503/500000)⟩, ⟨areaIndex (2,3,7),true,(169683/1000000)⟩, ⟨areaIndex (3,5,9),true,(189131/500000)⟩,
   ⟨areaIndex (3,5,7),true,(336679/1000000)⟩, ⟨areaIndex (3,4,9),true,(28251/100000)⟩, ⟨areaIndex (3,4,7),true,(57539/200000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 12,[281, 40, 14, 291, 15, 287, 234],⟨areaIndex (0,4,8),true,(137357/1000000)⟩⟩, .regular ⟨.polynomial 48,[9, 299, 296, 12, 301, 3, 232],⟨areaIndex (4,7,9),true,(148491/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[293, 66, 38, 7, 19, 283, 32],⟨areaIndex (5,8,9),true,(188777/1000000)⟩⟩, .regular ⟨.polynomial 18,[322, 2, 292],⟨areaIndex (0,3,4),true,(323357/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[323, 5, 291],⟨areaIndex (0,3,5),true,(47803/125000)⟩⟩, .regular ⟨.polynomial 22,[33, 314, 12],⟨areaIndex (1,2,3),true,(196349/500000)⟩⟩,
   .regular ⟨.polynomial 23,[34, 6, 304],⟨areaIndex (1,2,4),true,(443659/1000000)⟩⟩, .regular ⟨.polynomial 25,[305, 304, 9],⟨areaIndex (2,4,5),true,(24553/62500)⟩⟩,
   .regular ⟨.polynomial 49,[297, 13, 289],⟨areaIndex (3,4,9),true,(282513/1000000)⟩⟩, .regular ⟨.polynomial 28,[296, 14, 6],⟨areaIndex (3,5,9),true,(37829/100000)⟩⟩,
   .support 30 ⟨areaIndex (4,5,7), areaIndex (4,5,8), areaIndex (5,7,8), (1023/1000)⟩ [12, 274] ⟨areaIndex (5,7,8),true,(150681/1000000)⟩, .regular ⟨.polynomial 31,[5],⟨areaIndex (1,2,5),true,(196349/500000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(196349/500000)⟩, ⟨areaIndex (5,7,8),true,(150681/1000000)⟩, ⟨areaIndex (3,5,9),true,(37829/100000)⟩,
   ⟨areaIndex (3,4,9),true,(282513/1000000)⟩, ⟨areaIndex (2,4,5),true,(24553/62500)⟩, ⟨areaIndex (1,2,4),true,(443659/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(196349/500000)⟩, ⟨areaIndex (0,3,5),true,(47803/125000)⟩, ⟨areaIndex (0,3,4),true,(323357/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(188777/1000000)⟩, ⟨areaIndex (4,7,9),true,(148491/1000000)⟩, ⟨areaIndex (0,4,8),true,(137357/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 33,[4],⟨areaIndex (2,3,4),false,(37947/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[291, 302, 12, 332, 230, 322, 13],⟨areaIndex (1,7,8),true,(1691/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[289, 12, 329, 41, 344, 7, 326],⟨areaIndex (1,2,7),true,(32513/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[289, 22, 324, 0, 343, 31, 11],⟨areaIndex (0,4,7),true,(181559/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,8,9, true⟩,[289, 314, 16, 1, 28, 80, 297],⟨areaIndex (7,8,9),true,(64757/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[289, 37, 322, 326, 39, 336, 31],⟨areaIndex (0,7,8),true,(135179/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[289, 298, 323, 21, 22, 301, 299],⟨areaIndex (4,7,8),true,(101711/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,3,9, true⟩,[6, 308, 62, 320, 319, 10],⟨areaIndex (3,8,9),true,(19303/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[251, 307, 39, 321, 350, 349, 347],⟨areaIndex (0,1,8),true,(61799/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[52, 23, 318, 319, 321, 12, 11],⟨areaIndex (3,7,9),true,(166213/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[28, 303, 2, 311, 39, 14, 317],⟨areaIndex (2,5,8),true,(354667/1000000)⟩⟩, .regular ⟨.polynomial 0,[346, 7, 321],⟨areaIndex (0,2,4),true,(367559/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(367559/1000000)⟩, ⟨areaIndex (2,5,8),true,(354667/1000000)⟩, ⟨areaIndex (3,7,9),true,(166213/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(61799/500000)⟩, ⟨areaIndex (3,8,9),true,(19303/200000)⟩, ⟨areaIndex (4,7,8),true,(101711/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(135179/1000000)⟩, ⟨areaIndex (7,8,9),true,(64757/500000)⟩, ⟨areaIndex (0,4,7),true,(181559/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(32513/250000)⟩, ⟨areaIndex (1,7,8),true,(1691/15625)⟩, ⟨areaIndex (2,3,4),false,(37947/62500)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 1,[8, 339, 22],⟨areaIndex (0,4,9),true,(8461/20000)⟩⟩, .regular ⟨.polynomial 36,[7, 340, 8],⟨areaIndex (0,8,9),true,(357693/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[11, 335, 33],⟨areaIndex (1,2,3),true,(78547/200000)⟩⟩, .regular ⟨.polynomial 37,[12, 27, 325],⟨areaIndex (1,2,4),true,(27731/62500)⟩⟩,
   .regular ⟨.polynomial 38,[14, 333, 11],⟨areaIndex (1,8,9),true,(165369/500000)⟩⟩, .regular ⟨.polynomial 39,[318, 314, 10],⟨areaIndex (3,4,7),true,(287711/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[319, 10, 311],⟨areaIndex (3,4,9),true,(56503/200000)⟩⟩, .regular ⟨.polynomial 41,[318, 316, 20],⟨areaIndex (3,5,7),true,(336681/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[319, 12, 29],⟨areaIndex (3,5,9),true,(94573/250000)⟩⟩, .regular ⟨.polynomial 43,[334, 2, 333, 322, 20],⟨areaIndex (3,8,9),true,(24129/250000)⟩⟩,
   .regular ⟨.polynomial 44,[6, 323, 345, 77, 21],⟨areaIndex (1,4,8),true,(4549/25000)⟩⟩, .regular ⟨.polynomial 45,[23, 3, 345, 332, 266],⟨areaIndex (1,5,7),true,(207913/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(207913/1000000)⟩, ⟨areaIndex (1,4,8),true,(4549/25000)⟩, ⟨areaIndex (3,8,9),true,(24129/250000)⟩,
   ⟨areaIndex (3,5,9),true,(94573/250000)⟩, ⟨areaIndex (3,5,7),true,(336681/1000000)⟩, ⟨areaIndex (3,4,9),true,(56503/200000)⟩,
   ⟨areaIndex (3,4,7),true,(287711/1000000)⟩, ⟨areaIndex (1,8,9),true,(165369/500000)⟩, ⟨areaIndex (1,2,4),true,(27731/62500)⟩,
   ⟨areaIndex (1,2,3),true,(78547/200000)⟩, ⟨areaIndex (0,8,9),true,(357693/1000000)⟩, ⟨areaIndex (0,4,9),true,(8461/20000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 7,[28, 345, 333, 347, 334, 346, 310],⟨areaIndex (4,5,7),true,(206849/1000000)⟩⟩, .regular ⟨.polynomial 46,[32, 80, 324, 13, 356, 29, 24],⟨areaIndex (0,5,8),true,(98257/500000)⟩⟩,
   .regular ⟨.polynomial 47,[349, 335, 8, 26, 347, 30, 269],⟨areaIndex (1,4,7),true,(110349/500000)⟩⟩, .regular ⟨.polynomial 12,[320, 34, 13, 330, 14, 326, 273],⟨areaIndex (0,4,8),true,(137427/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[7, 338, 335, 10, 340, 3, 271],⟨areaIndex (4,7,9),true,(148499/1000000)⟩⟩, .regular ⟨.polynomial 17,[332, 105, 33, 7, 58, 322, 28],⟨areaIndex (5,8,9),true,(188781/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[361, 2, 331],⟨areaIndex (0,3,4),true,(323427/1000000)⟩⟩, .regular ⟨.polynomial 19,[362, 5, 330],⟨areaIndex (0,3,5),true,(191257/500000)⟩⟩,
   .regular ⟨.polynomial 23,[29, 5, 342],⟨areaIndex (1,2,4),true,(71/160)⟩⟩, .regular ⟨.polynomial 25,[343, 342, 8],⟨areaIndex (2,4,5),true,(392849/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[335, 12, 327],⟨areaIndex (3,4,9),true,(70629/250000)⟩⟩, .regular ⟨.polynomial 28,[334, 13, 5],⟨areaIndex (3,5,9),true,(378297/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(378297/1000000)⟩, ⟨areaIndex (3,4,9),true,(70629/250000)⟩, ⟨areaIndex (2,4,5),true,(392849/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(71/160)⟩, ⟨areaIndex (0,3,5),true,(191257/500000)⟩, ⟨areaIndex (0,3,4),true,(323427/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(188781/1000000)⟩, ⟨areaIndex (4,7,9),true,(148499/1000000)⟩, ⟨areaIndex (0,4,8),true,(137427/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(110349/500000)⟩, ⟨areaIndex (0,5,8),true,(98257/500000)⟩, ⟨areaIndex (4,5,7),true,(206849/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 31,[21],⟨areaIndex (1,2,5),true,(78547/200000)⟩⟩, .regular ⟨.polynomial 33,[3],⟨areaIndex (2,3,4),false,(607151/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[328, 339, 10, 369, 267, 359, 11],⟨areaIndex (1,7,8),true,(10823/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[326, 10, 366, 35, 381, 6, 363],⟨areaIndex (1,2,7),true,(65031/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[326, 59, 361, 0, 380, 28, 9],⟨areaIndex (0,4,7),true,(181591/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,8,9, true⟩,[326, 351, 14, 1, 24, 117, 334],⟨areaIndex (7,8,9),true,(129523/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[326, 32, 359, 363, 33, 373, 28],⟨areaIndex (0,7,8),true,(67597/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[326, 335, 360, 19, 20, 338, 336],⟨areaIndex (4,7,8),true,(20343/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[6, 345, 99, 357, 6],⟨areaIndex (2,3,8),false,(387077/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[288, 25, 354, 64, 8, 367],⟨areaIndex (1,5,7),true,(207927/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[289, 345, 35, 359, 388, 387, 385],⟨areaIndex (0,1,8),true,(123599/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[90, 22, 356, 357, 359, 12, 11],⟨areaIndex (3,7,9),true,(33243/200000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(33243/200000)⟩, ⟨areaIndex (0,1,8),true,(123599/1000000)⟩, ⟨areaIndex (1,5,7),true,(207927/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(387077/1000000)⟩, ⟨areaIndex (4,7,8),true,(20343/200000)⟩, ⟨areaIndex (0,7,8),true,(67597/500000)⟩,
   ⟨areaIndex (7,8,9),true,(129523/1000000)⟩, ⟨areaIndex (0,4,7),true,(181591/1000000)⟩, ⟨areaIndex (1,2,7),true,(65031/500000)⟩,
   ⟨areaIndex (1,7,8),true,(10823/100000)⟩, ⟨areaIndex (2,3,4),false,(607151/1000000)⟩, ⟨areaIndex (1,2,5),true,(78547/200000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 0,[383, 7, 358],⟨areaIndex (0,2,4),true,(367591/1000000)⟩⟩, .regular ⟨.polynomial 1,[8, 376, 20],⟨areaIndex (0,4,9),true,(42309/100000)⟩⟩,
   .regular ⟨.polynomial 36,[7, 377, 8],⟨areaIndex (0,8,9),true,(357717/1000000)⟩⟩, .regular ⟨.polynomial 51,[11, 372, 70],⟨areaIndex (1,2,3),true,(78549/200000)⟩⟩,
   .regular ⟨.polynomial 37,[12, 25, 362],⟨areaIndex (1,2,4),true,(5547/12500)⟩⟩, .regular ⟨.polynomial 52,[374, 370, 5],⟨areaIndex (1,3,9),true,(70443/200000)⟩⟩,
   .regular ⟨.polynomial 38,[15, 371, 12],⟨areaIndex (1,8,9),true,(330753/1000000)⟩⟩, .regular ⟨.polynomial 39,[356, 352, 11],⟨areaIndex (3,4,7),true,(57543/200000)⟩⟩,
   .regular ⟨.polynomial 44,[3, 357, 379, 111, 18],⟨areaIndex (1,4,8),true,(181971/1000000)⟩⟩, .regular ⟨.polynomial 46,[25, 112, 356, 8, 388, 23, 19],⟨areaIndex (0,5,8),true,(98269/500000)⟩⟩,
   .regular ⟨.polynomial 47,[381, 367, 2, 21, 379, 24, 301],⟨areaIndex (1,4,7),true,(220711/1000000)⟩⟩, .regular ⟨.polynomial 12,[352, 27, 8, 362, 9, 358, 305],⟨areaIndex (0,4,8),true,(68723/500000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(68723/500000)⟩, ⟨areaIndex (1,4,7),true,(220711/1000000)⟩, ⟨areaIndex (0,5,8),true,(98269/500000)⟩,
   ⟨areaIndex (1,4,8),true,(181971/1000000)⟩, ⟨areaIndex (3,4,7),true,(57543/200000)⟩, ⟨areaIndex (1,8,9),true,(330753/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(70443/200000)⟩, ⟨areaIndex (1,2,4),true,(5547/12500)⟩, ⟨areaIndex (1,2,3),true,(78549/200000)⟩,
   ⟨areaIndex (0,8,9),true,(357717/1000000)⟩, ⟨areaIndex (0,4,9),true,(42309/100000)⟩, ⟨areaIndex (0,2,4),true,(367591/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 48,[24, 370, 367, 4, 372, 35, 303],⟨areaIndex (4,7,9),true,(148501/1000000)⟩⟩, .regular ⟨.polynomial 18,[392, 1, 362],⟨areaIndex (0,3,4),true,(161723/500000)⟩⟩,
   .regular ⟨.polynomial 19,[393, 4, 361],⟨areaIndex (0,3,5),true,(191269/500000)⟩⟩, .regular ⟨.polynomial 23,[23, 4, 373],⟨areaIndex (1,2,4),true,(443773/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[12],⟨areaIndex (1,2,5),true,(78549/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[352, 4, 392, 24, 407, 1, 389],⟨areaIndex (1,2,7),true,(8129/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[352, 85, 387, 0, 406, 17, 4],⟨areaIndex (0,4,7),true,(181599/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,8,9, true⟩,[352, 377, 8, 1, 12, 143, 360],⟨areaIndex (7,8,9),true,(5181/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[352, 20, 385, 389, 21, 399, 17],⟨areaIndex (0,7,8),true,(135197/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[352, 361, 386, 23, 12, 364, 362],⟨areaIndex (4,7,8),true,(25429/250000)⟩⟩,
   .regular ⟨.polynomial 0,[405, 3, 380],⟨areaIndex (0,2,4),true,(367599/1000000)⟩⟩, .regular ⟨.polynomial 1,[4, 398, 10],⟨areaIndex (0,4,9),true,(4231/10000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(4231/10000)⟩, ⟨areaIndex (0,2,4),true,(367599/1000000)⟩, ⟨areaIndex (4,7,8),true,(25429/250000)⟩,
   ⟨areaIndex (0,7,8),true,(135197/1000000)⟩, ⟨areaIndex (7,8,9),true,(5181/40000)⟩, ⟨areaIndex (0,4,7),true,(181599/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(8129/62500)⟩, ⟨areaIndex (1,2,5),true,(78549/200000)⟩, ⟨areaIndex (1,2,4),true,(443773/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(191269/500000)⟩, ⟨areaIndex (0,3,4),true,(161723/500000)⟩, ⟨areaIndex (4,7,9),true,(148501/1000000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 36,[3, 399, 4],⟨areaIndex (0,8,9),true,(178861/500000)⟩⟩, .regular ⟨.polynomial 51,[7, 394, 92],⟨areaIndex (1,2,3),true,(392747/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[375, 371, 4],⟨areaIndex (3,4,7),true,(71929/250000)⟩⟩, .regular ⟨.polynomial 46,[12, 130, 374, 4, 406, 41, 37],⟨areaIndex (0,5,8),true,(3071/15625)⟩⟩,
   .regular ⟨.polynomial 47,[399, 385, 1, 11, 397, 42, 319],⟨areaIndex (1,4,7),true,(44143/200000)⟩⟩, .regular ⟨.polynomial 12,[370, 14, 4, 380, 5, 376, 323],⟨areaIndex (0,4,8),true,(2749/20000)⟩⟩,
   .regular ⟨.polynomial 48,[42, 388, 385, 3, 390, 53, 321],⟨areaIndex (4,7,9),true,(74251/500000)⟩⟩, .regular ⟨.polynomial 18,[410, 1, 380],⟨areaIndex (0,3,4),true,(6469/20000)⟩⟩,
   .regular ⟨.polynomial 19,[411, 4, 379],⟨areaIndex (0,3,5),true,(23909/62500)⟩⟩, .regular ⟨.polynomial 23,[15, 4, 391],⟨areaIndex (1,2,4),true,(443779/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[8],⟨areaIndex (1,2,5),true,(392747/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[370, 4, 410, 16, 425, 1, 407],⟨areaIndex (1,2,7),true,(26013/200000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(26013/200000)⟩, ⟨areaIndex (1,2,5),true,(392747/1000000)⟩, ⟨areaIndex (1,2,4),true,(443779/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(23909/62500)⟩, ⟨areaIndex (0,3,4),true,(6469/20000)⟩, ⟨areaIndex (4,7,9),true,(74251/500000)⟩,
   ⟨areaIndex (0,4,8),true,(2749/20000)⟩, ⟨areaIndex (1,4,7),true,(44143/200000)⟩, ⟨areaIndex (0,5,8),true,(3071/15625)⟩,
   ⟨areaIndex (3,4,7),true,(71929/250000)⟩, ⟨areaIndex (1,2,3),true,(392747/1000000)⟩, ⟨areaIndex (0,8,9),true,(178861/500000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[370, 103, 405, 0, 424, 13, 4],⟨areaIndex (0,4,7),true,(181601/1000000)⟩⟩, .regular ⟨.polynomial 0,[420, 0, 395],⟨areaIndex (0,2,4),true,(367601/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[2, 407, 105],⟨areaIndex (1,2,3),true,(98187/250000)⟩⟩, .regular ⟨.polynomial 46,[6, 142, 386, 1, 418, 53, 49],⟨areaIndex (0,5,8),true,(98273/500000)⟩⟩,
   .regular ⟨.polynomial 47,[411, 397, 13, 5, 409, 54, 331],⟨areaIndex (1,4,7),true,(55179/250000)⟩⟩, .regular ⟨.polynomial 19,[420, 1, 388],⟨areaIndex (0,3,5),true,(191273/500000)⟩⟩,
   .regular ⟨.polynomial 23,[6, 1, 400],⟨areaIndex (1,2,4),true,(443781/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(443781/1000000)⟩, ⟨areaIndex (0,3,5),true,(191273/500000)⟩, ⟨areaIndex (1,4,7),true,(55179/250000)⟩,
   ⟨areaIndex (0,5,8),true,(98273/500000)⟩, ⟨areaIndex (1,2,3),true,(98187/250000)⟩, ⟨areaIndex (0,2,4),true,(367601/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(181601/1000000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(191273/500000)⟩, ⟨areaIndex (1,2,3),true,(98187/250000)⟩, ⟨areaIndex (1,2,4),true,(443781/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(70443/200000)⟩, ⟨areaIndex (2,3,8),false,(387077/1000000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(354667/1000000)⟩, ⟨areaIndex (2,7,8),true,(103691/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩]

theorem exported_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : ∀ e ∈ exported, e.Holds (areaVars W) := by
  have hx := S.domain.area_vars
  have hr := clauses_hold S hbox hs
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
  have hsub : exported.all (state30.contains) = true := by decide +kernel
  intro e he
  exact hb31 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmpmpmmplStage1
