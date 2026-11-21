module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_EF/rmpmpmpmmm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmpmpmmmStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(162431/250000)), ((21139/200000),(201211/500000)), ((507027/1000000),(881577/1000000)), ((606061/1000000),(907/1000)), ((21139/200000),(135963/200000)), ((606061/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((209057/500000),(74563/100000)), ((212863/1000000),(136257/250000)), ((9187/31250),(907/1000)), ((95053/200000),(879663/1000000)), ((71/100),(1)), ((119863/1000000),(16451/31250))]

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
   Bracket.fact (0,7,9) false, Bracket.fact (4,8,9) false, Bracket.fact (5,7,9) false,
   Bracket.fact (3,5,7) true, Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true,
   Bracket.fact (0,2,8) true, Bracket.fact (1,7,9) false, Bracket.fact (0,8,9) false,
   Bracket.fact (0,2,7) true, Bracket.fact (4,7,9) true, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(72446369337/100000000000)⟩, ⟨areaIndex (3,5,9),false,(814107/1000000)⟩, ⟨areaIndex (3,4,9),false,(347/500)⟩,
   ⟨areaIndex (2,4,5),false,(379648460259/500000000000)⟩, ⟨areaIndex (2,3,5),false,(952846489/1000000000)⟩, ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩,
   ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩,
   ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,1,3),false,(94157190309/125000000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(279/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(279/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(347/500)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,7),true,(279/1000)⟩, ⟨areaIndex (3,4,9),true,(279/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(279/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (1,5,9),true,(58661634611/250000000000)⟩, ⟨areaIndex (1,3,8),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(606061/1000000)⟩, ⟨areaIndex (1,3,4),true,(345982549/1000000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,8),true,(279/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,8,9),true,(279/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(279/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩,
   ⟨areaIndex (0,3,4),true,(279/1000)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩,
   ⟨areaIndex (0,2,3),true,(183189256673/500000000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(21139/200000)⟩,
   ⟨areaIndex (0,1,3),true,(17125169761/100000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (72446369337/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (379648460259/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (952846489/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (94157190309/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,5,9) false true
      [((-1),[1, 13]), ((-1),[5, 12]), ((1),[1, 5])] (58661634611/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (606061/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (345982549/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (183189256673/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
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

def relation0 : Relation := .fan (3,5,9) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (3,5,9) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨3,2,5,7,8⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨3,2,5,7,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨3,5,7,8,9⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨5,0,1,3,9⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨5,2,3,7,9⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨8,0,3,5,9⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨9,1,2,3,5⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 1 3 2 4 5 7

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 1 3 2 5 7 8

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 1 3 2 5 7 9

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 3 5 0 4 8 9

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 3 9 2 4 5 7

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 4 8 2 3 5 9

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 5 9 0 3 4 7

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 5 9 1 2 7 8

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 5 9 2 3 4 7

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .affine (0,2,4,7)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (0,3,4,8)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (0,3,5,8)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (1,2,3,7)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (2,3,4,8)

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (2,4,5,7)

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (3,4,8,9)

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .affine (3,5,7,8)

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .affine (3,5,7,9)

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .affine (5,7,8,9)

def clause31 : Clause := [(relation31.index facts false).getD []]

def terms32 : SignedPoly := [((1),[(0,3,5),(3,5,7)]), ((-1023/1000),[(0,3,5)]), ((-1023/1000),[(0,5,7)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 0) (c := 1) (d := 7) (e := 3) (sg := true) (by decide) (by decide +kernel)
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

def terms36 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause36 : Clause := [(terms36.index facts).getD []]

theorem clause36_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause36).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms36 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms36,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms37 : SignedPoly := [((-10137/20000),[]), ((1),[(3,5,9)]), ((1),[(3,7,8)]), ((1),[(7,8,9)])]

def clause37 : Clause := [(terms37.index facts).getD []]

theorem clause37_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause37).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms37 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 9 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms37,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation38 : Relation := .fan (0,2,4) 7

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .fan (0,3,5) 8

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .fan (1,2,3) 7

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .fan (2,3,4) 8

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .fan (5,8,9) 7

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .plucker ⟨3,1,4,5,7⟩

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .plucker ⟨5,1,2,3,9⟩

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .six 1 3 5 7 8 9

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .six 2 4 0 3 5 8

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .six 4 7 2 3 5 9

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .six 7 9 1 2 3 5

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .affine (4,5,7,9)

def clause49 : Clause := [(relation49.index facts false).getD []]

def terms50 : SignedPoly := [((1),[(3,4,9),(3,4,7)]), ((-1023/1000),[(3,4,9)]), ((1023/1000),[(3,7,9)])]

def clause50 : Clause := [(terms50.index facts).getD []]

theorem clause50_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause50).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms50 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 9) (c := 2) (d := 7) (e := 4) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms50,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation51 : Relation := .fan (1,3,9) 7

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .plucker ⟨3,0,1,8,9⟩

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .plucker ⟨7,2,3,4,9⟩

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .six 1 3 4 5 7 9

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .six 2 5 1 3 4 7

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .six 2 7 3 4 5 8

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .six 5 9 1 3 7 8

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .six 5 9 2 3 7 8

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .affine (1,7,8,9)

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .affine (2,3,5,7)

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .fan (1,2,4) 7

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .fan (2,3,5) 7

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .fan (2,5,8) 7

def clause63 : Clause := [(relation63.index facts false).getD []]

def relation64 : Relation := .fan (3,5,7) 8

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .plucker ⟨2,1,5,7,9⟩

def clause65 : Clause := [(relation65.index facts false).getD []]

def relation66 : Relation := .plucker ⟨7,1,2,3,4⟩

def clause66 : Clause := [(relation66.index facts false).getD []]

def relation67 : Relation := .plucker ⟨7,1,2,5,9⟩

def clause67 : Clause := [(relation67.index facts false).getD []]

def relation68 : Relation := .plucker ⟨7,2,3,4,5⟩

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .plucker ⟨8,2,3,5,7⟩

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .plucker ⟨9,1,2,5,7⟩

def clause70 : Clause := [(relation70.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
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
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   clause50_holds S hs,
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[1, 20, 14],⟨areaIndex (3,5,7),false,(628107/1000000)⟩⟩, .regular ⟨.polynomial 1,[2, 24, 14],⟨areaIndex (3,8,9),false,(442107/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[3, 25, 21],⟨areaIndex (5,8,9),false,(628107/1000000)⟩⟩, .regular ⟨.polynomial 2,[64, 45, 61, 49, 14],⟨areaIndex (1,2,5),true,(13659/125000)⟩⟩,
   .regular ⟨.polynomial 3,[0, 39, 48, 40, 12],⟨areaIndex (2,5,9),true,(107643/1000000)⟩⟩, .regular ⟨.polynomial 4,[42, 37, 41, 38, 8],⟨areaIndex (2,3,7),true,(59587/500000)⟩⟩,
   .regular ⟨.polynomial 5,[42, 27, 0, 29, 5],⟨areaIndex (2,3,8),true,(120401/1000000)⟩⟩, .regular ⟨.polynomial 6,[1, 29, 42, 31, 11],⟨areaIndex (3,7,9),true,(11403/100000)⟩⟩,
   .regular ⟨.polynomial 7,[31, 0, 30, 29, 7],⟨areaIndex (3,8,9),true,(2991/25000)⟩⟩, .regular ⟨.polynomial 8,[67, 45, 62, 5, 15],⟨areaIndex (0,2,5),true,(23993/250000)⟩⟩,
   .regular ⟨.polynomial 9,[68, 32, 63, 49, 16],⟨areaIndex (0,5,9),true,(131299/1000000)⟩⟩, .regular ⟨.polynomial 10,[47, 25, 6, 35, 12],⟨areaIndex (2,5,7),true,(116169/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(116169/1000000)⟩, ⟨areaIndex (0,5,9),true,(131299/1000000)⟩, ⟨areaIndex (0,2,5),true,(23993/250000)⟩,
   ⟨areaIndex (3,8,9),true,(2991/25000)⟩, ⟨areaIndex (3,7,9),true,(11403/100000)⟩, ⟨areaIndex (2,3,8),true,(120401/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(59587/500000)⟩, ⟨areaIndex (2,5,9),true,(107643/1000000)⟩, ⟨areaIndex (1,2,5),true,(13659/125000)⟩,
   ⟨areaIndex (5,8,9),false,(628107/1000000)⟩, ⟨areaIndex (3,8,9),false,(442107/1000000)⟩, ⟨areaIndex (3,5,7),false,(628107/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[63, 25, 59, 35, 10],⟨areaIndex (0,5,8),true,(58689/500000)⟩⟩, .regular ⟨.polynomial 12,[57, 35, 52, 48, 18],⟨areaIndex (2,5,9),true,(61343/500000)⟩⟩,
   .regular ⟨.polynomial 13,[48, 55, 2, 57, 47, 56, 22],⟨areaIndex (4,5,7),true,(176517/1000000)⟩⟩, .regular ⟨.polynomial 14,[3, 55, 45, 57, 46, 56, 23],⟨areaIndex (5,7,8),true,(13417/100000)⟩⟩,
   .regular ⟨.polynomial 15,[30, 62, 45, 58, 2, 57, 21],⟨areaIndex (2,5,7),true,(8321/62500)⟩⟩, .regular ⟨.polynomial 16,[32, 70, 64, 45, 66, 40, 18],⟨areaIndex (0,4,8),true,(19123/200000)⟩⟩,
   .regular ⟨.polynomial 17,[3, 53, 1, 43, 51, 40, 21],⟨areaIndex (3,7,9),true,(77771/500000)⟩⟩, .regular ⟨.polynomial 18,[55, 34, 5, 45, 54, 37, 20],⟨areaIndex (2,4,8),true,(51959/500000)⟩⟩,
   .regular ⟨.polynomial 19,[74, 34, 47, 9, 72, 37, 21],⟨areaIndex (0,4,7),true,(5437/50000)⟩⟩, .regular ⟨.polynomial 20,[51, 60, 59, 7, 66, 35, 18],⟨areaIndex (1,2,7),true,(94217/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[59, 36, 49, 8, 55, 44, 22],⟨areaIndex (2,3,7),true,(21519/125000)⟩⟩, .regular ⟨.polynomial 22,[79, 2, 56],⟨areaIndex (0,2,4),true,(14737/50000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(14737/50000)⟩, ⟨areaIndex (2,3,7),true,(21519/125000)⟩, ⟨areaIndex (1,2,7),true,(94217/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(5437/50000)⟩, ⟨areaIndex (2,4,8),true,(51959/500000)⟩, ⟨areaIndex (3,7,9),true,(77771/500000)⟩,
   ⟨areaIndex (0,4,8),true,(19123/200000)⟩, ⟨areaIndex (2,5,7),true,(8321/62500)⟩, ⟨areaIndex (5,7,8),true,(13417/100000)⟩,
   ⟨areaIndex (4,5,7),true,(176517/1000000)⟩, ⟨areaIndex (2,5,9),true,(61343/500000)⟩, ⟨areaIndex (0,5,8),true,(58689/500000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[75, 6, 50],⟨areaIndex (0,3,4),true,(56323/200000)⟩⟩, .regular ⟨.polynomial 24,[76, 12, 48],⟨areaIndex (0,3,5),true,(151689/500000)⟩⟩,
   .regular ⟨.polynomial 25,[4, 67, 3],⟨areaIndex (1,2,3),true,(359369/1000000)⟩⟩, .regular ⟨.polynomial 26,[20, 7, 53],⟨areaIndex (2,3,4),true,(317319/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[61, 11, 13],⟨areaIndex (2,4,5),true,(402653/1000000)⟩⟩, .regular ⟨.polynomial 28,[55, 20, 44],⟨areaIndex (3,4,9),true,(7641/25000)⟩⟩,
   .regular ⟨.polynomial 29,[53, 51, 14],⟨areaIndex (3,5,7),true,(32017/100000)⟩⟩, .regular ⟨.polynomial 30,[32, 12, 45],⟨areaIndex (3,5,7),false,(113113/200000)⟩⟩,
   .regular ⟨.polynomial 31,[16, 46, 44],⟨areaIndex (5,8,9),true,(32017/100000)⟩⟩, .support 32 ⟨areaIndex (0,3,5), areaIndex (3,5,7), areaIndex (0,5,7), (1023/1000)⟩ [7, 1] ⟨areaIndex (0,5,7),true,(27131/200000)⟩,
   .regular ⟨.polynomial 33,[7],⟨areaIndex (1,2,5),true,(359369/1000000)⟩⟩, .regular ⟨.polynomial 34,[63],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(359369/1000000)⟩, ⟨areaIndex (0,5,7),true,(27131/200000)⟩,
   ⟨areaIndex (5,8,9),true,(32017/100000)⟩, ⟨areaIndex (3,5,7),false,(113113/200000)⟩, ⟨areaIndex (3,5,7),true,(32017/100000)⟩,
   ⟨areaIndex (3,4,9),true,(7641/25000)⟩, ⟨areaIndex (2,4,5),true,(402653/1000000)⟩, ⟨areaIndex (2,3,4),true,(317319/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(359369/1000000)⟩, ⟨areaIndex (0,3,5),true,(151689/500000)⟩, ⟨areaIndex (0,3,4),true,(56323/200000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 34,[72],⟨areaIndex (3,4,5),false,(153/500)⟩⟩, .regular ⟨.polynomial 35,[9],⟨areaIndex (2,4,5),false,(682681/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[9],⟨areaIndex (2,3,4),false,(597347/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[49, 62, 26, 90, 94, 74, 25],⟨areaIndex (2,8,9),true,(12017/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[49, 21, 88, 92, 101, 13, 84],⟨areaIndex (1,2,7),true,(124471/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[49, 18, 82, 0, 100, 17, 16],⟨areaIndex (0,4,7),true,(162579/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[4, 27, 25, 75, 3, 5],⟨areaIndex (3,4,7),false,(110291/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[5, 28, 26, 76, 78, 13, 65],⟨areaIndex (3,7,9),true,(216341/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,8,9, true⟩,[6, 29, 27, 77, 4, 59, 11],⟨areaIndex (7,8,9),true,(124757/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[2, 61, 66, 71, 19, 95, 11],⟨areaIndex (0,5,8),true,(7317/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[48, 61, 37, 72, 23, 79, 75],⟨areaIndex (2,7,8),true,(51803/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[15, 31, 68, 70, 83, 24],⟨areaIndex (2,3,8),true,(142427/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(142427/1000000)⟩, ⟨areaIndex (2,7,8),true,(51803/500000)⟩, ⟨areaIndex (0,5,8),true,(7317/50000)⟩,
   ⟨areaIndex (7,8,9),true,(124757/1000000)⟩, ⟨areaIndex (3,7,9),true,(216341/1000000)⟩, ⟨areaIndex (3,4,7),false,(110291/250000)⟩,
   ⟨areaIndex (0,4,7),true,(162579/1000000)⟩, ⟨areaIndex (1,2,7),true,(124471/1000000)⟩, ⟨areaIndex (2,8,9),true,(12017/125000)⟩,
   ⟨areaIndex (2,3,4),false,(597347/1000000)⟩, ⟨areaIndex (2,4,5),false,(682681/1000000)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 7,0,2, false⟩,[49, 62, 4, 17, 105, 38, 103],⟨areaIndex (0,2,7),true,(125019/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[50, 63, 5, 18, 22, 14, 93],⟨areaIndex (1,2,7),true,(194213/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,3,5, true⟩,[51, 64, 6, 19, 51],⟨areaIndex (3,5,7),false,(252383/500000)⟩⟩, .regular ⟨.polynomial 36,[4, 72],⟨areaIndex (2,3,5),true,(21983/31250)⟩⟩,
   .regular ⟨.polynomial 37,[73, 7],⟨areaIndex (3,5,9),true,(724607/1000000)⟩⟩, .regular ⟨.polynomial 38,[4, 11, 86],⟨areaIndex (0,2,4),true,(190299/500000)⟩⟩,
   .regular ⟨.polynomial 39,[105, 8, 77],⟨areaIndex (0,3,5),true,(16617/50000)⟩⟩, .regular ⟨.polynomial 40,[5, 96, 32],⟨areaIndex (1,2,3),true,(91873/200000)⟩⟩,
   .regular ⟨.polynomial 41,[8, 36, 82],⟨areaIndex (2,3,4),true,(67869/200000)⟩⟩, .regular ⟨.polynomial 42,[41, 71, 12],⟨areaIndex (5,8,9),true,(351927/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[23, 93, 102, 6, 66],⟨areaIndex (2,5,9),true,(17803/125000)⟩⟩, .regular ⟨.polynomial 43,[101, 86, 100, 87, 8],⟨areaIndex (1,3,4),true,(352123/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(352123/1000000)⟩, ⟨areaIndex (2,5,9),true,(17803/125000)⟩, ⟨areaIndex (5,8,9),true,(351927/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(67869/200000)⟩, ⟨areaIndex (1,2,3),true,(91873/200000)⟩, ⟨areaIndex (0,3,5),true,(16617/50000)⟩,
   ⟨areaIndex (0,2,4),true,(190299/500000)⟩, ⟨areaIndex (3,5,9),true,(724607/1000000)⟩, ⟨areaIndex (2,3,5),true,(21983/31250)⟩,
   ⟨areaIndex (3,5,7),false,(252383/500000)⟩, ⟨areaIndex (1,2,7),true,(194213/1000000)⟩, ⟨areaIndex (0,2,7),true,(125019/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 5,[8, 81, 37, 83, 9],⟨areaIndex (2,3,8),true,(6453/40000)⟩⟩, .regular ⟨.polynomial 7,[84, 17, 8, 82, 10],⟨areaIndex (3,8,9),true,(173363/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[27, 9, 104, 3, 26],⟨areaIndex (1,5,9),true,(38227/100000)⟩⟩, .regular ⟨.polynomial 10,[11, 77, 4, 32, 64],⟨areaIndex (2,5,7),true,(136371/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[108, 11, 1, 99, 69],⟨areaIndex (2,5,9),true,(146233/1000000)⟩⟩, .regular ⟨.polynomial 13,[36, 106, 1, 5, 98, 107, 73],⟨areaIndex (4,5,7),true,(40873/200000)⟩⟩,
   .regular ⟨.polynomial 15,[80, 10, 95, 108, 1, 107, 71],⟨areaIndex (2,5,7),true,(40019/250000)⟩⟩, .regular ⟨.polynomial 45,[22, 109, 9, 108, 81, 107, 72],⟨areaIndex (5,7,8),true,(16619/100000)⟩⟩,
   .regular ⟨.polynomial 46,[13, 48, 91, 14, 119, 39, 29],⟨areaIndex (0,5,8),true,(89879/500000)⟩⟩, .regular ⟨.polynomial 47,[16, 102, 4, 96, 104, 3, 33],⟨areaIndex (4,7,9),true,(28047/200000)⟩⟩,
   .regular ⟨.polynomial 18,[18, 85, 5, 96, 105, 88, 71],⟨areaIndex (2,4,8),true,(13461/125000)⟩⟩, .regular ⟨.polynomial 21,[14, 85, 98, 6, 104, 18, 71],⟨areaIndex (2,3,7),true,(3014/15625)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(3014/15625)⟩, ⟨areaIndex (2,4,8),true,(13461/125000)⟩, ⟨areaIndex (4,7,9),true,(28047/200000)⟩,
   ⟨areaIndex (0,5,8),true,(89879/500000)⟩, ⟨areaIndex (5,7,8),true,(16619/100000)⟩, ⟨areaIndex (2,5,7),true,(40019/250000)⟩,
   ⟨areaIndex (4,5,7),true,(40873/200000)⟩, ⟨areaIndex (2,5,9),true,(146233/1000000)⟩, ⟨areaIndex (2,5,7),true,(136371/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(38227/100000)⟩, ⟨areaIndex (3,8,9),true,(173363/1000000)⟩, ⟨areaIndex (2,3,8),true,(6453/40000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 48,[16, 86, 114, 101, 37, 28, 36],⟨areaIndex (1,7,9),true,(97481/500000)⟩⟩, .regular ⟨.polynomial 25,[23, 114, 1],⟨areaIndex (1,2,3),true,(480109/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[13, 3, 100],⟨areaIndex (2,3,4),true,(362013/1000000)⟩⟩, .regular ⟨.polynomial 27,[108, 8, 9],⟨areaIndex (2,4,5),true,(457441/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[102, 14, 91],⟨areaIndex (3,4,9),true,(359363/1000000)⟩⟩, .regular ⟨.polynomial 29,[100, 98, 9],⟨areaIndex (3,5,7),true,(35219/100000)⟩⟩,
   .regular ⟨.polynomial 30,[0, 79, 92],⟨areaIndex (3,7,9),false,(368917/1000000)⟩⟩, .regular ⟨.polynomial 49,[13, 9, 93],⟨areaIndex (4,5,9),true,(547/1250)⟩⟩,
   .regular ⟨.polynomial 31,[12, 94, 35],⟨areaIndex (5,8,9),true,(383947/1000000)⟩⟩, .support 50 ⟨areaIndex (3,4,9), areaIndex (3,4,7), areaIndex (3,7,9), (1023/1000)⟩ [2, 38] ⟨areaIndex (3,4,9),false,(2027/3125)⟩,
   .regular ⟨.polynomial 33,[8],⟨areaIndex (1,2,5),true,(480109/1000000)⟩⟩, .regular ⟨.polynomial 34,[31],⟨areaIndex (3,4,5),false,(9267/31250)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(9267/31250)⟩, ⟨areaIndex (1,2,5),true,(480109/1000000)⟩, ⟨areaIndex (3,4,9),false,(2027/3125)⟩,
   ⟨areaIndex (5,8,9),true,(383947/1000000)⟩, ⟨areaIndex (4,5,9),true,(547/1250)⟩, ⟨areaIndex (3,7,9),false,(368917/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(35219/100000)⟩, ⟨areaIndex (3,4,9),true,(359363/1000000)⟩, ⟨areaIndex (2,4,5),true,(457441/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(362013/1000000)⟩, ⟨areaIndex (1,2,3),true,(480109/1000000)⟩, ⟨areaIndex (1,7,9),true,(97481/500000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 35,[9],⟨areaIndex (2,4,5),false,(637987/1000000)⟩⟩, .regular ⟨.polynomial 35,[9],⟨areaIndex (2,3,4),false,(542559/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[96, 109, 17, 137, 141, 121, 21],⟨areaIndex (2,8,9),true,(1541/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[2, 21, 20, 120, 12, 35],⟨areaIndex (2,3,7),true,(1547/8000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[3, 22, 21, 121, 2, 4],⟨areaIndex (3,4,7),false,(74113/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[4, 23, 22, 122, 124, 12, 36],⟨areaIndex (3,7,9),true,(125951/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,8,9, true⟩,[5, 24, 23, 123, 3, 105, 9],⟨areaIndex (7,8,9),true,(137213/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[9, 106, 29, 117, 3, 124, 120],⟨areaIndex (2,7,8),true,(107391/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[41, 24, 113, 115, 40, 4],⟨areaIndex (2,3,8),true,(33047/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[42, 25, 114, 116, 128, 28, 122],⟨areaIndex (2,8,9),true,(102807/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,3,9, true⟩,[43, 26, 115, 117, 41, 4],⟨areaIndex (3,8,9),true,(35983/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[96, 109, 5, 17, 21, 12, 139],⟨areaIndex (1,2,7),true,(257001/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(257001/1000000)⟩, ⟨areaIndex (3,8,9),true,(35983/200000)⟩, ⟨areaIndex (2,8,9),true,(102807/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(33047/200000)⟩, ⟨areaIndex (2,7,8),true,(107391/1000000)⟩, ⟨areaIndex (7,8,9),true,(137213/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(125951/500000)⟩, ⟨areaIndex (3,4,7),false,(74113/200000)⟩, ⟨areaIndex (2,3,7),true,(1547/8000)⟩,
   ⟨areaIndex (2,8,9),true,(1541/15625)⟩, ⟨areaIndex (2,3,4),false,(542559/1000000)⟩, ⟨areaIndex (2,4,5),false,(637987/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 7,3,5, true⟩,[97, 110, 6, 18, 97],⟨areaIndex (3,5,7),false,(93841/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,5,9, true⟩,[98, 16, 2, 120, 98],⟨areaIndex (5,8,9),false,(67649/125000)⟩⟩,
   .regular ⟨.polynomial 36,[6, 119],⟨areaIndex (2,3,5),true,(707241/1000000)⟩⟩, .regular ⟨.polynomial 37,[120, 8],⟨areaIndex (3,5,9),true,(737063/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[4, 141, 12],⟨areaIndex (1,2,3),true,(33961/62500)⟩⟩, .regular ⟨.polynomial 40,[109, 5, 142],⟨areaIndex (2,3,7),false,(343999/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[143, 29, 12],⟨areaIndex (1,3,9),true,(67483/125000)⟩⟩, .regular ⟨.polynomial 41,[10, 32, 129],⟨areaIndex (2,3,4),true,(365923/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[36, 118, 13],⟨areaIndex (5,8,9),true,(396403/1000000)⟩⟩, .regular ⟨.polynomial 3,[22, 140, 149, 6, 113],⟨areaIndex (2,5,9),true,(159111/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[2, 39, 7, 139, 21],⟨areaIndex (2,3,7),true,(48727/250000)⟩⟩, .regular ⟨.polynomial 52,[167, 12, 158, 4, 116],⟨areaIndex (1,3,8),true,(102927/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(102927/1000000)⟩, ⟨areaIndex (2,3,7),true,(48727/250000)⟩, ⟨areaIndex (2,5,9),true,(159111/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(396403/1000000)⟩, ⟨areaIndex (2,3,4),true,(365923/1000000)⟩, ⟨areaIndex (1,3,9),true,(67483/125000)⟩,
   ⟨areaIndex (2,3,7),false,(343999/1000000)⟩, ⟨areaIndex (1,2,3),true,(33961/62500)⟩, ⟨areaIndex (3,5,9),true,(737063/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(707241/1000000)⟩, ⟨areaIndex (5,8,9),false,(67649/125000)⟩, ⟨areaIndex (3,5,7),false,(93841/200000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 43,[150, 135, 149, 136, 11],⟨areaIndex (1,3,4),true,(378811/1000000)⟩⟩, .regular ⟨.polynomial 5,[10, 130, 2, 132, 12],⟨areaIndex (2,3,8),true,(44703/250000)⟩⟩,
   .regular ⟨.polynomial 7,[133, 20, 10, 131, 13],⟨areaIndex (3,8,9),true,(9801/50000)⟩⟩, .regular ⟨.polynomial 44,[28, 11, 153, 5, 75],⟨areaIndex (1,5,9),true,(496473/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[145, 22, 141, 139, 10],⟨areaIndex (4,7,9),true,(143529/1000000)⟩⟩, .regular ⟨.polynomial 12,[157, 13, 1, 148, 118],⟨areaIndex (2,5,9),true,(81483/500000)⟩⟩,
   .regular ⟨.polynomial 15,[128, 13, 143, 156, 0, 155, 119],⟨areaIndex (2,5,7),true,(86693/500000)⟩⟩, .regular ⟨.polynomial 54,[129, 6, 2, 157, 35, 156, 120],⟨areaIndex (4,5,7),true,(23143/100000)⟩⟩,
   .regular ⟨.polynomial 45,[25, 158, 11, 157, 130, 8, 121],⟨areaIndex (5,7,8),true,(92051/500000)⟩⟩, .regular ⟨.polynomial 55,[8, 2, 144, 34, 158, 41, 81],⟨areaIndex (1,4,7),true,(66751/250000)⟩⟩,
   .regular ⟨.polynomial 56,[146, 26, 141, 151, 144, 3, 16],⟨areaIndex (4,5,8),true,(2021/20000)⟩⟩, .regular ⟨.polynomial 18,[20, 134, 5, 145, 154, 0, 120],⟨areaIndex (2,4,8),true,(13869/125000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(13869/125000)⟩, ⟨areaIndex (4,5,8),true,(2021/20000)⟩, ⟨areaIndex (1,4,7),true,(66751/250000)⟩,
   ⟨areaIndex (5,7,8),true,(92051/500000)⟩, ⟨areaIndex (4,5,7),true,(23143/100000)⟩, ⟨areaIndex (2,5,7),true,(86693/500000)⟩,
   ⟨areaIndex (2,5,9),true,(81483/500000)⟩, ⟨areaIndex (4,7,9),true,(143529/1000000)⟩, ⟨areaIndex (1,5,9),true,(496473/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(9801/50000)⟩, ⟨areaIndex (2,3,8),true,(44703/250000)⟩, ⟨areaIndex (1,3,4),true,(378811/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 57,[161, 15, 141, 8, 12, 134, 121],⟨areaIndex (1,7,8),true,(28439/250000)⟩⟩, .regular ⟨.polynomial 58,[142, 7, 29, 21, 11, 135, 23],⟨areaIndex (2,3,7),true,(20499/100000)⟩⟩,
   .regular ⟨.polynomial 48,[21, 136, 164, 151, 39, 32, 86],⟨areaIndex (1,7,9),true,(251199/1000000)⟩⟩, .regular ⟨.polynomial 25,[27, 164, 1],⟨areaIndex (1,2,3),true,(554991/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[3, 1, 33],⟨areaIndex (1,8,9),true,(62771/125000)⟩⟩, .regular ⟨.polynomial 26,[15, 5, 151],⟨areaIndex (2,3,4),true,(95691/250000)⟩⟩,
   .regular ⟨.polynomial 60,[4, 11, 48],⟨areaIndex (2,3,5),true,(365283/500000)⟩⟩, .regular ⟨.polynomial 28,[153, 16, 142],⟨areaIndex (3,4,9),true,(19101/50000)⟩⟩,
   .regular ⟨.polynomial 29,[151, 149, 11],⟨areaIndex (3,5,7),true,(185051/500000)⟩⟩, .regular ⟨.polynomial 30,[0, 130, 143],⟨areaIndex (3,7,9),false,(70201/200000)⟩⟩,
   .support 50 ⟨areaIndex (3,4,9), areaIndex (3,4,7), areaIndex (3,7,9), (1023/1000)⟩ [0, 41] ⟨areaIndex (3,4,9),false,(550367/1000000)⟩, .regular ⟨.polynomial 33,[7],⟨areaIndex (1,2,5),true,(554991/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(554991/1000000)⟩, ⟨areaIndex (3,4,9),false,(550367/1000000)⟩, ⟨areaIndex (3,7,9),false,(70201/200000)⟩,
   ⟨areaIndex (3,5,7),true,(185051/500000)⟩, ⟨areaIndex (3,4,9),true,(19101/50000)⟩, ⟨areaIndex (2,3,5),true,(365283/500000)⟩,
   ⟨areaIndex (2,3,4),true,(95691/250000)⟩, ⟨areaIndex (1,8,9),true,(62771/125000)⟩, ⟨areaIndex (1,2,3),true,(554991/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(251199/1000000)⟩, ⟨areaIndex (2,3,7),true,(20499/100000)⟩, ⟨areaIndex (1,7,8),true,(28439/250000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 35,[6],⟨areaIndex (2,4,5),false,(154309/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,8,9, true⟩,[140, 166, 15, 37, 8, 39, 148],⟨areaIndex (7,8,9),true,(145419/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[98, 5, 19, 12, 2, 176],⟨areaIndex (1,5,7),true,(342321/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[2, 19, 20, 168, 9, 8],⟨areaIndex (2,3,7),true,(54399/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[3, 20, 21, 169, 171, 8, 36],⟨areaIndex (3,7,9),true,(271229/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[6, 152, 26, 163, 1, 170, 166],⟨areaIndex (2,7,8),true,(57027/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[139, 152, 1, 9, 14, 6, 182],⟨areaIndex (1,2,7),true,(299693/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,3,5, true⟩,[140, 153, 2, 10, 140],⟨areaIndex (3,5,7),false,(224939/500000)⟩⟩,
   .regular ⟨.polynomial 37,[161, 6],⟨areaIndex (3,5,9),true,(745269/1000000)⟩⟩, .regular ⟨.polynomial 40,[2, 182, 5],⟨areaIndex (1,2,3),true,(610289/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[150, 183, 6],⟨areaIndex (1,2,7),false,(95851/250000)⟩⟩, .regular ⟨.polynomial 40,[151, 4, 184],⟨areaIndex (2,3,7),false,(301307/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,3,7),false,(301307/1000000)⟩, ⟨areaIndex (1,2,7),false,(95851/250000)⟩, ⟨areaIndex (1,2,3),true,(610289/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(745269/1000000)⟩, ⟨areaIndex (3,5,7),false,(224939/500000)⟩, ⟨areaIndex (1,2,7),true,(299693/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(57027/500000)⟩, ⟨areaIndex (3,7,9),true,(271229/1000000)⟩, ⟨areaIndex (2,3,7),true,(54399/250000)⟩,
   ⟨areaIndex (1,5,7),true,(342321/1000000)⟩, ⟨areaIndex (7,8,9),true,(145419/1000000)⟩, ⟨areaIndex (2,4,5),false,(154309/250000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 61,[151, 5, 177],⟨areaIndex (1,4,7),false,(383189/1000000)⟩⟩, .regular ⟨.polynomial 51,[150, 186, 8],⟨areaIndex (1,7,9),false,(5308/15625)⟩⟩,
   .regular ⟨.polynomial 62,[10, 31, 17],⟨areaIndex (2,3,5),true,(190271/250000)⟩⟩, .regular ⟨.polynomial 63,[32, 9, 30],⟨areaIndex (2,5,8),true,(235771/500000)⟩⟩,
   .regular ⟨.polynomial 64,[8, 171, 169],⟨areaIndex (5,7,8),false,(131939/500000)⟩⟩, .regular ⟨.polynomial 65,[17, 178, 193, 34, 6],⟨areaIndex (2,5,9),true,(88339/500000)⟩⟩,
   .regular ⟨.polynomial 44,[18, 9, 192, 0, 114],⟨areaIndex (1,5,9),true,(114817/200000)⟩⟩, .regular ⟨.polynomial 66,[12, 178, 192, 184, 6],⟨areaIndex (2,3,7),true,(240777/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[13, 166, 17, 181, 6],⟨areaIndex (2,5,7),true,(87879/500000)⟩⟩, .regular ⟨.polynomial 68,[186, 24, 0, 180, 9],⟨areaIndex (4,5,7),true,(276979/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[6, 175, 16, 177, 5],⟨areaIndex (2,3,8),true,(12899/62500)⟩⟩, .regular ⟨.polynomial 70,[199, 169, 4, 184, 9],⟨areaIndex (2,5,9),true,(91311/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(91311/500000)⟩, ⟨areaIndex (2,3,8),true,(12899/62500)⟩, ⟨areaIndex (4,5,7),true,(276979/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(87879/500000)⟩, ⟨areaIndex (2,3,7),true,(240777/1000000)⟩, ⟨areaIndex (1,5,9),true,(114817/200000)⟩,
   ⟨areaIndex (2,5,9),true,(88339/500000)⟩, ⟨areaIndex (5,7,8),false,(131939/500000)⟩, ⟨areaIndex (2,5,8),true,(235771/500000)⟩,
   ⟨areaIndex (2,3,5),true,(190271/250000)⟩, ⟨areaIndex (1,7,9),false,(5308/15625)⟩, ⟨areaIndex (1,4,7),false,(383189/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 15,[170, 14, 185, 198, 0, 197, 161],⟨areaIndex (2,5,7),true,(92411/500000)⟩⟩, .regular ⟨.polynomial 56,[185, 19, 180, 190, 183, 0, 13],⟨areaIndex (4,5,8),true,(60477/500000)⟩⟩,
   .regular ⟨.polynomial 18,[11, 173, 2, 184, 193, 0, 159],⟨areaIndex (2,4,8),true,(60811/500000)⟩⟩, .regular ⟨.polynomial 26,[4, 0, 185],⟨areaIndex (2,3,4),true,(210503/500000)⟩⟩,
   .regular ⟨.polynomial 60,[8, 3, 31],⟨areaIndex (2,3,5),true,(795701/1000000)⟩⟩, .regular ⟨.polynomial 27,[194, 4, 7],⟨areaIndex (2,4,5),true,(554801/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[1],⟨areaIndex (3,4,5),false,(204299/1000000)⟩⟩, .regular ⟨.polynomial 35,[3],⟨areaIndex (2,4,5),false,(289497/500000)⟩⟩,
   .regular ⟨.polynomial 35,[2],⟨areaIndex (2,3,4),false,(445199/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[1, 11, 8, 198, 0, 2],⟨areaIndex (3,4,7),false,(33049/125000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(33049/125000)⟩, ⟨areaIndex (2,3,4),false,(445199/1000000)⟩, ⟨areaIndex (2,4,5),false,(289497/500000)⟩,
   ⟨areaIndex (3,4,5),false,(204299/1000000)⟩, ⟨areaIndex (2,4,5),true,(554801/1000000)⟩, ⟨areaIndex (2,3,5),true,(795701/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(210503/500000)⟩, ⟨areaIndex (2,4,8),true,(60811/500000)⟩, ⟨areaIndex (4,5,8),true,(60477/500000)⟩,
   ⟨areaIndex (2,5,7),true,(92411/500000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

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
  exact false_of_endpoints (l := 193) (u := 0)
    (index := areaIndex (3,4,7)) (low := (279/1000))
    (high := (33049/125000)) hb14
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmpmpmmmStage0
