module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage SE_HA/rmpppmpmm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpppmpmmStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(307023/500000)), ((21139/200000),(589857/1000000)), ((93/250),(881577/1000000)), ((83193/200000),(907/1000)), ((79249/250000),(881577/1000000)), ((505817/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((16869/40000),(907/1000)), ((82381/500000),(196689/250000)), ((21133/200000),(317921/500000)), ((10339/31250),(860159/1000000)), ((71/100),(1)), ((119863/1000000),(147617/250000))]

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
   Bracket.fact (1,7,8) true, Bracket.fact (2,7,8) true, Bracket.fact (7,8,9) true,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) false,
   Bracket.fact (3,5,7) true, Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) false,
   Bracket.fact (0,8,9) false, Bracket.fact (0,2,7) true, Bracket.fact (1,7,9) false,
   Bracket.fact (0,2,8) true, Bracket.fact (1,8,9) false, Bracket.fact (1,5,7) false,
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true,
   Bracket.fact (0,4,8) true, Bracket.fact (1,3,7) true, Bracket.fact (2,4,7) false,
   Bracket.fact (4,7,9) true, Bracket.fact (5,7,9) false, Bracket.fact (5,8,9) false,
   Bracket.fact (0,4,7) false, Bracket.fact (1,3,8) true, Bracket.fact (1,4,8) true,
   Bracket.fact (2,4,8) true, Bracket.fact (4,8,9) true, Bracket.fact (1,4,7) false]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(417215584729/500000000000)⟩, ⟨areaIndex (3,5,9),false,(814107/1000000)⟩, ⟨areaIndex (2,4,9),false,(41279881367/62500000000)⟩,
   ⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (2,3,9),false,(123580509/250000000)⟩, ⟨areaIndex (2,3,5),false,(241351/250000)⟩,
   ⟨areaIndex (1,5,9),false,(47835725763/50000000000)⟩, ⟨areaIndex (1,4,9),false,(868977828237/1000000000000)⟩, ⟨areaIndex (1,4,5),false,(881577/1000000)⟩,
   ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,3,4),false,(161282235907/200000000000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,5),false,(775908536049/1000000000000)⟩,
   ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,2,9),false,(75659373/125000000)⟩,
   ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (0,2,3),false,(436153754229/500000000000)⟩, ⟨areaIndex (0,1,3),false,(393423483789/500000000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(279/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(279/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩,
   ⟨areaIndex (4,5,9),true,(347/500)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,9),true,(347/500)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(279/1000)⟩,
   ⟨areaIndex (2,4,9),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩,
   ⟨areaIndex (1,5,9),true,(65736200711/500000000000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,3,4),true,(279/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(279/1000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(63846245771/500000000000)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩,
   ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(42278126727/125000000000)⟩, ⟨areaIndex (0,1,9),true,(93/1000)⟩,
   ⟨areaIndex (0,1,8),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(279/1000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (417215584729/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (41279881367/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (47835725763/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (868977828237/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (161282235907/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[4, 5]), ((-1),[0, 4])] (775908536049/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (75659373/125000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (436153754229/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (393423483789/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,5,9) false true
      [((-1),[1, 13]), ((-1),[5, 12]), ((1),[1, 5])] (65736200711/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (63846245771/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (42278126727/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (3,5,9) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (3,5,9) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (4,5,9) 7

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨2,0,1,4,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨3,1,2,5,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨3,5,7,8,9⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨4,0,2,5,9⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨4,0,2,8,9⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨4,2,5,7,9⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨5,0,1,4,9⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨5,1,2,3,9⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .plucker ⟨5,3,7,8,9⟩

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .plucker ⟨5,4,7,8,9⟩

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .plucker ⟨7,2,4,5,9⟩

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .plucker ⟨9,1,2,4,5⟩

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .plucker ⟨9,3,4,5,7⟩

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 0 2 1 3 5 9

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 0 2 4 5 7 9

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 0 8 1 3 4 5

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .six 4 8 0 1 3 5

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .six 4 9 0 3 5 7

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .six 5 9 0 1 3 7

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .six 5 9 0 3 4 7

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .six 7 8 3 4 5 9

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .six 7 9 0 2 4 5

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (0,1,3,7)

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (0,3,5,8)

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (0,4,5,8)

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .affine (2,4,7,9)

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .affine (3,7,8,9)

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .affine (4,7,8,9)

def clause32 : Clause := [(relation32.index facts true).getD []]

def terms33 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms34 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms34 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms34,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms35 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,4,9)]), ((-1),[(4,5,9)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms36 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

def clause36 : Clause := [(terms36.index facts).getD []]

theorem clause36_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause36).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms36 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms36,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms37 : SignedPoly := [((1),[(1,3,5),(3,5,9)]), ((-105741/100000),[(1,3,5)]), ((-105741/100000),[(1,5,9)])]

def clause37 : Clause := [(terms37.index facts).getD []]

theorem clause37_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause37).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms37 ?_ (by decide +kernel)
  have hc := (pentagon_occupancy_of_signs S.domain hs 5 1 2 9 3 7 8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)).2
  norm_num [terms37,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms38 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause38 : Clause := [(terms38.index facts).getD []]

theorem clause38_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause38).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms38 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms38,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms39 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause39 : Clause := [(terms39.index facts).getD []]

theorem clause39_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause39).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms39 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms39,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms40 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause40 : Clause := [(terms40.index facts).getD []]

theorem clause40_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause40).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms40 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms40,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms41 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(3,7,8)]), ((1),[(5,7,8)])]

def clause41 : Clause := [(terms41.index facts).getD []]

theorem clause41_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause41).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms41 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 3 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms41,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms42 : SignedPoly := [((-10137/20000),[]), ((1),[(3,5,9)]), ((1),[(3,7,8)]), ((1),[(5,7,8)])]

def clause42 : Clause := [(terms42.index facts).getD []]

theorem clause42_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause42).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms42 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 9 3 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms42,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms43 : SignedPoly := [((-10137/20000),[]), ((1),[(4,5,9)]), ((1),[(4,7,8)]), ((1),[(5,7,8)])]

def clause43 : Clause := [(terms43.index facts).getD []]

theorem clause43_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause43).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms43 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 9 4 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms43,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation44 : Relation := .fan (0,4,5) 8

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .fan (1,4,5) 8

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .fan (1,5,7) 8

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .fan (2,4,5) 8

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .fan (2,4,9) 7

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .plucker ⟨2,0,1,3,5⟩

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .plucker ⟨2,0,4,5,9⟩

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .plucker ⟨2,1,4,5,9⟩

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .plucker ⟨4,1,2,5,9⟩

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .plucker ⟨4,2,3,5,9⟩

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .plucker ⟨5,0,2,4,9⟩

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .plucker ⟨5,2,3,4,9⟩

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .plucker ⟨7,2,3,4,9⟩

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .plucker ⟨9,0,1,2,4⟩

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .plucker ⟨9,0,1,4,5⟩

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .plucker ⟨9,0,2,4,5⟩

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .plucker ⟨9,1,2,5,7⟩

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .six 0 2 1 5 7 9

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .six 0 7 2 3 4 5

def clause63 : Clause := [(relation63.index facts false).getD []]

def relation64 : Relation := .six 1 7 3 4 5 9

def clause64 : Clause := [(relation64.index facts false).getD []]

def relation65 : Relation := .six 2 7 3 4 5 9

def clause65 : Clause := [(relation65.index facts false).getD []]

def relation66 : Relation := .six 3 7 0 1 2 9

def clause66 : Clause := [(relation66.index facts false).getD []]

def relation67 : Relation := .six 4 7 0 1 2 9

def clause67 : Clause := [(relation67.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   clause33_holds S hbox hs,
   clause34_holds S hbox hs,
   clause35_holds S hbox hs,
   clause36_holds S hbox hs,
   clause37_holds S hs,
   clause38_holds S hs,
   clause39_holds S hs,
   clause40_holds S hs,
   clause41_holds S hs,
   clause42_holds S hs,
   clause43_holds S hs,
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[1, 32, 28],⟨areaIndex (5,7,9),false,(628107/1000000)⟩⟩, .regular ⟨.polynomial 1,[2, 32, 23],⟨areaIndex (3,8,9),false,(628107/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[2, 28, 25],⟨areaIndex (4,5,7),false,(14451/31250)⟩⟩, .regular ⟨.polynomial 3,[69, 51, 67, 54, 23],⟨areaIndex (1,2,5),true,(46509/500000)⟩⟩,
   .regular ⟨.polynomial 4,[70, 43, 65, 54, 21],⟨areaIndex (1,2,4),true,(23709/250000)⟩⟩, .regular ⟨.polynomial 5,[1, 46, 55, 48, 17],⟨areaIndex (2,5,9),true,(13183/125000)⟩⟩,
   .regular ⟨.polynomial 6,[57, 36, 54, 47, 11],⟨areaIndex (1,3,9),true,(133709/1000000)⟩⟩, .regular ⟨.polynomial 7,[38, 35, 37, 36, 5],⟨areaIndex (3,5,7),true,(58263/500000)⟩⟩,
   .regular ⟨.polynomial 8,[69, 35, 63, 47, 21],⟨areaIndex (2,4,5),true,(5549/15625)⟩⟩, .regular ⟨.polynomial 9,[70, 34, 63, 48, 22],⟨areaIndex (2,4,8),true,(17087/125000)⟩⟩,
   .regular ⟨.polynomial 10,[1, 36, 50, 37, 12],⟨areaIndex (4,5,7),true,(5909/40000)⟩⟩, .regular ⟨.polynomial 11,[75, 38, 66, 56, 19],⟨areaIndex (0,5,9),true,(5741/50000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(5741/50000)⟩, ⟨areaIndex (4,5,7),true,(5909/40000)⟩, ⟨areaIndex (2,4,8),true,(17087/125000)⟩,
   ⟨areaIndex (2,4,5),true,(5549/15625)⟩, ⟨areaIndex (3,5,7),true,(58263/500000)⟩, ⟨areaIndex (1,3,9),true,(133709/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(13183/125000)⟩, ⟨areaIndex (1,2,4),true,(23709/250000)⟩, ⟨areaIndex (1,2,5),true,(46509/500000)⟩,
   ⟨areaIndex (4,5,7),false,(14451/31250)⟩, ⟨areaIndex (3,8,9),false,(628107/1000000)⟩, ⟨areaIndex (5,7,9),false,(628107/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[8, 42, 60, 6, 17],⟨areaIndex (1,5,9),true,(71341/500000)⟩⟩, .regular ⟨.polynomial 13,[5, 35, 43, 37, 12],⟨areaIndex (3,5,8),true,(120009/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[3, 36, 41, 38, 13],⟨areaIndex (4,5,8),true,(124629/1000000)⟩⟩, .regular ⟨.polynomial 15,[55, 38, 53, 41, 12],⟨areaIndex (2,7,9),true,(112219/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[66, 43, 3, 55, 23],⟨areaIndex (2,5,9),true,(120083/1000000)⟩⟩, .regular ⟨.polynomial 17,[50, 40, 47, 43, 17],⟨areaIndex (3,7,9),true,(108443/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[66, 77, 48, 84, 11, 78, 37],⟨areaIndex (1,5,9),true,(32447/200000)⟩⟩, .regular ⟨.polynomial 19,[8, 78, 42, 80, 45, 79, 19],⟨areaIndex (0,2,7),true,(69959/500000)⟩⟩,
   .regular ⟨.polynomial 20,[69, 72, 56, 83, 68, 74, 28],⟨areaIndex (0,3,8),true,(22491/200000)⟩⟩, .regular ⟨.polynomial 21,[86, 6, 69, 75, 85, 55, 37],⟨areaIndex (1,4,8),true,(24533/200000)⟩⟩,
   .regular ⟨.polynomial 22,[79, 48, 75, 55, 78, 49, 35],⟨areaIndex (3,5,7),true,(132293/1000000)⟩⟩, .regular ⟨.polynomial 23,[88, 46, 70, 11, 79, 4, 24],⟨areaIndex (0,1,7),true,(3977/31250)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(3977/31250)⟩, ⟨areaIndex (3,5,7),true,(132293/1000000)⟩, ⟨areaIndex (1,4,8),true,(24533/200000)⟩,
   ⟨areaIndex (0,3,8),true,(22491/200000)⟩, ⟨areaIndex (0,2,7),true,(69959/500000)⟩, ⟨areaIndex (1,5,9),true,(32447/200000)⟩,
   ⟨areaIndex (3,7,9),true,(108443/1000000)⟩, ⟨areaIndex (2,5,9),true,(120083/1000000)⟩, ⟨areaIndex (2,7,9),true,(112219/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(124629/1000000)⟩, ⟨areaIndex (3,5,8),true,(120009/1000000)⟩, ⟨areaIndex (1,5,9),true,(71341/500000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[82, 47, 59, 12, 80, 51, 25],⟨areaIndex (0,4,7),true,(136157/1000000)⟩⟩, .regular ⟨.polynomial 25,[61, 46, 52, 54, 58, 49, 26],⟨areaIndex (4,7,8),true,(100527/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[87, 49, 81, 10, 86, 52, 29],⟨areaIndex (0,7,9),true,(76183/500000)⟩⟩, .regular ⟨.polynomial 27,[3, 83, 74],⟨areaIndex (0,1,3),true,(19579/62500)⟩⟩,
   .regular ⟨.polynomial 28,[7, 80, 14],⟨areaIndex (0,3,5),true,(40683/125000)⟩⟩, .regular ⟨.polynomial 29,[83, 81, 14],⟨areaIndex (0,4,5),true,(310629/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[70, 14, 56],⟨areaIndex (2,4,9),true,(298219/1000000)⟩⟩, .regular ⟨.polynomial 31,[60, 13, 52],⟨areaIndex (3,8,9),true,(294443/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[6, 58, 53],⟨areaIndex (4,8,9),true,(286527/1000000)⟩⟩, .regular ⟨.polynomial 33,[24],⟨areaIndex (2,4,9),false,(10076/15625)⟩⟩,
   .regular ⟨.polynomial 33,[3],⟨areaIndex (2,4,5),false,(701781/1000000)⟩⟩, .regular ⟨.polynomial 34,[62],⟨areaIndex (2,5,9),false,(153/500)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(153/500)⟩, ⟨areaIndex (2,4,5),false,(701781/1000000)⟩, ⟨areaIndex (2,4,9),false,(10076/15625)⟩,
   ⟨areaIndex (4,8,9),true,(286527/1000000)⟩, ⟨areaIndex (3,8,9),true,(294443/1000000)⟩, ⟨areaIndex (2,4,9),true,(298219/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(310629/1000000)⟩, ⟨areaIndex (0,3,5),true,(40683/125000)⟩, ⟨areaIndex (0,1,3),true,(19579/62500)⟩,
   ⟨areaIndex (0,7,9),true,(76183/500000)⟩, ⟨areaIndex (4,7,8),true,(100527/1000000)⟩, ⟨areaIndex (0,4,7),true,(136157/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 35,[63],⟨areaIndex (3,4,9),false,(186137/1000000)⟩⟩, .regular ⟨.polynomial 35,[70],⟨areaIndex (4,5,9),false,(787137/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[74],⟨areaIndex (3,5,9),false,(787137/1000000)⟩⟩, .regular ⟨.polynomial 36,[69],⟨areaIndex (3,4,5),false,(186137/1000000)⟩⟩,
   .support 37 ⟨areaIndex (1,3,5), areaIndex (3,5,9), areaIndex (1,5,9), (105741/100000)⟩ [88, 1] ⟨areaIndex (1,5,9),true,(35477/200000)⟩, .regular ⟨.polynomial 38,[11],⟨areaIndex (0,2,5),true,(310629/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[78],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 40,[34],⟨areaIndex (2,3,4),false,(10076/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,1,5, false⟩,[64, 91, 100, 20, 108, 54],⟨areaIndex (1,5,7),false,(186279/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,4,8, false⟩,[60, 27, 18, 101, 99, 79, 12],⟨areaIndex (4,7,8),true,(23173/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,2, false⟩,[60, 31, 98, 100, 112, 41, 42],⟨areaIndex (1,2,8),true,(46611/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[61, 32, 99, 101, 19, 96, 95],⟨areaIndex (1,3,8),true,(66849/200000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(66849/200000)⟩, ⟨areaIndex (1,2,8),true,(46611/500000)⟩, ⟨areaIndex (4,7,8),true,(23173/200000)⟩,
   ⟨areaIndex (1,5,7),false,(186279/250000)⟩, ⟨areaIndex (2,3,4),false,(10076/15625)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (0,2,5),true,(310629/1000000)⟩, ⟨areaIndex (1,5,9),true,(35477/200000)⟩, ⟨areaIndex (3,4,5),false,(186137/1000000)⟩,
   ⟨areaIndex (3,5,9),false,(787137/1000000)⟩, ⟨areaIndex (4,5,9),false,(787137/1000000)⟩, ⟨areaIndex (3,4,9),false,(186137/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[62, 33, 100, 102, 28, 88, 86],⟨areaIndex (2,7,8),true,(122829/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[63, 34, 101, 103, 105, 84, 26],⟨areaIndex (3,7,8),true,(97709/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,2,5, false⟩,[63, 76, 23, 25, 8, 15, 14],⟨areaIndex (2,5,7),false,(266789/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[62, 86, 97, 98, 101, 92, 20],⟨areaIndex (2,7,9),true,(116667/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[8, 87, 92, 94, 10, 23, 22],⟨areaIndex (0,5,7),true,(4887/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[9, 88, 93, 95, 6, 5, 31],⟨areaIndex (1,7,8),true,(132227/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,9, true⟩,[11, 31, 92, 96, 58, 18],⟨areaIndex (2,7,9),false,(12591/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,1,9, true⟩,[21, 81, 3, 95, 105, 62],⟨areaIndex (1,7,9),false,(151231/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,0,5, true⟩,[5, 80, 7, 93, 14, 3],⟨areaIndex (0,5,8),true,(21731/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,1,9, true⟩,[6, 81, 8, 94, 107, 63, 1],⟨areaIndex (1,8,9),false,(17811/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,2,9, true⟩,[7, 82, 9, 95, 22, 3],⟨areaIndex (2,8,9),false,(155189/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[8, 83, 10, 96, 102, 36],⟨areaIndex (3,5,8),true,(72009/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(72009/500000)⟩, ⟨areaIndex (2,8,9),false,(155189/500000)⟩, ⟨areaIndex (1,8,9),false,(17811/25000)⟩,
   ⟨areaIndex (0,5,8),true,(21731/200000)⟩, ⟨areaIndex (1,7,9),false,(151231/250000)⟩, ⟨areaIndex (2,7,9),false,(12591/31250)⟩,
   ⟨areaIndex (1,7,8),true,(132227/1000000)⟩, ⟨areaIndex (0,5,7),true,(4887/15625)⟩, ⟨areaIndex (2,7,9),true,(116667/1000000)⟩,
   ⟨areaIndex (2,5,7),false,(266789/500000)⟩, ⟨areaIndex (3,7,8),true,(97709/1000000)⟩, ⟨areaIndex (2,7,8),true,(122829/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 7,3,4, true⟩,[21, 83, 42, 37, 20, 23],⟨areaIndex (3,4,7),false,(120161/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,1,5, true⟩,[22, 83, 29, 1, 109, 20],⟨areaIndex (1,5,8),true,(114451/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,2,5, true⟩,[23, 84, 30, 2, 105, 45],⟨areaIndex (2,5,8),true,(51983/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,3,9, false⟩,[24, 85, 31, 3, 24],⟨areaIndex (3,8,9),false,(550119/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,4,5, false⟩,[25, 86, 32, 4, 100, 91],⟨areaIndex (4,5,8),true,(27593/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,1,9, true⟩,[1, 86, 47, 15, 74, 7],⟨areaIndex (1,7,9),false,(36529/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,2,9, true⟩,[2, 87, 48, 16, 70, 7],⟨areaIndex (2,7,9),false,(46283/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,3,5, false⟩,[3, 88, 49, 17, 7, 97],⟨areaIndex (3,5,7),true,(75827/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,4,5, false⟩,[4, 89, 50, 18, 104, 3, 95],⟨areaIndex (4,5,7),true,(208609/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,2,5, false⟩,[31, 92, 95, 0, 34, 33],⟨areaIndex (2,5,7),false,(20559/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,2,9, false⟩,[32, 93, 96, 1, 39, 53],⟨areaIndex (2,7,9),true,(119891/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,3,9, true⟩,[33, 94, 97, 2, 104, 101],⟨areaIndex (3,7,9),true,(114959/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(114959/1000000)⟩, ⟨areaIndex (2,7,9),true,(119891/1000000)⟩, ⟨areaIndex (2,5,7),false,(20559/40000)⟩,
   ⟨areaIndex (4,5,7),true,(208609/1000000)⟩, ⟨areaIndex (3,5,7),true,(75827/500000)⟩, ⟨areaIndex (2,7,9),false,(46283/125000)⟩,
   ⟨areaIndex (1,7,9),false,(36529/62500)⟩, ⟨areaIndex (4,5,8),true,(27593/200000)⟩, ⟨areaIndex (3,8,9),false,(550119/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(51983/500000)⟩, ⟨areaIndex (1,5,8),true,(114451/1000000)⟩, ⟨areaIndex (3,4,7),false,(120161/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,9), 7,5,9, true⟩,[34, 95, 98, 3, 34],⟨areaIndex (5,7,9),false,(60691/125000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,4,5, false⟩,[0, 94, 95, 97, 4, 100],⟨areaIndex (4,5,8),true,(172889/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[24, 98],⟨areaIndex (2,3,5),true,(697559/1000000)⟩⟩, .regular ⟨.polynomial 42,[25, 99],⟨areaIndex (3,5,9),true,(697559/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[30, 100],⟨areaIndex (4,5,9),true,(143143/200000)⟩⟩, .regular ⟨.polynomial 44,[131, 20, 3],⟨areaIndex (0,4,5),true,(23409/62500)⟩⟩,
   .regular ⟨.polynomial 45,[56, 16, 4],⟨areaIndex (1,4,5),true,(82001/200000)⟩⟩, .regular ⟨.polynomial 46,[17, 25, 103],⟨areaIndex (1,5,7),true,(169839/500000)⟩⟩,
   .regular ⟨.polynomial 47,[70, 17, 6],⟨areaIndex (2,4,5),true,(413551/1000000)⟩⟩, .regular ⟨.polynomial 48,[121, 10, 107],⟨areaIndex (2,4,9),true,(305891/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[148, 7, 40, 133, 101],⟨areaIndex (1,2,5),true,(53743/500000)⟩⟩, .regular ⟨.polynomial 50,[41, 1, 142, 2, 47],⟨areaIndex (0,2,4),true,(87241/200000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(87241/200000)⟩, ⟨areaIndex (1,2,5),true,(53743/500000)⟩, ⟨areaIndex (2,4,9),true,(305891/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(413551/1000000)⟩, ⟨areaIndex (1,5,7),true,(169839/500000)⟩, ⟨areaIndex (1,4,5),true,(82001/200000)⟩,
   ⟨areaIndex (0,4,5),true,(23409/62500)⟩, ⟨areaIndex (4,5,9),true,(143143/200000)⟩, ⟨areaIndex (3,5,9),true,(697559/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(697559/1000000)⟩, ⟨areaIndex (4,5,8),true,(172889/1000000)⟩, ⟨areaIndex (5,7,9),false,(60691/125000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 50,[42, 2, 143, 3, 102],⟨areaIndex (2,5,9),true,(151409/1000000)⟩⟩, .regular ⟨.polynomial 5,[2, 126, 135, 10, 49],⟨areaIndex (1,2,3),true,(24467/100000)⟩⟩,
   .regular ⟨.polynomial 51,[3, 4, 136, 5, 50],⟨areaIndex (1,2,4),true,(116567/500000)⟩⟩, .regular ⟨.polynomial 52,[1, 19, 134, 12, 97],⟨areaIndex (2,3,7),true,(10299/100000)⟩⟩,
   .regular ⟨.polynomial 8,[4, 11, 10, 6, 53],⟨areaIndex (0,4,9),true,(608121/1000000)⟩⟩, .regular ⟨.polynomial 53,[2, 12, 10, 7, 54],⟨areaIndex (1,4,9),true,(16659/40000)⟩⟩,
   .regular ⟨.polynomial 54,[134, 13, 56, 50, 55],⟨areaIndex (3,4,9),true,(56749/500000)⟩⟩, .regular ⟨.polynomial 54,[135, 14, 56, 54, 51],⟨areaIndex (2,4,9),true,(371001/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[136, 15, 57, 55, 58],⟨areaIndex (3,4,5),true,(107087/1000000)⟩⟩, .regular ⟨.polynomial 55,[51, 16, 15, 8, 58],⟨areaIndex (0,5,9),true,(99401/250000)⟩⟩,
   .regular ⟨.polynomial 56,[59, 55, 58, 54, 17],⟨areaIndex (2,3,5),false,(170279/200000)⟩⟩, .regular ⟨.polynomial 56,[20, 18, 59, 55, 56],⟨areaIndex (2,4,5),true,(35119/62500)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(35119/62500)⟩, ⟨areaIndex (2,3,5),false,(170279/200000)⟩, ⟨areaIndex (0,5,9),true,(99401/250000)⟩,
   ⟨areaIndex (3,4,5),true,(107087/1000000)⟩, ⟨areaIndex (2,4,9),true,(371001/1000000)⟩, ⟨areaIndex (3,4,9),true,(56749/500000)⟩,
   ⟨areaIndex (1,4,9),true,(16659/40000)⟩, ⟨areaIndex (0,4,9),true,(608121/1000000)⟩, ⟨areaIndex (2,3,7),true,(10299/100000)⟩,
   ⟨areaIndex (1,2,4),true,(116567/500000)⟩, ⟨areaIndex (1,2,3),true,(24467/100000)⟩, ⟨areaIndex (2,5,9),true,(151409/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 57,[8, 122, 136, 24, 35],⟨areaIndex (2,7,9),true,(42171/250000)⟩⟩, .regular ⟨.polynomial 58,[159, 5, 8, 147, 104],⟨areaIndex (0,2,9),true,(104787/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[160, 21, 4, 8, 111],⟨areaIndex (1,5,9),true,(263769/1000000)⟩⟩, .regular ⟨.polynomial 60,[112, 63, 5, 7, 22],⟨areaIndex (0,2,9),false,(34039/200000)⟩⟩,
   .regular ⟨.polynomial 16,[107, 64, 150, 23, 8],⟨areaIndex (1,5,9),false,(537319/1000000)⟩⟩, .regular ⟨.polynomial 61,[151, 124, 2, 4, 65],⟨areaIndex (1,7,9),true,(115099/500000)⟩⟩,
   .regular ⟨.polynomial 17,[11, 125, 26, 128, 64],⟨areaIndex (3,7,9),true,(24529/200000)⟩⟩, .regular ⟨.polynomial 62,[23, 5, 126, 169, 1, 61, 2],⟨areaIndex (0,2,7),true,(61903/250000)⟩⟩,
   .regular ⟨.polynomial 63,[148, 51, 11, 0, 8, 160, 9],⟨areaIndex (0,4,7),true,(39003/200000)⟩⟩, .regular ⟨.polynomial 64,[65, 39, 68, 60, 28, 152, 29],⟨areaIndex (1,4,7),false,(129683/500000)⟩⟩,
   .regular ⟨.polynomial 65,[66, 39, 69, 36, 30, 146, 29],⟨areaIndex (2,3,7),false,(5573/40000)⟩⟩, .regular ⟨.polynomial 66,[173, 4, 157, 163, 9, 154, 0],⟨areaIndex (0,1,9),true,(213889/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(213889/1000000)⟩, ⟨areaIndex (2,3,7),false,(5573/40000)⟩, ⟨areaIndex (1,4,7),false,(129683/500000)⟩,
   ⟨areaIndex (0,4,7),true,(39003/200000)⟩, ⟨areaIndex (0,2,7),true,(61903/250000)⟩, ⟨areaIndex (3,7,9),true,(24529/200000)⟩,
   ⟨areaIndex (1,7,9),true,(115099/500000)⟩, ⟨areaIndex (1,5,9),false,(537319/1000000)⟩, ⟨areaIndex (0,2,9),false,(34039/200000)⟩,
   ⟨areaIndex (1,5,9),true,(263769/1000000)⟩, ⟨areaIndex (0,2,9),true,(104787/1000000)⟩, ⟨areaIndex (2,7,9),true,(42171/250000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 67,[8, 2, 158, 3, 0, 148, 134],⟨areaIndex (0,1,2),false,(263/4000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,1,2),false,(263/4000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

theorem excluded (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : False := by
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
  exact false_of_endpoints (l := 175) (u := 0)
    (index := areaIndex (0,1,2)) (low := (93/1000))
    (high := (263/4000)) hb10
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpppmpmmStage0
