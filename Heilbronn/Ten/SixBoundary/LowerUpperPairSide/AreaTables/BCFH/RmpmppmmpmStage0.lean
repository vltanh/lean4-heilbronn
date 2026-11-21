module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage BC_FH/rmpmppmmpm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmpmppmmpmStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(44639/62500)), ((21139/200000),(260757/500000)), ((478337/1000000),(881577/1000000)), ((83193/200000),(907/1000)), ((478337/1000000),(881577/1000000)), ((18607/40000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((4344/15625),(184993/250000)), ((212863/1000000),(656731/1000000)), ((28341/250000),(73849/100000)), ((45259/100000),(448229/500000)), ((71/100),(1)), ((119863/1000000),(508997/1000000))]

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
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true,
   Bracket.fact (2,4,7) true, Bracket.fact (2,4,8) true, Bracket.fact (1,5,7) false,
   Bracket.fact (1,5,8) false, Bracket.fact (4,7,9) true, Bracket.fact (4,8,9) true,
   Bracket.fact (0,2,7) true, Bracket.fact (0,2,8) true, Bracket.fact (0,3,7) false,
   Bracket.fact (0,3,8) true, Bracket.fact (0,4,8) false, Bracket.fact (1,3,7) true,
   Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) false, Bracket.fact (1,4,7) false,
   Bracket.fact (1,4,8) true, Bracket.fact (5,7,9) false, Bracket.fact (0,4,7) false,
   Bracket.fact (1,7,9) false, Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true,
   Bracket.fact (3,5,7) true, Bracket.fact (0,8,9) false, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(26226378657/31250000000)⟩, ⟨areaIndex (3,5,9),false,(814107/1000000)⟩, ⟨areaIndex (2,5,9),false,(765135097989/1000000000000)⟩,
   ⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (2,3,5),false,(955514659/1000000000)⟩, ⟨areaIndex (1,4,9),false,(424819505977/500000000000)⟩,
   ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,2,5),false,(387941/500000)⟩,
   ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩,
   ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (0,1,9),false,(138506506447/200000000000)⟩,
   ⟨areaIndex (0,1,4),false,(48667477257/62500000000)⟩, ⟨areaIndex (0,1,2),false,(17317298299/31250000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,8,9),true,(279/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(347/500)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(347/500)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(279/1000)⟩, ⟨areaIndex (2,4,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(118423/1000000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (1,5,9),true,(9386825477/62500000000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,8),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩,
   ⟨areaIndex (1,3,4),true,(279/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,7),true,(279/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(279/1000)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩,
   ⟨areaIndex (0,2,4),true,(347/500)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(279/1000)⟩,
   ⟨areaIndex (0,1,3),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (26226378657/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (765135097989/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (955514659/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (424819505977/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,2,5) true false
      [((1),[2, 5]), ((-1),[1, 5])] (387941/500000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (138506506447/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (48667477257/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,2) true false
      [((-1),[0, 1]), ((1),[0, 2])] (17317298299/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (118423/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,5,9) false true
      [((-1),[1, 13]), ((-1),[5, 12]), ((1),[1, 5])] (9386825477/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def terms0 : SignedPoly := [((-10137/20000),[]), ((1),[(3,5,9)]), ((1),[(3,7,8)]), ((1),[(7,8,9)])]

def clause0 : Clause := [(terms0.index facts).getD []]

theorem clause0_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause0).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms0 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 9 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms0,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation1 : Relation := .fan (0,2,4) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (0,4,9) 8

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .fan (1,3,5) 8

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .fan (2,3,5) 8

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .fan (3,5,9) 7

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .fan (3,5,9) 8

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨0,1,2,4,9⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨2,0,1,4,5⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨2,0,1,4,9⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨3,1,2,5,8⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .plucker ⟨3,1,2,5,9⟩

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .plucker ⟨3,1,5,8,9⟩

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .plucker ⟨5,0,1,3,9⟩

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .plucker ⟨5,1,2,3,9⟩

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .plucker ⟨5,1,3,8,9⟩

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .plucker ⟨5,3,4,8,9⟩

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .plucker ⟨8,2,3,4,7⟩

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .plucker ⟨9,0,2,3,4⟩

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .plucker ⟨9,1,2,3,5⟩

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .six 0 1 3 5 8 9

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .six 0 4 2 5 7 9

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .six 0 9 2 4 7 8

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .six 1 7 2 3 5 8

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .six 1 7 2 3 5 9

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .six 1 7 3 5 8 9

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .six 2 4 0 5 7 9

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .six 2 7 1 3 5 8

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .six 2 8 0 4 7 9

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .six 3 5 2 4 7 8

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .six 3 5 4 7 8 9

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .six 5 9 0 2 4 7

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .six 7 8 1 2 3 9

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .six 7 8 2 4 5 9

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .six 7 8 3 4 5 9

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .affine (1,3,7,8)

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .affine (3,5,7,8)

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .affine (4,5,7,8)

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .affine (5,7,8,9)

def clause41 : Clause := [(relation41.index facts false).getD []]

def terms42 : SignedPoly := [((1),[]), ((-1),[(0,1,3)]), ((-1),[(0,3,4)])]

def clause42 : Clause := [(terms42.index facts).getD []]

theorem clause42_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause42).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms42 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms42,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms43 : SignedPoly := [((1),[]), ((-1),[(0,1,4)]), ((-1),[(1,3,4)])]

def clause43 : Clause := [(terms43.index facts).getD []]

theorem clause43_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause43).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms43 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms43,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms44 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause44 : Clause := [(terms44.index facts).getD []]

theorem clause44_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause44).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms44 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms44,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms45 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,4,9)]), ((-1),[(4,5,9)])]

def clause45 : Clause := [(terms45.index facts).getD []]

theorem clause45_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause45).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms45 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms45,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms46 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

def clause46 : Clause := [(terms46.index facts).getD []]

theorem clause46_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause46).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms46 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms46,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms47 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause47 : Clause := [(terms47.index facts).getD []]

theorem clause47_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause47).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms47 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms47,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms48 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause48 : Clause := [(terms48.index facts).getD []]

theorem clause48_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause48).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms48 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms48,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms49 : SignedPoly := [((-10137/20000),[]), ((-1),[(0,4,9)]), ((1),[(4,7,8)]), ((1),[(7,8,9)])]

def clause49 : Clause := [(terms49.index facts).getD []]

theorem clause49_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause49).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms49 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 0 9 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms49,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms50 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause50 : Clause := [(terms50.index facts).getD []]

theorem clause50_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause50).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms50 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms50,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms51 : SignedPoly := [((-10137/20000),[]), ((1),[(4,5,9)]), ((1),[(4,7,8)]), ((1),[(7,8,9)])]

def clause51 : Clause := [(terms51.index facts).getD []]

theorem clause51_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause51).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms51 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 9 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms51,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation52 : Relation := .fan (1,3,4) 7

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .fan (2,5,8) 7

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .fan (4,5,7) 8

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .plucker ⟨2,3,5,7,8⟩

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .plucker ⟨2,4,5,7,8⟩

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .plucker ⟨3,1,4,5,9⟩

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .plucker ⟨4,0,2,3,8⟩

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .plucker ⟨4,0,3,5,9⟩

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .plucker ⟨4,0,3,7,8⟩

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .plucker ⟨4,2,5,7,8⟩

def clause61 : Clause := [(relation61.index facts false).getD []]

def relation62 : Relation := .plucker ⟨7,1,2,3,4⟩

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .plucker ⟨7,1,3,4,5⟩

def clause63 : Clause := [(relation63.index facts false).getD []]

def relation64 : Relation := .plucker ⟨7,1,3,4,8⟩

def clause64 : Clause := [(relation64.index facts false).getD []]

def relation65 : Relation := .plucker ⟨8,0,1,3,4⟩

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .plucker ⟨8,0,3,4,5⟩

def clause66 : Clause := [(relation66.index facts false).getD []]

def relation67 : Relation := .plucker ⟨8,0,3,4,7⟩

def clause67 : Clause := [(relation67.index facts true).getD []]

def relation68 : Relation := .plucker ⟨8,2,4,5,7⟩

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .plucker ⟨9,2,3,4,5⟩

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .six 2 8 1 3 4 7

def clause70 : Clause := [(relation70.index facts false).getD []]

def relation71 : Relation := .six 4 7 3 5 8 9

def clause71 : Clause := [(relation71.index facts false).getD []]

def relation72 : Relation := .six 5 8 1 3 4 7

def clause72 : Clause := [(relation72.index facts true).getD []]

def relation73 : Relation := .six 5 9 2 4 7 8

def clause73 : Clause := [(relation73.index facts true).getD []]

def relation74 : Relation := .six 7 8 0 2 4 9

def clause74 : Clause := [(relation74.index facts false).getD []]

def relation75 : Relation := .six 8 9 1 3 4 7

def clause75 : Clause := [(relation75.index facts true).getD []]

def relation76 : Relation := .affine (0,3,5,8)

def clause76 : Clause := [(relation76.index facts true).getD []]

def relation77 : Relation := .affine (0,4,7,8)

def clause77 : Clause := [(relation77.index facts false).getD []]

def relation78 : Relation := .affine (1,2,4,7)

def clause78 : Clause := [(relation78.index facts true).getD []]

def relation79 : Relation := .affine (1,5,8,9)

def clause79 : Clause := [(relation79.index facts true).getD []]

def relation80 : Relation := .affine (2,5,7,8)

def clause80 : Clause := [(relation80.index facts true).getD []]

def terms81 : SignedPoly := [((1),[(1,3,4),(1,3,8)]), ((-2697/5000),[(1,3,4)]), ((2697/5000),[(3,4,8)])]

def clause81 : Clause := [(terms81.index facts).getD []]

theorem clause81_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause81).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms81 ?_ (by decide +kernel)
  have hc := S.domain.quad_support hs (a := 3) (b := 1) (c := 8) (d := 4) (sg := false) (ps := [7]) (i := 0) (by decide +kernel)
  norm_num [terms81,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,OneCorner.LowerCentralSidePair.supportRate] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms82 : SignedPoly := [((1),[(1,2,4),(1,3,4)]), ((-1023/1000),[(1,2,4)]), ((1023/1000),[(1,2,3)])]

def clause82 : Clause := [(terms82.index facts).getD []]

theorem clause82_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause82).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms82 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 2) (c := 9) (d := 3) (e := 4) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms82,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms83 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause83 : Clause := [(terms83.index facts).getD []]

theorem clause83_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause83).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms83 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms83,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation84 : Relation := .fan (0,2,4) 7

def clause84 : Clause := [(relation84.index facts true).getD []]

def relation85 : Relation := .plucker ⟨4,0,2,3,7⟩

def clause85 : Clause := [(relation85.index facts false).getD []]

def relation86 : Relation := .plucker ⟨4,5,7,8,9⟩

def clause86 : Clause := [(relation86.index facts true).getD []]

def relation87 : Relation := .plucker ⟨7,1,3,4,9⟩

def clause87 : Clause := [(relation87.index facts true).getD []]

def relation88 : Relation := .plucker ⟨8,1,2,3,5⟩

def clause88 : Clause := [(relation88.index facts false).getD []]

def relation89 : Relation := .plucker ⟨8,3,4,5,9⟩

def clause89 : Clause := [(relation89.index facts false).getD []]

def relation90 : Relation := .six 1 7 3 4 5 9

def clause90 : Clause := [(relation90.index facts false).getD []]

def relation91 : Relation := .six 4 7 2 3 5 8

def clause91 : Clause := [(relation91.index facts true).getD []]

def relation92 : Relation := .six 5 9 2 3 7 8

def clause92 : Clause := [(relation92.index facts true).getD []]

def relation93 : Relation := .affine (0,1,2,8)

def clause93 : Clause := [(relation93.index facts true).getD []]

def relation94 : Relation := .affine (0,2,3,4)

def clause94 : Clause := [(relation94.index facts false).getD []]

def relation95 : Relation := .affine (0,2,4,7)

def clause95 : Clause := [(relation95.index facts true).getD []]

def relation96 : Relation := .affine (0,2,4,8)

def clause96 : Clause := [(relation96.index facts true).getD []]

def relation97 : Relation := .affine (0,3,4,9)

def clause97 : Clause := [(relation97.index facts false).getD []]

def relation98 : Relation := .affine (1,2,5,8)

def clause98 : Clause := [(relation98.index facts true).getD []]

def relation99 : Relation := .affine (1,3,7,9)

def clause99 : Clause := [(relation99.index facts true).getD []]

def relation100 : Relation := .affine (2,3,5,7)

def clause100 : Clause := [(relation100.index facts true).getD []]

def relation101 : Relation := .affine (2,4,5,7)

def clause101 : Clause := [(relation101.index facts true).getD []]

def relation102 : Relation := .affine (3,5,7,9)

def clause102 : Clause := [(relation102.index facts false).getD []]

def relation103 : Relation := .fan (2,4,5) 7

def clause103 : Clause := [(relation103.index facts true).getD []]

def relation104 : Relation := .fan (3,5,7) 8

def clause104 : Clause := [(relation104.index facts true).getD []]

def relation105 : Relation := .fan (4,5,9) 7

def clause105 : Clause := [(relation105.index facts true).getD []]

def relation106 : Relation := .fan (5,8,9) 7

def clause106 : Clause := [(relation106.index facts false).getD []]

def relation107 : Relation := .plucker ⟨2,0,3,4,9⟩

def clause107 : Clause := [(relation107.index facts true).getD []]

def relation108 : Relation := .plucker ⟨3,0,1,4,7⟩

def clause108 : Clause := [(relation108.index facts true).getD []]

def relation109 : Relation := .plucker ⟨3,0,4,5,9⟩

def clause109 : Clause := [(relation109.index facts true).getD []]

def relation110 : Relation := .plucker ⟨3,1,2,4,5⟩

def clause110 : Clause := [(relation110.index facts true).getD []]

def relation111 : Relation := .plucker ⟨4,0,2,3,9⟩

def clause111 : Clause := [(relation111.index facts true).getD []]

def relation112 : Relation := .plucker ⟨4,0,3,7,9⟩

def clause112 : Clause := [(relation112.index facts false).getD []]

def relation113 : Relation := .plucker ⟨4,0,3,8,9⟩

def clause113 : Clause := [(relation113.index facts false).getD []]

def relation114 : Relation := .plucker ⟨4,0,5,7,9⟩

def clause114 : Clause := [(relation114.index facts true).getD []]

def relation115 : Relation := .plucker ⟨4,0,5,8,9⟩

def clause115 : Clause := [(relation115.index facts true).getD []]

def relation116 : Relation := .plucker ⟨4,2,3,7,8⟩

def clause116 : Clause := [(relation116.index facts true).getD []]

def relation117 : Relation := .plucker ⟨5,0,1,3,7⟩

def clause117 : Clause := [(relation117.index facts true).getD []]

def relation118 : Relation := .plucker ⟨5,2,4,7,9⟩

def clause118 : Clause := [(relation118.index facts true).getD []]

def relation119 : Relation := .plucker ⟨7,0,2,4,5⟩

def clause119 : Clause := [(relation119.index facts true).getD []]

def relation120 : Relation := .plucker ⟨7,0,2,4,8⟩

def clause120 : Clause := [(relation120.index facts false).getD []]

def relation121 : Relation := .plucker ⟨7,0,2,5,8⟩

def clause121 : Clause := [(relation121.index facts false).getD []]

def relation122 : Relation := .plucker ⟨7,0,2,5,9⟩

def clause122 : Clause := [(relation122.index facts false).getD []]

def relation123 : Relation := .plucker ⟨7,0,2,8,9⟩

def clause123 : Clause := [(relation123.index facts false).getD []]

def relation124 : Relation := .plucker ⟨7,0,3,4,9⟩

def clause124 : Clause := [(relation124.index facts true).getD []]

def relation125 : Relation := .plucker ⟨7,0,4,5,9⟩

def clause125 : Clause := [(relation125.index facts true).getD []]

def relation126 : Relation := .plucker ⟨7,0,4,8,9⟩

def clause126 : Clause := [(relation126.index facts false).getD []]

def relation127 : Relation := .plucker ⟨7,0,5,8,9⟩

def clause127 : Clause := [(relation127.index facts false).getD []]

def relation128 : Relation := .plucker ⟨7,3,4,5,8⟩

def clause128 : Clause := [(relation128.index facts true).getD []]

def relation129 : Relation := .plucker ⟨8,0,2,3,4⟩

def clause129 : Clause := [(relation129.index facts true).getD []]

def relation130 : Relation := .plucker ⟨8,0,2,3,5⟩

def clause130 : Clause := [(relation130.index facts false).getD []]

def relation131 : Relation := .plucker ⟨8,0,2,4,7⟩

def clause131 : Clause := [(relation131.index facts true).getD []]

def relation132 : Relation := .plucker ⟨8,0,2,5,7⟩

def clause132 : Clause := [(relation132.index facts true).getD []]

def relation133 : Relation := .plucker ⟨8,0,3,5,7⟩

def clause133 : Clause := [(relation133.index facts false).getD []]

def relation134 : Relation := .plucker ⟨8,0,4,5,7⟩

def clause134 : Clause := [(relation134.index facts true).getD []]

def relation135 : Relation := .plucker ⟨8,2,4,5,9⟩

def clause135 : Clause := [(relation135.index facts false).getD []]

def relation136 : Relation := .plucker ⟨8,2,5,7,9⟩

def clause136 : Clause := [(relation136.index facts false).getD []]

def relation137 : Relation := .plucker ⟨8,3,4,7,9⟩

def clause137 : Clause := [(relation137.index facts false).getD []]

def relation138 : Relation := .plucker ⟨8,3,5,7,9⟩

def clause138 : Clause := [(relation138.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90, clause91, clause92, clause93, clause94, clause95, clause96, clause97, clause98, clause99, clause100, clause101, clause102, clause103, clause104, clause105, clause106, clause107, clause108, clause109, clause110, clause111, clause112, clause113, clause114, clause115, clause116, clause117, clause118, clause119, clause120, clause121, clause122, clause123, clause124, clause125, clause126, clause127, clause128, clause129, clause130, clause131, clause132, clause133, clause134, clause135, clause136, clause137, clause138]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   clause42_holds S hbox hs,
   clause43_holds S hbox hs,
   clause44_holds S hbox hs,
   clause45_holds S hbox hs,
   clause46_holds S hbox hs,
   clause47_holds S hs,
   clause48_holds S hs,
   clause49_holds S hs,
   clause50_holds S hs,
   clause51_holds S hs,
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 true (by decide) (by decide +kernel),
   clause81_holds S hs,
   clause82_holds S hs,
   clause83_holds S hs,
   UpperPairSidePair.equation_clause hs relation84 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation86 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation87 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation88 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation89 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation90 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation91 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation92 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation93 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation94 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation95 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation96 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation97 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation98 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation99 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation100 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation101 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation102 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation103 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation104 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation105 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation106 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation107 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation108 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation109 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation110 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation111 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation112 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation113 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation114 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation115 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation116 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation117 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation118 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation119 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation120 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation121 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation122 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation123 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation124 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation125 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation126 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation127 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation128 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation129 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation130 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation131 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation132 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation133 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation134 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation135 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation136 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation137 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation138 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[1, 17],⟨areaIndex (3,7,8),false,(214257/1000000)⟩⟩, .regular ⟨.polynomial 0,[2, 26],⟨areaIndex (7,8,9),false,(214257/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[15, 58, 38],⟨areaIndex (0,2,8),false,(695577/1000000)⟩⟩, .regular ⟨.polynomial 2,[14, 59, 24],⟨areaIndex (0,8,9),false,(694137/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[11, 49, 31],⟨areaIndex (1,5,8),false,(618171/1000000)⟩⟩, .regular ⟨.polynomial 4,[9, 39, 32],⟨areaIndex (2,3,8),false,(116703/200000)⟩⟩,
   .regular ⟨.polynomial 5,[7, 30, 25],⟨areaIndex (3,5,7),false,(628107/1000000)⟩⟩, .regular ⟨.polynomial 6,[8, 34, 25],⟨areaIndex (3,8,9),false,(442107/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[75, 66, 72, 71, 23],⟨areaIndex (0,2,5),true,(93993/1000000)⟩⟩, .regular ⟨.polynomial 8,[76, 64, 74, 71, 22],⟨areaIndex (0,1,9),true,(25661/250000)⟩⟩,
   .regular ⟨.polynomial 9,[77, 47, 1, 61, 23],⟨areaIndex (1,2,5),true,(51479/500000)⟩⟩, .regular ⟨.polynomial 10,[78, 46, 74, 60, 20],⟨areaIndex (0,2,9),true,(23583/250000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(23583/250000)⟩, ⟨areaIndex (1,2,5),true,(51479/500000)⟩, ⟨areaIndex (0,1,9),true,(25661/250000)⟩,
   ⟨areaIndex (0,2,5),true,(93993/1000000)⟩, ⟨areaIndex (3,8,9),false,(442107/1000000)⟩, ⟨areaIndex (3,5,7),false,(628107/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(116703/200000)⟩, ⟨areaIndex (1,5,8),false,(618171/1000000)⟩, ⟨areaIndex (0,8,9),false,(694137/1000000)⟩,
   ⟨areaIndex (0,2,8),false,(695577/1000000)⟩, ⟨areaIndex (7,8,9),false,(214257/1000000)⟩, ⟨areaIndex (3,7,8),false,(214257/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[1, 50, 61, 51, 14],⟨areaIndex (1,2,3),true,(96867/1000000)⟩⟩, .regular ⟨.polynomial 11,[2, 51, 62, 52, 23],⟨areaIndex (2,5,9),true,(26699/250000)⟩⟩,
   .regular ⟨.polynomial 12,[1, 41, 59, 53, 21],⟨areaIndex (2,3,8),true,(102323/500000)⟩⟩, .regular ⟨.polynomial 13,[2, 41, 62, 53, 19],⟨areaIndex (1,3,9),true,(68951/500000)⟩⟩,
   .regular ⟨.polynomial 14,[61, 42, 0, 43, 23],⟨areaIndex (3,8,9),true,(417/2000)⟩⟩, .regular ⟨.polynomial 15,[81, 56, 77, 6, 24],⟨areaIndex (0,2,5),true,(94193/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[82, 44, 78, 60, 25],⟨areaIndex (0,5,9),true,(107501/1000000)⟩⟩, .regular ⟨.polynomial 17,[8, 45, 66, 5, 23],⟨areaIndex (1,5,9),true,(76173/500000)⟩⟩,
   .regular ⟨.polynomial 18,[67, 38, 0, 47, 21],⟨areaIndex (1,5,8),true,(255241/1000000)⟩⟩, .regular ⟨.polynomial 19,[51, 39, 48, 44, 22],⟨areaIndex (4,5,8),true,(111151/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[7, 44, 55, 51, 21],⟨areaIndex (2,4,8),true,(25839/200000)⟩⟩, .regular ⟨.polynomial 21,[11, 51, 78, 61, 35],⟨areaIndex (2,4,9),true,(93141/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(93141/1000000)⟩, ⟨areaIndex (2,4,8),true,(25839/200000)⟩, ⟨areaIndex (4,5,8),true,(111151/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(255241/1000000)⟩, ⟨areaIndex (1,5,9),true,(76173/500000)⟩, ⟨areaIndex (0,5,9),true,(107501/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(94193/1000000)⟩, ⟨areaIndex (3,8,9),true,(417/2000)⟩, ⟨areaIndex (1,3,9),true,(68951/500000)⟩,
   ⟨areaIndex (2,3,8),true,(102323/500000)⟩, ⟨areaIndex (2,5,9),true,(26699/250000)⟩, ⟨areaIndex (1,2,3),true,(96867/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 22,[73, 50, 4, 62, 30],⟨areaIndex (2,5,9),true,(111813/1000000)⟩⟩, .regular ⟨.polynomial 23,[52, 15, 43, 91, 8, 89, 26],⟨areaIndex (0,1,8),true,(65579/500000)⟩⟩,
   .regular ⟨.polynomial 24,[45, 89, 58, 84, 1, 83, 37],⟨areaIndex (2,5,7),true,(59301/500000)⟩⟩, .regular ⟨.polynomial 25,[49, 15, 60, 82, 4, 79, 23],⟨areaIndex (2,4,7),true,(122929/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[67, 69, 55, 78, 62, 74, 22],⟨areaIndex (1,5,7),true,(169897/1000000)⟩⟩, .regular ⟨.polynomial 27,[55, 79, 4, 75, 67, 0, 33],⟨areaIndex (1,7,9),true,(18993/200000)⟩⟩,
   .regular ⟨.polynomial 28,[57, 0, 48, 76, 56, 71, 22],⟨areaIndex (1,5,7),true,(224653/1000000)⟩⟩, .regular ⟨.polynomial 29,[85, 7, 50, 94, 12, 3, 34],⟨areaIndex (0,7,9),true,(98027/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[79, 65, 59, 82, 77, 5, 27],⟨areaIndex (2,3,7),true,(21491/125000)⟩⟩, .regular ⟨.polynomial 31,[90, 64, 1, 10, 88, 66, 30],⟨areaIndex (4,7,9),true,(148299/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[6, 61, 56, 73, 67, 64, 27],⟨areaIndex (2,4,8),true,(134727/1000000)⟩⟩, .regular ⟨.polynomial 33,[57, 61, 52, 65, 1, 62, 28],⟨areaIndex (4,8,9),true,(34621/250000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(34621/250000)⟩, ⟨areaIndex (2,4,8),true,(134727/1000000)⟩, ⟨areaIndex (4,7,9),true,(148299/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(21491/125000)⟩, ⟨areaIndex (0,7,9),true,(98027/1000000)⟩, ⟨areaIndex (1,5,7),true,(224653/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(18993/200000)⟩, ⟨areaIndex (1,5,7),true,(169897/1000000)⟩, ⟨areaIndex (2,4,7),true,(122929/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(59301/500000)⟩, ⟨areaIndex (0,1,8),true,(65579/500000)⟩, ⟨areaIndex (2,5,9),true,(111813/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 34,[99, 55, 8, 17, 93, 11, 36],⟨areaIndex (0,2,7),true,(64911/500000)⟩⟩, .regular ⟨.polynomial 35,[75, 78, 21, 70, 86, 62, 35],⟨areaIndex (1,2,3),true,(8787/62500)⟩⟩,
   .regular ⟨.polynomial 36,[61, 71, 13, 60, 14, 58, 41],⟨areaIndex (7,8,9),true,(94833/1000000)⟩⟩, .regular ⟨.polynomial 37,[69, 0, 65, 61, 67, 59, 39],⟨areaIndex (3,7,8),true,(97719/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[86, 81, 0],⟨areaIndex (1,3,8),true,(283719/1000000)⟩⟩, .regular ⟨.polynomial 39,[68, 1, 61],⟨areaIndex (3,5,7),true,(283719/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[20, 64, 62],⟨areaIndex (4,5,7),true,(297151/1000000)⟩⟩, .regular ⟨.polynomial 41,[63, 62, 4],⟨areaIndex (5,8,9),true,(280833/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[105],⟨areaIndex (0,1,3),false,(721/1000)⟩⟩, .regular ⟨.polynomial 43,[93],⟨areaIndex (0,1,4),false,(721/1000)⟩⟩,
   .regular ⟨.polynomial 44,[69],⟨areaIndex (2,5,9),false,(153/500)⟩⟩, .regular ⟨.polynomial 45,[70],⟨areaIndex (3,4,9),false,(186137/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (3,4,9),false,(186137/1000000)⟩, ⟨areaIndex (2,5,9),false,(153/500)⟩, ⟨areaIndex (0,1,4),false,(721/1000)⟩,
   ⟨areaIndex (0,1,3),false,(721/1000)⟩, ⟨areaIndex (5,8,9),true,(280833/1000000)⟩, ⟨areaIndex (4,5,7),true,(297151/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(283719/1000000)⟩, ⟨areaIndex (1,3,8),true,(283719/1000000)⟩, ⟨areaIndex (3,7,8),true,(97719/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(94833/1000000)⟩, ⟨areaIndex (1,2,3),true,(8787/62500)⟩, ⟨areaIndex (0,2,7),true,(64911/500000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 45,[76],⟨areaIndex (4,5,9),false,(787137/1000000)⟩⟩, .regular ⟨.polynomial 46,[79],⟨areaIndex (3,5,9),false,(787137/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[76],⟨areaIndex (3,4,5),false,(186137/1000000)⟩⟩, .regular ⟨.polynomial 47,[13],⟨areaIndex (1,2,5),true,(8787/62500)⟩⟩,
   .regular ⟨.polynomial 48,[82],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,2, true⟩,[7, 96, 109, 27, 120, 66],⟨areaIndex (0,2,8),false,(642157/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[0, 87, 107, 17, 115, 94, 83],⟨areaIndex (3,4,7),true,(123619/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[62, 13, 24, 101, 104, 93, 30],⟨areaIndex (2,7,9),true,(47383/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[63, 83, 35, 15, 4, 3],⟨areaIndex (2,5,8),false,(6859/12500)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,3,9, true⟩,[64, 84, 36, 16, 41, 83],⟨areaIndex (3,8,9),true,(211807/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[1, 78, 91, 31, 95, 23],⟨areaIndex (2,4,7),true,(146743/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[2, 79, 92, 32, 97, 85, 1],⟨areaIndex (3,7,9),true,(220539/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(220539/1000000)⟩, ⟨areaIndex (2,4,7),true,(146743/1000000)⟩, ⟨areaIndex (3,8,9),true,(211807/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(6859/12500)⟩, ⟨areaIndex (2,7,9),true,(47383/500000)⟩, ⟨areaIndex (3,4,7),true,(123619/1000000)⟩,
   ⟨areaIndex (0,2,8),false,(642157/1000000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(8787/62500)⟩,
   ⟨areaIndex (3,4,5),false,(186137/1000000)⟩, ⟨areaIndex (3,5,9),false,(787137/1000000)⟩, ⟨areaIndex (4,5,9),false,(787137/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,4,9, true⟩,[3, 80, 93, 33, 36, 83, 24],⟨areaIndex (4,7,9),true,(102389/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,3,4, true⟩,[11, 80, 1, 19, 10, 13],⟨areaIndex (3,4,7),false,(32829/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,3,5, true⟩,[12, 81, 2, 20, 12],⟨areaIndex (3,5,7),false,(236799/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,4,5, true⟩,[13, 82, 3, 21, 12, 14],⟨areaIndex (4,5,7),false,(495591/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,3,4, true⟩,[14, 20, 6, 91, 13, 16],⟨areaIndex (3,4,8),false,(7483/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,4,5, false⟩,[15, 21, 7, 92, 95, 88],⟨areaIndex (4,5,8),true,(14397/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[2, 86, 88, 0, 106, 105, 33],⟨areaIndex (2,3,8),true,(238867/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,4, false⟩,[3, 87, 89, 1, 104, 8],⟨areaIndex (2,4,8),true,(32867/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[4, 88, 90, 2, 96, 94, 8],⟨areaIndex (3,8,9),true,(11771/50000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,0,2, false⟩,[20, 88, 8, 26, 132, 51, 57],⟨areaIndex (0,2,7),true,(20639/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,2,5, true⟩,[21, 89, 9, 27, 107, 45],⟨areaIndex (2,5,7),true,(62103/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,4,5, true⟩,[22, 90, 10, 28, 22],⟨areaIndex (4,5,7),false,(489359/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(489359/1000000)⟩, ⟨areaIndex (2,5,7),true,(62103/500000)⟩, ⟨areaIndex (0,2,7),true,(20639/125000)⟩,
   ⟨areaIndex (3,8,9),true,(11771/50000)⟩, ⟨areaIndex (2,4,8),true,(32867/200000)⟩, ⟨areaIndex (2,3,8),true,(238867/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(14397/125000)⟩, ⟨areaIndex (3,4,8),false,(7483/62500)⟩, ⟨areaIndex (4,5,7),false,(495591/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(236799/500000)⟩, ⟨areaIndex (3,4,7),false,(32829/200000)⟩, ⟨areaIndex (4,7,9),true,(102389/500000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 49,[94, 33],⟨areaIndex (0,4,9),true,(694683/1000000)⟩⟩, .regular ⟨.polynomial 50,[106, 33],⟨areaIndex (2,3,5),true,(697569/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[34, 35],⟨areaIndex (3,5,9),true,(349701/500000)⟩⟩, .regular ⟨.polynomial 51,[97, 36],⟨areaIndex (4,5,9),true,(694683/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[122, 120, 21],⟨areaIndex (1,3,4),true,(309619/1000000)⟩⟩, .regular ⟨.polynomial 53,[6, 110, 97],⟨areaIndex (2,5,8),true,(155103/500000)⟩⟩,
   .regular ⟨.polynomial 6,[28, 105, 9],⟨areaIndex (5,8,9),false,(458717/1000000)⟩⟩, .regular ⟨.polynomial 54,[13, 101, 99],⟨areaIndex (4,5,7),true,(37647/125000)⟩⟩,
   .regular ⟨.polynomial 10,[147, 56, 143, 129, 89],⟨areaIndex (0,2,9),true,(94349/1000000)⟩⟩, .regular ⟨.polynomial 11,[29, 119, 130, 7, 91],⟨areaIndex (2,5,9),true,(56159/500000)⟩⟩,
   .regular ⟨.polynomial 55,[8, 115, 15, 11, 25],⟨areaIndex (2,3,7),true,(21537/125000)⟩⟩, .regular ⟨.polynomial 56,[120, 116, 15, 12, 26],⟨areaIndex (2,4,7),true,(154821/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(154821/1000000)⟩, ⟨areaIndex (2,3,7),true,(21537/125000)⟩, ⟨areaIndex (2,5,9),true,(56159/500000)⟩,
   ⟨areaIndex (0,2,9),true,(94349/1000000)⟩, ⟨areaIndex (4,5,7),true,(37647/125000)⟩, ⟨areaIndex (5,8,9),false,(458717/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(155103/500000)⟩, ⟨areaIndex (1,3,4),true,(309619/1000000)⟩, ⟨areaIndex (4,5,9),true,(694683/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(349701/500000)⟩, ⟨areaIndex (2,3,5),true,(697569/1000000)⟩, ⟨areaIndex (0,4,9),true,(694683/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 57,[91, 36, 90, 33, 9],⟨areaIndex (1,3,4),false,(450867/1000000)⟩⟩, .regular ⟨.polynomial 58,[98, 20, 141, 125, 146],⟨areaIndex (2,4,8),false,(8471/25000)⟩⟩,
   .regular ⟨.polynomial 59,[147, 10, 97, 35, 38],⟨areaIndex (0,4,5),true,(1007/6250)⟩⟩, .regular ⟨.polynomial 60,[148, 109, 143, 32, 22],⟨areaIndex (0,4,7),true,(156369/500000)⟩⟩,
   .regular ⟨.polynomial 61,[125, 110, 4, 22, 16],⟨areaIndex (2,4,8),true,(168329/1000000)⟩⟩, .regular ⟨.polynomial 17,[37, 14, 136, 7, 36],⟨areaIndex (1,5,9),true,(194353/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[120, 46, 117, 14, 40],⟨areaIndex (4,5,8),true,(14407/125000)⟩⟩, .regular ⟨.polynomial 62,[137, 7, 135, 8, 29],⟨areaIndex (1,2,7),true,(37067/200000)⟩⟩,
   .regular ⟨.polynomial 63,[138, 12, 136, 50, 30],⟨areaIndex (1,5,7),true,(66277/200000)⟩⟩, .regular ⟨.polynomial 64,[139, 115, 137, 53, 31],⟨areaIndex (1,7,8),true,(13507/125000)⟩⟩,
   .regular ⟨.polynomial 65,[153, 137, 150, 53, 29],⟨areaIndex (0,1,8),true,(14631/50000)⟩⟩, .regular ⟨.polynomial 66,[154, 4, 151, 122, 30],⟨areaIndex (0,5,8),true,(32353/200000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(32353/200000)⟩, ⟨areaIndex (0,1,8),true,(14631/50000)⟩, ⟨areaIndex (1,7,8),true,(13507/125000)⟩,
   ⟨areaIndex (1,5,7),true,(66277/200000)⟩, ⟨areaIndex (1,2,7),true,(37067/200000)⟩, ⟨areaIndex (4,5,8),true,(14407/125000)⟩,
   ⟨areaIndex (1,5,9),true,(194353/1000000)⟩, ⟨areaIndex (2,4,8),true,(168329/1000000)⟩, ⟨areaIndex (0,4,7),true,(156369/500000)⟩,
   ⟨areaIndex (0,4,5),true,(1007/6250)⟩, ⟨areaIndex (2,4,8),false,(8471/25000)⟩, ⟨areaIndex (1,3,4),false,(450867/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 67,[155, 118, 152, 56, 31],⟨areaIndex (0,7,8),true,(148143/1000000)⟩⟩, .regular ⟨.polynomial 68,[19, 119, 130, 6, 11],⟨areaIndex (5,7,8),true,(58387/500000)⟩⟩,
   .regular ⟨.polynomial 22,[147, 23, 8, 136, 51],⟨areaIndex (1,3,9),true,(271631/1000000)⟩⟩, .regular ⟨.polynomial 22,[148, 24, 9, 137, 105],⟨areaIndex (2,5,9),true,(118077/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[138, 24, 0, 128, 50],⟨areaIndex (2,4,9),true,(96027/1000000)⟩⟩, .regular ⟨.polynomial 24,[120, 164, 45, 14, 1, 13, 112],⟨areaIndex (2,5,7),true,(33159/250000)⟩⟩,
   .regular ⟨.polynomial 70,[25, 135, 146, 35, 148, 13, 40],⟨areaIndex (1,2,8),true,(406127/1000000)⟩⟩, .regular ⟨.polynomial 32,[19, 130, 125, 29, 136, 133, 40],⟨areaIndex (2,4,8),true,(37129/200000)⟩⟩,
   .regular ⟨.polynomial 33,[126, 29, 65, 134, 43, 131, 41],⟨areaIndex (4,8,9),true,(7847/40000)⟩⟩, .regular ⟨.polynomial 71,[132, 44, 61, 50, 30, 127, 33],⟨areaIndex (3,8,9),true,(30347/125000)⟩⟩,
   .regular ⟨.polynomial 72,[29, 8, 150, 133, 152, 15, 44],⟨areaIndex (1,5,8),true,(338257/1000000)⟩⟩, .regular ⟨.polynomial 73,[129, 7, 140, 31, 3, 126, 28],⟨areaIndex (2,4,7),true,(12651/62500)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(12651/62500)⟩, ⟨areaIndex (1,5,8),true,(338257/1000000)⟩, ⟨areaIndex (3,8,9),true,(30347/125000)⟩,
   ⟨areaIndex (4,8,9),true,(7847/40000)⟩, ⟨areaIndex (2,4,8),true,(37129/200000)⟩, ⟨areaIndex (1,2,8),true,(406127/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(33159/250000)⟩, ⟨areaIndex (2,4,9),true,(96027/1000000)⟩, ⟨areaIndex (2,5,9),true,(118077/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(271631/1000000)⟩, ⟨areaIndex (5,7,8),true,(58387/500000)⟩, ⟨areaIndex (0,7,8),true,(148143/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 74,[7, 11, 35, 141, 27, 130, 121],⟨areaIndex (7,8,9),true,(99373/1000000)⟩⟩, .regular ⟨.polynomial 37,[139, 0, 34, 131, 137, 11, 60],⟨areaIndex (3,7,8),true,(108171/1000000)⟩⟩,
   .regular ⟨.polynomial 75,[33, 1, 154, 4, 156, 5, 48],⟨areaIndex (1,8,9),true,(21807/50000)⟩⟩, .regular ⟨.polynomial 76,[170, 15, 138],⟨areaIndex (0,3,5),true,(69553/200000)⟩⟩,
   .regular ⟨.polynomial 77,[168, 15, 134],⟨areaIndex (0,4,7),true,(334143/1000000)⟩⟩, .regular ⟨.polynomial 78,[21, 157, 5],⟨areaIndex (1,2,4),true,(480751/1000000)⟩⟩,
   .regular ⟨.polynomial 79,[7, 3, 35],⟨areaIndex (1,5,9),true,(1973/6250)⟩⟩, .regular ⟨.polynomial 80,[13, 148, 17],⟨areaIndex (2,5,8),true,(34241/100000)⟩⟩,
   .regular ⟨.polynomial 39,[143, 6, 18],⟨areaIndex (3,5,7),true,(63589/200000)⟩⟩, .regular ⟨.polynomial 40,[26, 139, 19],⟨areaIndex (4,5,7),true,(32503/100000)⟩⟩,
   .regular ⟨.polynomial 41,[20, 137, 9],⟨areaIndex (5,8,9),true,(309147/1000000)⟩⟩, .support 81 ⟨areaIndex (1,3,4), areaIndex (1,3,8), areaIndex (3,4,8), (2697/5000)⟩ [42, 54] ⟨areaIndex (1,3,8),true,(5169/15625)⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(5169/15625)⟩, ⟨areaIndex (5,8,9),true,(309147/1000000)⟩, ⟨areaIndex (4,5,7),true,(32503/100000)⟩,
   ⟨areaIndex (3,5,7),true,(63589/200000)⟩, ⟨areaIndex (2,5,8),true,(34241/100000)⟩, ⟨areaIndex (1,5,9),true,(1973/6250)⟩,
   ⟨areaIndex (1,2,4),true,(480751/1000000)⟩, ⟨areaIndex (0,4,7),true,(334143/1000000)⟩, ⟨areaIndex (0,3,5),true,(69553/200000)⟩,
   ⟨areaIndex (1,8,9),true,(21807/50000)⟩, ⟨areaIndex (3,7,8),true,(108171/1000000)⟩, ⟨areaIndex (7,8,9),true,(99373/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 43,[43],⟨areaIndex (0,1,4),false,(690381/1000000)⟩⟩, .regular ⟨.polynomial 45,[45],⟨areaIndex (3,4,9),false,(92727/500000)⟩⟩,
   .regular ⟨.polynomial 46,[47],⟨areaIndex (3,4,5),false,(36147/200000)⟩⟩, .support 82 ⟨areaIndex (1,2,4), areaIndex (1,3,4), areaIndex (1,2,3), (1023/1000)⟩ [9, 38] ⟨areaIndex (1,2,3),true,(268869/1000000)⟩,
   .regular ⟨.polynomial 47,[0],⟨areaIndex (1,2,5),true,(268869/1000000)⟩⟩, .regular ⟨.polynomial 83,[38],⟨areaIndex (0,2,5),true,(1007/6250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,1,2, true⟩,[5, 169, 182, 31, 142, 135],⟨areaIndex (1,2,8),false,(80187/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,1,9, true⟩,[140, 19, 14, 57, 141, 176, 132],⟨areaIndex (1,7,9),false,(11407/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,3,4, false⟩,[1, 161, 34, 36, 51, 168, 157],⟨areaIndex (3,4,7),true,(64343/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[136, 12, 36, 175, 178, 167, 29],⟨areaIndex (2,7,9),true,(19071/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,1,5, false⟩,[137, 157, 23, 10, 137],⟨areaIndex (1,5,8),false,(113271/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[138, 158, 24, 11, 6, 78],⟨areaIndex (2,5,8),false,(49353/100000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(49353/100000)⟩, ⟨areaIndex (1,5,8),false,(113271/200000)⟩, ⟨areaIndex (2,7,9),true,(19071/200000)⟩,
   ⟨areaIndex (3,4,7),true,(64343/500000)⟩, ⟨areaIndex (1,7,9),false,(11407/25000)⟩, ⟨areaIndex (1,2,8),false,(80187/125000)⟩,
   ⟨areaIndex (0,2,5),true,(1007/6250)⟩, ⟨areaIndex (1,2,5),true,(268869/1000000)⟩, ⟨areaIndex (1,2,3),true,(268869/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(36147/200000)⟩, ⟨areaIndex (3,4,9),false,(92727/500000)⟩, ⟨areaIndex (0,1,4),false,(690381/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 8,3,9, true⟩,[139, 159, 25, 12, 33, 57],⟨areaIndex (3,8,9),true,(129591/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,5,9, true⟩,[140, 160, 26, 13, 18, 83],⟨areaIndex (5,8,9),false,(16823/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,1,5, false⟩,[2, 36, 167, 32, 142, 3],⟨areaIndex (1,5,7),false,(286683/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[3, 37, 168, 33, 173, 60, 2],⟨areaIndex (3,7,9),true,(25193/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,4,9, true⟩,[4, 38, 169, 34, 35, 60, 31],⟨areaIndex (4,7,9),true,(235751/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,3,4, true⟩,[87, 156, 1, 20, 14, 15],⟨areaIndex (3,4,7),false,(162033/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,3,5, true⟩,[88, 157, 2, 21, 88],⟨areaIndex (3,5,7),false,(442207/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,4,5, true⟩,[89, 158, 3, 22, 16, 90],⟨areaIndex (4,5,7),false,(463561/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,3,4, true⟩,[90, 21, 7, 167, 17, 18],⟨areaIndex (3,4,8),false,(13883/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,3,9, false⟩,[91, 22, 8, 168, 91],⟨areaIndex (3,8,9),false,(38499/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,4,5, false⟩,[92, 23, 9, 169, 172, 66],⟨areaIndex (4,5,8),true,(59301/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,4, false⟩,[3, 45, 165, 0, 180, 35],⟨areaIndex (2,4,8),true,(95509/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(95509/500000)⟩, ⟨areaIndex (4,5,8),true,(59301/500000)⟩, ⟨areaIndex (3,8,9),false,(38499/100000)⟩,
   ⟨areaIndex (3,4,8),false,(13883/125000)⟩, ⟨areaIndex (4,5,7),false,(463561/1000000)⟩, ⟨areaIndex (3,5,7),false,(442207/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(162033/1000000)⟩, ⟨areaIndex (4,7,9),true,(235751/1000000)⟩, ⟨areaIndex (3,7,9),true,(25193/100000)⟩,
   ⟨areaIndex (1,5,7),false,(286683/500000)⟩, ⟨areaIndex (5,8,9),false,(16823/40000)⟩, ⟨areaIndex (3,8,9),true,(129591/500000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,9), 7,0,2, false⟩,[95, 163, 7, 26, 207, 18, 63],⟨areaIndex (0,2,7),true,(37039/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,4,5, true⟩,[96, 164, 8, 27, 96],⟨areaIndex (4,5,7),false,(229193/500000)⟩⟩,
   .regular ⟨.polynomial 50,[179, 36],⟨areaIndex (2,3,5),true,(708021/1000000)⟩⟩, .regular ⟨.polynomial 0,[37, 38],⟨areaIndex (3,5,9),true,(357197/500000)⟩⟩,
   .regular ⟨.polynomial 51,[170, 39],⟨areaIndex (4,5,9),true,(699223/1000000)⟩⟩, .regular ⟨.polynomial 84,[4, 36, 41],⟨areaIndex (0,2,4),true,(360877/500000)⟩⟩,
   .regular ⟨.polynomial 1,[163, 206, 6],⟨areaIndex (0,2,8),false,(597559/1000000)⟩⟩, .regular ⟨.polynomial 52,[197, 195, 22],⟨areaIndex (1,3,4),true,(157343/500000)⟩⟩,
   .regular ⟨.polynomial 3,[32, 45, 179],⟨areaIndex (1,3,5),true,(762073/1000000)⟩⟩, .regular ⟨.polynomial 54,[10, 175, 55],⟨areaIndex (4,5,7),true,(41047/125000)⟩⟩,
   .regular ⟨.polynomial 10,[221, 53, 4, 203, 163],⟨areaIndex (0,2,9),true,(49011/500000)⟩⟩, .regular ⟨.polynomial 11,[30, 193, 204, 8, 165],⟨areaIndex (2,5,9),true,(32727/250000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(32727/250000)⟩, ⟨areaIndex (0,2,9),true,(49011/500000)⟩, ⟨areaIndex (4,5,7),true,(41047/125000)⟩,
   ⟨areaIndex (1,3,5),true,(762073/1000000)⟩, ⟨areaIndex (1,3,4),true,(157343/500000)⟩, ⟨areaIndex (0,2,8),false,(597559/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(360877/500000)⟩, ⟨areaIndex (4,5,9),true,(699223/1000000)⟩, ⟨areaIndex (3,5,9),true,(357197/500000)⟩,
   ⟨areaIndex (2,3,5),true,(708021/1000000)⟩, ⟨areaIndex (4,5,7),false,(229193/500000)⟩, ⟨areaIndex (0,2,7),true,(37039/200000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 57,[4, 8, 162, 33, 163],⟨areaIndex (3,4,9),true,(98551/1000000)⟩⟩, .regular ⟨.polynomial 85,[170, 19, 218, 49, 44],⟨areaIndex (2,3,4),false,(64621/250000)⟩⟩,
   .regular ⟨.polynomial 58,[171, 17, 214, 198, 219],⟨areaIndex (2,4,8),false,(311463/1000000)⟩⟩, .regular ⟨.polynomial 59,[220, 10, 170, 36, 37],⟨areaIndex (0,4,5),true,(194181/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[221, 182, 216, 31, 19],⟨areaIndex (0,4,7),true,(341377/1000000)⟩⟩, .regular ⟨.polynomial 61,[198, 183, 53, 18, 15],⟨areaIndex (2,4,8),true,(7727/40000)⟩⟩,
   .regular ⟨.polynomial 86,[19, 25, 13, 184, 16],⟨areaIndex (4,8,9),true,(10143/50000)⟩⟩, .regular ⟨.polynomial 16,[227, 15, 51, 48, 170],⟨areaIndex (0,5,9),true,(17797/100000)⟩⟩,
   .regular ⟨.polynomial 17,[39, 16, 11, 8, 111],⟨areaIndex (1,5,9),true,(321763/1000000)⟩⟩, .regular ⟨.polynomial 19,[195, 46, 192, 16, 115],⟨areaIndex (4,5,8),true,(59569/500000)⟩⟩,
   .regular ⟨.polynomial 63,[212, 12, 210, 49, 28],⟨areaIndex (1,5,7),true,(4637/12500)⟩⟩, .regular ⟨.polynomial 87,[213, 30, 211, 31, 29],⟨areaIndex (1,7,9),true,(69977/250000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(69977/250000)⟩, ⟨areaIndex (1,5,7),true,(4637/12500)⟩, ⟨areaIndex (4,5,8),true,(59569/500000)⟩,
   ⟨areaIndex (1,5,9),true,(321763/1000000)⟩, ⟨areaIndex (0,5,9),true,(17797/100000)⟩, ⟨areaIndex (4,8,9),true,(10143/50000)⟩,
   ⟨areaIndex (2,4,8),true,(7727/40000)⟩, ⟨areaIndex (0,4,7),true,(341377/1000000)⟩, ⟨areaIndex (0,4,5),true,(194181/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(311463/1000000)⟩, ⟨areaIndex (2,3,4),false,(64621/250000)⟩, ⟨areaIndex (3,4,9),true,(98551/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 65,[227, 211, 224, 48, 27],⟨areaIndex (0,1,8),true,(88721/250000)⟩⟩, .regular ⟨.polynomial 66,[228, 3, 225, 196, 28],⟨areaIndex (0,5,8),true,(88817/500000)⟩⟩,
   .regular ⟨.polynomial 67,[229, 192, 226, 60, 29],⟨areaIndex (0,7,8),true,(168451/1000000)⟩⟩, .regular ⟨.polynomial 88,[68, 198, 51, 55, 40],⟨areaIndex (2,3,8),true,(53339/200000)⟩⟩,
   .regular ⟨.polynomial 68,[56, 194, 205, 6, 13],⟨areaIndex (5,7,8),true,(68907/500000)⟩⟩, .regular ⟨.polynomial 89,[202, 54, 200, 10, 31],⟨areaIndex (4,5,8),true,(61841/500000)⟩⟩,
   .regular ⟨.polynomial 22,[223, 26, 9, 212, 180],⟨areaIndex (2,5,9),true,(13689/100000)⟩⟩, .regular ⟨.polynomial 69,[213, 26, 0, 18, 125],⟨areaIndex (2,4,9),true,(99751/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[195, 26, 46, 16, 1, 15, 187],⟨areaIndex (2,5,7),true,(150397/1000000)⟩⟩, .regular ⟨.polynomial 90,[54, 49, 55, 42, 29, 221, 28],⟨areaIndex (1,3,7),false,(34999/200000)⟩⟩,
   .regular ⟨.polynomial 70,[26, 211, 222, 6, 224, 16, 40],⟨areaIndex (1,2,8),true,(444561/1000000)⟩⟩, .regular ⟨.polynomial 32,[71, 206, 201, 32, 212, 209, 40],⟨areaIndex (2,4,8),true,(211031/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(211031/1000000)⟩, ⟨areaIndex (1,2,8),true,(444561/1000000)⟩, ⟨areaIndex (1,3,7),false,(34999/200000)⟩,
   ⟨areaIndex (2,5,7),true,(150397/1000000)⟩, ⟨areaIndex (2,4,9),true,(99751/1000000)⟩, ⟨areaIndex (2,5,9),true,(13689/100000)⟩,
   ⟨areaIndex (4,5,8),true,(61841/500000)⟩, ⟨areaIndex (5,7,8),true,(68907/500000)⟩, ⟨areaIndex (2,3,8),true,(53339/200000)⟩,
   ⟨areaIndex (0,7,8),true,(168451/1000000)⟩, ⟨areaIndex (0,5,8),true,(88817/500000)⟩, ⟨areaIndex (0,1,8),true,(88721/250000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 33,[202, 32, 71, 210, 43, 207, 41],⟨areaIndex (4,8,9),true,(110361/500000)⟩⟩, .regular ⟨.polynomial 91,[34, 203, 208, 73, 65, 52, 35],⟨areaIndex (2,3,8),true,(280841/1000000)⟩⟩,
   .regular ⟨.polynomial 71,[209, 45, 63, 53, 34, 204, 36],⟨areaIndex (3,8,9),true,(279559/1000000)⟩⟩, .regular ⟨.polynomial 71,[210, 46, 64, 54, 35, 205, 41],⟨areaIndex (4,5,7),true,(41607/125000)⟩⟩,
   .regular ⟨.polynomial 72,[32, 11, 228, 211, 230, 10, 46],⟨areaIndex (1,5,8),true,(24501/62500)⟩⟩, .regular ⟨.polynomial 34,[35, 204, 77, 21, 24, 10, 136],⟨areaIndex (0,2,7),true,(190409/1000000)⟩⟩,
   .regular ⟨.polynomial 92,[76, 11, 219, 38, 4, 205, 52],⟨areaIndex (2,3,7),true,(255279/1000000)⟩⟩, .regular ⟨.polynomial 73,[209, 12, 220, 38, 7, 206, 53],⟨areaIndex (2,4,7),true,(4631/20000)⟩⟩,
   .regular ⟨.polynomial 36,[39, 221, 13, 210, 12, 15, 191],⟨areaIndex (7,8,9),true,(103797/1000000)⟩⟩, .regular ⟨.polynomial 37,[219, 0, 41, 211, 32, 16, 140],⟨areaIndex (3,7,8),true,(113923/1000000)⟩⟩,
   .regular ⟨.polynomial 75,[38, 1, 234, 7, 236, 9, 52],⟨areaIndex (1,8,9),true,(19549/40000)⟩⟩, .regular ⟨.polynomial 93,[22, 40, 12],⟨areaIndex (0,1,2),true,(100943/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(100943/500000)⟩, ⟨areaIndex (1,8,9),true,(19549/40000)⟩, ⟨areaIndex (3,7,8),true,(113923/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(103797/1000000)⟩, ⟨areaIndex (2,4,7),true,(4631/20000)⟩, ⟨areaIndex (2,3,7),true,(255279/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(190409/1000000)⟩, ⟨areaIndex (1,5,8),true,(24501/62500)⟩, ⟨areaIndex (4,5,7),true,(41607/125000)⟩,
   ⟨areaIndex (3,8,9),true,(279559/1000000)⟩, ⟨areaIndex (2,3,8),true,(280841/1000000)⟩, ⟨areaIndex (4,8,9),true,(110361/500000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 94,[205, 253, 34],⟨areaIndex (0,2,3),false,(861061/1000000)⟩⟩, .regular ⟨.polynomial 95,[7, 32, 5],⟨areaIndex (0,2,4),true,(95417/125000)⟩⟩,
   .regular ⟨.polynomial 96,[207, 250, 14],⟨areaIndex (0,2,8),false,(288773/500000)⟩⟩, .regular ⟨.polynomial 97,[256, 206, 73],⟨areaIndex (0,3,9),false,(786591/1000000)⟩⟩,
   .regular ⟨.polynomial 77,[252, 25, 218],⟨areaIndex (0,4,7),true,(354451/1000000)⟩⟩, .regular ⟨.polynomial 98,[18, 12, 65],⟨areaIndex (1,2,5),true,(343047/1000000)⟩⟩,
   .regular ⟨.polynomial 99,[20, 30, 62],⟨areaIndex (1,3,9),true,(356843/1000000)⟩⟩, .regular ⟨.polynomial 79,[14, 8, 65],⟨areaIndex (1,5,9),true,(230083/500000)⟩⟩,
   .regular ⟨.polynomial 100,[13, 23, 83],⟨areaIndex (2,3,5),true,(723621/1000000)⟩⟩, .regular ⟨.polynomial 101,[13, 24, 17],⟨areaIndex (2,4,5),true,(714803/1000000)⟩⟩,
   .regular ⟨.polynomial 80,[25, 235, 29],⟨areaIndex (2,5,8),true,(381211/1000000)⟩⟩, .regular ⟨.polynomial 39,[230, 13, 30],⟨areaIndex (3,5,7),true,(344737/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(344737/1000000)⟩, ⟨areaIndex (2,5,8),true,(381211/1000000)⟩, ⟨areaIndex (2,4,5),true,(714803/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(723621/1000000)⟩, ⟨areaIndex (1,5,9),true,(230083/500000)⟩, ⟨areaIndex (1,3,9),true,(356843/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(343047/1000000)⟩, ⟨areaIndex (0,4,7),true,(354451/1000000)⟩, ⟨areaIndex (0,3,9),false,(786591/1000000)⟩,
   ⟨areaIndex (0,2,8),false,(288773/500000)⟩, ⟨areaIndex (0,2,4),true,(95417/125000)⟩, ⟨areaIndex (0,2,3),false,(861061/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 102,[0, 154, 223],⟨areaIndex (3,7,9),false,(1747/5000)⟩⟩, .regular ⟨.polynomial 40,[31, 227, 32],⟨areaIndex (4,5,7),true,(5539/15625)⟩⟩,
   .regular ⟨.polynomial 41,[33, 225, 17],⟨areaIndex (5,8,9),true,(334611/1000000)⟩⟩, .support 81 ⟨areaIndex (1,3,4), areaIndex (1,3,8), areaIndex (3,4,8), (2697/5000)⟩ [55, 66] ⟨areaIndex (1,3,8),true,(174513/500000)⟩,
   .regular ⟨.polynomial 44,[59],⟨areaIndex (2,5,9),false,(300777/1000000)⟩⟩, .regular ⟨.polynomial 45,[60],⟨areaIndex (3,4,9),false,(90457/500000)⟩⟩,
   .regular ⟨.polynomial 45,[53],⟨areaIndex (4,5,9),false,(390793/500000)⟩⟩, .regular ⟨.polynomial 46,[63],⟨areaIndex (3,4,5),false,(165743/1000000)⟩⟩,
   .regular ⟨.polynomial 83,[52],⟨areaIndex (0,2,5),true,(194181/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,0,2, true⟩,[226, 25, 16, 27, 226],⟨areaIndex (0,2,7),false,(36947/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[19, 247, 43, 28, 275, 254, 243],⟨areaIndex (3,4,7),true,(26073/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,5,8, true⟩,[20, 248, 44, 29, 45, 12],⟨areaIndex (5,7,8),true,(13979/100000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(13979/100000)⟩, ⟨areaIndex (3,4,7),true,(26073/200000)⟩, ⟨areaIndex (0,2,7),false,(36947/125000)⟩,
   ⟨areaIndex (0,2,5),true,(194181/1000000)⟩, ⟨areaIndex (3,4,5),false,(165743/1000000)⟩, ⟨areaIndex (4,5,9),false,(390793/500000)⟩,
   ⟨areaIndex (3,4,9),false,(90457/500000)⟩, ⟨areaIndex (2,5,9),false,(300777/1000000)⟩, ⟨areaIndex (1,3,8),true,(174513/500000)⟩,
   ⟨areaIndex (5,8,9),true,(334611/1000000)⟩, ⟨areaIndex (4,5,7),true,(5539/15625)⟩, ⟨areaIndex (3,7,9),false,(1747/5000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[223, 12, 49, 262, 265, 254, 41],⟨areaIndex (2,7,9),true,(48561/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[224, 244, 32, 9, 19, 164],⟨areaIndex (2,5,8),false,(469883/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[225, 245, 33, 10, 267, 256, 43],⟨areaIndex (2,8,9),true,(10847/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,3,9, true⟩,[226, 246, 34, 11, 20, 71],⟨areaIndex (3,8,9),true,(285333/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,5,9, true⟩,[227, 247, 35, 12, 20, 170],⟨areaIndex (5,8,9),false,(24533/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,7,9, true⟩,[228, 248, 36, 13, 53, 16, 240],⟨areaIndex (7,8,9),false,(8397/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[4, 6, 255, 45, 260, 74, 2],⟨areaIndex (3,7,9),true,(277547/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,4,9, true⟩,[5, 7, 256, 46, 47, 74, 42],⟨areaIndex (4,7,9),true,(257119/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,3,4, true⟩,[174, 243, 1, 20, 12, 14],⟨areaIndex (3,4,7),false,(15419/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,4,5, true⟩,[175, 244, 2, 21, 13, 14],⟨areaIndex (4,5,7),false,(86647/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,3,4, true⟩,[176, 19, 6, 253, 14, 16],⟨areaIndex (3,4,8),false,(98509/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[1, 11, 249, 53, 267, 26, 40],⟨areaIndex (2,3,8),true,(287407/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(287407/1000000)⟩, ⟨areaIndex (3,4,8),false,(98509/1000000)⟩, ⟨areaIndex (4,5,7),false,(86647/200000)⟩,
   ⟨areaIndex (3,4,7),false,(15419/100000)⟩, ⟨areaIndex (4,7,9),true,(257119/1000000)⟩, ⟨areaIndex (3,7,9),true,(277547/1000000)⟩,
   ⟨areaIndex (7,8,9),false,(8397/62500)⟩, ⟨areaIndex (5,8,9),false,(24533/62500)⟩, ⟨areaIndex (3,8,9),true,(285333/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(10847/100000)⟩, ⟨areaIndex (2,5,8),false,(469883/1000000)⟩, ⟨areaIndex (2,7,9),true,(48561/500000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,2,4, false⟩,[2, 12, 250, 54, 26, 40],⟨areaIndex (2,4,8),true,(109773/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,7, true⟩,[3, 13, 251, 55, 14, 25],⟨areaIndex (3,7,8),true,(58033/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,4,9, true⟩,[4, 14, 252, 56, 81, 6],⟨areaIndex (4,8,9),true,(223501/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,0,2, false⟩,[20, 250, 7, 25, 37, 18, 76],⟨areaIndex (0,2,7),true,(10441/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,4,5, true⟩,[21, 251, 8, 26, 21],⟨areaIndex (4,5,7),false,(431467/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,8), 7,5,8, false⟩,[12, 44, 252, 17, 12],⟨areaIndex (5,7,8),false,(195731/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[4, 45],⟨areaIndex (3,5,9),true,(726713/1000000)⟩⟩, .regular ⟨.polynomial 84,[3, 38, 47],⟨areaIndex (0,2,4),true,(794821/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[249, 292, 7],⟨areaIndex (0,2,8),false,(569031/1000000)⟩⟩, .regular ⟨.polynomial 52,[283, 281, 22],⟨areaIndex (1,3,4),true,(63273/200000)⟩⟩,
   .regular ⟨.polynomial 4,[10, 35, 265],⟨areaIndex (2,3,5),true,(380809/500000)⟩⟩, .regular ⟨.polynomial 103,[51, 62, 33],⟨areaIndex (2,4,5),true,(736443/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(736443/1000000)⟩, ⟨areaIndex (2,3,5),true,(380809/500000)⟩, ⟨areaIndex (1,3,4),true,(63273/200000)⟩,
   ⟨areaIndex (0,2,8),false,(569031/1000000)⟩, ⟨areaIndex (0,2,4),true,(794821/1000000)⟩, ⟨areaIndex (3,5,9),true,(726713/1000000)⟩,
   ⟨areaIndex (5,7,8),false,(195731/1000000)⟩, ⟨areaIndex (4,5,7),false,(431467/1000000)⟩, ⟨areaIndex (0,2,7),true,(10441/50000)⟩,
   ⟨areaIndex (4,8,9),true,(223501/1000000)⟩, ⟨areaIndex (3,7,8),true,(58033/500000)⟩, ⟨areaIndex (2,4,8),true,(109773/500000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 53,[63, 273, 24],⟨areaIndex (2,5,8),true,(383187/1000000)⟩⟩, .regular ⟨.polynomial 104,[268, 11, 25],⟨areaIndex (3,5,7),true,(43607/125000)⟩⟩,
   .regular ⟨.polynomial 54,[68, 264, 26],⟨areaIndex (4,5,7),true,(44559/125000)⟩⟩, .regular ⟨.polynomial 105,[0, 19, 262],⟨areaIndex (4,5,9),true,(706591/1000000)⟩⟩,
   .regular ⟨.polynomial 106,[28, 263, 55],⟨areaIndex (5,8,9),true,(336587/1000000)⟩⟩, .regular ⟨.polynomial 10,[53, 69, 9, 294, 254],⟨areaIndex (0,2,9),true,(4849/40000)⟩⟩,
   .regular ⟨.polynomial 107,[10, 284, 0, 286, 53],⟨areaIndex (2,4,9),true,(102517/1000000)⟩⟩, .regular ⟨.polynomial 11,[49, 285, 296, 8, 38],⟨areaIndex (1,2,3),true,(341561/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[50, 286, 297, 9, 258],⟨areaIndex (2,5,9),true,(148031/1000000)⟩⟩, .regular ⟨.polynomial 108,[204, 24, 310, 295, 11],⟨areaIndex (0,3,7),false,(134693/500000)⟩⟩,
   .regular ⟨.polynomial 109,[311, 15, 54, 38, 40],⟨areaIndex (0,3,5),true,(100021/250000)⟩⟩, .regular ⟨.polynomial 110,[13, 12, 261, 39, 258],⟨areaIndex (2,3,4),true,(127173/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(127173/1000000)⟩, ⟨areaIndex (0,3,5),true,(100021/250000)⟩, ⟨areaIndex (0,3,7),false,(134693/500000)⟩,
   ⟨areaIndex (2,5,9),true,(148031/1000000)⟩, ⟨areaIndex (1,2,3),true,(341561/1000000)⟩, ⟨areaIndex (2,4,9),true,(102517/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(4849/40000)⟩, ⟨areaIndex (5,8,9),true,(336587/1000000)⟩, ⟨areaIndex (4,5,9),true,(706591/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(44559/125000)⟩, ⟨areaIndex (3,5,7),true,(43607/125000)⟩, ⟨areaIndex (2,5,8),true,(383187/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 12,[4, 279, 44, 13, 259],⟨areaIndex (2,3,8),true,(300543/1000000)⟩⟩, .regular ⟨.polynomial 57,[15, 18, 259, 41, 260],⟨areaIndex (3,4,9),true,(114357/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[267, 27, 310, 2, 315],⟨areaIndex (2,4,8),false,(67219/250000)⟩⟩, .regular ⟨.polynomial 111,[19, 1, 316, 8, 266],⟨areaIndex (2,3,4),true,(135769/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[317, 12, 267, 44, 46],⟨areaIndex (0,4,5),true,(283351/1000000)⟩⟩, .regular ⟨.polynomial 60,[318, 279, 313, 42, 30],⟨areaIndex (0,4,7),true,(386471/1000000)⟩⟩,
   .regular ⟨.polynomial 112,[319, 34, 0, 4, 269],⟨areaIndex (3,4,7),true,(3293/25000)⟩⟩, .regular ⟨.polynomial 112,[270, 34, 1, 5, 320],⟨areaIndex (4,7,9),false,(328003/1000000)⟩⟩,
   .regular ⟨.polynomial 113,[271, 33, 316, 6, 321],⟨areaIndex (4,8,9),false,(272639/1000000)⟩⟩, .regular ⟨.polynomial 114,[4, 37, 3, 17, 272],⟨areaIndex (4,5,7),true,(393043/1000000)⟩⟩,
   .regular ⟨.polynomial 115,[5, 31, 318, 18, 273],⟨areaIndex (4,5,8),true,(18327/125000)⟩⟩, .regular ⟨.polynomial 116,[8, 38, 7, 285, 292],⟨areaIndex (2,4,7),false,(4844/15625)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,4,7),false,(4844/15625)⟩, ⟨areaIndex (4,5,8),true,(18327/125000)⟩, ⟨areaIndex (4,5,7),true,(393043/1000000)⟩,
   ⟨areaIndex (4,8,9),false,(272639/1000000)⟩, ⟨areaIndex (4,7,9),false,(328003/1000000)⟩, ⟨areaIndex (3,4,7),true,(3293/25000)⟩,
   ⟨areaIndex (0,4,7),true,(386471/1000000)⟩, ⟨areaIndex (0,4,5),true,(283351/1000000)⟩, ⟨areaIndex (2,3,4),true,(135769/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(67219/250000)⟩, ⟨areaIndex (3,4,9),true,(114357/1000000)⟩, ⟨areaIndex (2,3,8),true,(300543/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 61,[24, 286, 76, 1, 31],⟨areaIndex (2,4,8),true,(118709/500000)⟩⟩, .regular ⟨.polynomial 117,[329, 23, 14, 98, 272],⟨areaIndex (0,5,7),true,(91327/500000)⟩⟩,
   .regular ⟨.polynomial 118,[26, 285, 17, 4, 55],⟨areaIndex (2,5,7),true,(16207/100000)⟩⟩, .regular ⟨.polynomial 119,[9, 0, 1, 79, 34],⟨areaIndex (0,2,7),true,(24319/100000)⟩⟩,
   .regular ⟨.polynomial 120,[0, 290, 10, 301, 4],⟨areaIndex (0,7,8),true,(23611/125000)⟩⟩, .regular ⟨.polynomial 121,[55, 35, 3, 302, 0],⟨areaIndex (2,5,7),false,(108177/500000)⟩⟩,
   .regular ⟨.polynomial 122,[2, 289, 4, 53, 0],⟨areaIndex (0,7,9),true,(186529/1000000)⟩⟩, .regular ⟨.polynomial 123,[2, 54, 0, 304, 57],⟨areaIndex (7,8,9),true,(24151/200000)⟩⟩,
   .regular ⟨.polynomial 123,[58, 50, 1, 305, 55],⟨areaIndex (0,7,8),false,(57567/250000)⟩⟩, .regular ⟨.polynomial 123,[59, 51, 4, 56, 306],⟨areaIndex (0,7,9),false,(229743/1000000)⟩⟩,
   .regular ⟨.polynomial 124,[16, 51, 0, 49, 24],⟨areaIndex (4,7,9),true,(266679/1000000)⟩⟩, .regular ⟨.polynomial 125,[17, 294, 9, 0, 42],⟨areaIndex (0,7,9),true,(39239/200000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(39239/200000)⟩, ⟨areaIndex (4,7,9),true,(266679/1000000)⟩, ⟨areaIndex (0,7,9),false,(229743/1000000)⟩,
   ⟨areaIndex (0,7,8),false,(57567/250000)⟩, ⟨areaIndex (7,8,9),true,(24151/200000)⟩, ⟨areaIndex (0,7,9),true,(186529/1000000)⟩,
   ⟨areaIndex (2,5,7),false,(108177/500000)⟩, ⟨areaIndex (0,7,8),true,(23611/125000)⟩, ⟨areaIndex (0,2,7),true,(24319/100000)⟩,
   ⟨areaIndex (2,5,7),true,(16207/100000)⟩, ⟨areaIndex (0,5,7),true,(91327/500000)⟩, ⟨areaIndex (2,4,8),true,(118709/500000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 126,[18, 4, 0, 298, 16],⟨areaIndex (0,7,8),true,(49477/250000)⟩⟩, .regular ⟨.polynomial 127,[11, 5, 0, 296, 3],⟨areaIndex (5,7,8),true,(176117/1000000)⟩⟩,
   .regular ⟨.polynomial 128,[19, 0, 36, 300, 45],⟨areaIndex (3,7,8),true,(128959/1000000)⟩⟩, .regular ⟨.polynomial 129,[338, 14, 335, 26, 52],⟨areaIndex (0,2,8),true,(126969/250000)⟩⟩,
   .regular ⟨.polynomial 129,[43, 53, 339, 15, 336],⟨areaIndex (2,3,8),false,(365321/1000000)⟩⟩, .regular ⟨.polynomial 130,[1, 308, 340, 40, 0],⟨areaIndex (0,5,8),true,(113419/500000)⟩⟩,
   .regular ⟨.polynomial 131,[2, 304, 338, 315, 27],⟨areaIndex (0,7,8),true,(207833/1000000)⟩⟩, .regular ⟨.polynomial 132,[1, 316, 0, 42, 46],⟨areaIndex (5,7,8),true,(44257/250000)⟩⟩,
   .regular ⟨.polynomial 67,[343, 306, 340, 5, 57],⟨areaIndex (0,7,8),true,(104773/500000)⟩⟩, .regular ⟨.polynomial 67,[12, 58, 344, 307, 341],⟨areaIndex (3,7,8),false,(150909/1000000)⟩⟩,
   .regular ⟨.polynomial 133,[345, 2, 1, 313, 0],⟨areaIndex (0,5,8),true,(29779/125000)⟩⟩, .regular ⟨.polynomial 134,[343, 3, 0, 309, 14],⟨areaIndex (4,5,8),true,(83857/500000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(83857/500000)⟩, ⟨areaIndex (0,5,8),true,(29779/125000)⟩, ⟨areaIndex (3,7,8),false,(150909/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(104773/500000)⟩, ⟨areaIndex (5,7,8),true,(44257/250000)⟩, ⟨areaIndex (0,7,8),true,(207833/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(113419/500000)⟩, ⟨areaIndex (2,3,8),false,(365321/1000000)⟩, ⟨areaIndex (0,2,8),true,(126969/250000)⟩,
   ⟨areaIndex (3,7,8),true,(128959/1000000)⟩, ⟨areaIndex (5,7,8),true,(176117/1000000)⟩, ⟨areaIndex (0,7,8),true,(49477/250000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 68,[47, 310, 321, 0, 54],⟨areaIndex (2,4,8),true,(65439/250000)⟩⟩, .regular ⟨.polynomial 68,[48, 311, 322, 1, 34],⟨areaIndex (5,7,8),true,(47637/250000)⟩⟩,
   .regular ⟨.polynomial 68,[35, 56, 323, 2, 312],⟨areaIndex (2,5,8),false,(99543/250000)⟩⟩, .regular ⟨.polynomial 68,[36, 57, 50, 313, 324],⟨areaIndex (4,5,8),false,(182699/1000000)⟩⟩,
   .regular ⟨.polynomial 135,[3, 47, 73, 4, 1],⟨areaIndex (4,8,9),true,(266959/1000000)⟩⟩, .regular ⟨.polynomial 136,[326, 48, 74, 3, 2],⟨areaIndex (7,8,9),true,(32631/250000)⟩⟩,
   .regular ⟨.polynomial 89,[323, 49, 321, 1, 2],⟨areaIndex (3,8,9),true,(12289/40000)⟩⟩, .regular ⟨.polynomial 137,[324, 1, 0, 317, 34],⟨areaIndex (3,7,8),true,(3733/25000)⟩⟩,
   .regular ⟨.polynomial 137,[10, 35, 325, 2, 318],⟨areaIndex (3,8,9),false,(155941/500000)⟩⟩, .regular ⟨.polynomial 138,[324, 3, 1, 52, 63],⟨areaIndex (3,8,9),true,(159397/500000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(159397/500000)⟩, ⟨areaIndex (3,8,9),false,(155941/500000)⟩, ⟨areaIndex (3,7,8),true,(3733/25000)⟩,
   ⟨areaIndex (3,8,9),true,(12289/40000)⟩, ⟨areaIndex (7,8,9),true,(32631/250000)⟩, ⟨areaIndex (4,8,9),true,(266959/1000000)⟩,
   ⟨areaIndex (4,5,8),false,(182699/1000000)⟩, ⟨areaIndex (2,5,8),false,(99543/250000)⟩, ⟨areaIndex (5,7,8),true,(47637/250000)⟩,
   ⟨areaIndex (2,4,8),true,(65439/250000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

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
  exact false_of_endpoints (l := 0) (u := 1)
    (index := areaIndex (3,8,9)) (low := (159397/500000))
    (high := (155941/500000)) hb25
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmpmppmmpmStage0
