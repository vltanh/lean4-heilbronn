module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage SE_HA/rmpmpmpmmp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmpmpmmpStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(632191/1000000)), ((21139/200000),(533749/1000000)), ((453523/1000000),(881577/1000000)), ((83193/200000),(907/1000)), ((21139/200000),(293619/500000)), ((60959/125000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((419827/1000000),(907/1000)), ((194899/1000000),(788443/1000000)), ((39739/200000),(636141/1000000)), ((16981/62500),(833227/1000000)), ((71/100),(1)), ((119863/1000000),(272853/500000))]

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
   Bracket.fact (0,4,8) false, Bracket.fact (1,3,7) true, Bracket.fact (2,4,7) false,
   Bracket.fact (2,4,8) true, Bracket.fact (1,4,8) false, Bracket.fact (4,7,9) false,
   Bracket.fact (5,8,9) true, Bracket.fact (0,4,7) false, Bracket.fact (1,3,8) true,
   Bracket.fact (1,4,7) false, Bracket.fact (4,8,9) true, Bracket.fact (5,7,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(814107/1000000)⟩, ⟨areaIndex (3,4,9),false,(347/500)⟩, ⟨areaIndex (2,3,5),false,(957822361/1000000000)⟩,
   ⟨areaIndex (2,3,4),false,(215489249/250000000)⟩, ⟨areaIndex (1,5,9),false,(95198339567/100000000000)⟩, ⟨areaIndex (1,4,9),false,(178861/200000)⟩,
   ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,3,4),false,(178861/200000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,5,9),false,(880137/1000000)⟩, ⟨areaIndex (0,2,3),false,(874456293793/1000000000000)⟩,
   ⟨areaIndex (0,1,3),false,(778870028941/1000000000000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,7),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(279/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(279/1000)⟩, ⟨areaIndex (3,4,9),true,(279/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(279/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,8),true,(279/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,5),true,(21139/200000)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩, ⟨areaIndex (1,3,8),true,(279/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,3,4),true,(347/500)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (0,8,9),true,(93/1000)⟩,
   ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(279/1000)⟩,
   ⟨areaIndex (0,4,9),true,(279/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(279/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(279/1000)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩,
   ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(279/1000)⟩, ⟨areaIndex (0,1,9),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(21139/200000)⟩, ⟨areaIndex (0,1,3),true,(279/1000)⟩,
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
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (957822361/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (215489249/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (95198339567/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (874456293793/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (778870028941/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (21139/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (21139/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (1,3,4) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨1,2,3,4,9⟩

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨1,3,4,5,8⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨3,0,1,4,7⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨3,1,2,4,9⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨5,2,3,4,9⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨8,1,2,3,4⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .six 1 3 0 2 5 7

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .six 1 4 2 3 5 9

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .six 1 4 3 5 8 9

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 1 8 2 3 5 9

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 2 9 1 3 5 8

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 4 7 2 3 5 9

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 4 9 0 1 3 7

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 5 9 1 3 4 8

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 7 9 1 2 3 4

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 7 9 2 3 4 5

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 8 9 2 3 4 5

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .affine (0,1,3,7)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (0,2,3,7)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (0,3,4,8)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (0,3,5,8)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (1,2,4,8)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (1,3,4,7)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (1,4,8,9)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (1,5,7,8)

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .affine (2,3,4,7)

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (2,5,8,9)

def clause27 : Clause := [(relation27.index facts true).getD []]

def terms28 : SignedPoly := [((1),[]), ((-1),[(0,1,3)]), ((-1),[(0,3,4)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms29 : SignedPoly := [((1),[]), ((-1),[(0,1,4)]), ((-1),[(1,3,4)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms30 : SignedPoly := [((-1),[(1,2,4),(1,4,7)]), ((-1023/1000),[(1,2,4)]), ((1023/1000),[(1,2,7)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 2) (c := 9) (d := 7) (e := 4) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms31 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause31 : Clause := [(terms31.index facts).getD []]

theorem clause31_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause31).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms31 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms31,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms32 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms33 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,4)]), ((1),[(3,7,8)]), ((1),[(4,7,8)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 1 3 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms34 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((1),[(3,7,8)]), ((1),[(5,7,8)])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms34 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 1 3 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms34,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms35 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(3,7,8)]), ((1),[(5,7,8)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 3 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation36 : Relation := .fan (0,1,3) 7

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .fan (0,2,3) 7

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .fan (0,3,4) 8

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .fan (0,3,5) 8

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .fan (0,4,7) 8

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .fan (0,5,7) 8

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .fan (1,2,4) 8

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .fan (1,4,7) 8

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .fan (1,4,9) 8

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .fan (2,3,8) 7

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .fan (2,5,9) 8

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .fan (3,4,9) 7

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .fan (3,5,9) 7

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .fan (3,8,9) 7

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .plucker ⟨3,0,1,5,7⟩

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .plucker ⟨4,0,1,3,5⟩

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .six 0 3 1 2 4 8

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .six 0 3 1 4 5 8

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .six 0 3 1 4 7 8

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .six 1 4 0 3 8 9

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .six 1 4 3 5 7 8

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .six 2 7 0 1 3 5

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .affine (1,3,7,8)

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .affine (1,4,7,8)

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .plucker ⟨1,0,3,4,5⟩

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .six 4 8 0 1 3 5

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .six 2 8 0 1 3 5

def clause62 : Clause := [(relation62.index facts false).getD []]

def relation63 : Relation := .affine (0,2,4,8)

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .six 7 9 0 2 3 4

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .affine (3,4,7,9)

def clause65 : Clause := [(relation65.index facts false).getD []]

def relation66 : Relation := .affine (3,5,7,9)

def clause66 : Clause := [(relation66.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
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
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   clause28_holds S hbox hs,
   clause29_holds S hbox hs,
   clause30_holds S hs,
   clause31_holds S hs,
   clause32_holds S hs,
   clause33_holds S hs,
   clause34_holds S hs,
   clause35_holds S hs,
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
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
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[7, 41, 38],⟨areaIndex (3,4,8),false,(104461/200000)⟩⟩, .regular ⟨.polynomial 1,[47, 41, 46, 45, 6],⟨areaIndex (1,2,3),true,(101183/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[45, 40, 43, 41, 9],⟨areaIndex (1,5,8),true,(13143/125000)⟩⟩, .regular ⟨.polynomial 3,[61, 45, 60, 47, 15],⟨areaIndex (3,4,7),true,(116179/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[2, 27, 48, 36, 7],⟨areaIndex (1,3,9),true,(107629/1000000)⟩⟩, .regular ⟨.polynomial 5,[36, 27, 32, 29, 7],⟨areaIndex (4,5,9),true,(54179/500000)⟩⟩,
   .regular ⟨.polynomial 6,[47, 36, 44, 39, 5],⟨areaIndex (1,2,8),true,(19871/200000)⟩⟩, .regular ⟨.polynomial 7,[67, 49, 36, 72, 57, 5, 13],⟨areaIndex (0,2,7),true,(57929/500000)⟩⟩,
   .regular ⟨.polynomial 8,[30, 54, 35, 52, 40, 47, 10],⟨areaIndex (1,4,9),true,(293683/1000000)⟩⟩, .regular ⟨.polynomial 9,[22, 53, 28, 48, 31, 47, 14],⟨areaIndex (3,5,8),true,(134157/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[32, 3, 37, 51, 42, 7, 12],⟨areaIndex (1,8,9),true,(60209/500000)⟩⟩, .regular ⟨.polynomial 11,[1, 56, 8, 43, 52, 38, 17],⟨areaIndex (2,8,9),true,(101089/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(101089/1000000)⟩, ⟨areaIndex (1,8,9),true,(60209/500000)⟩, ⟨areaIndex (3,5,8),true,(134157/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(293683/1000000)⟩, ⟨areaIndex (0,2,7),true,(57929/500000)⟩, ⟨areaIndex (1,2,8),true,(19871/200000)⟩,
   ⟨areaIndex (4,5,9),true,(54179/500000)⟩, ⟨areaIndex (1,3,9),true,(107629/1000000)⟩, ⟨areaIndex (3,4,7),true,(116179/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(13143/125000)⟩, ⟨areaIndex (1,2,3),true,(101183/1000000)⟩, ⟨areaIndex (3,4,8),false,(104461/200000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[47, 27, 39, 8, 44, 30, 12],⟨areaIndex (2,4,7),true,(64859/500000)⟩⟩, .regular ⟨.polynomial 13,[78, 28, 55, 64, 70, 4, 14],⟨areaIndex (0,1,7),true,(11413/100000)⟩⟩,
   .regular ⟨.polynomial 14,[58, 27, 52, 36, 55, 8, 18],⟨areaIndex (3,4,8),true,(126809/1000000)⟩⟩, .regular ⟨.polynomial 15,[13, 30, 59, 40, 61, 35, 18],⟨areaIndex (1,7,9),true,(115897/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[40, 41, 47, 36, 51, 31, 19],⟨areaIndex (5,7,9),true,(23003/200000)⟩⟩, .regular ⟨.polynomial 17,[53, 30, 41, 5, 48, 36, 19],⟨areaIndex (4,8,9),true,(118173/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[4, 75, 60],⟨areaIndex (0,1,3),true,(30013/100000)⟩⟩, .regular ⟨.polynomial 19,[11, 76, 53],⟨areaIndex (0,2,3),true,(150929/500000)⟩⟩,
   .regular ⟨.polynomial 20,[76, 72, 5],⟨areaIndex (0,3,4),true,(312809/1000000)⟩⟩, .regular ⟨.polynomial 21,[77, 70, 11],⟨areaIndex (0,3,5),true,(320157/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[15, 60, 52],⟨areaIndex (1,2,4),true,(57071/200000)⟩⟩, .regular ⟨.polynomial 23,[30, 65, 19],⟨areaIndex (1,4,7),false,(342563/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,4,7),false,(342563/500000)⟩, ⟨areaIndex (1,2,4),true,(57071/200000)⟩, ⟨areaIndex (0,3,5),true,(320157/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(312809/1000000)⟩, ⟨areaIndex (0,2,3),true,(150929/500000)⟩, ⟨areaIndex (0,1,3),true,(30013/100000)⟩,
   ⟨areaIndex (4,8,9),true,(118173/1000000)⟩, ⟨areaIndex (5,7,9),true,(23003/200000)⟩, ⟨areaIndex (1,7,9),true,(115897/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(126809/1000000)⟩, ⟨areaIndex (0,1,7),true,(11413/100000)⟩, ⟨areaIndex (2,4,7),true,(64859/500000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[62, 13, 6],⟨areaIndex (1,4,9),true,(331591/1000000)⟩⟩, .regular ⟨.polynomial 25,[22, 62, 39],⟨areaIndex (1,5,7),true,(36393/125000)⟩⟩,
   .regular ⟨.polynomial 26,[60, 13, 22],⟨areaIndex (2,3,4),true,(338897/1000000)⟩⟩, .regular ⟨.polynomial 27,[55, 15, 40],⟨areaIndex (2,5,9),true,(287089/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[7],⟨areaIndex (0,1,3),false,(687191/1000000)⟩⟩, .regular ⟨.polynomial 28,[10],⟨areaIndex (0,3,4),false,(69987/100000)⟩⟩,
   .regular ⟨.polynomial 29,[74],⟨areaIndex (0,1,4),false,(153/500)⟩⟩, .support 30 ⟨areaIndex (1,2,4), areaIndex (1,4,7), areaIndex (1,2,7), (1023/1000)⟩ [8, 7] ⟨areaIndex (1,2,7),true,(47123/500000)⟩,
   .regular ⟨.polynomial 31,[56],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 32,[6],⟨areaIndex (2,4,5),false,(661103/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[65],⟨areaIndex (2,3,4),false,(721/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,4, false⟩,[6, 77, 92, 21, 4, 5],⟨areaIndex (0,4,7),false,(551851/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,4,7),false,(551851/1000000)⟩, ⟨areaIndex (2,3,4),false,(721/1000)⟩, ⟨areaIndex (2,4,5),false,(661103/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,7),true,(47123/500000)⟩, ⟨areaIndex (0,1,4),false,(153/500)⟩,
   ⟨areaIndex (0,3,4),false,(69987/100000)⟩, ⟨areaIndex (0,1,3),false,(687191/1000000)⟩, ⟨areaIndex (2,5,9),true,(287089/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(338897/1000000)⟩, ⟨areaIndex (1,5,7),true,(36393/125000)⟩, ⟨areaIndex (1,4,9),true,(331591/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 7,1,4, false⟩,[7, 78, 93, 22, 100, 43],⟨areaIndex (1,4,7),false,(318971/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,1,5, false⟩,[8, 79, 94, 23, 100, 43],⟨areaIndex (1,5,7),false,(354789/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,3,4, false⟩,[9, 80, 95, 24, 17, 82],⟨areaIndex (3,4,7),true,(27251/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[10, 81, 96, 25, 17, 82],⟨areaIndex (3,5,7),true,(137249/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[51, 74, 97, 32, 94, 71, 64],⟨areaIndex (4,5,7),true,(112781/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,2, false⟩,[5, 57, 89, 93, 107, 18, 9],⟨areaIndex (1,2,8),true,(62813/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,1,9, false⟩,[6, 58, 90, 94, 104, 17, 26],⟨areaIndex (1,8,9),true,(68533/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,4,7, true⟩,[53, 56, 90, 92, 96, 2, 58],⟨areaIndex (4,7,8),true,(114743/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,2,3, true⟩,[52, 74, 82, 2, 53, 9],⟨areaIndex (2,3,8),false,(631343/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[51, 5, 19, 87, 90, 77, 17],⟨areaIndex (2,7,9),true,(111229/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[52, 36, 43, 87, 91, 78, 18],⟨areaIndex (2,8,9),true,(18461/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[10, 3, 84, 85, 110, 101, 97],⟨areaIndex (0,5,8),true,(24023/200000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(24023/200000)⟩, ⟨areaIndex (2,8,9),true,(18461/125000)⟩, ⟨areaIndex (2,7,9),true,(111229/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(631343/1000000)⟩, ⟨areaIndex (4,7,8),true,(114743/1000000)⟩, ⟨areaIndex (1,8,9),true,(68533/500000)⟩,
   ⟨areaIndex (1,2,8),true,(62813/500000)⟩, ⟨areaIndex (4,5,7),true,(112781/1000000)⟩, ⟨areaIndex (3,5,7),true,(137249/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(27251/200000)⟩, ⟨areaIndex (1,5,7),false,(354789/500000)⟩, ⟨areaIndex (1,4,7),false,(318971/500000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[10, 62, 85, 45, 92, 72, 9],⟨areaIndex (3,4,8),true,(89089/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[16, 9, 78, 83, 115, 30, 112],⟨areaIndex (0,1,7),true,(78357/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[5, 71, 76, 84, 81, 74, 67],⟨areaIndex (4,5,7),true,(60199/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[17, 68, 79, 81, 5, 66, 34],⟨areaIndex (7,8,9),true,(98661/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,0,2, false⟩,[53, 67, 72, 13, 32, 113, 111],⟨areaIndex (0,2,7),true,(145913/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,1,2, false⟩,[54, 68, 73, 14, 51, 30, 98],⟨areaIndex (1,2,7),true,(119873/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[55, 69, 74, 15, 89, 85, 26],⟨areaIndex (2,5,7),true,(1681/5000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[56, 70, 75, 16, 88, 85, 8],⟨areaIndex (2,7,8),true,(64331/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[57, 71, 76, 17, 46, 73, 69],⟨areaIndex (5,7,8),true,(19703/200000)⟩⟩, .regular ⟨.polynomial 33,[78, 13],⟨areaIndex (1,3,4),true,(714593/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[79, 1],⟨areaIndex (1,3,5),true,(139673/200000)⟩⟩, .regular ⟨.polynomial 35,[80, 2],⟨areaIndex (2,3,5),true,(139673/200000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(139673/200000)⟩, ⟨areaIndex (1,3,5),true,(139673/200000)⟩, ⟨areaIndex (1,3,4),true,(714593/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(19703/200000)⟩, ⟨areaIndex (2,7,8),true,(64331/500000)⟩, ⟨areaIndex (2,5,7),true,(1681/5000)⟩,
   ⟨areaIndex (1,2,7),true,(119873/1000000)⟩, ⟨areaIndex (0,2,7),true,(145913/1000000)⟩, ⟨areaIndex (7,8,9),true,(98661/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(60199/500000)⟩, ⟨areaIndex (0,1,7),true,(78357/500000)⟩, ⟨areaIndex (3,4,8),true,(89089/500000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 36,[10, 117, 102],⟨areaIndex (0,1,3),true,(171357/500000)⟩⟩, .regular ⟨.polynomial 37,[8, 118, 95],⟨areaIndex (0,2,3),true,(331913/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[118, 114, 13],⟨areaIndex (0,3,4),true,(182089/500000)⟩⟩, .regular ⟨.polynomial 39,[119, 15, 53],⟨areaIndex (0,3,5),true,(43409/125000)⟩⟩,
   .regular ⟨.polynomial 40,[116, 112, 20],⟨areaIndex (0,4,7),true,(300743/1000000)⟩⟩, .regular ⟨.polynomial 41,[17, 113, 8],⟨areaIndex (0,5,7),true,(31163/100000)⟩⟩,
   .regular ⟨.polynomial 42,[24, 104, 96],⟨areaIndex (1,2,4),true,(155813/500000)⟩⟩, .regular ⟨.polynomial 43,[105, 104, 23],⟨areaIndex (1,4,7),true,(300743/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[106, 25, 50],⟨areaIndex (1,4,9),true,(348239/1000000)⟩⟩, .regular ⟨.polynomial 45,[103, 13, 90],⟨areaIndex (2,3,8),true,(157331/500000)⟩⟩,
   .regular ⟨.polynomial 46,[98, 23, 83],⟨areaIndex (2,5,9),true,(41711/125000)⟩⟩, .regular ⟨.polynomial 47,[32, 91, 86],⟨areaIndex (3,4,9),true,(64451/200000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (3,4,9),true,(64451/200000)⟩, ⟨areaIndex (2,5,9),true,(41711/125000)⟩, ⟨areaIndex (2,3,8),true,(157331/500000)⟩,
   ⟨areaIndex (1,4,9),true,(348239/1000000)⟩, ⟨areaIndex (1,4,7),true,(300743/1000000)⟩, ⟨areaIndex (1,2,4),true,(155813/500000)⟩,
   ⟨areaIndex (0,5,7),true,(31163/100000)⟩, ⟨areaIndex (0,4,7),true,(300743/1000000)⟩, ⟨areaIndex (0,3,5),true,(43409/125000)⟩,
   ⟨areaIndex (0,3,4),true,(182089/500000)⟩, ⟨areaIndex (0,2,3),true,(331913/1000000)⟩, ⟨areaIndex (0,1,3),true,(171357/500000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 48,[32, 92, 55],⟨areaIndex (3,5,9),true,(21579/62500)⟩⟩, .regular ⟨.polynomial 49,[94, 93, 21],⟨areaIndex (3,8,9),true,(284661/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[7, 69, 119, 16, 79],⟨areaIndex (1,2,3),true,(22363/200000)⟩⟩, .regular ⟨.polynomial 50,[11, 117, 132, 16, 46],⟨areaIndex (3,5,7),true,(141509/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[1, 4, 18, 108, 41],⟨areaIndex (1,3,9),true,(142149/1000000)⟩⟩, .regular ⟨.polynomial 51,[141, 101, 131, 19, 47],⟨areaIndex (1,4,5),true,(109001/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[11, 134, 108, 17, 116, 16, 48],⟨areaIndex (1,2,8),true,(26211/200000)⟩⟩, .regular ⟨.polynomial 53,[1, 135, 96, 18, 117, 15, 49],⟨areaIndex (1,5,8),true,(10617/100000)⟩⟩,
   .regular ⟨.polynomial 54,[12, 136, 36, 19, 118, 137, 50],⟨areaIndex (1,7,8),true,(27127/250000)⟩⟩, .regular ⟨.polynomial 55,[137, 12, 7, 145, 136, 119, 88],⟨areaIndex (0,8,9),true,(9887/100000)⟩⟩,
   .regular ⟨.polynomial 56,[6, 120, 25, 24, 103, 4, 45],⟨areaIndex (3,5,8),true,(146871/1000000)⟩⟩, .regular ⟨.polynomial 10,[10, 4, 12, 124, 115, 3, 50],⟨areaIndex (1,8,9),true,(163419/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(163419/1000000)⟩, ⟨areaIndex (3,5,8),true,(146871/1000000)⟩, ⟨areaIndex (0,8,9),true,(9887/100000)⟩,
   ⟨areaIndex (1,7,8),true,(27127/250000)⟩, ⟨areaIndex (1,5,8),true,(10617/100000)⟩, ⟨areaIndex (1,2,8),true,(26211/200000)⟩,
   ⟨areaIndex (1,4,5),true,(109001/1000000)⟩, ⟨areaIndex (1,3,9),true,(142149/1000000)⟩, ⟨areaIndex (3,5,7),true,(141509/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(22363/200000)⟩, ⟨areaIndex (3,8,9),true,(284661/1000000)⟩, ⟨areaIndex (3,5,9),true,(21579/62500)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 57,[23, 29, 20, 30, 147, 118, 90],⟨areaIndex (0,2,7),true,(8357/50000)⟩⟩, .regular ⟨.polynomial 16,[109, 39, 116, 105, 25, 100, 50],⟨areaIndex (5,7,9),true,(28083/200000)⟩⟩,
   .regular ⟨.polynomial 19,[1, 143, 120],⟨areaIndex (0,2,3),true,(17657/50000)⟩⟩, .regular ⟨.polynomial 21,[143, 39, 4],⟨areaIndex (0,3,5),true,(179993/500000)⟩⟩,
   .regular ⟨.polynomial 22,[9, 126, 118],⟨areaIndex (1,2,4),true,(63411/200000)⟩⟩, .regular ⟨.polynomial 58,[131, 8, 110],⟨areaIndex (1,3,8),true,(73627/250000)⟩⟩,
   .regular ⟨.polynomial 59,[128, 9, 46],⟨areaIndex (1,4,7),true,(316251/1000000)⟩⟩, .regular ⟨.polynomial 25,[11, 10, 34],⟨areaIndex (1,5,7),true,(313193/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[29],⟨areaIndex (0,1,3),false,(317911/500000)⟩⟩, .regular ⟨.polynomial 28,[32],⟨areaIndex (0,3,4),false,(328643/500000)⟩⟩,
   .regular ⟨.polynomial 29,[36],⟨areaIndex (0,1,4),false,(285407/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,4, false⟩,[2, 137, 152, 45, 0, 1],⟨areaIndex (0,4,7),false,(506753/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,4,7),false,(506753/1000000)⟩, ⟨areaIndex (0,1,4),false,(285407/1000000)⟩, ⟨areaIndex (0,3,4),false,(328643/500000)⟩,
   ⟨areaIndex (0,1,3),false,(317911/500000)⟩, ⟨areaIndex (1,5,7),true,(313193/1000000)⟩, ⟨areaIndex (1,4,7),true,(316251/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(73627/250000)⟩, ⟨areaIndex (1,2,4),true,(63411/200000)⟩, ⟨areaIndex (0,3,5),true,(179993/500000)⟩,
   ⟨areaIndex (0,2,3),true,(17657/50000)⟩, ⟨areaIndex (5,7,9),true,(28083/200000)⟩, ⟨areaIndex (0,2,7),true,(8357/50000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 7,1,4, false⟩,[3, 138, 153, 46, 160, 103],⟨areaIndex (1,4,7),false,(617231/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,1,5, false⟩,[4, 139, 154, 47, 160, 103],⟨areaIndex (1,5,7),false,(686909/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,3,4, false⟩,[5, 140, 155, 48, 35, 40],⟨areaIndex (3,4,7),true,(39447/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[6, 141, 156, 49, 11, 40],⟨areaIndex (3,5,7),true,(77401/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,1,2, false⟩,[4, 56, 148, 152, 166, 11, 46],⟨areaIndex (1,2,8),true,(2781/20000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,4,7, true⟩,[111, 114, 19, 53, 36, 50, 116],⟨areaIndex (4,7,8),true,(29507/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,1,5, true⟩,[109, 53, 140, 12, 43, 24],⟨areaIndex (1,5,8),true,(108519/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[109, 3, 11, 145, 148, 135, 32],⟨areaIndex (2,7,9),true,(57803/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[110, 21, 1, 14, 149, 136, 33],⟨areaIndex (2,8,9),true,(41147/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[8, 3, 24, 143, 168, 159, 39],⟨areaIndex (0,5,8),true,(125941/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[8, 49, 25, 3, 48, 130, 7],⟨areaIndex (3,4,8),true,(96191/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,4,7, true⟩,[111, 120, 23, 4, 16, 56, 122],⟨areaIndex (4,7,8),true,(14939/125000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(14939/125000)⟩, ⟨areaIndex (3,4,8),true,(96191/500000)⟩, ⟨areaIndex (0,5,8),true,(125941/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(41147/250000)⟩, ⟨areaIndex (2,7,9),true,(57803/500000)⟩, ⟨areaIndex (1,5,8),true,(108519/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(29507/250000)⟩, ⟨areaIndex (1,2,8),true,(2781/20000)⟩, ⟨areaIndex (3,5,7),true,(77401/500000)⟩,
   ⟨areaIndex (3,4,7),true,(39447/250000)⟩, ⟨areaIndex (1,5,7),false,(686909/1000000)⟩, ⟨areaIndex (1,4,7),false,(617231/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[75, 8, 53, 142, 174, 47, 171],⟨areaIndex (0,1,7),true,(92781/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,1,2, false⟩,[110, 124, 129, 10, 34, 20, 154],⟨areaIndex (1,2,7),true,(25109/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[111, 125, 130, 11, 50, 141, 39],⟨areaIndex (2,5,7),true,(347631/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[112, 126, 131, 12, 41, 141, 6],⟨areaIndex (2,7,8),true,(6949/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[113, 127, 132, 13, 29, 129, 125],⟨areaIndex (5,7,8),true,(100219/1000000)⟩⟩, .regular ⟨.polynomial 33,[134, 5],⟨areaIndex (1,3,4),true,(359681/500000)⟩⟩,
   .regular ⟨.polynomial 34,[135, 1],⟨areaIndex (1,3,5),true,(700069/1000000)⟩⟩, .regular ⟨.polynomial 35,[136, 2],⟨areaIndex (2,3,5),true,(700069/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[7, 173, 158],⟨areaIndex (0,1,3),true,(185781/500000)⟩⟩, .regular ⟨.polynomial 38,[173, 169, 10],⟨areaIndex (0,3,4),true,(189191/500000)⟩⟩,
   .regular ⟨.polynomial 39,[174, 12, 35],⟨areaIndex (0,3,5),true,(91453/250000)⟩⟩, .regular ⟨.polynomial 41,[13, 167, 6],⟨areaIndex (0,5,7),true,(7979/25000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(7979/25000)⟩, ⟨areaIndex (0,3,5),true,(91453/250000)⟩, ⟨areaIndex (0,3,4),true,(189191/500000)⟩,
   ⟨areaIndex (0,1,3),true,(185781/500000)⟩, ⟨areaIndex (2,3,5),true,(700069/1000000)⟩, ⟨areaIndex (1,3,5),true,(700069/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(359681/500000)⟩, ⟨areaIndex (5,7,8),true,(100219/1000000)⟩, ⟨areaIndex (2,7,8),true,(6949/50000)⟩,
   ⟨areaIndex (2,5,7),true,(347631/1000000)⟩, ⟨areaIndex (1,2,7),true,(25109/200000)⟩, ⟨areaIndex (0,1,7),true,(92781/500000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 42,[19, 158, 150],⟨areaIndex (1,2,4),true,(6501/20000)⟩⟩, .regular ⟨.polynomial 43,[159, 40, 13],⟨areaIndex (1,4,7),true,(16051/50000)⟩⟩,
   .regular ⟨.polynomial 45,[156, 10, 143],⟨areaIndex (2,3,8),true,(16249/50000)⟩⟩, .regular ⟨.polynomial 46,[151, 18, 136],⟨areaIndex (2,5,9),true,(87647/250000)⟩⟩,
   .regular ⟨.polynomial 47,[25, 144, 139],⟨areaIndex (3,4,9),true,(85947/250000)⟩⟩, .regular ⟨.polynomial 48,[25, 145, 39],⟨areaIndex (3,5,9),true,(388217/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[9, 48, 189, 12, 132],⟨areaIndex (0,1,4),true,(108467/1000000)⟩⟩, .regular ⟨.polynomial 1,[6, 50, 172, 13, 132],⟨areaIndex (1,2,3),true,(126473/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[9, 170, 185, 13, 35],⟨areaIndex (3,5,7),true,(155903/1000000)⟩⟩, .regular ⟨.polynomial 4,[1, 4, 15, 161, 94],⟨areaIndex (1,3,9),true,(153093/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[3, 154, 184, 16, 36],⟨areaIndex (1,4,5),true,(11713/100000)⟩⟩, .regular ⟨.polynomial 52,[10, 187, 161, 14, 169, 44, 37],⟨areaIndex (1,2,8),true,(14853/100000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(14853/100000)⟩, ⟨areaIndex (1,4,5),true,(11713/100000)⟩, ⟨areaIndex (1,3,9),true,(153093/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(155903/1000000)⟩, ⟨areaIndex (1,2,3),true,(126473/1000000)⟩, ⟨areaIndex (0,1,4),true,(108467/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(388217/1000000)⟩, ⟨areaIndex (3,4,9),true,(85947/250000)⟩, ⟨areaIndex (2,5,9),true,(87647/250000)⟩,
   ⟨areaIndex (2,3,8),true,(16249/50000)⟩, ⟨areaIndex (1,4,7),true,(16051/50000)⟩, ⟨areaIndex (1,2,4),true,(6501/20000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 53,[1, 188, 149, 15, 170, 13, 38],⟨areaIndex (1,5,8),true,(15113/125000)⟩⟩, .regular ⟨.polynomial 54,[11, 189, 25, 16, 171, 190, 39],⟨areaIndex (1,7,8),true,(126139/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[5, 172, 21, 20, 155, 3, 37],⟨areaIndex (3,5,8),true,(7897/50000)⟩⟩, .regular ⟨.polynomial 10,[9, 3, 11, 45, 167, 2, 102],⟨areaIndex (1,8,9),true,(189809/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[19, 25, 17, 26, 199, 170, 142],⟨areaIndex (0,2,7),true,(37113/200000)⟩⟩, .regular ⟨.polynomial 16,[161, 33, 168, 157, 21, 152, 102],⟨areaIndex (5,7,9),true,(141199/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[1, 195, 172],⟨areaIndex (0,2,3),true,(74313/200000)⟩⟩, .regular ⟨.polynomial 21,[195, 33, 4],⟨areaIndex (0,3,5),true,(376881/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[8, 178, 170],⟨areaIndex (1,2,4),true,(33453/100000)⟩⟩, .regular ⟨.polynomial 58,[183, 7, 162],⟨areaIndex (1,3,8),true,(312139/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[180, 8, 34],⟨areaIndex (1,4,7),true,(338651/1000000)⟩⟩, .regular ⟨.polynomial 25,[10, 9, 30],⟨areaIndex (1,5,7),true,(173631/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(173631/500000)⟩, ⟨areaIndex (1,4,7),true,(338651/1000000)⟩, ⟨areaIndex (1,3,8),true,(312139/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(33453/100000)⟩, ⟨areaIndex (0,3,5),true,(376881/1000000)⟩, ⟨areaIndex (0,2,3),true,(74313/200000)⟩,
   ⟨areaIndex (5,7,9),true,(141199/1000000)⟩, ⟨areaIndex (0,2,7),true,(37113/200000)⟩, ⟨areaIndex (1,8,9),true,(189809/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(7897/50000)⟩, ⟨areaIndex (1,7,8),true,(126139/1000000)⟩, ⟨areaIndex (1,5,8),true,(15113/125000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 28,[26],⟨areaIndex (0,1,3),false,(310809/500000)⟩⟩, .regular ⟨.polynomial 28,[28],⟨areaIndex (0,3,4),false,(314219/500000)⟩⟩,
   .regular ⟨.polynomial 29,[19],⟨areaIndex (1,3,4),false,(891533/1000000)⟩⟩, .support 30 ⟨areaIndex (1,2,4), areaIndex (1,4,7), areaIndex (1,2,7), (1023/1000)⟩ [6, 50] ⟨areaIndex (1,2,7),true,(13269/100000)⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,1,4, false⟩,[3, 190, 205, 39, 21, 1],⟨areaIndex (1,4,7),false,(304271/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,1,5, false⟩,[4, 191, 206, 40, 212, 155],⟨areaIndex (1,5,7),false,(679979/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,3,4, false⟩,[5, 192, 207, 41, 32, 36],⟨areaIndex (3,4,7),true,(164233/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[6, 193, 208, 42, 11, 36],⟨areaIndex (3,5,7),true,(80561/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[158, 0, 8, 194, 197, 184, 28],⟨areaIndex (2,7,9),true,(117193/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[159, 18, 20, 11, 198, 185, 29],⟨areaIndex (2,8,9),true,(174201/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[5, 46, 20, 192, 217, 208, 34],⟨areaIndex (0,5,8),true,(63781/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[5, 42, 21, 22, 41, 179, 4],⟨areaIndex (3,4,8),true,(98991/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(98991/500000)⟩, ⟨areaIndex (0,5,8),true,(63781/500000)⟩, ⟨areaIndex (2,8,9),true,(174201/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(117193/1000000)⟩, ⟨areaIndex (3,5,7),true,(80561/500000)⟩, ⟨areaIndex (3,4,7),true,(164233/1000000)⟩,
   ⟨areaIndex (1,5,7),false,(679979/1000000)⟩, ⟨areaIndex (1,4,7),false,(304271/500000)⟩, ⟨areaIndex (1,2,7),true,(13269/100000)⟩,
   ⟨areaIndex (1,3,4),false,(891533/1000000)⟩, ⟨areaIndex (0,3,4),false,(314219/500000)⟩, ⟨areaIndex (0,1,3),false,(310809/500000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,5), 8,4,7, true⟩,[160, 169, 20, 23, 13, 105, 171],⟨areaIndex (4,7,8),true,(6123/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[124, 5, 46, 191, 223, 40, 220],⟨areaIndex (0,1,7),true,(99883/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[159, 173, 178, 7, 42, 189, 34],⟨areaIndex (2,5,7),true,(176183/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[160, 174, 179, 8, 36, 189, 5],⟨areaIndex (2,7,8),true,(71651/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[161, 175, 180, 9, 25, 177, 173],⟨areaIndex (5,7,8),true,(50851/500000)⟩⟩, .regular ⟨.polynomial 33,[182, 4],⟨areaIndex (1,3,4),true,(72231/100000)⟩⟩,
   .regular ⟨.polynomial 34,[183, 1],⟨areaIndex (1,3,5),true,(43847/62500)⟩⟩, .regular ⟨.polynomial 35,[184, 2],⟨areaIndex (2,3,5),true,(43847/62500)⟩⟩,
   .regular ⟨.polynomial 36,[6, 221, 206],⟨areaIndex (0,1,3),true,(192883/500000)⟩⟩, .regular ⟨.polynomial 38,[221, 217, 9],⟨areaIndex (0,3,4),true,(191991/500000)⟩⟩,
   .regular ⟨.polynomial 39,[222, 11, 31],⟨areaIndex (0,3,5),true,(189251/500000)⟩⟩, .regular ⟨.polynomial 41,[12, 215, 6],⟨areaIndex (0,5,7),true,(40283/125000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(40283/125000)⟩, ⟨areaIndex (0,3,5),true,(189251/500000)⟩, ⟨areaIndex (0,3,4),true,(191991/500000)⟩,
   ⟨areaIndex (0,1,3),true,(192883/500000)⟩, ⟨areaIndex (2,3,5),true,(43847/62500)⟩, ⟨areaIndex (1,3,5),true,(43847/62500)⟩,
   ⟨areaIndex (1,3,4),true,(72231/100000)⟩, ⟨areaIndex (5,7,8),true,(50851/500000)⟩, ⟨areaIndex (2,7,8),true,(71651/500000)⟩,
   ⟨areaIndex (2,5,7),true,(176183/500000)⟩, ⟨areaIndex (0,1,7),true,(99883/500000)⟩, ⟨areaIndex (4,7,8),true,(6123/50000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 43,[206, 34, 11],⟨areaIndex (1,4,7),true,(341599/1000000)⟩⟩, .regular ⟨.polynomial 45,[203, 9, 190],⟨areaIndex (2,3,8),true,(164651/500000)⟩⟩,
   .regular ⟨.polynomial 46,[198, 16, 183],⟨areaIndex (2,5,9),true,(360201/1000000)⟩⟩, .regular ⟨.polynomial 47,[20, 191, 186],⟨areaIndex (3,4,9),true,(350233/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[20, 192, 34],⟨areaIndex (3,5,9),true,(395321/1000000)⟩⟩, .regular ⟨.polynomial 60,[8, 42, 236, 11, 179],⟨areaIndex (0,1,4),true,(4539/40000)⟩⟩,
   .regular ⟨.polynomial 1,[33, 44, 219, 12, 179],⟨areaIndex (1,2,3),true,(132381/1000000)⟩⟩, .regular ⟨.polynomial 50,[8, 217, 232, 12, 30],⟨areaIndex (3,5,7),true,(80793/500000)⟩⟩,
   .regular ⟨.polynomial 4,[1, 4, 14, 208, 141],⟨areaIndex (1,3,9),true,(78737/500000)⟩⟩, .regular ⟨.polynomial 51,[3, 201, 231, 15, 31],⟨areaIndex (1,4,5),true,(30921/250000)⟩⟩,
   .regular ⟨.polynomial 52,[37, 234, 208, 13, 216, 39, 32],⟨areaIndex (1,2,8),true,(8079/50000)⟩⟩, .regular ⟨.polynomial 53,[1, 235, 196, 14, 217, 12, 33],⟨areaIndex (1,5,8),true,(32851/250000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(32851/250000)⟩, ⟨areaIndex (1,2,8),true,(8079/50000)⟩, ⟨areaIndex (1,4,5),true,(30921/250000)⟩,
   ⟨areaIndex (1,3,9),true,(78737/500000)⟩, ⟨areaIndex (3,5,7),true,(80793/500000)⟩, ⟨areaIndex (1,2,3),true,(132381/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(4539/40000)⟩, ⟨areaIndex (3,5,9),true,(395321/1000000)⟩, ⟨areaIndex (3,4,9),true,(350233/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(360201/1000000)⟩, ⟨areaIndex (2,3,8),true,(164651/500000)⟩, ⟨areaIndex (1,4,7),true,(341599/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 54,[11, 236, 23, 15, 218, 237, 34],⟨areaIndex (1,7,8),true,(69743/500000)⟩⟩, .regular ⟨.polynomial 56,[5, 219, 20, 19, 202, 3, 32],⟨areaIndex (3,5,8),true,(164311/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[9, 3, 11, 40, 214, 2, 149],⟨areaIndex (1,8,9),true,(10393/50000)⟩⟩, .regular ⟨.polynomial 57,[18, 24, 16, 35, 246, 217, 189],⟨areaIndex (0,2,7),true,(196737/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[208, 31, 215, 204, 20, 199, 149],⟨areaIndex (5,7,9),true,(28319/200000)⟩⟩, .regular ⟨.polynomial 19,[1, 242, 219],⟨areaIndex (0,2,3),true,(382737/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[242, 31, 4],⟨areaIndex (0,3,5),true,(384873/1000000)⟩⟩, .regular ⟨.polynomial 22,[8, 225, 217],⟨areaIndex (1,2,4),true,(17379/50000)⟩⟩,
   .regular ⟨.polynomial 58,[230, 7, 209],⟨areaIndex (1,3,8),true,(162743/500000)⟩⟩, .regular ⟨.polynomial 59,[227, 8, 32],⟨areaIndex (1,4,7),true,(177473/500000)⟩⟩,
   .regular ⟨.polynomial 25,[10, 9, 29],⟨areaIndex (1,5,7),true,(23287/62500)⟩⟩, .regular ⟨.polynomial 28,[25],⟨areaIndex (0,1,3),false,(308009/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,1,3),false,(308009/500000)⟩, ⟨areaIndex (1,5,7),true,(23287/62500)⟩, ⟨areaIndex (1,4,7),true,(177473/500000)⟩,
   ⟨areaIndex (1,3,8),true,(162743/500000)⟩, ⟨areaIndex (1,2,4),true,(17379/50000)⟩, ⟨areaIndex (0,3,5),true,(384873/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(382737/1000000)⟩, ⟨areaIndex (5,7,9),true,(28319/200000)⟩, ⟨areaIndex (0,2,7),true,(196737/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(10393/50000)⟩, ⟨areaIndex (3,5,8),true,(164311/1000000)⟩, ⟨areaIndex (1,7,8),true,(69743/500000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 28,[27],⟨areaIndex (0,3,4),false,(307117/500000)⟩⟩, .regular ⟨.polynomial 29,[19],⟨areaIndex (1,3,4),false,(35461/40000)⟩⟩,
   .support 30 ⟨areaIndex (1,2,4), areaIndex (1,4,7), areaIndex (1,2,7), (1023/1000)⟩ [6, 45] ⟨areaIndex (1,2,7),true,(70409/500000)⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,1,4, false⟩,[3, 237, 252, 37, 21, 1],⟨areaIndex (1,4,7),false,(300859/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,1,5, false⟩,[4, 238, 253, 38, 259, 202],⟨areaIndex (1,5,7),false,(677159/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,3,4, false⟩,[5, 239, 254, 39, 31, 35],⟨areaIndex (3,4,7),true,(20877/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[6, 240, 255, 40, 11, 35],⟨areaIndex (3,5,7),true,(164017/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[205, 0, 8, 241, 244, 231, 28],⟨areaIndex (2,7,9),true,(7381/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[206, 18, 20, 11, 245, 232, 29],⟨areaIndex (2,8,9),true,(180833/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[5, 44, 20, 239, 264, 255, 33],⟨areaIndex (0,5,8),true,(64217/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[5, 41, 21, 22, 40, 226, 4],⟨areaIndex (3,4,8),true,(100939/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,4,7, true⟩,[207, 216, 20, 23, 13, 152, 218],⟨areaIndex (4,7,8),true,(124571/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(124571/1000000)⟩, ⟨areaIndex (3,4,8),true,(100939/500000)⟩, ⟨areaIndex (0,5,8),true,(64217/500000)⟩,
   ⟨areaIndex (2,8,9),true,(180833/1000000)⟩, ⟨areaIndex (2,7,9),true,(7381/62500)⟩, ⟨areaIndex (3,5,7),true,(164017/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(20877/125000)⟩, ⟨areaIndex (1,5,7),false,(677159/1000000)⟩, ⟨areaIndex (1,4,7),false,(300859/500000)⟩,
   ⟨areaIndex (1,2,7),true,(70409/500000)⟩, ⟨areaIndex (1,3,4),false,(35461/40000)⟩, ⟨areaIndex (0,3,4),false,(307117/500000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[171, 5, 45, 238, 270, 39, 267],⟨areaIndex (0,1,7),true,(103369/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[206, 220, 225, 7, 41, 236, 34],⟨areaIndex (2,5,7),true,(71033/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[207, 221, 226, 8, 36, 236, 5],⟨areaIndex (2,7,8),true,(145803/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[208, 222, 227, 9, 25, 224, 220],⟨areaIndex (5,7,8),true,(25639/250000)⟩⟩,
   .regular ⟨.polynomial 33,[229, 4],⟨areaIndex (1,3,4),true,(724421/1000000)⟩⟩, .regular ⟨.polynomial 34,[230, 1],⟨areaIndex (1,3,5),true,(351203/500000)⟩⟩,
   .regular ⟨.polynomial 35,[231, 2],⟨areaIndex (2,3,5),true,(351203/500000)⟩⟩, .regular ⟨.polynomial 36,[6, 268, 253],⟨areaIndex (0,1,3),true,(196369/500000)⟩⟩,
   .regular ⟨.polynomial 38,[268, 264, 9],⟨areaIndex (0,3,4),true,(193939/500000)⟩⟩, .regular ⟨.polynomial 39,[269, 11, 31],⟨areaIndex (0,3,5),true,(77149/200000)⟩⟩,
   .regular ⟨.polynomial 41,[12, 262, 6],⟨areaIndex (0,5,7),true,(32399/100000)⟩⟩, .regular ⟨.polynomial 43,[253, 34, 11],⟨areaIndex (1,4,7),true,(357057/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(357057/1000000)⟩, ⟨areaIndex (0,5,7),true,(32399/100000)⟩, ⟨areaIndex (0,3,5),true,(77149/200000)⟩,
   ⟨areaIndex (0,3,4),true,(193939/500000)⟩, ⟨areaIndex (0,1,3),true,(196369/500000)⟩, ⟨areaIndex (2,3,5),true,(351203/500000)⟩,
   ⟨areaIndex (1,3,5),true,(351203/500000)⟩, ⟨areaIndex (1,3,4),true,(724421/1000000)⟩, ⟨areaIndex (5,7,8),true,(25639/250000)⟩,
   ⟨areaIndex (2,7,8),true,(145803/1000000)⟩, ⟨areaIndex (2,5,7),true,(71033/200000)⟩, ⟨areaIndex (0,1,7),true,(103369/500000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 45,[250, 9, 237],⟨areaIndex (2,3,8),true,(331803/1000000)⟩⟩, .regular ⟨.polynomial 46,[245, 16, 230],⟨areaIndex (2,5,9),true,(366833/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[20, 238, 233],⟨areaIndex (3,4,9),true,(44127/125000)⟩⟩, .regular ⟨.polynomial 48,[20, 239, 34],⟨areaIndex (3,5,9),true,(99653/250000)⟩⟩,
   .regular ⟨.polynomial 60,[8, 42, 283, 11, 226],⟨areaIndex (0,1,4),true,(117097/1000000)⟩⟩, .regular ⟨.polynomial 1,[33, 44, 266, 12, 226],⟨areaIndex (1,2,3),true,(136537/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[8, 264, 279, 12, 30],⟨areaIndex (3,5,7),true,(164277/1000000)⟩⟩, .regular ⟨.polynomial 4,[1, 4, 14, 255, 188],⟨areaIndex (1,3,9),true,(40073/250000)⟩⟩,
   .regular ⟨.polynomial 51,[3, 248, 278, 15, 31],⟨areaIndex (1,4,5),true,(31853/250000)⟩⟩, .regular ⟨.polynomial 52,[37, 281, 255, 13, 263, 39, 32],⟨areaIndex (1,2,8),true,(170039/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[1, 282, 243, 14, 264, 12, 33],⟨areaIndex (1,5,8),true,(137159/1000000)⟩⟩, .regular ⟨.polynomial 54,[11, 283, 23, 15, 265, 284, 34],⟨areaIndex (1,7,8),true,(9237/62500)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(9237/62500)⟩, ⟨areaIndex (1,5,8),true,(137159/1000000)⟩, ⟨areaIndex (1,2,8),true,(170039/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(31853/250000)⟩, ⟨areaIndex (1,3,9),true,(40073/250000)⟩, ⟨areaIndex (3,5,7),true,(164277/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(136537/1000000)⟩, ⟨areaIndex (0,1,4),true,(117097/1000000)⟩, ⟨areaIndex (3,5,9),true,(99653/250000)⟩,
   ⟨areaIndex (3,4,9),true,(44127/125000)⟩, ⟨areaIndex (2,5,9),true,(366833/1000000)⟩, ⟨areaIndex (2,3,8),true,(331803/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 56,[5, 266, 20, 19, 249, 3, 32],⟨areaIndex (3,5,8),true,(21069/125000)⟩⟩, .regular ⟨.polynomial 10,[9, 3, 11, 40, 261, 2, 196],⟨areaIndex (1,8,9),true,(110217/500000)⟩⟩,
   .regular ⟨.polynomial 57,[18, 24, 16, 35, 293, 264, 236],⟨areaIndex (0,2,7),true,(40893/200000)⟩⟩, .regular ⟨.polynomial 16,[255, 31, 262, 251, 20, 246, 196],⟨areaIndex (5,7,9),true,(70911/500000)⟩⟩,
   .regular ⟨.polynomial 19,[1, 289, 266],⟨areaIndex (0,2,3),true,(78093/200000)⟩⟩, .regular ⟨.polynomial 21,[289, 31, 4],⟨areaIndex (0,3,5),true,(194993/500000)⟩⟩,
   .regular ⟨.polynomial 22,[8, 272, 264],⟨areaIndex (1,2,4),true,(356039/1000000)⟩⟩, .regular ⟨.polynomial 58,[277, 7, 256],⟨areaIndex (1,3,8),true,(10431/31250)⟩⟩,
   .regular ⟨.polynomial 59,[274, 8, 32],⟨areaIndex (1,4,7),true,(365363/1000000)⟩⟩, .regular ⟨.polynomial 25,[10, 9, 29],⟨areaIndex (1,5,7),true,(387507/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[25],⟨areaIndex (0,1,3),false,(306061/500000)⟩⟩, .regular ⟨.polynomial 28,[27],⟨areaIndex (0,3,4),false,(303631/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,3,4),false,(303631/500000)⟩, ⟨areaIndex (0,1,3),false,(306061/500000)⟩, ⟨areaIndex (1,5,7),true,(387507/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(365363/1000000)⟩, ⟨areaIndex (1,3,8),true,(10431/31250)⟩, ⟨areaIndex (1,2,4),true,(356039/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(194993/500000)⟩, ⟨areaIndex (0,2,3),true,(78093/200000)⟩, ⟨areaIndex (5,7,9),true,(70911/500000)⟩,
   ⟨areaIndex (0,2,7),true,(40893/200000)⟩, ⟨areaIndex (1,8,9),true,(110217/500000)⟩, ⟨areaIndex (3,5,8),true,(21069/125000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 29,[19],⟨areaIndex (1,3,4),false,(882903/1000000)⟩⟩, .support 30 ⟨areaIndex (1,2,4), areaIndex (1,4,7), areaIndex (1,2,7), (1023/1000)⟩ [6, 45] ⟨areaIndex (1,2,7),true,(7331/50000)⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,1,4, false⟩,[3, 284, 299, 37, 21, 1],⟨areaIndex (1,4,7),false,(596833/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,1,5, false⟩,[4, 285, 300, 38, 306, 249],⟨areaIndex (1,5,7),false,(675167/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,3,4, false⟩,[5, 286, 301, 39, 31, 35],⟨areaIndex (3,4,7),true,(5281/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[6, 287, 302, 40, 11, 35],⟨areaIndex (3,5,7),true,(165967/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[252, 0, 8, 288, 291, 278, 28],⟨areaIndex (2,7,9),true,(118719/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[253, 18, 20, 11, 292, 279, 29],⟨areaIndex (2,8,9),true,(18531/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[5, 44, 20, 286, 311, 302, 33],⟨areaIndex (0,5,8),true,(128993/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[5, 41, 21, 22, 40, 273, 4],⟨areaIndex (3,4,8),true,(51087/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 8,4,7, true⟩,[254, 263, 20, 23, 13, 199, 265],⟨areaIndex (4,7,8),true,(125951/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[218, 5, 45, 285, 317, 39, 314],⟨areaIndex (0,1,7),true,(52593/250000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(52593/250000)⟩, ⟨areaIndex (4,7,8),true,(125951/1000000)⟩, ⟨areaIndex (3,4,8),true,(51087/250000)⟩,
   ⟨areaIndex (0,5,8),true,(128993/1000000)⟩, ⟨areaIndex (2,8,9),true,(18531/100000)⟩, ⟨areaIndex (2,7,9),true,(118719/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(165967/1000000)⟩, ⟨areaIndex (3,4,7),true,(5281/31250)⟩, ⟨areaIndex (1,5,7),false,(675167/1000000)⟩,
   ⟨areaIndex (1,4,7),false,(596833/1000000)⟩, ⟨areaIndex (1,2,7),true,(7331/50000)⟩, ⟨areaIndex (1,3,4),false,(882903/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[253, 267, 272, 7, 41, 283, 34],⟨areaIndex (2,5,7),true,(178563/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[254, 268, 273, 8, 36, 283, 5],⟨areaIndex (2,7,8),true,(73739/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[255, 269, 274, 9, 25, 271, 267],⟨areaIndex (5,7,8),true,(25781/250000)⟩⟩, .regular ⟨.polynomial 33,[276, 4],⟨areaIndex (1,3,4),true,(725801/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[277, 1],⟨areaIndex (1,3,5),true,(351487/500000)⟩⟩, .regular ⟨.polynomial 35,[278, 2],⟨areaIndex (2,3,5),true,(351487/500000)⟩⟩,
   .regular ⟨.polynomial 36,[6, 315, 300],⟨areaIndex (0,1,3),true,(99093/250000)⟩⟩, .regular ⟨.polynomial 39,[315, 10, 30],⟨areaIndex (0,3,5),true,(78109/200000)⟩⟩,
   .regular ⟨.polynomial 41,[11, 308, 5],⟨areaIndex (0,5,7),true,(325117/1000000)⟩⟩, .regular ⟨.polynomial 43,[299, 33, 10],⟨areaIndex (1,4,7),true,(366743/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[296, 8, 283],⟨areaIndex (2,3,8),true,(166739/500000)⟩⟩, .regular ⟨.polynomial 46,[291, 15, 276],⟨areaIndex (2,5,9),true,(37131/100000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(37131/100000)⟩, ⟨areaIndex (2,3,8),true,(166739/500000)⟩, ⟨areaIndex (1,4,7),true,(366743/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(325117/1000000)⟩, ⟨areaIndex (0,3,5),true,(78109/200000)⟩, ⟨areaIndex (0,1,3),true,(99093/250000)⟩,
   ⟨areaIndex (2,3,5),true,(351487/500000)⟩, ⟨areaIndex (1,3,5),true,(351487/500000)⟩, ⟨areaIndex (1,3,4),true,(725801/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(25781/250000)⟩, ⟨areaIndex (2,7,8),true,(73739/500000)⟩, ⟨areaIndex (2,5,7),true,(178563/500000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 47,[19, 284, 279],⟨areaIndex (3,4,9),true,(22187/62500)⟩⟩, .regular ⟨.polynomial 48,[19, 285, 33],⟨areaIndex (3,5,9),true,(400789/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[7, 41, 329, 10, 272],⟨areaIndex (0,1,4),true,(119173/1000000)⟩⟩, .regular ⟨.polynomial 1,[32, 43, 312, 11, 272],⟨areaIndex (1,2,3),true,(34823/250000)⟩⟩,
   .regular ⟨.polynomial 50,[8, 310, 325, 11, 29],⟨areaIndex (3,5,7),true,(83069/500000)⟩⟩, .regular ⟨.polynomial 4,[1, 4, 13, 301, 234],⟨areaIndex (1,3,9),true,(162201/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[3, 294, 324, 14, 30],⟨areaIndex (1,4,5),true,(32351/250000)⟩⟩, .regular ⟨.polynomial 52,[36, 327, 301, 12, 309, 38, 31],⟨areaIndex (1,2,8),true,(175027/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[1, 328, 289, 13, 310, 12, 32],⟨areaIndex (1,5,8),true,(140331/1000000)⟩⟩, .regular ⟨.polynomial 54,[11, 329, 22, 14, 311, 330, 33],⟨areaIndex (1,7,8),true,(76309/500000)⟩⟩,
   .regular ⟨.polynomial 56,[5, 312, 19, 18, 295, 3, 31],⟨areaIndex (3,5,8),true,(171459/1000000)⟩⟩, .regular ⟨.polynomial 10,[9, 3, 11, 39, 307, 2, 242],⟨areaIndex (1,8,9),true,(228379/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(228379/1000000)⟩, ⟨areaIndex (3,5,8),true,(171459/1000000)⟩, ⟨areaIndex (1,7,8),true,(76309/500000)⟩,
   ⟨areaIndex (1,5,8),true,(140331/1000000)⟩, ⟨areaIndex (1,2,8),true,(175027/1000000)⟩, ⟨areaIndex (1,4,5),true,(32351/250000)⟩,
   ⟨areaIndex (1,3,9),true,(162201/1000000)⟩, ⟨areaIndex (3,5,7),true,(83069/500000)⟩, ⟨areaIndex (1,2,3),true,(34823/250000)⟩,
   ⟨areaIndex (0,1,4),true,(119173/1000000)⟩, ⟨areaIndex (3,5,9),true,(400789/1000000)⟩, ⟨areaIndex (3,4,9),true,(22187/62500)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 57,[17, 23, 16, 34, 339, 310, 282],⟨areaIndex (0,2,7),true,(8381/40000)⟩⟩, .regular ⟨.polynomial 61,[18, 294, 17, 315, 340, 27, 283],⟨areaIndex (0,4,8),true,(46551/500000)⟩⟩,
   .regular ⟨.polynomial 16,[302, 31, 309, 298, 20, 293, 243],⟨areaIndex (5,7,9),true,(5679/40000)⟩⟩, .regular ⟨.polynomial 19,[2, 336, 313],⟨areaIndex (0,2,3),true,(15821/40000)⟩⟩,
   .regular ⟨.polynomial 20,[336, 2, 30],⟨areaIndex (0,3,4),true,(7809/20000)⟩⟩, .regular ⟨.polynomial 21,[337, 32, 6],⟨areaIndex (0,3,5),true,(98363/250000)⟩⟩,
   .regular ⟨.polynomial 22,[10, 320, 312],⟨areaIndex (1,2,4),true,(361027/1000000)⟩⟩, .regular ⟨.polynomial 58,[325, 9, 304],⟨areaIndex (1,3,8),true,(169309/500000)⟩⟩,
   .regular ⟨.polynomial 59,[322, 10, 33],⟨areaIndex (1,4,7),true,(371569/1000000)⟩⟩, .regular ⟨.polynomial 25,[12, 11, 30],⟨areaIndex (1,5,7),true,(396073/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[5],⟨areaIndex (0,1,3),false,(12191/20000)⟩⟩, .regular ⟨.polynomial 28,[28],⟨areaIndex (0,3,4),false,(150907/250000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,3,4),false,(150907/250000)⟩, ⟨areaIndex (0,1,3),false,(12191/20000)⟩, ⟨areaIndex (1,5,7),true,(396073/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(371569/1000000)⟩, ⟨areaIndex (1,3,8),true,(169309/500000)⟩, ⟨areaIndex (1,2,4),true,(361027/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(98363/250000)⟩, ⟨areaIndex (0,3,4),true,(7809/20000)⟩, ⟨areaIndex (0,2,3),true,(15821/40000)⟩,
   ⟨areaIndex (5,7,9),true,(5679/40000)⟩, ⟨areaIndex (0,4,8),true,(46551/500000)⟩, ⟨areaIndex (0,2,7),true,(8381/40000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 29,[21],⟨areaIndex (1,3,4),false,(880827/1000000)⟩⟩, .support 30 ⟨areaIndex (1,2,4), areaIndex (1,4,7), areaIndex (1,2,7), (1023/1000)⟩ [6, 46] ⟨areaIndex (1,2,7),true,(75199/500000)⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,1,4, false⟩,[3, 332, 347, 38, 23, 1],⟨areaIndex (1,4,7),false,(593867/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,1,5, false⟩,[4, 333, 348, 39, 354, 297],⟨areaIndex (1,5,7),false,(336919/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,3,4, false⟩,[5, 334, 349, 40, 11, 36],⟨areaIndex (3,4,7),true,(42577/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[6, 335, 350, 41, 11, 36],⟨areaIndex (3,5,7),true,(167283/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[300, 0, 8, 336, 339, 326, 30],⟨areaIndex (2,7,9),true,(119139/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[301, 20, 22, 11, 340, 327, 31],⟨areaIndex (2,8,9),true,(11761/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[5, 45, 22, 334, 359, 350, 35],⟨areaIndex (0,5,8),true,(129349/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[5, 42, 23, 24, 41, 321, 4],⟨areaIndex (3,4,8),true,(205943/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 8,4,7, true⟩,[302, 311, 22, 25, 13, 247, 313],⟨areaIndex (4,7,8),true,(63393/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[266, 5, 46, 333, 365, 40, 362],⟨areaIndex (0,1,7),true,(4249/20000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(4249/20000)⟩, ⟨areaIndex (4,7,8),true,(63393/500000)⟩, ⟨areaIndex (3,4,8),true,(205943/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(129349/1000000)⟩, ⟨areaIndex (2,8,9),true,(11761/62500)⟩, ⟨areaIndex (2,7,9),true,(119139/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(167283/1000000)⟩, ⟨areaIndex (3,4,7),true,(42577/250000)⟩, ⟨areaIndex (1,5,7),false,(336919/500000)⟩,
   ⟨areaIndex (1,4,7),false,(593867/1000000)⟩, ⟨areaIndex (1,2,7),true,(75199/500000)⟩, ⟨areaIndex (1,3,4),false,(880827/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[301, 315, 320, 7, 42, 331, 36],⟨areaIndex (2,5,7),true,(358467/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[302, 316, 321, 8, 38, 331, 5],⟨areaIndex (2,7,8),true,(148581/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[303, 317, 322, 9, 27, 319, 315],⟨areaIndex (5,7,8),true,(103513/1000000)⟩⟩, .regular ⟨.polynomial 33,[324, 4],⟨areaIndex (1,3,4),true,(181659/250000)⟩⟩,
   .regular ⟨.polynomial 34,[325, 1],⟨areaIndex (1,3,5),true,(703363/1000000)⟩⟩, .regular ⟨.polynomial 35,[326, 2],⟨areaIndex (2,3,5),true,(703363/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[6, 363, 348],⟨areaIndex (0,1,3),true,(7969/20000)⟩⟩, .regular ⟨.polynomial 39,[363, 10, 32],⟨areaIndex (0,3,5),true,(24613/62500)⟩⟩,
   .regular ⟨.polynomial 41,[11, 356, 5],⟨areaIndex (0,5,7),true,(162931/500000)⟩⟩, .regular ⟨.polynomial 43,[347, 35, 10],⟨areaIndex (1,4,7),true,(93101/250000)⟩⟩,
   .regular ⟨.polynomial 45,[344, 8, 331],⟨areaIndex (2,3,8),true,(334581/1000000)⟩⟩, .regular ⟨.polynomial 46,[339, 15, 324],⟨areaIndex (2,5,9),true,(11693/31250)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(11693/31250)⟩, ⟨areaIndex (2,3,8),true,(334581/1000000)⟩, ⟨areaIndex (1,4,7),true,(93101/250000)⟩,
   ⟨areaIndex (0,5,7),true,(162931/500000)⟩, ⟨areaIndex (0,3,5),true,(24613/62500)⟩, ⟨areaIndex (0,1,3),true,(7969/20000)⟩,
   ⟨areaIndex (2,3,5),true,(703363/1000000)⟩, ⟨areaIndex (1,3,5),true,(703363/1000000)⟩, ⟨areaIndex (1,3,4),true,(181659/250000)⟩,
   ⟨areaIndex (5,7,8),true,(103513/1000000)⟩, ⟨areaIndex (2,7,8),true,(148581/1000000)⟩, ⟨areaIndex (2,5,7),true,(358467/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 47,[19, 332, 327],⟨areaIndex (3,4,9),true,(89077/250000)⟩⟩, .regular ⟨.polynomial 48,[19, 333, 34],⟨areaIndex (3,5,9),true,(201129/500000)⟩⟩,
   .regular ⟨.polynomial 60,[7, 43, 377, 10, 320],⟨areaIndex (0,1,4),true,(376/3125)⟩⟩, .regular ⟨.polynomial 1,[32, 45, 360, 11, 320],⟨areaIndex (1,2,3),true,(141043/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[8, 358, 373, 11, 29],⟨areaIndex (3,5,7),true,(167397/1000000)⟩⟩, .regular ⟨.polynomial 4,[1, 4, 13, 349, 282],⟨areaIndex (1,3,9),true,(40857/250000)⟩⟩,
   .regular ⟨.polynomial 51,[3, 342, 372, 14, 30],⟨areaIndex (1,4,5),true,(130489/1000000)⟩⟩, .regular ⟨.polynomial 52,[36, 375, 349, 12, 357, 39, 31],⟨areaIndex (1,2,8),true,(177949/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[1, 376, 337, 13, 358, 12, 32],⟨areaIndex (1,5,8),true,(71083/500000)⟩⟩, .regular ⟨.polynomial 54,[11, 377, 22, 14, 359, 378, 33],⟨areaIndex (1,7,8),true,(77697/500000)⟩⟩,
   .regular ⟨.polynomial 56,[5, 360, 19, 18, 343, 3, 31],⟨areaIndex (3,5,8),true,(21663/125000)⟩⟩, .regular ⟨.polynomial 10,[9, 3, 11, 39, 355, 2, 290],⟨areaIndex (1,8,9),true,(29149/125000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(29149/125000)⟩, ⟨areaIndex (3,5,8),true,(21663/125000)⟩, ⟨areaIndex (1,7,8),true,(77697/500000)⟩,
   ⟨areaIndex (1,5,8),true,(71083/500000)⟩, ⟨areaIndex (1,2,8),true,(177949/1000000)⟩, ⟨areaIndex (1,4,5),true,(130489/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(40857/250000)⟩, ⟨areaIndex (3,5,7),true,(167397/1000000)⟩, ⟨areaIndex (1,2,3),true,(141043/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(376/3125)⟩, ⟨areaIndex (3,5,9),true,(201129/500000)⟩, ⟨areaIndex (3,4,9),true,(89077/250000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 57,[17, 23, 16, 34, 387, 358, 330],⟨areaIndex (0,2,7),true,(212799/1000000)⟩⟩, .regular ⟨.polynomial 61,[18, 342, 17, 363, 388, 27, 331],⟨areaIndex (0,4,8),true,(46877/500000)⟩⟩,
   .regular ⟨.polynomial 16,[350, 31, 357, 346, 20, 341, 291],⟨areaIndex (5,7,9),true,(444/3125)⟩⟩, .regular ⟨.polynomial 19,[2, 384, 361],⟨areaIndex (0,2,3),true,(398799/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[384, 2, 30],⟨areaIndex (0,3,4),true,(392697/1000000)⟩⟩, .regular ⟨.polynomial 21,[385, 32, 6],⟨areaIndex (0,3,5),true,(395653/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[10, 368, 360],⟨areaIndex (1,2,4),true,(363949/1000000)⟩⟩, .regular ⟨.polynomial 58,[373, 9, 352],⟨areaIndex (1,3,8),true,(170697/500000)⟩⟩,
   .regular ⟨.polynomial 59,[370, 10, 33],⟨areaIndex (1,4,7),true,(18759/50000)⟩⟩, .regular ⟨.polynomial 25,[12, 11, 30],⟨areaIndex (1,5,7),true,(401073/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[5],⟨areaIndex (0,1,3),false,(607303/1000000)⟩⟩, .regular ⟨.polynomial 28,[28],⟨areaIndex (0,3,4),false,(12031/20000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,3,4),false,(12031/20000)⟩, ⟨areaIndex (0,1,3),false,(607303/1000000)⟩, ⟨areaIndex (1,5,7),true,(401073/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(18759/50000)⟩, ⟨areaIndex (1,3,8),true,(170697/500000)⟩, ⟨areaIndex (1,2,4),true,(363949/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(395653/1000000)⟩, ⟨areaIndex (0,3,4),true,(392697/1000000)⟩, ⟨areaIndex (0,2,3),true,(398799/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(444/3125)⟩, ⟨areaIndex (0,4,8),true,(46877/500000)⟩, ⟨areaIndex (0,2,7),true,(212799/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 29,[21],⟨areaIndex (1,3,4),false,(2749/3125)⟩⟩, .support 30 ⟨areaIndex (1,2,4), areaIndex (1,4,7), areaIndex (1,2,7), (1023/1000)⟩ [6, 46] ⟨areaIndex (1,2,7),true,(152671/1000000)⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,1,4, false⟩,[3, 380, 395, 38, 23, 1],⟨areaIndex (1,4,7),false,(295917/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,1,5, false⟩,[4, 381, 396, 39, 402, 345],⟨areaIndex (1,5,7),false,(168167/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,3,4, false⟩,[5, 382, 397, 40, 11, 36],⟨areaIndex (3,4,7),true,(17141/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[6, 383, 398, 41, 11, 36],⟨areaIndex (3,5,7),true,(168299/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[348, 0, 8, 384, 387, 374, 30],⟨areaIndex (2,7,9),true,(7463/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[349, 20, 22, 11, 388, 375, 31],⟨areaIndex (2,8,9),true,(23743/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[5, 45, 22, 382, 407, 398, 35],⟨areaIndex (0,5,8),true,(129591/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[5, 42, 23, 24, 41, 369, 4],⟨areaIndex (3,4,8),true,(103539/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 8,4,7, true⟩,[350, 359, 22, 25, 13, 295, 361],⟨areaIndex (4,7,8),true,(127277/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[314, 5, 46, 381, 413, 40, 410],⟨areaIndex (0,1,7),true,(5343/25000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(5343/25000)⟩, ⟨areaIndex (4,7,8),true,(127277/1000000)⟩, ⟨areaIndex (3,4,8),true,(103539/500000)⟩,
   ⟨areaIndex (0,5,8),true,(129591/1000000)⟩, ⟨areaIndex (2,8,9),true,(23743/125000)⟩, ⟨areaIndex (2,7,9),true,(7463/62500)⟩,
   ⟨areaIndex (3,5,7),true,(168299/1000000)⟩, ⟨areaIndex (3,4,7),true,(17141/100000)⟩, ⟨areaIndex (1,5,7),false,(168167/250000)⟩,
   ⟨areaIndex (1,4,7),false,(295917/500000)⟩, ⟨areaIndex (1,2,7),true,(152671/1000000)⟩, ⟨areaIndex (1,3,4),false,(2749/3125)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[349, 363, 368, 7, 42, 379, 36],⟨areaIndex (2,5,7),true,(179687/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[350, 364, 369, 8, 38, 379, 5],⟨areaIndex (2,7,8),true,(149317/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[351, 365, 370, 9, 27, 367, 363],⟨areaIndex (5,7,8),true,(103761/1000000)⟩⟩, .regular ⟨.polynomial 33,[372, 4],⟨areaIndex (1,3,4),true,(727127/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[373, 1],⟨areaIndex (1,3,5),true,(703611/1000000)⟩⟩, .regular ⟨.polynomial 35,[374, 2],⟨areaIndex (2,3,5),true,(703611/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[6, 411, 396],⟨areaIndex (0,1,3),true,(9993/25000)⟩⟩, .regular ⟨.polynomial 39,[411, 10, 32],⟨areaIndex (0,3,5),true,(79179/200000)⟩⟩,
   .regular ⟨.polynomial 41,[11, 404, 5],⟨areaIndex (0,5,7),true,(20397/62500)⟩⟩, .regular ⟨.polynomial 43,[395, 35, 10],⟨areaIndex (1,4,7),true,(375671/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[392, 8, 379],⟨areaIndex (2,3,8),true,(335317/1000000)⟩⟩, .regular ⟨.polynomial 46,[387, 15, 372],⟨areaIndex (2,5,9),true,(46993/125000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(46993/125000)⟩, ⟨areaIndex (2,3,8),true,(335317/1000000)⟩, ⟨areaIndex (1,4,7),true,(375671/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(20397/62500)⟩, ⟨areaIndex (0,3,5),true,(79179/200000)⟩, ⟨areaIndex (0,1,3),true,(9993/25000)⟩,
   ⟨areaIndex (2,3,5),true,(703611/1000000)⟩, ⟨areaIndex (1,3,5),true,(703611/1000000)⟩, ⟨areaIndex (1,3,4),true,(727127/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(103761/1000000)⟩, ⟨areaIndex (2,7,8),true,(149317/1000000)⟩, ⟨areaIndex (2,5,7),true,(179687/500000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 47,[19, 380, 375],⟨areaIndex (3,4,9),true,(35741/100000)⟩⟩, .regular ⟨.polynomial 48,[19, 381, 34],⟨areaIndex (3,5,9),true,(403379/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[7, 43, 425, 10, 368],⟨areaIndex (0,1,4),true,(12097/100000)⟩⟩, .regular ⟨.polynomial 1,[32, 45, 408, 11, 368],⟨areaIndex (1,2,3),true,(35531/250000)⟩⟩,
   .regular ⟨.polynomial 50,[8, 406, 421, 11, 29],⟨areaIndex (3,5,7),true,(84187/500000)⟩⟩, .regular ⟨.polynomial 4,[1, 4, 13, 397, 330],⟨areaIndex (1,3,9),true,(164243/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[3, 390, 420, 14, 30],⟨areaIndex (1,4,5),true,(32779/250000)⟩⟩, .regular ⟨.polynomial 52,[36, 423, 397, 12, 405, 39, 31],⟨areaIndex (1,2,8),true,(89859/500000)⟩⟩,
   .regular ⟨.polynomial 53,[1, 424, 385, 13, 406, 12, 32],⟨areaIndex (1,5,8),true,(143273/1000000)⟩⟩, .regular ⟨.polynomial 54,[11, 425, 22, 14, 407, 426, 33],⟨areaIndex (1,7,8),true,(15703/100000)⟩⟩,
   .regular ⟨.polynomial 56,[5, 408, 19, 18, 391, 3, 31],⟨areaIndex (3,5,8),true,(87271/500000)⟩⟩, .regular ⟨.polynomial 10,[9, 3, 11, 39, 403, 2, 338],⟨areaIndex (1,8,9),true,(236123/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(236123/1000000)⟩, ⟨areaIndex (3,5,8),true,(87271/500000)⟩, ⟨areaIndex (1,7,8),true,(15703/100000)⟩,
   ⟨areaIndex (1,5,8),true,(143273/1000000)⟩, ⟨areaIndex (1,2,8),true,(89859/500000)⟩, ⟨areaIndex (1,4,5),true,(32779/250000)⟩,
   ⟨areaIndex (1,3,9),true,(164243/1000000)⟩, ⟨areaIndex (3,5,7),true,(84187/500000)⟩, ⟨areaIndex (1,2,3),true,(35531/250000)⟩,
   ⟨areaIndex (0,1,4),true,(12097/100000)⟩, ⟨areaIndex (3,5,9),true,(403379/1000000)⟩, ⟨areaIndex (3,4,9),true,(35741/100000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 57,[17, 23, 16, 34, 435, 406, 378],⟨areaIndex (0,2,7),true,(214851/1000000)⟩⟩, .regular ⟨.polynomial 61,[18, 390, 17, 411, 436, 27, 379],⟨areaIndex (0,4,8),true,(2943/31250)⟩⟩,
   .regular ⟨.polynomial 16,[398, 31, 405, 394, 20, 389, 339],⟨areaIndex (5,7,9),true,(71073/500000)⟩⟩, .regular ⟨.polynomial 19,[2, 432, 409],⟨areaIndex (0,2,3),true,(400851/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[432, 2, 30],⟨areaIndex (0,3,4),true,(197127/500000)⟩⟩, .regular ⟨.polynomial 21,[433, 32, 6],⟨areaIndex (0,3,5),true,(397133/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[10, 416, 408],⟨areaIndex (1,2,4),true,(182859/500000)⟩⟩, .regular ⟨.polynomial 58,[421, 9, 400],⟨areaIndex (1,3,8),true,(34303/100000)⟩⟩,
   .regular ⟨.polynomial 59,[418, 10, 33],⟨areaIndex (1,4,7),true,(377307/1000000)⟩⟩, .regular ⟨.polynomial 25,[12, 11, 30],⟨areaIndex (1,5,7),true,(12627/31250)⟩⟩,
   .regular ⟨.polynomial 28,[5],⟨areaIndex (0,1,3),false,(302873/500000)⟩⟩, .regular ⟨.polynomial 28,[28],⟨areaIndex (0,3,4),false,(15007/25000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (0,3,4),false,(15007/25000)⟩, ⟨areaIndex (0,1,3),false,(302873/500000)⟩, ⟨areaIndex (1,5,7),true,(12627/31250)⟩,
   ⟨areaIndex (1,4,7),true,(377307/1000000)⟩, ⟨areaIndex (1,3,8),true,(34303/100000)⟩, ⟨areaIndex (1,2,4),true,(182859/500000)⟩,
   ⟨areaIndex (0,3,5),true,(397133/1000000)⟩, ⟨areaIndex (0,3,4),true,(197127/500000)⟩, ⟨areaIndex (0,2,3),true,(400851/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(71073/500000)⟩, ⟨areaIndex (0,4,8),true,(2943/31250)⟩, ⟨areaIndex (0,2,7),true,(214851/1000000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 29,[21],⟨areaIndex (1,3,4),false,(87903/100000)⟩⟩, .support 30 ⟨areaIndex (1,2,4), areaIndex (1,4,7), areaIndex (1,2,7), (1023/1000)⟩ [6, 46] ⟨areaIndex (1,2,7),true,(154139/1000000)⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,1,4, false⟩,[3, 428, 443, 38, 23, 1],⟨areaIndex (1,4,7),false,(36909/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,1,5, false⟩,[4, 429, 444, 39, 450, 393],⟨areaIndex (1,5,7),false,(671851/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,3,4, false⟩,[5, 430, 445, 40, 11, 36],⟨areaIndex (3,4,7),true,(34433/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[6, 431, 446, 41, 11, 36],⟨areaIndex (3,5,7),true,(42249/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[396, 0, 8, 432, 435, 422, 30],⟨areaIndex (2,7,9),true,(4783/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[397, 20, 22, 11, 436, 423, 31],⟨areaIndex (2,8,9),true,(191021/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[5, 45, 22, 430, 455, 446, 35],⟨areaIndex (0,5,8),true,(32437/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[5, 42, 23, 24, 41, 417, 4],⟨areaIndex (3,4,8),true,(25977/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 8,4,7, true⟩,[398, 407, 22, 25, 13, 343, 409],⟨areaIndex (4,7,8),true,(127569/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[362, 5, 46, 429, 461, 40, 458],⟨areaIndex (0,1,7),true,(214529/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(214529/1000000)⟩, ⟨areaIndex (4,7,8),true,(127569/1000000)⟩, ⟨areaIndex (3,4,8),true,(25977/125000)⟩,
   ⟨areaIndex (0,5,8),true,(32437/250000)⟩, ⟨areaIndex (2,8,9),true,(191021/1000000)⟩, ⟨areaIndex (2,7,9),true,(4783/40000)⟩,
   ⟨areaIndex (3,5,7),true,(42249/250000)⟩, ⟨areaIndex (3,4,7),true,(34433/200000)⟩, ⟨areaIndex (1,5,7),false,(671851/1000000)⟩,
   ⟨areaIndex (1,4,7),false,(36909/62500)⟩, ⟨areaIndex (1,2,7),true,(154139/1000000)⟩, ⟨areaIndex (1,3,4),false,(87903/100000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[397, 411, 416, 7, 42, 427, 36],⟨areaIndex (2,5,7),true,(359949/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[398, 412, 417, 8, 38, 427, 5],⟨areaIndex (2,7,8),true,(37447/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[399, 413, 418, 9, 27, 415, 411],⟨areaIndex (5,7,8),true,(103927/1000000)⟩⟩, .regular ⟨.polynomial 33,[420, 4],⟨areaIndex (1,3,4),true,(727419/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[421, 1],⟨areaIndex (1,3,5),true,(703777/1000000)⟩⟩, .regular ⟨.polynomial 36,[5, 458, 443],⟨areaIndex (0,1,3),true,(400529/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[458, 9, 31],⟨areaIndex (0,3,5),true,(39729/100000)⟩⟩, .regular ⟨.polynomial 41,[10, 451, 4],⟨areaIndex (0,5,7),true,(13067/40000)⟩⟩,
   .regular ⟨.polynomial 43,[442, 34, 9],⟨areaIndex (1,4,7),true,(377599/1000000)⟩⟩, .regular ⟨.polynomial 45,[439, 7, 426],⟨areaIndex (2,3,8),true,(83947/250000)⟩⟩,
   .regular ⟨.polynomial 46,[434, 14, 419],⟨areaIndex (2,5,9),true,(377021/1000000)⟩⟩, .regular ⟨.polynomial 47,[18, 427, 422],⟨areaIndex (3,4,9),true,(71633/200000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (3,4,9),true,(71633/200000)⟩, ⟨areaIndex (2,5,9),true,(377021/1000000)⟩, ⟨areaIndex (2,3,8),true,(83947/250000)⟩,
   ⟨areaIndex (1,4,7),true,(377599/1000000)⟩, ⟨areaIndex (0,5,7),true,(13067/40000)⟩, ⟨areaIndex (0,3,5),true,(39729/100000)⟩,
   ⟨areaIndex (0,1,3),true,(400529/1000000)⟩, ⟨areaIndex (1,3,5),true,(703777/1000000)⟩, ⟨areaIndex (1,3,4),true,(727419/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(103927/1000000)⟩, ⟨areaIndex (2,7,8),true,(37447/250000)⟩, ⟨areaIndex (2,5,7),true,(359949/1000000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 48,[18, 428, 33],⟨areaIndex (3,5,9),true,(202071/500000)⟩⟩, .regular ⟨.polynomial 60,[7, 42, 472, 9, 415],⟨areaIndex (0,1,4),true,(60679/500000)⟩⟩,
   .regular ⟨.polynomial 1,[31, 44, 455, 10, 415],⟨areaIndex (1,2,3),true,(14281/100000)⟩⟩, .regular ⟨.polynomial 50,[8, 453, 468, 10, 28],⟨areaIndex (3,5,7),true,(84523/500000)⟩⟩,
   .regular ⟨.polynomial 4,[1, 4, 12, 444, 377],⟨areaIndex (1,3,9),true,(16477/100000)⟩⟩, .regular ⟨.polynomial 51,[3, 437, 467, 13, 29],⟨areaIndex (1,4,5),true,(131499/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[35, 470, 444, 12, 452, 38, 30],⟨areaIndex (1,2,8),true,(36163/200000)⟩⟩, .regular ⟨.polynomial 53,[1, 471, 432, 13, 453, 12, 31],⟨areaIndex (1,5,8),true,(143977/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[11, 472, 21, 14, 454, 473, 32],⟨areaIndex (1,7,8),true,(158027/1000000)⟩⟩, .regular ⟨.polynomial 56,[5, 455, 18, 17, 438, 3, 30],⟨areaIndex (3,5,8),true,(35069/200000)⟩⟩,
   .regular ⟨.polynomial 10,[9, 3, 11, 38, 450, 2, 385],⟨areaIndex (1,8,9),true,(1487/6250)⟩⟩, .regular ⟨.polynomial 57,[17, 22, 16, 33, 482, 453, 425],⟨areaIndex (0,2,7),true,(216181/1000000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(216181/1000000)⟩, ⟨areaIndex (1,8,9),true,(1487/6250)⟩, ⟨areaIndex (3,5,8),true,(35069/200000)⟩,
   ⟨areaIndex (1,7,8),true,(158027/1000000)⟩, ⟨areaIndex (1,5,8),true,(143977/1000000)⟩, ⟨areaIndex (1,2,8),true,(36163/200000)⟩,
   ⟨areaIndex (1,4,5),true,(131499/1000000)⟩, ⟨areaIndex (1,3,9),true,(16477/100000)⟩, ⟨areaIndex (3,5,7),true,(84523/500000)⟩,
   ⟨areaIndex (1,2,3),true,(14281/100000)⟩, ⟨areaIndex (0,1,4),true,(60679/500000)⟩, ⟨areaIndex (3,5,9),true,(202071/500000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 62,[18, 448, 17, 5, 483, 14, 426],⟨areaIndex (0,2,8),true,(70853/500000)⟩⟩, .regular ⟨.polynomial 61,[19, 438, 18, 459, 484, 27, 427],⟨areaIndex (0,4,8),true,(23613/250000)⟩⟩,
   .regular ⟨.polynomial 15,[11, 437, 22, 31, 43, 442, 387],⟨areaIndex (1,7,9),true,(186233/1000000)⟩⟩, .regular ⟨.polynomial 19,[3, 480, 457],⟨areaIndex (0,2,3),true,(402181/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[3, 2, 454],⟨areaIndex (0,2,4),true,(164579/500000)⟩⟩, .regular ⟨.polynomial 20,[481, 3, 31],⟨areaIndex (0,3,4),true,(98817/250000)⟩⟩,
   .regular ⟨.polynomial 21,[482, 33, 8],⟨areaIndex (0,3,5),true,(398093/1000000)⟩⟩, .regular ⟨.polynomial 22,[12, 465, 457],⟨areaIndex (1,2,4),true,(73363/200000)⟩⟩,
   .regular ⟨.polynomial 59,[466, 11, 33],⟨areaIndex (1,4,7),true,(94649/250000)⟩⟩, .regular ⟨.polynomial 25,[13, 12, 30],⟨areaIndex (1,5,7),true,(405931/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[4],⟨areaIndex (0,1,3),false,(151183/250000)⟩⟩, .regular ⟨.polynomial 28,[29],⟨areaIndex (0,3,4),false,(599471/1000000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (0,3,4),false,(599471/1000000)⟩, ⟨areaIndex (0,1,3),false,(151183/250000)⟩, ⟨areaIndex (1,5,7),true,(405931/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(94649/250000)⟩, ⟨areaIndex (1,2,4),true,(73363/200000)⟩, ⟨areaIndex (0,3,5),true,(398093/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(98817/250000)⟩, ⟨areaIndex (0,2,4),true,(164579/500000)⟩, ⟨areaIndex (0,2,3),true,(402181/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(186233/1000000)⟩, ⟨areaIndex (0,4,8),true,(23613/250000)⟩, ⟨areaIndex (0,2,8),true,(70853/500000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 29,[22],⟨areaIndex (1,3,4),false,(439321/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,1,4, false⟩,[2, 475, 490, 37, 23, 0],⟨areaIndex (1,4,7),false,(147433/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,1,5, false⟩,[3, 476, 491, 38, 497, 440],⟨areaIndex (1,5,7),false,(335659/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,3,4, false⟩,[4, 477, 492, 39, 9, 35],⟨areaIndex (3,4,7),true,(86327/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[5, 478, 493, 40, 9, 35],⟨areaIndex (3,5,7),true,(169453/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,7,9, true⟩,[445, 467, 475, 22, 14, 46, 452],⟨areaIndex (7,8,9),true,(671/6250)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[444, 1, 8, 480, 483, 470, 31],⟨areaIndex (2,7,9),true,(29919/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[5, 44, 22, 477, 502, 493, 35],⟨areaIndex (0,5,8),true,(2597/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[5, 41, 23, 24, 40, 464, 4],⟨areaIndex (3,4,8),true,(208297/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,4,7, true⟩,[445, 454, 22, 25, 12, 390, 456],⟨areaIndex (4,7,8),true,(127747/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[409, 5, 45, 476, 508, 40, 505],⟨areaIndex (0,1,7),true,(53761/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[444, 458, 463, 7, 25, 460, 456],⟨areaIndex (5,7,8),true,(52017/500000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(52017/500000)⟩, ⟨areaIndex (0,1,7),true,(53761/250000)⟩, ⟨areaIndex (4,7,8),true,(127747/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(208297/1000000)⟩, ⟨areaIndex (0,5,8),true,(2597/20000)⟩, ⟨areaIndex (2,7,9),true,(29919/250000)⟩,
   ⟨areaIndex (7,8,9),true,(671/6250)⟩, ⟨areaIndex (3,5,7),true,(169453/1000000)⟩, ⟨areaIndex (3,4,7),true,(86327/500000)⟩,
   ⟨areaIndex (1,5,7),false,(335659/500000)⟩, ⟨areaIndex (1,4,7),false,(147433/250000)⟩, ⟨areaIndex (1,3,4),false,(439321/500000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 33,[465, 2],⟨areaIndex (1,3,4),true,(727597/1000000)⟩⟩, .regular ⟨.polynomial 34,[466, 1],⟨areaIndex (1,3,5),true,(175971/250000)⟩⟩,
   .regular ⟨.polynomial 35,[467, 2],⟨areaIndex (2,3,5),true,(175971/250000)⟩⟩, .regular ⟨.polynomial 36,[4, 504, 489],⟨areaIndex (0,1,3),true,(100261/250000)⟩⟩,
   .regular ⟨.polynomial 38,[504, 26, 7],⟨areaIndex (0,3,4),true,(395749/1000000)⟩⟩, .regular ⟨.polynomial 39,[505, 9, 31],⟨areaIndex (0,3,5),true,(79639/200000)⟩⟩,
   .regular ⟨.polynomial 43,[488, 33, 8],⟨areaIndex (1,4,7),true,(189387/500000)⟩⟩, .regular ⟨.polynomial 49,[472, 471, 13],⟨areaIndex (3,8,9),true,(3667/12500)⟩⟩,
   .regular ⟨.polynomial 60,[4, 38, 515, 7, 458],⟨areaIndex (0,1,4),true,(60799/500000)⟩⟩, .regular ⟨.polynomial 1,[25, 40, 498, 8, 458],⟨areaIndex (1,2,3),true,(143247/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[5, 496, 511, 9, 23],⟨areaIndex (3,4,7),true,(43189/250000)⟩⟩, .regular ⟨.polynomial 50,[5, 497, 512, 9, 24],⟨areaIndex (3,5,7),true,(33897/200000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(33897/200000)⟩, ⟨areaIndex (3,4,7),true,(43189/250000)⟩, ⟨areaIndex (1,2,3),true,(143247/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(60799/500000)⟩, ⟨areaIndex (3,8,9),true,(3667/12500)⟩, ⟨areaIndex (1,4,7),true,(189387/500000)⟩,
   ⟨areaIndex (0,3,5),true,(79639/200000)⟩, ⟨areaIndex (0,3,4),true,(395749/1000000)⟩, ⟨areaIndex (0,1,3),true,(100261/250000)⟩,
   ⟨areaIndex (2,3,5),true,(175971/250000)⟩, ⟨areaIndex (1,3,5),true,(175971/250000)⟩, ⟨areaIndex (1,3,4),true,(727597/1000000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 51,[3, 480, 510, 11, 24],⟨areaIndex (1,4,5),true,(131741/1000000)⟩⟩, .regular ⟨.polynomial 52,[29, 513, 487, 9, 495, 33, 25],⟨areaIndex (1,2,8),true,(45379/250000)⟩⟩,
   .regular ⟨.polynomial 53,[1, 514, 475, 10, 496, 8, 26],⟨areaIndex (1,5,8),true,(144429/1000000)⟩⟩, .regular ⟨.polynomial 54,[8, 515, 17, 11, 497, 516, 27],⟨areaIndex (1,7,8),true,(158651/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[4, 498, 16, 15, 481, 3, 26],⟨areaIndex (3,5,8),true,(175857/1000000)⟩⟩, .regular ⟨.polynomial 61,[13, 478, 11, 499, 524, 20, 467],⟨areaIndex (0,4,8),true,(94631/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[38, 477, 13, 23, 37, 482, 427],⟨areaIndex (0,7,9),true,(80011/500000)⟩⟩, .regular ⟨.polynomial 15,[9, 478, 18, 24, 35, 483, 428],⟨areaIndex (1,7,9),true,(93281/500000)⟩⟩,
   .regular ⟨.polynomial 16,[488, 25, 495, 484, 17, 479, 429],⟨areaIndex (5,7,9),true,(17777/125000)⟩⟩, .regular ⟨.polynomial 20,[521, 3, 24],⟨areaIndex (0,3,4),true,(49491/125000)⟩⟩,
   .regular ⟨.polynomial 21,[522, 26, 5],⟨areaIndex (0,3,5),true,(398707/1000000)⟩⟩, .regular ⟨.polynomial 22,[9, 505, 497],⟨areaIndex (1,2,4),true,(91879/250000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(91879/250000)⟩, ⟨areaIndex (0,3,5),true,(398707/1000000)⟩, ⟨areaIndex (0,3,4),true,(49491/125000)⟩,
   ⟨areaIndex (5,7,9),true,(17777/125000)⟩, ⟨areaIndex (1,7,9),true,(93281/500000)⟩, ⟨areaIndex (0,7,9),true,(80011/500000)⟩,
   ⟨areaIndex (0,4,8),true,(94631/1000000)⟩, ⟨areaIndex (3,5,8),true,(175857/1000000)⟩, ⟨areaIndex (1,7,8),true,(158651/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(144429/1000000)⟩, ⟨areaIndex (1,2,8),true,(45379/250000)⟩, ⟨areaIndex (1,4,5),true,(131741/1000000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 59,[506, 8, 26],⟨areaIndex (1,4,7),true,(189699/500000)⟩⟩, .regular ⟨.polynomial 25,[10, 9, 25],⟨areaIndex (1,5,7),true,(203557/500000)⟩⟩,
   .regular ⟨.polynomial 65,[15, 490, 485],⟨areaIndex (3,4,9),true,(89689/250000)⟩⟩, .regular ⟨.polynomial 66,[15, 491, 6],⟨areaIndex (3,5,9),true,(404701/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[6],⟨areaIndex (0,1,3),false,(75509/125000)⟩⟩, .support 30 ⟨areaIndex (1,2,4), areaIndex (1,4,7), areaIndex (1,2,7), (1023/1000)⟩ [5, 39] ⟨areaIndex (1,2,7),true,(38913/250000)⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,3,4, false⟩,[1, 516, 531, 31, 8, 29],⟨areaIndex (3,4,7),true,(43243/250000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(43243/250000)⟩, ⟨areaIndex (1,2,7),true,(38913/250000)⟩, ⟨areaIndex (0,1,3),false,(75509/125000)⟩,
   ⟨areaIndex (3,5,9),true,(404701/1000000)⟩, ⟨areaIndex (3,4,9),true,(89689/250000)⟩, ⟨areaIndex (1,5,7),true,(203557/500000)⟩,
   ⟨areaIndex (1,4,7),true,(189699/500000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(398707/1000000)⟩, ⟨areaIndex (0,7,9),true,(80011/500000)⟩, ⟨areaIndex (1,2,4),true,(91879/250000)⟩,
   ⟨areaIndex (1,2,7),true,(38913/250000)⟩, ⟨areaIndex (1,3,4),true,(727597/1000000)⟩, ⟨areaIndex (1,4,7),true,(189699/500000)⟩,
   ⟨areaIndex (1,5,7),true,(203557/500000)⟩, ⟨areaIndex (1,7,9),true,(93281/500000)⟩, ⟨areaIndex (3,4,7),true,(43243/250000)⟩,
   ⟨areaIndex (3,4,9),true,(89689/250000)⟩, ⟨areaIndex (3,5,8),true,(175857/1000000)⟩, ⟨areaIndex (3,5,9),true,(404701/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(3667/12500)⟩]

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
  have hb32 := replay_sound hs hx hr hb31 steps31_checked
  have hb33 := replay_sound hs hx hr hb32 steps32_checked
  have hb34 := replay_sound hs hx hr hb33 steps33_checked
  have hb35 := replay_sound hs hx hr hb34 steps34_checked
  have hb36 := replay_sound hs hx hr hb35 steps35_checked
  have hb37 := replay_sound hs hx hr hb36 steps36_checked
  have hb38 := replay_sound hs hx hr hb37 steps37_checked
  have hb39 := replay_sound hs hx hr hb38 steps38_checked
  have hb40 := replay_sound hs hx hr hb39 steps39_checked
  have hsub : exported.all (state39.contains) = true := by decide +kernel
  intro e he
  exact hb40 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmpmpmmpStage0
