module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage SE_HA/rmpmmmpppmp-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmmmpppmpStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(33201/50000)), ((21139/200000),(201211/500000)), ((476753/1000000),(881577/1000000)), ((606061/1000000),(907/1000)), ((122589/500000),(879761/1000000)), ((606061/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((51443/125000),(881851/1000000)), ((194037/1000000),(683183/1000000)), ((21133/200000),(634509/1000000)), ((264237/1000000),(840193/1000000)), ((71/100),(1)), ((119863/1000000),(276179/500000))]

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
   Bracket.fact (0,4,8) false, Bracket.fact (1,3,7) false, Bracket.fact (2,4,7) false,
   Bracket.fact (2,4,8) true, Bracket.fact (1,4,8) true, Bracket.fact (4,7,9) true,
   Bracket.fact (5,7,9) false, Bracket.fact (5,8,9) true, Bracket.fact (0,4,7) false,
   Bracket.fact (1,4,7) false, Bracket.fact (1,3,8) true, Bracket.fact (4,8,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(410838519339/500000000000)⟩, ⟨areaIndex (3,5,9),false,(814107/1000000)⟩, ⟨areaIndex (2,4,9),false,(13023186077/20000000000)⟩,
   ⟨areaIndex (2,3,5),false,(955661971/1000000000)⟩, ⟨areaIndex (1,5,9),false,(95268647881/100000000000)⟩, ⟨areaIndex (1,4,9),false,(877586149171/1000000000000)⟩,
   ⟨areaIndex (1,4,5),false,(879761/1000000)⟩, ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (1,2,5),false,(387941/500000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,5,9),false,(880137/1000000)⟩,
   ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(190232986689/250000000000)⟩, ⟨areaIndex (0,2,9),false,(305392403257/500000000000)⟩, ⟨areaIndex (0,2,5),false,(775908536049/1000000000000)⟩,
   ⟨areaIndex (0,2,4),false,(110169916099/125000000000)⟩, ⟨areaIndex (0,2,3),false,(43911278973/50000000000)⟩, ⟨areaIndex (0,1,9),false,(65221788491/100000000000)⟩,
   ⟨areaIndex (0,1,5),false,(177093245907/500000000000)⟩, ⟨areaIndex (0,1,4),false,(35969232139/50000000000)⟩, ⟨areaIndex (0,1,3),false,(19045012439/25000000000)⟩,
   ⟨areaIndex (0,1,2),false,(12880029141/25000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(279/1000)⟩,
   ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(279/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,8,9),true,(279/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(279/1000)⟩,
   ⟨areaIndex (2,4,9),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,5,9),true,(279/1000)⟩, ⟨areaIndex (1,5,8),true,(93/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,5),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(606061/1000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩,
   ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(279/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(279/1000)⟩,
   ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,3),true,(175829677547/500000000000)⟩, ⟨areaIndex (0,1,8),true,(93/1000)⟩,
   ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(279/1000)⟩,
   ⟨areaIndex (0,1,3),true,(17125169761/100000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (410838519339/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (13023186077/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (955661971/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (95268647881/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (877586149171/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (879761/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (190232986689/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (305392403257/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,5) true false
      [((1),[2, 5]), ((-1),[0, 2])] (775908536049/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (110169916099/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (43911278973/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (65221788491/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,5) true false
      [((1),[1, 5]), ((-1),[0, 1])] (177093245907/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (35969232139/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (19045012439/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,2) true false
      [((-1),[0, 1]), ((1),[0, 2])] (12880029141/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (606061/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (175829677547/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (17125169761/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,4,9) 8

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .plucker ⟨0,1,2,4,9⟩

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨0,3,4,8,9⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨3,1,2,4,5⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨8,0,3,4,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨9,0,1,2,4⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨9,0,4,5,7⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .six 0 3 2 5 8 9

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 1 3 4 5 7 9

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 1 7 0 3 4 9

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 2 7 0 1 4 9

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 3 7 0 1 4 9

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 4 8 1 2 3 5

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 5 9 1 2 3 7

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 7 9 1 2 3 5

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (0,3,4,8)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (0,3,7,9)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (0,5,8,9)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (1,2,3,7)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (2,5,8,9)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (3,5,7,9)

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .affine (4,5,7,9)

def clause23 : Clause := [(relation23.index facts false).getD []]

def terms24 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms25 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms25 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms26 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms27 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms27,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms28 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms29 : SignedPoly := [((-10137/20000),[]), ((-1),[(0,4,9)]), ((-1),[(0,7,8)]), ((-1),[(7,8,9)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 0 9 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms30 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(3,7,8)]), ((1),[(5,7,8)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 3 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation31 : Relation := .fan (0,1,4) 8

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .fan (0,3,4) 8

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .fan (0,3,9) 7

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .fan (1,2,3) 7

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .fan (2,5,7) 8

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .fan (2,5,9) 8

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .fan (4,5,9) 7

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .fan (4,8,9) 7

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .plucker ⟨5,1,2,3,8⟩

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .six 0 8 1 2 3 5

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .six 4 7 0 1 2 3

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .six 4 8 1 2 5 9

def clause42 : Clause := [(relation42.index facts false).getD []]

def terms43 : SignedPoly := [((1),[(0,1,4),(0,3,4)]), ((-1156/625),[(0,1,4)]), ((1156/625),[(0,1,3)])]

def clause43 : Clause := [(terms43.index facts).getD []]

theorem clause43_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause43).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms43 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 0) (b := 1)
        (c := 2) (d := 3) (e := 4) (by decide +kernel)
      have he0 := UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (0,1,2) true hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((38/125) : ℝ)^2 ≤ sarea (W 0) (W 1) (W 2) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (1,2,3) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((66/125) : ℝ)^2 ≤ sarea (W 1) (W 2) (W 3) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((66/125) : ℝ)^2 ≤ sarea (W 2) (W 3) (W 4) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (38/125)) (v := (66/125))
        (w := (66/125)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms43,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation44 : Relation := .plucker ⟨0,4,7,8,9⟩

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .affine (2,4,5,8)

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .fan (2,4,5) 8

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .plucker ⟨5,2,4,8,9⟩

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .affine (1,4,5,8)

def clause48 : Clause := [(relation48.index facts true).getD []]

def terms49 : SignedPoly := [((1),[]), ((-1),[(0,1,3)]), ((-1),[(0,3,4)])]

def clause49 : Clause := [(terms49.index facts).getD []]

theorem clause49_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause49).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms49 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms49,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation50 : Relation := .affine (0,4,8,9)

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .affine (1,3,7,9)

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .affine (1,4,7,9)

def clause52 : Clause := [(relation52.index facts true).getD []]

def terms53 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause53 : Clause := [(terms53.index facts).getD []]

theorem clause53_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause53).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms53 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms53,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation54 : Relation := .fan (0,3,5) 8

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .six 2 5 1 3 4 8

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .six 2 5 1 4 8 9

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .affine (0,2,3,7)

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .affine (1,5,8,9)

def clause59 : Clause := [(relation59.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   clause24_holds S hbox hs,
   clause25_holds S hbox hs,
   clause26_holds S hbox hs,
   clause27_holds S hs,
   clause28_holds S hs,
   clause29_holds S hs,
   clause30_holds S hs,
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   clause43_holds S hs,
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   clause49_holds S hbox hs,
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   clause53_holds S hs,
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[12, 61, 29],⟨areaIndex (0,8,9),false,(508137/1000000)⟩⟩, .regular ⟨.polynomial 1,[74, 61, 72, 67, 19],⟨areaIndex (0,1,9),true,(102669/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[66, 62, 65, 63, 17],⟨areaIndex (0,8,9),true,(59459/500000)⟩⟩, .regular ⟨.polynomial 3,[76, 56, 73, 59, 26],⟨areaIndex (1,2,5),true,(108047/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[60, 41, 57, 50, 7],⟨areaIndex (1,3,4),true,(102043/500000)⟩⟩, .regular ⟨.polynomial 5,[58, 49, 57, 50, 15],⟨areaIndex (3,5,7),true,(34843/200000)⟩⟩,
   .regular ⟨.polynomial 6,[70, 35, 67, 39, 5],⟨areaIndex (3,4,8),true,(51063/500000)⟩⟩, .regular ⟨.polynomial 7,[5, 49, 67, 61, 12],⟨areaIndex (0,2,9),true,(21237/200000)⟩⟩,
   .regular ⟨.polynomial 8,[68, 35, 66, 38, 8],⟨areaIndex (0,7,9),true,(110127/1000000)⟩⟩, .regular ⟨.polynomial 9,[49, 72, 35, 76, 48, 73, 23],⟨areaIndex (2,8,9),true,(96119/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[37, 5, 40, 63, 41, 62, 17],⟨areaIndex (4,5,7),true,(14389/100000)⟩⟩, .regular ⟨.polynomial 11,[76, 58, 46, 80, 71, 63, 24],⟨areaIndex (1,4,7),true,(125947/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(125947/1000000)⟩, ⟨areaIndex (4,5,7),true,(14389/100000)⟩, ⟨areaIndex (2,8,9),true,(96119/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(110127/1000000)⟩, ⟨areaIndex (0,2,9),true,(21237/200000)⟩, ⟨areaIndex (3,4,8),true,(51063/500000)⟩,
   ⟨areaIndex (3,5,7),true,(34843/200000)⟩, ⟨areaIndex (1,3,4),true,(102043/500000)⟩, ⟨areaIndex (1,2,5),true,(108047/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(59459/500000)⟩, ⟨areaIndex (0,1,9),true,(102669/1000000)⟩, ⟨areaIndex (0,8,9),false,(508137/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[83, 50, 72, 67, 10, 55, 17],⟨areaIndex (0,2,7),true,(113991/1000000)⟩⟩, .regular ⟨.polynomial 13,[84, 47, 73, 65, 11, 49, 18],⟨areaIndex (0,3,7),true,(113991/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[70, 46, 59, 64, 10, 7, 22],⟨areaIndex (2,4,8),true,(102531/1000000)⟩⟩, .regular ⟨.polynomial 15,[71, 42, 59, 63, 67, 54, 16],⟨areaIndex (1,2,7),true,(19123/200000)⟩⟩,
   .regular ⟨.polynomial 16,[72, 43, 69, 54, 12, 50, 19],⟨areaIndex (1,7,9),true,(24161/250000)⟩⟩, .regular ⟨.polynomial 17,[81, 78, 10],⟨areaIndex (0,3,4),true,(144063/500000)⟩⟩,
   .regular ⟨.polynomial 18,[4, 9, 52],⟨areaIndex (0,3,9),true,(158559/500000)⟩⟩, .regular ⟨.polynomial 19,[78, 16, 45],⟨areaIndex (0,5,9),true,(152459/500000)⟩⟩,
   .regular ⟨.polynomial 20,[4, 72, 64],⟨areaIndex (1,2,3),true,(56323/200000)⟩⟩, .regular ⟨.polynomial 21,[61, 11, 47],⟨areaIndex (2,5,9),true,(282119/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[16, 56, 49],⟨areaIndex (3,5,9),true,(72043/200000)⟩⟩, .regular ⟨.polynomial 23,[12, 53, 50],⟨areaIndex (4,5,9),true,(32989/100000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(32989/100000)⟩, ⟨areaIndex (3,5,9),true,(72043/200000)⟩, ⟨areaIndex (2,5,9),true,(282119/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(56323/200000)⟩, ⟨areaIndex (0,5,9),true,(152459/500000)⟩, ⟨areaIndex (0,3,9),true,(158559/500000)⟩,
   ⟨areaIndex (0,3,4),true,(144063/500000)⟩, ⟨areaIndex (1,7,9),true,(24161/250000)⟩, ⟨areaIndex (1,2,7),true,(19123/200000)⟩,
   ⟨areaIndex (2,4,8),true,(102531/1000000)⟩, ⟨areaIndex (0,3,7),true,(113991/1000000)⟩, ⟨areaIndex (0,2,7),true,(113991/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[66],⟨areaIndex (2,4,5),false,(721/1000)⟩⟩, .regular ⟨.polynomial 25,[1],⟨areaIndex (2,5,9),false,(67011/100000)⟩⟩,
   .regular ⟨.polynomial 25,[4],⟨areaIndex (4,5,9),false,(717881/1000000)⟩⟩, .regular ⟨.polynomial 26,[64],⟨areaIndex (3,5,9),false,(787137/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[7],⟨areaIndex (1,2,5),true,(56323/200000)⟩⟩, .regular ⟨.polynomial 28,[66],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,0,5, false⟩,[49, 74, 16, 17, 47, 44],⟨areaIndex (0,5,7),false,(773407/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,0,9, false⟩,[46, 24, 92, 95, 12, 91],⟨areaIndex (0,8,9),true,(123577/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[45, 66, 23, 18, 105, 11, 86],⟨areaIndex (1,2,7),true,(29847/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[2, 61, 90, 92, 15, 70, 69],⟨areaIndex (3,4,8),true,(116463/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,4, true⟩,[41, 68, 17, 86, 105, 16, 94],⟨areaIndex (0,4,7),true,(335079/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[42, 69, 18, 87, 103, 99, 3],⟨areaIndex (0,7,8),true,(97039/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(97039/1000000)⟩, ⟨areaIndex (0,4,7),true,(335079/1000000)⟩, ⟨areaIndex (3,4,8),true,(116463/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(29847/250000)⟩, ⟨areaIndex (0,8,9),true,(123577/1000000)⟩, ⟨areaIndex (0,5,7),false,(773407/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(56323/200000)⟩, ⟨areaIndex (3,5,9),false,(787137/1000000)⟩,
   ⟨areaIndex (4,5,9),false,(717881/1000000)⟩, ⟨areaIndex (2,5,9),false,(67011/100000)⟩, ⟨areaIndex (2,4,5),false,(721/1000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,3), 7,4,5, false⟩,[43, 70, 19, 88, 87, 73, 12],⟨areaIndex (4,5,7),true,(148869/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[44, 71, 20, 89, 87, 3, 66],⟨areaIndex (4,7,8),true,(60397/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[44, 70, 87, 88, 5, 81, 79],⟨areaIndex (2,7,8),true,(115451/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,9, false⟩,[45, 71, 88, 89, 93, 81, 17],⟨areaIndex (2,8,9),true,(66327/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[46, 72, 89, 90, 92, 76, 34],⟨areaIndex (3,7,8),true,(20317/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,2,5, false⟩,[46, 71, 24, 29, 12, 16, 15],⟨areaIndex (2,5,7),false,(607447/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[17, 74, 82, 27, 115, 113, 112],⟨areaIndex (0,1,8),true,(116991/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[1, 71, 4, 83, 89, 80, 79],⟨areaIndex (3,4,8),true,(30369/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[18, 70, 4, 84, 89, 21],⟨areaIndex (3,5,8),true,(146307/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[17, 72, 79, 39, 24, 16, 99],⟨areaIndex (1,2,7),true,(137569/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,0,9, false⟩,[19, 73, 76, 9, 106, 26],⟨areaIndex (0,7,9),true,(129407/1000000)⟩⟩, .regular ⟨.polynomial 29,[11, 72],⟨areaIndex (0,4,9),true,(696889/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(696889/1000000)⟩, ⟨areaIndex (0,7,9),true,(129407/1000000)⟩, ⟨areaIndex (1,2,7),true,(137569/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(146307/1000000)⟩, ⟨areaIndex (3,4,8),true,(30369/250000)⟩, ⟨areaIndex (0,1,8),true,(116991/1000000)⟩,
   ⟨areaIndex (2,5,7),false,(607447/1000000)⟩, ⟨areaIndex (3,7,8),true,(20317/200000)⟩, ⟨areaIndex (2,8,9),true,(66327/500000)⟩,
   ⟨areaIndex (2,7,8),true,(115451/1000000)⟩, ⟨areaIndex (4,7,8),true,(60397/500000)⟩, ⟨areaIndex (4,5,7),true,(148869/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 30,[7, 76],⟨areaIndex (2,3,5),true,(140287/200000)⟩⟩, .regular ⟨.polynomial 30,[19, 77],⟨areaIndex (3,7,8),false,(6143/20000)⟩⟩,
   .regular ⟨.polynomial 31,[7, 111, 100],⟨areaIndex (0,1,4),true,(302991/1000000)⟩⟩, .regular ⟨.polynomial 32,[115, 112, 7],⟨areaIndex (0,3,4),true,(76869/250000)⟩⟩,
   .regular ⟨.polynomial 33,[38, 5, 86],⟨areaIndex (0,3,9),true,(168199/500000)⟩⟩, .regular ⟨.polynomial 34,[7, 105, 97],⟨areaIndex (1,2,3),true,(323569/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[94, 15, 82],⟨areaIndex (2,5,7),true,(301451/1000000)⟩⟩, .regular ⟨.polynomial 36,[95, 15, 81],⟨areaIndex (2,5,9),true,(159327/500000)⟩⟩,
   .regular ⟨.polynomial 37,[19, 86, 83],⟨areaIndex (4,5,9),true,(334869/1000000)⟩⟩, .regular ⟨.polynomial 38,[19, 87, 82],⟨areaIndex (4,8,9),true,(153397/500000)⟩⟩,
   .regular ⟨.polynomial 1,[131, 10, 7, 50, 76],⟨areaIndex (0,1,9),true,(55019/500000)⟩⟩, .regular ⟨.polynomial 2,[123, 11, 6, 120, 74],⟨areaIndex (0,8,9),true,(63143/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(63143/500000)⟩, ⟨areaIndex (0,1,9),true,(55019/500000)⟩, ⟨areaIndex (4,8,9),true,(153397/500000)⟩,
   ⟨areaIndex (4,5,9),true,(334869/1000000)⟩, ⟨areaIndex (2,5,9),true,(159327/500000)⟩, ⟨areaIndex (2,5,7),true,(301451/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(323569/1000000)⟩, ⟨areaIndex (0,3,9),true,(168199/500000)⟩, ⟨areaIndex (0,3,4),true,(76869/250000)⟩,
   ⟨areaIndex (0,1,4),true,(302991/1000000)⟩, ⟨areaIndex (3,7,8),false,(6143/20000)⟩, ⟨areaIndex (2,3,5),true,(140287/200000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 4,[6, 97, 113, 106, 30],⟨areaIndex (1,3,4),true,(109803/500000)⟩⟩, .regular ⟨.polynomial 5,[114, 105, 113, 12, 71],⟨areaIndex (3,5,7),true,(43803/250000)⟩⟩,
   .regular ⟨.polynomial 39,[33, 17, 115, 102, 32],⟨areaIndex (1,5,8),true,(107569/1000000)⟩⟩, .regular ⟨.polynomial 7,[4, 105, 15, 117, 68],⟨areaIndex (0,2,9),true,(54417/500000)⟩⟩,
   .regular ⟨.polynomial 40,[10, 123, 15, 21, 35, 128, 72],⟨areaIndex (0,2,8),true,(139717/1000000)⟩⟩, .regular ⟨.polynomial 10,[92, 4, 95, 118, 8, 117, 72],⟨areaIndex (4,5,7),true,(76661/500000)⟩⟩,
   .regular ⟨.polynomial 41,[139, 102, 12, 31, 138, 109, 85],⟨areaIndex (1,4,7),true,(151437/1000000)⟩⟩, .regular ⟨.polynomial 42,[38, 9, 11, 117, 121, 99, 71],⟨areaIndex (2,4,8),true,(130873/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[14, 95, 121, 106, 39, 102, 38],⟨areaIndex (1,7,9),true,(31049/250000)⟩⟩, .regular ⟨.polynomial 19,[128, 9, 95],⟨areaIndex (0,5,9),true,(156143/500000)⟩⟩,
   .regular ⟨.polynomial 22,[8, 104, 97],⟨areaIndex (3,5,9),true,(90303/250000)⟩⟩, .regular ⟨.polynomial 23,[5, 101, 98],⟨areaIndex (4,5,9),true,(169661/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(169661/500000)⟩, ⟨areaIndex (3,5,9),true,(90303/250000)⟩, ⟨areaIndex (0,5,9),true,(156143/500000)⟩,
   ⟨areaIndex (1,7,9),true,(31049/250000)⟩, ⟨areaIndex (2,4,8),true,(130873/1000000)⟩, ⟨areaIndex (1,4,7),true,(151437/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(76661/500000)⟩, ⟨areaIndex (0,2,8),true,(139717/1000000)⟩, ⟨areaIndex (0,2,9),true,(54417/500000)⟩,
   ⟨areaIndex (1,5,8),true,(107569/1000000)⟩, ⟨areaIndex (3,5,7),true,(43803/250000)⟩, ⟨areaIndex (1,3,4),true,(109803/500000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 25,[0],⟨areaIndex (2,5,9),false,(330339/500000)⟩⟩, .regular ⟨.polynomial 25,[17],⟨areaIndex (4,5,9),false,(340673/500000)⟩⟩,
   .regular ⟨.polynomial 27,[20],⟨areaIndex (1,2,5),true,(323569/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[85, 119, 127, 29, 32, 10, 139],⟨areaIndex (0,7,8),true,(4099/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,4, true⟩,[83, 110, 7, 128, 25, 24, 28],⟨areaIndex (0,4,7),true,(355821/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[84, 111, 8, 129, 127, 33, 19],⟨areaIndex (4,7,8),true,(126269/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[84, 110, 15, 128, 32, 121, 23],⟨areaIndex (2,7,8),true,(59873/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,9, false⟩,[85, 111, 16, 129, 133, 121, 23],⟨areaIndex (2,8,9),true,(34899/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[86, 112, 17, 130, 132, 116, 18],⟨areaIndex (3,7,8),true,(10169/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,2,5, false⟩,[86, 111, 12, 14, 6, 56, 8],⟨areaIndex (2,5,7),false,(74987/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[57, 114, 122, 14, 155, 31, 152],⟨areaIndex (0,1,8),true,(60043/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[1, 111, 4, 123, 129, 120, 119],⟨areaIndex (3,4,8),true,(60917/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(60917/500000)⟩, ⟨areaIndex (0,1,8),true,(60043/500000)⟩, ⟨areaIndex (2,5,7),false,(74987/125000)⟩,
   ⟨areaIndex (3,7,8),true,(10169/100000)⟩, ⟨areaIndex (2,8,9),true,(34899/250000)⟩, ⟨areaIndex (2,7,8),true,(59873/500000)⟩,
   ⟨areaIndex (4,7,8),true,(126269/1000000)⟩, ⟨areaIndex (0,4,7),true,(355821/1000000)⟩, ⟨areaIndex (0,7,8),true,(4099/40000)⟩,
   ⟨areaIndex (1,2,5),true,(323569/1000000)⟩, ⟨areaIndex (4,5,9),false,(340673/500000)⟩, ⟨areaIndex (2,5,9),false,(330339/500000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[11, 110, 4, 124, 35, 13],⟨areaIndex (3,5,8),true,(74791/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[57, 112, 119, 23, 31, 10, 139],⟨areaIndex (1,2,7),true,(147483/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,0,4, false⟩,[12, 113, 116, 20, 148, 98],⟨areaIndex (0,4,7),false,(78397/125000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,0,9, false⟩,[13, 114, 117, 21, 39, 17],⟨areaIndex (0,7,9),true,(68873/500000)⟩⟩,
   .support 43 ⟨areaIndex (0,1,4), areaIndex (0,3,4), areaIndex (0,1,3), (1156/625)⟩ [37, 103] ⟨areaIndex (0,1,3),true,(178339/1000000)⟩, .regular ⟨.polynomial 29,[13, 114],⟨areaIndex (0,4,9),true,(28093/40000)⟩⟩,
   .regular ⟨.polynomial 30,[9, 118],⟨areaIndex (2,3,5),true,(35077/50000)⟩⟩, .regular ⟨.polynomial 31,[8, 152, 141],⟨areaIndex (0,1,4),true,(153043/500000)⟩⟩,
   .regular ⟨.polynomial 32,[156, 153, 8],⟨areaIndex (0,3,4),true,(153917/500000)⟩⟩, .regular ⟨.polynomial 34,[7, 145, 137],⟨areaIndex (1,2,3),true,(333483/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[134, 15, 122],⟨areaIndex (2,5,7),true,(152873/500000)⟩⟩, .regular ⟨.polynomial 36,[135, 15, 121],⟨areaIndex (2,5,9),true,(81399/250000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(81399/250000)⟩, ⟨areaIndex (2,5,7),true,(152873/500000)⟩, ⟨areaIndex (1,2,3),true,(333483/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(153917/500000)⟩, ⟨areaIndex (0,1,4),true,(153043/500000)⟩, ⟨areaIndex (2,3,5),true,(35077/50000)⟩,
   ⟨areaIndex (0,4,9),true,(28093/40000)⟩, ⟨areaIndex (0,1,3),true,(178339/1000000)⟩, ⟨areaIndex (0,7,9),true,(68873/500000)⟩,
   ⟨areaIndex (0,4,7),false,(78397/125000)⟩, ⟨areaIndex (1,2,7),true,(147483/1000000)⟩, ⟨areaIndex (3,5,8),true,(74791/500000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 38,[18, 126, 121],⟨areaIndex (4,8,9),true,(312269/1000000)⟩⟩, .regular ⟨.polynomial 1,[170, 7, 5, 33, 115],⟨areaIndex (0,1,9),true,(22381/200000)⟩⟩,
   .regular ⟨.polynomial 44,[159, 10, 8, 22, 11],⟨areaIndex (0,8,9),true,(135179/1000000)⟩⟩, .regular ⟨.polynomial 4,[5, 136, 152, 145, 69],⟨areaIndex (1,3,4),true,(110311/500000)⟩⟩,
   .regular ⟨.polynomial 5,[153, 144, 152, 9, 110],⟨areaIndex (3,5,7),true,(87613/500000)⟩⟩, .regular ⟨.polynomial 39,[26, 16, 154, 141, 71],⟨areaIndex (1,5,8),true,(23101/200000)⟩⟩,
   .regular ⟨.polynomial 7,[4, 144, 12, 156, 107],⟨areaIndex (0,2,9),true,(110003/1000000)⟩⟩, .regular ⟨.polynomial 40,[9, 162, 12, 20, 28, 167, 111],⟨areaIndex (0,2,8),true,(146793/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[131, 4, 134, 157, 32, 156, 111],⟨areaIndex (4,5,7),true,(38511/250000)⟩⟩, .regular ⟨.polynomial 41,[178, 141, 11, 28, 16, 148, 124],⟨areaIndex (1,4,7),true,(163847/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[31, 9, 10, 156, 160, 138, 110],⟨areaIndex (2,4,8),true,(146921/1000000)⟩⟩, .regular ⟨.polynomial 16,[13, 134, 160, 145, 32, 141, 77],⟨areaIndex (1,7,9),true,(64757/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(64757/500000)⟩, ⟨areaIndex (2,4,8),true,(146921/1000000)⟩, ⟨areaIndex (1,4,7),true,(163847/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(38511/250000)⟩, ⟨areaIndex (0,2,8),true,(146793/1000000)⟩, ⟨areaIndex (0,2,9),true,(110003/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(23101/200000)⟩, ⟨areaIndex (3,5,7),true,(87613/500000)⟩, ⟨areaIndex (1,3,4),true,(110311/500000)⟩,
   ⟨areaIndex (0,8,9),true,(135179/1000000)⟩, ⟨areaIndex (0,1,9),true,(22381/200000)⟩, ⟨areaIndex (4,8,9),true,(312269/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 19,[167, 9, 134],⟨areaIndex (0,5,9),true,(321179/1000000)⟩⟩, .regular ⟨.polynomial 45,[2, 149, 141],⟨areaIndex (2,4,5),true,(332921/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[9, 144, 137],⟨areaIndex (3,5,9),true,(180613/500000)⟩⟩, .regular ⟨.polynomial 23,[6, 141, 138],⟨areaIndex (4,5,9),true,(85011/250000)⟩⟩,
   .regular ⟨.polynomial 25,[0],⟨areaIndex (2,5,9),false,(164989/250000)⟩⟩, .regular ⟨.polynomial 25,[17],⟨areaIndex (4,5,9),false,(168601/250000)⟩⟩,
   .regular ⟨.polynomial 27,[20],⟨areaIndex (1,2,5),true,(333483/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[125, 159, 167, 29, 32, 11, 179],⟨areaIndex (0,7,8),true,(51919/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,4, true⟩,[123, 150, 8, 168, 24, 23, 26],⟨areaIndex (0,4,7),true,(89689/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[124, 151, 9, 169, 167, 33, 20],⟨areaIndex (4,7,8),true,(127273/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[124, 150, 16, 168, 32, 161, 23],⟨areaIndex (2,7,8),true,(3789/31250)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,9, false⟩,[125, 151, 17, 169, 173, 161, 23],⟨areaIndex (2,8,9),true,(17751/125000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(17751/125000)⟩, ⟨areaIndex (2,7,8),true,(3789/31250)⟩, ⟨areaIndex (4,7,8),true,(127273/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(89689/250000)⟩, ⟨areaIndex (0,7,8),true,(51919/500000)⟩, ⟨areaIndex (1,2,5),true,(333483/1000000)⟩,
   ⟨areaIndex (4,5,9),false,(168601/250000)⟩, ⟨areaIndex (2,5,9),false,(164989/250000)⟩, ⟨areaIndex (4,5,9),true,(85011/250000)⟩,
   ⟨areaIndex (3,5,9),true,(180613/500000)⟩, ⟨areaIndex (2,4,5),true,(332921/1000000)⟩, ⟨areaIndex (0,5,9),true,(321179/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[126, 152, 18, 170, 172, 156, 19],⟨areaIndex (3,7,8),true,(25423/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,2,5, false⟩,[126, 151, 13, 15, 6, 96, 8],⟨areaIndex (2,5,7),false,(597857/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[97, 154, 162, 15, 195, 30, 192],⟨areaIndex (0,1,8),true,(24097/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[1, 151, 4, 163, 169, 160, 159],⟨areaIndex (3,4,8),true,(121933/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[11, 150, 4, 164, 33, 13],⟨areaIndex (3,5,8),true,(149763/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,4,5, false⟩,[12, 151, 5, 165, 15, 13],⟨areaIndex (4,5,8),true,(94833/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[98, 153, 160, 25, 32, 11, 180],⟨areaIndex (1,2,7),true,(5993/40000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,0,4, false⟩,[13, 154, 157, 22, 189, 139],⟨areaIndex (0,4,7),false,(156143/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,0,9, false⟩,[14, 155, 158, 23, 38, 19],⟨areaIndex (0,7,9),true,(7057/50000)⟩⟩, .support 43 ⟨areaIndex (0,1,4), areaIndex (0,3,4), areaIndex (0,1,3), (1156/625)⟩ [37, 144] ⟨areaIndex (0,1,3),true,(180161/1000000)⟩,
   .regular ⟨.polynomial 29,[14, 155],⟨areaIndex (0,4,9),true,(87961/125000)⟩⟩, .regular ⟨.polynomial 30,[10, 159],⟨areaIndex (2,3,5),true,(350771/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(350771/500000)⟩, ⟨areaIndex (0,4,9),true,(87961/125000)⟩, ⟨areaIndex (0,1,3),true,(180161/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(7057/50000)⟩, ⟨areaIndex (0,4,7),false,(156143/250000)⟩, ⟨areaIndex (1,2,7),true,(5993/40000)⟩,
   ⟨areaIndex (4,5,8),true,(94833/1000000)⟩, ⟨areaIndex (3,5,8),true,(149763/1000000)⟩, ⟨areaIndex (3,4,8),true,(121933/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(24097/200000)⟩, ⟨areaIndex (2,5,7),false,(597857/1000000)⟩, ⟨areaIndex (3,7,8),true,(25423/250000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 31,[9, 193, 182],⟨areaIndex (0,1,4),true,(61297/200000)⟩⟩, .regular ⟨.polynomial 32,[197, 194, 9],⟨areaIndex (0,3,4),true,(307933/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[7, 186, 178],⟨areaIndex (1,2,3),true,(13433/40000)⟩⟩, .regular ⟨.polynomial 46,[28, 175, 9],⟨areaIndex (2,4,5),true,(167377/500000)⟩⟩,
   .regular ⟨.polynomial 35,[176, 17, 164],⟨areaIndex (2,5,7),true,(19203/62500)⟩⟩, .regular ⟨.polynomial 36,[177, 17, 163],⟨areaIndex (2,5,9),true,(41001/125000)⟩⟩,
   .regular ⟨.polynomial 38,[20, 168, 163],⟨areaIndex (4,8,9),true,(313273/1000000)⟩⟩, .regular ⟨.polynomial 1,[212, 8, 6, 36, 157],⟨areaIndex (0,1,9),true,(14063/125000)⟩⟩,
   .regular ⟨.polynomial 44,[201, 11, 9, 24, 12],⟨areaIndex (0,8,9),true,(138007/1000000)⟩⟩, .regular ⟨.polynomial 4,[6, 178, 194, 187, 111],⟨areaIndex (1,3,4),true,(220863/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[27, 17, 195, 182, 112],⟨areaIndex (1,5,8),true,(117207/1000000)⟩⟩, .regular ⟨.polynomial 47,[7, 169, 183, 31, 30],⟨areaIndex (4,5,8),true,(95091/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(95091/1000000)⟩, ⟨areaIndex (1,5,8),true,(117207/1000000)⟩, ⟨areaIndex (1,3,4),true,(220863/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(138007/1000000)⟩, ⟨areaIndex (0,1,9),true,(14063/125000)⟩, ⟨areaIndex (4,8,9),true,(313273/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(41001/125000)⟩, ⟨areaIndex (2,5,7),true,(19203/62500)⟩, ⟨areaIndex (2,4,5),true,(167377/500000)⟩,
   ⟨areaIndex (1,2,3),true,(13433/40000)⟩, ⟨areaIndex (0,3,4),true,(307933/1000000)⟩, ⟨areaIndex (0,1,4),true,(61297/200000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 7,[4, 186, 13, 198, 149],⟨areaIndex (0,2,9),true,(55169/500000)⟩⟩, .regular ⟨.polynomial 40,[10, 204, 13, 22, 30, 209, 153],⟨areaIndex (0,2,8),true,(148227/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[173, 4, 176, 199, 34, 198, 153],⟨areaIndex (4,5,7),true,(38543/250000)⟩⟩, .regular ⟨.polynomial 41,[220, 183, 12, 30, 17, 190, 166],⟨areaIndex (1,4,7),true,(166111/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[33, 9, 10, 198, 202, 4, 152],⟨areaIndex (2,4,8),true,(150961/1000000)⟩⟩, .regular ⟨.polynomial 16,[14, 176, 202, 187, 34, 183, 119],⟨areaIndex (1,7,9),true,(130771/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[209, 9, 176],⟨areaIndex (0,5,9),true,(324007/1000000)⟩⟩, .regular ⟨.polynomial 48,[201, 8, 7],⟨areaIndex (1,4,5),true,(152649/500000)⟩⟩,
   .regular ⟨.polynomial 45,[3, 192, 8],⟨areaIndex (2,4,5),true,(84763/250000)⟩⟩, .regular ⟨.polynomial 23,[6, 183, 180],⟨areaIndex (4,5,9),true,(85043/250000)⟩⟩,
   .regular ⟨.polynomial 25,[0],⟨areaIndex (2,5,9),false,(164957/250000)⟩⟩, .regular ⟨.polynomial 25,[17],⟨areaIndex (4,5,9),false,(83999/125000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(83999/125000)⟩, ⟨areaIndex (2,5,9),false,(164957/250000)⟩, ⟨areaIndex (4,5,9),true,(85043/250000)⟩,
   ⟨areaIndex (2,4,5),true,(84763/250000)⟩, ⟨areaIndex (1,4,5),true,(152649/500000)⟩, ⟨areaIndex (0,5,9),true,(324007/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(130771/1000000)⟩, ⟨areaIndex (2,4,8),true,(150961/1000000)⟩, ⟨areaIndex (1,4,7),true,(166111/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(38543/250000)⟩, ⟨areaIndex (0,2,8),true,(148227/1000000)⟩, ⟨areaIndex (0,2,9),true,(55169/500000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 27,[21],⟨areaIndex (1,2,5),true,(13433/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[167, 201, 209, 30, 34, 11, 221],⟨areaIndex (0,7,8),true,(104083/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[168, 202, 210, 31, 6, 5, 195],⟨areaIndex (4,5,7),true,(154421/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,4, true⟩,[166, 193, 9, 211, 26, 25, 28],⟨areaIndex (0,4,7),true,(359229/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[167, 194, 10, 212, 210, 36, 21],⟨areaIndex (4,7,8),true,(5099/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[167, 17, 18, 211, 34, 204, 24],⟨areaIndex (2,7,8),true,(12179/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,9, false⟩,[168, 18, 19, 212, 216, 204, 24],⟨areaIndex (2,8,9),true,(71311/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,2,5, false⟩,[168, 193, 13, 15, 6, 138, 8],⟨areaIndex (2,5,7),false,(597427/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[139, 20, 204, 15, 237, 31, 234],⟨areaIndex (0,1,8),true,(15067/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[1, 193, 3, 205, 211, 202, 201],⟨areaIndex (3,4,8),true,(60977/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[11, 192, 3, 206, 34, 55],⟨areaIndex (3,5,8),true,(4681/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,4,5, false⟩,[12, 193, 4, 207, 14, 13],⟨areaIndex (4,5,8),true,(95733/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(95733/1000000)⟩, ⟨areaIndex (3,5,8),true,(4681/31250)⟩, ⟨areaIndex (3,4,8),true,(60977/500000)⟩,
   ⟨areaIndex (0,1,8),true,(15067/125000)⟩, ⟨areaIndex (2,5,7),false,(597427/1000000)⟩, ⟨areaIndex (2,8,9),true,(71311/500000)⟩,
   ⟨areaIndex (2,7,8),true,(12179/100000)⟩, ⟨areaIndex (4,7,8),true,(5099/40000)⟩, ⟨areaIndex (0,4,7),true,(359229/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(154421/1000000)⟩, ⟨areaIndex (0,7,8),true,(104083/1000000)⟩, ⟨areaIndex (1,2,5),true,(13433/40000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[140, 195, 202, 67, 33, 11, 222],⟨areaIndex (1,2,7),true,(150379/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,0,4, false⟩,[13, 196, 199, 10, 231, 181],⟨areaIndex (0,4,7),false,(124731/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,0,9, false⟩,[14, 197, 200, 11, 39, 19],⟨areaIndex (0,7,9),true,(142227/1000000)⟩⟩, .support 43 ⟨areaIndex (0,1,4), areaIndex (0,3,4), areaIndex (0,1,3), (1156/625)⟩ [38, 186] ⟨areaIndex (0,1,3),true,(36079/200000)⟩,
   .regular ⟨.polynomial 29,[14, 197],⟨areaIndex (0,4,9),true,(703933/1000000)⟩⟩, .regular ⟨.polynomial 31,[8, 234, 223],⟨areaIndex (0,1,4),true,(38317/125000)⟩⟩,
   .regular ⟨.polynomial 32,[238, 235, 8],⟨areaIndex (0,3,4),true,(153977/500000)⟩⟩, .regular ⟨.polynomial 34,[6, 227, 219],⟨areaIndex (1,2,3),true,(336379/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[27, 216, 8],⟨areaIndex (2,4,5),true,(169847/500000)⟩⟩, .regular ⟨.polynomial 35,[217, 15, 205],⟨areaIndex (2,5,7),true,(30779/100000)⟩⟩,
   .regular ⟨.polynomial 36,[218, 15, 204],⟨areaIndex (2,5,9),true,(164311/500000)⟩⟩, .regular ⟨.polynomial 37,[20, 209, 206],⟨areaIndex (4,5,9),true,(340421/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(340421/1000000)⟩, ⟨areaIndex (2,5,9),true,(164311/500000)⟩, ⟨areaIndex (2,5,7),true,(30779/100000)⟩,
   ⟨areaIndex (2,4,5),true,(169847/500000)⟩, ⟨areaIndex (1,2,3),true,(336379/1000000)⟩, ⟨areaIndex (0,3,4),true,(153977/500000)⟩,
   ⟨areaIndex (0,1,4),true,(38317/125000)⟩, ⟨areaIndex (0,4,9),true,(703933/1000000)⟩, ⟨areaIndex (0,1,3),true,(36079/200000)⟩,
   ⟨areaIndex (0,7,9),true,(142227/1000000)⟩, ⟨areaIndex (0,4,7),false,(124731/200000)⟩, ⟨areaIndex (1,2,7),true,(150379/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 38,[19, 210, 205],⟨areaIndex (4,8,9),true,(12539/40000)⟩⟩, .regular ⟨.polynomial 1,[254, 8, 7, 36, 199],⟨areaIndex (0,1,9),true,(112653/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[243, 11, 9, 24, 12],⟨areaIndex (0,8,9),true,(138689/1000000)⟩⟩, .regular ⟨.polynomial 39,[26, 16, 236, 223, 153],⟨areaIndex (1,5,8),true,(29401/250000)⟩⟩,
   .regular ⟨.polynomial 47,[7, 210, 224, 4, 29],⟨areaIndex (4,5,8),true,(95859/1000000)⟩⟩, .regular ⟨.polynomial 7,[3, 227, 12, 239, 190],⟨areaIndex (0,2,9),true,(110411/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[10, 245, 54, 21, 29, 250, 194],⟨areaIndex (0,2,8),true,(18567/125000)⟩⟩, .regular ⟨.polynomial 41,[260, 223, 11, 27, 15, 230, 206],⟨areaIndex (1,4,7),true,(166543/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[31, 7, 9, 238, 242, 3, 192],⟨areaIndex (2,4,8),true,(75969/500000)⟩⟩, .regular ⟨.polynomial 16,[13, 216, 242, 227, 32, 223, 159],⟨areaIndex (1,7,9),true,(131067/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[249, 7, 216],⟨areaIndex (0,5,9),true,(324689/1000000)⟩⟩, .regular ⟨.polynomial 48,[241, 7, 6],⟨areaIndex (1,4,5),true,(306463/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(306463/1000000)⟩, ⟨areaIndex (0,5,9),true,(324689/1000000)⟩, ⟨areaIndex (1,7,9),true,(131067/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(75969/500000)⟩, ⟨areaIndex (1,4,7),true,(166543/1000000)⟩, ⟨areaIndex (0,2,8),true,(18567/125000)⟩,
   ⟨areaIndex (0,2,9),true,(110411/1000000)⟩, ⟨areaIndex (4,5,8),true,(95859/1000000)⟩, ⟨areaIndex (1,5,8),true,(29401/250000)⟩,
   ⟨areaIndex (0,8,9),true,(138689/1000000)⟩, ⟨areaIndex (0,1,9),true,(112653/1000000)⟩, ⟨areaIndex (4,8,9),true,(12539/40000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 45,[3, 232, 7],⟨areaIndex (2,4,5),true,(340797/1000000)⟩⟩, .regular ⟨.polynomial 25,[13],⟨areaIndex (2,5,9),false,(659579/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[15],⟨areaIndex (4,5,9),false,(335689/500000)⟩⟩, .regular ⟨.polynomial 27,[19],⟨areaIndex (1,2,5),true,(336379/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[206, 240, 248, 27, 31, 9, 260],⟨areaIndex (0,7,8),true,(26033/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[207, 241, 249, 28, 5, 4, 234],⟨areaIndex (4,5,7),true,(154811/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,4, true⟩,[205, 232, 8, 250, 24, 23, 25],⟨areaIndex (0,4,7),true,(359301/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[206, 233, 9, 251, 249, 33, 18],⟨areaIndex (4,7,8),true,(63759/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[206, 15, 16, 250, 31, 243, 22],⟨areaIndex (2,7,8),true,(121957/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,9, false⟩,[207, 16, 17, 251, 255, 243, 22],⟨areaIndex (2,8,9),true,(142771/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,2,5, false⟩,[207, 232, 12, 14, 6, 177, 8],⟨areaIndex (2,5,7),false,(597291/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[178, 18, 243, 14, 276, 29, 273],⟨areaIndex (0,1,8),true,(120543/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(120543/1000000)⟩, ⟨areaIndex (2,5,7),false,(597291/1000000)⟩, ⟨areaIndex (2,8,9),true,(142771/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(121957/1000000)⟩, ⟨areaIndex (4,7,8),true,(63759/500000)⟩, ⟨areaIndex (0,4,7),true,(359301/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(154811/1000000)⟩, ⟨areaIndex (0,7,8),true,(26033/250000)⟩, ⟨areaIndex (1,2,5),true,(336379/1000000)⟩,
   ⟨areaIndex (4,5,9),false,(335689/500000)⟩, ⟨areaIndex (2,5,9),false,(659579/1000000)⟩, ⟨areaIndex (2,4,5),true,(340797/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[1, 232, 3, 244, 250, 241, 240],⟨areaIndex (3,4,8),true,(3049/25000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[11, 231, 3, 245, 73, 94],⟨areaIndex (3,5,8),true,(149849/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,4,5, false⟩,[12, 232, 4, 246, 13, 26],⟨areaIndex (4,5,8),true,(96051/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[179, 234, 241, 106, 31, 11, 261],⟨areaIndex (1,2,7),true,(15051/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,0,4, false⟩,[13, 235, 238, 10, 270, 220],⟨areaIndex (0,4,7),false,(31171/50000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,0,9, false⟩,[14, 236, 239, 11, 36, 18],⟨areaIndex (0,7,9),true,(28497/200000)⟩⟩,
   .support 43 ⟨areaIndex (0,1,4), areaIndex (0,3,4), areaIndex (0,1,3), (1156/625)⟩ [36, 225] ⟨areaIndex (0,1,3),true,(90213/500000)⟩, .regular ⟨.polynomial 29,[14, 236],⟨areaIndex (0,4,9),true,(351991/500000)⟩⟩,
   .regular ⟨.polynomial 31,[8, 273, 262],⟨areaIndex (0,1,4),true,(306543/1000000)⟩⟩, .regular ⟨.polynomial 32,[277, 274, 8],⟨areaIndex (0,3,4),true,(7699/25000)⟩⟩,
   .regular ⟨.polynomial 34,[6, 266, 258],⟨areaIndex (1,2,3),true,(33651/100000)⟩⟩, .regular ⟨.polynomial 46,[26, 255, 8],⟨areaIndex (2,4,5),true,(340989/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(340989/1000000)⟩, ⟨areaIndex (1,2,3),true,(33651/100000)⟩, ⟨areaIndex (0,3,4),true,(7699/25000)⟩,
   ⟨areaIndex (0,1,4),true,(306543/1000000)⟩, ⟨areaIndex (0,4,9),true,(351991/500000)⟩, ⟨areaIndex (0,1,3),true,(90213/500000)⟩,
   ⟨areaIndex (0,7,9),true,(28497/200000)⟩, ⟨areaIndex (0,4,7),false,(31171/50000)⟩, ⟨areaIndex (1,2,7),true,(15051/100000)⟩,
   ⟨areaIndex (4,5,8),true,(96051/1000000)⟩, ⟨areaIndex (3,5,8),true,(149849/1000000)⟩, ⟨areaIndex (3,4,8),true,(3049/25000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 35,[256, 15, 244],⟨areaIndex (2,5,7),true,(307957/1000000)⟩⟩, .regular ⟨.polynomial 36,[257, 15, 243],⟨areaIndex (2,5,9),true,(328771/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[20, 248, 245],⟨areaIndex (4,5,9),true,(340811/1000000)⟩⟩, .regular ⟨.polynomial 38,[19, 249, 244],⟨areaIndex (4,8,9),true,(156759/500000)⟩⟩,
   .regular ⟨.polynomial 1,[293, 8, 7, 34, 238],⟨areaIndex (0,1,9),true,(22537/200000)⟩⟩, .regular ⟨.polynomial 44,[282, 11, 9, 24, 12],⟨areaIndex (0,8,9),true,(34711/250000)⟩⟩,
   .regular ⟨.polynomial 39,[26, 16, 275, 262, 192],⟨areaIndex (1,5,8),true,(117717/1000000)⟩⟩, .regular ⟨.polynomial 47,[7, 249, 263, 4, 29],⟨areaIndex (4,5,8),true,(96133/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[3, 266, 12, 278, 229],⟨areaIndex (0,2,9),true,(110427/1000000)⟩⟩, .regular ⟨.polynomial 40,[10, 284, 93, 21, 29, 289, 233],⟨areaIndex (0,2,8),true,(29721/200000)⟩⟩,
   .regular ⟨.polynomial 41,[299, 262, 11, 27, 15, 269, 245],⟨areaIndex (1,4,7),true,(41657/250000)⟩⟩, .regular ⟨.polynomial 42,[31, 7, 9, 277, 281, 3, 231],⟨areaIndex (2,4,8),true,(9511/62500)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(9511/62500)⟩, ⟨areaIndex (1,4,7),true,(41657/250000)⟩, ⟨areaIndex (0,2,8),true,(29721/200000)⟩,
   ⟨areaIndex (0,2,9),true,(110427/1000000)⟩, ⟨areaIndex (4,5,8),true,(96133/1000000)⟩, ⟨areaIndex (1,5,8),true,(117717/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(34711/250000)⟩, ⟨areaIndex (0,1,9),true,(22537/200000)⟩, ⟨areaIndex (4,8,9),true,(156759/500000)⟩,
   ⟨areaIndex (4,5,9),true,(340811/1000000)⟩, ⟨areaIndex (2,5,9),true,(328771/1000000)⟩, ⟨areaIndex (2,5,7),true,(307957/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 16,[13, 255, 281, 266, 32, 262, 198],⟨areaIndex (1,7,9),true,(65569/500000)⟩⟩, .regular ⟨.polynomial 19,[288, 7, 255],⟨areaIndex (0,5,9),true,(81211/250000)⟩⟩,
   .regular ⟨.polynomial 48,[280, 7, 6],⟨areaIndex (1,4,5),true,(6137/20000)⟩⟩, .regular ⟨.polynomial 45,[3, 271, 7],⟨areaIndex (2,4,5),true,(341309/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[13],⟨areaIndex (2,5,9),false,(659189/1000000)⟩⟩, .regular ⟨.polynomial 25,[15],⟨areaIndex (4,5,9),false,(671229/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[19],⟨areaIndex (1,2,5),true,(33651/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[245, 279, 287, 27, 31, 9, 299],⟨areaIndex (0,7,8),true,(52071/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[246, 280, 288, 28, 5, 4, 273],⟨areaIndex (4,5,7),true,(154931/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,4, true⟩,[244, 271, 8, 289, 24, 23, 25],⟨areaIndex (0,4,7),true,(179657/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[245, 272, 9, 290, 288, 33, 18],⟨areaIndex (4,7,8),true,(15941/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[245, 15, 16, 289, 31, 282, 22],⟨areaIndex (2,7,8),true,(122007/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(122007/1000000)⟩, ⟨areaIndex (4,7,8),true,(15941/125000)⟩, ⟨areaIndex (0,4,7),true,(179657/500000)⟩,
   ⟨areaIndex (4,5,7),true,(154931/1000000)⟩, ⟨areaIndex (0,7,8),true,(52071/500000)⟩, ⟨areaIndex (1,2,5),true,(33651/100000)⟩,
   ⟨areaIndex (4,5,9),false,(671229/1000000)⟩, ⟨areaIndex (2,5,9),false,(659189/1000000)⟩, ⟨areaIndex (2,4,5),true,(341309/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(6137/20000)⟩, ⟨areaIndex (0,5,9),true,(81211/250000)⟩, ⟨areaIndex (1,7,9),true,(65569/500000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 8,2,9, false⟩,[246, 16, 17, 290, 294, 282, 22],⟨areaIndex (2,8,9),true,(142811/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,2,5, false⟩,[246, 271, 12, 14, 6, 216, 8],⟨areaIndex (2,5,7),false,(597197/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[217, 18, 282, 14, 315, 29, 312],⟨areaIndex (0,1,8),true,(3767/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[1, 271, 3, 283, 289, 280, 279],⟨areaIndex (3,4,8),true,(24393/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[11, 270, 3, 284, 112, 133],⟨areaIndex (3,5,8),true,(149937/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,4,5, false⟩,[12, 271, 4, 285, 13, 26],⟨areaIndex (4,5,8),true,(19247/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[218, 273, 280, 145, 31, 11, 300],⟨areaIndex (1,2,7),true,(150541/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,0,4, false⟩,[13, 274, 277, 10, 309, 259],⟨areaIndex (0,4,7),false,(623363/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,0,9, false⟩,[14, 275, 278, 11, 36, 18],⟨areaIndex (0,7,9),true,(28509/200000)⟩⟩, .support 43 ⟨areaIndex (0,1,4), areaIndex (0,3,4), areaIndex (0,1,3), (1156/625)⟩ [36, 264] ⟨areaIndex (0,1,3),true,(18043/100000)⟩,
   .regular ⟨.polynomial 29,[14, 275],⟨areaIndex (0,4,9),true,(87999/125000)⟩⟩, .regular ⟨.polynomial 31,[8, 312, 301],⟨areaIndex (0,1,4),true,(19159/62500)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(19159/62500)⟩, ⟨areaIndex (0,4,9),true,(87999/125000)⟩, ⟨areaIndex (0,1,3),true,(18043/100000)⟩,
   ⟨areaIndex (0,7,9),true,(28509/200000)⟩, ⟨areaIndex (0,4,7),false,(623363/1000000)⟩, ⟨areaIndex (1,2,7),true,(150541/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(19247/200000)⟩, ⟨areaIndex (3,5,8),true,(149937/1000000)⟩, ⟨areaIndex (3,4,8),true,(24393/200000)⟩,
   ⟨areaIndex (0,1,8),true,(3767/31250)⟩, ⟨areaIndex (2,5,7),false,(597197/1000000)⟩, ⟨areaIndex (2,8,9),true,(142811/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 32,[316, 313, 8],⟨areaIndex (0,3,4),true,(61593/200000)⟩⟩, .regular ⟨.polynomial 34,[6, 305, 297],⟨areaIndex (1,2,3),true,(336541/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[26, 294, 8],⟨areaIndex (2,4,5),true,(341411/1000000)⟩⟩, .regular ⟨.polynomial 35,[295, 15, 283],⟨areaIndex (2,5,7),true,(308007/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[296, 15, 282],⟨areaIndex (2,5,9),true,(328811/1000000)⟩⟩, .regular ⟨.polynomial 37,[20, 287, 284],⟨areaIndex (4,5,9),true,(340931/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[19, 288, 283],⟨areaIndex (4,8,9),true,(39191/125000)⟩⟩, .regular ⟨.polynomial 1,[332, 8, 7, 34, 277],⟨areaIndex (0,1,9),true,(112691/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[321, 11, 9, 24, 12],⟨areaIndex (0,8,9),true,(69439/500000)⟩⟩, .regular ⟨.polynomial 39,[26, 16, 314, 301, 231],⟨areaIndex (1,5,8),true,(117771/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[7, 288, 302, 4, 29],⟨areaIndex (4,5,8),true,(48133/500000)⟩⟩, .regular ⟨.polynomial 7,[3, 305, 12, 317, 268],⟨areaIndex (0,2,9),true,(11043/100000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(11043/100000)⟩, ⟨areaIndex (4,5,8),true,(48133/500000)⟩, ⟨areaIndex (1,5,8),true,(117771/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(69439/500000)⟩, ⟨areaIndex (0,1,9),true,(112691/1000000)⟩, ⟨areaIndex (4,8,9),true,(39191/125000)⟩,
   ⟨areaIndex (4,5,9),true,(340931/1000000)⟩, ⟨areaIndex (2,5,9),true,(328811/1000000)⟩, ⟨areaIndex (2,5,7),true,(308007/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(341411/1000000)⟩, ⟨areaIndex (1,2,3),true,(336541/1000000)⟩, ⟨areaIndex (0,3,4),true,(61593/200000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 40,[10, 323, 132, 21, 29, 328, 272],⟨areaIndex (0,2,8),true,(148621/1000000)⟩⟩, .regular ⟨.polynomial 13,[13, 299, 14, 317, 5, 301, 270],⟨areaIndex (0,3,7),true,(119031/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[339, 302, 12, 28, 16, 309, 285],⟨areaIndex (1,4,7),true,(83323/500000)⟩⟩, .regular ⟨.polynomial 42,[32, 8, 10, 317, 321, 4, 271],⟨areaIndex (2,4,8),true,(1903/12500)⟩⟩,
   .regular ⟨.polynomial 16,[14, 295, 321, 306, 33, 302, 238],⟨areaIndex (1,7,9),true,(65577/500000)⟩⟩, .regular ⟨.polynomial 19,[328, 8, 295],⟨areaIndex (0,5,9),true,(162439/500000)⟩⟩,
   .regular ⟨.polynomial 48,[320, 8, 7],⟨areaIndex (1,4,5),true,(307037/1000000)⟩⟩, .regular ⟨.polynomial 45,[3, 311, 8],⟨areaIndex (2,4,5),true,(170753/500000)⟩⟩,
   .regular ⟨.polynomial 25,[14],⟨areaIndex (2,5,9),false,(659069/1000000)⟩⟩, .regular ⟨.polynomial 25,[16],⟨areaIndex (4,5,9),false,(671189/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[20],⟨areaIndex (1,2,5),true,(336541/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[285, 319, 327, 28, 32, 10, 339],⟨areaIndex (0,7,8),true,(6509/62500)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(6509/62500)⟩, ⟨areaIndex (1,2,5),true,(336541/1000000)⟩, ⟨areaIndex (4,5,9),false,(671189/1000000)⟩,
   ⟨areaIndex (2,5,9),false,(659069/1000000)⟩, ⟨areaIndex (2,4,5),true,(170753/500000)⟩, ⟨areaIndex (1,4,5),true,(307037/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(162439/500000)⟩, ⟨areaIndex (1,7,9),true,(65577/500000)⟩, ⟨areaIndex (2,4,8),true,(1903/12500)⟩,
   ⟨areaIndex (1,4,7),true,(83323/500000)⟩, ⟨areaIndex (0,3,7),true,(119031/1000000)⟩, ⟨areaIndex (0,2,8),true,(148621/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[286, 320, 328, 29, 5, 4, 313],⟨areaIndex (4,5,7),true,(154983/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,4, true⟩,[284, 311, 8, 329, 25, 24, 26],⟨areaIndex (0,4,7),true,(89829/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[285, 312, 9, 330, 328, 34, 19],⟨areaIndex (4,7,8),true,(127531/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[285, 16, 17, 329, 32, 322, 23],⟨areaIndex (2,7,8),true,(15253/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,9, false⟩,[286, 17, 18, 330, 334, 322, 23],⟨areaIndex (2,8,9),true,(71413/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,2,5, false⟩,[286, 311, 12, 14, 6, 256, 8],⟨areaIndex (2,5,7),false,(59717/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[0, 310, 2, 322, 328, 319, 318],⟨areaIndex (3,4,8),true,(60983/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[10, 309, 2, 323, 151, 172],⟨areaIndex (3,5,8),true,(29993/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,4,5, false⟩,[11, 310, 3, 324, 12, 26],⟨areaIndex (4,5,8),true,(96297/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[257, 312, 319, 184, 31, 10, 339],⟨areaIndex (1,2,7),true,(37637/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,0,4, false⟩,[12, 313, 316, 9, 348, 298],⟨areaIndex (0,4,7),false,(155837/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,0,9, false⟩,[13, 314, 317, 10, 36, 17],⟨areaIndex (0,7,9),true,(891/6250)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(891/6250)⟩, ⟨areaIndex (0,4,7),false,(155837/250000)⟩, ⟨areaIndex (1,2,7),true,(37637/250000)⟩,
   ⟨areaIndex (4,5,8),true,(96297/1000000)⟩, ⟨areaIndex (3,5,8),true,(29993/200000)⟩, ⟨areaIndex (3,4,8),true,(60983/500000)⟩,
   ⟨areaIndex (2,5,7),false,(59717/100000)⟩, ⟨areaIndex (2,8,9),true,(71413/500000)⟩, ⟨areaIndex (2,7,8),true,(15253/125000)⟩,
   ⟨areaIndex (4,7,8),true,(127531/1000000)⟩, ⟨areaIndex (0,4,7),true,(89829/250000)⟩, ⟨areaIndex (4,5,7),true,(154983/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 29,[12, 313],⟨areaIndex (0,4,9),true,(351997/500000)⟩⟩, .regular ⟨.polynomial 32,[353, 350, 6],⟨areaIndex (0,3,4),true,(153983/500000)⟩⟩,
   .regular ⟨.polynomial 34,[4, 342, 334],⟨areaIndex (1,2,3),true,(84137/250000)⟩⟩, .regular ⟨.polynomial 46,[23, 331, 6],⟨areaIndex (2,4,5),true,(341537/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[332, 12, 320],⟨areaIndex (2,5,7),true,(38503/125000)⟩⟩, .regular ⟨.polynomial 36,[333, 12, 319],⟨areaIndex (2,5,9),true,(164413/500000)⟩⟩,
   .regular ⟨.polynomial 37,[17, 324, 321],⟨areaIndex (4,5,9),true,(340983/1000000)⟩⟩, .regular ⟨.polynomial 38,[16, 325, 320],⟨areaIndex (4,8,9),true,(313531/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[369, 7, 44, 32, 314],⟨areaIndex (0,1,9),true,(112693/1000000)⟩⟩, .regular ⟨.polynomial 44,[358, 9, 8, 21, 10],⟨areaIndex (0,8,9),true,(69443/500000)⟩⟩,
   .regular ⟨.polynomial 4,[7, 335, 351, 344, 268],⟨areaIndex (1,3,4),true,(220937/1000000)⟩⟩, .regular ⟨.polynomial 39,[24, 15, 352, 339, 269],⟨areaIndex (1,5,8),true,(117787/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(117787/1000000)⟩, ⟨areaIndex (1,3,4),true,(220937/1000000)⟩, ⟨areaIndex (0,8,9),true,(69443/500000)⟩,
   ⟨areaIndex (0,1,9),true,(112693/1000000)⟩, ⟨areaIndex (4,8,9),true,(313531/1000000)⟩, ⟨areaIndex (4,5,9),true,(340983/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(164413/500000)⟩, ⟨areaIndex (2,5,7),true,(38503/125000)⟩, ⟨areaIndex (2,4,5),true,(341537/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(84137/250000)⟩, ⟨areaIndex (0,3,4),true,(153983/500000)⟩, ⟨areaIndex (0,4,9),true,(351997/500000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 47,[8, 326, 340, 5, 27],⟨areaIndex (4,5,8),true,(96309/1000000)⟩⟩, .regular ⟨.polynomial 7,[4, 343, 12, 355, 306],⟨areaIndex (0,2,9),true,(110431/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[375, 338, 11, 24, 52, 345, 321],⟨areaIndex (1,4,7),true,(166649/1000000)⟩⟩, .regular ⟨.polynomial 42,[28, 7, 9, 353, 357, 2, 307],⟨areaIndex (2,4,8),true,(152257/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[13, 331, 357, 342, 29, 338, 274],⟨areaIndex (1,7,9),true,(65579/500000)⟩⟩, .regular ⟨.polynomial 19,[364, 7, 331],⟨areaIndex (0,5,9),true,(162443/500000)⟩⟩,
   .regular ⟨.polynomial 48,[356, 6, 5],⟨areaIndex (1,4,5),true,(38387/125000)⟩⟩, .regular ⟨.polynomial 45,[3, 347, 6],⟨areaIndex (2,4,5),true,(170783/500000)⟩⟩,
   .regular ⟨.polynomial 49,[18],⟨areaIndex (0,1,3),false,(346017/500000)⟩⟩, .regular ⟨.polynomial 25,[14],⟨areaIndex (2,5,9),false,(659017/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[16],⟨areaIndex (4,5,9),false,(335587/500000)⟩⟩, .regular ⟨.polynomial 27,[20],⟨areaIndex (1,2,5),true,(84137/250000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(84137/250000)⟩, ⟨areaIndex (4,5,9),false,(335587/500000)⟩, ⟨areaIndex (2,5,9),false,(659017/1000000)⟩,
   ⟨areaIndex (0,1,3),false,(346017/500000)⟩, ⟨areaIndex (2,4,5),true,(170783/500000)⟩, ⟨areaIndex (1,4,5),true,(38387/125000)⟩,
   ⟨areaIndex (0,5,9),true,(162443/500000)⟩, ⟨areaIndex (1,7,9),true,(65579/500000)⟩, ⟨areaIndex (2,4,8),true,(152257/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(166649/1000000)⟩, ⟨areaIndex (0,2,9),true,(110431/1000000)⟩, ⟨areaIndex (4,5,8),true,(96309/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,0,1, true⟩,[322, 356, 364, 26, 336, 3],⟨areaIndex (0,1,7),false,(575601/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[323, 357, 365, 27, 6, 5, 350],⟨areaIndex (4,5,7),true,(154999/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,4, true⟩,[321, 348, 9, 366, 62, 24, 25],⟨areaIndex (0,4,7),true,(359317/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[322, 349, 10, 367, 365, 32, 19],⟨areaIndex (4,7,8),true,(31883/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[322, 15, 16, 366, 30, 359, 23],⟨areaIndex (2,7,8),true,(12203/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,9, false⟩,[323, 16, 17, 367, 371, 359, 23],⟨areaIndex (2,8,9),true,(142831/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,2,5, false⟩,[323, 348, 13, 15, 6, 293, 8],⟨areaIndex (2,5,7),false,(597159/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[0, 347, 2, 359, 365, 356, 355],⟨areaIndex (3,4,8),true,(121967/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[10, 346, 2, 360, 188, 209],⟨areaIndex (3,5,8),true,(149977/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,4,5, false⟩,[11, 347, 3, 361, 13, 26],⟨areaIndex (4,5,8),true,(301/3125)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[294, 349, 356, 221, 31, 10, 376],⟨areaIndex (1,2,7),true,(3011/20000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,0,4, false⟩,[12, 350, 353, 9, 385, 335],⟨areaIndex (0,4,7),false,(311671/500000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,4,7),false,(311671/500000)⟩, ⟨areaIndex (1,2,7),true,(3011/20000)⟩, ⟨areaIndex (4,5,8),true,(301/3125)⟩,
   ⟨areaIndex (3,5,8),true,(149977/1000000)⟩, ⟨areaIndex (3,4,8),true,(121967/1000000)⟩, ⟨areaIndex (2,5,7),false,(597159/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(142831/1000000)⟩, ⟨areaIndex (2,7,8),true,(12203/100000)⟩, ⟨areaIndex (4,7,8),true,(31883/250000)⟩,
   ⟨areaIndex (0,4,7),true,(359317/1000000)⟩, ⟨areaIndex (4,5,7),true,(154999/1000000)⟩, ⟨areaIndex (0,1,7),false,(575601/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,9), 7,0,9, false⟩,[13, 351, 354, 10, 35, 18],⟨areaIndex (0,7,9),true,(35641/250000)⟩⟩, .regular ⟨.polynomial 32,[389, 386, 5],⟨areaIndex (0,3,4),true,(307967/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[3, 378, 370],⟨areaIndex (1,2,3),true,(6731/20000)⟩⟩, .regular ⟨.polynomial 46,[23, 367, 5],⟨areaIndex (2,4,5),true,(341577/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[368, 11, 356],⟨areaIndex (2,5,7),true,(30803/100000)⟩⟩, .regular ⟨.polynomial 36,[369, 11, 355],⟨areaIndex (2,5,9),true,(328831/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[16, 360, 357],⟨areaIndex (4,5,9),true,(340999/1000000)⟩⟩, .regular ⟨.polynomial 38,[15, 361, 356],⟨areaIndex (4,8,9),true,(78383/250000)⟩⟩,
   .regular ⟨.polynomial 44,[393, 7, 43, 56, 8],⟨areaIndex (0,8,9),true,(17361/125000)⟩⟩, .regular ⟨.polynomial 39,[21, 12, 386, 373, 303],⟨areaIndex (1,5,8),true,(3681/31250)⟩⟩,
   .regular ⟨.polynomial 47,[6, 360, 374, 3, 24],⟨areaIndex (4,5,8),true,(24081/250000)⟩⟩, .regular ⟨.polynomial 40,[8, 394, 203, 92, 23, 399, 343],⟨areaIndex (0,2,8),true,(1189/8000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(1189/8000)⟩, ⟨areaIndex (4,5,8),true,(24081/250000)⟩, ⟨areaIndex (1,5,8),true,(3681/31250)⟩,
   ⟨areaIndex (0,8,9),true,(17361/125000)⟩, ⟨areaIndex (4,8,9),true,(78383/250000)⟩, ⟨areaIndex (4,5,9),true,(340999/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(328831/1000000)⟩, ⟨areaIndex (2,5,7),true,(30803/100000)⟩, ⟨areaIndex (2,4,5),true,(341577/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(6731/20000)⟩, ⟨areaIndex (0,3,4),true,(307967/1000000)⟩, ⟨areaIndex (0,7,9),true,(35641/250000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 41,[409, 372, 9, 21, 86, 379, 355],⟨areaIndex (1,4,7),true,(3333/20000)⟩⟩, .regular ⟨.polynomial 42,[25, 5, 7, 387, 391, 2, 341],⟨areaIndex (2,4,8),true,(76131/500000)⟩⟩,
   .regular ⟨.polynomial 16,[11, 365, 391, 376, 26, 372, 308],⟨areaIndex (1,7,9),true,(131159/1000000)⟩⟩, .regular ⟨.polynomial 50,[400, 351, 7],⟨areaIndex (0,8,9),false,(94721/200000)⟩⟩,
   .regular ⟨.polynomial 19,[399, 7, 366],⟨areaIndex (0,5,9),true,(40611/125000)⟩⟩, .regular ⟨.polynomial 51,[393, 2, 375],⟨areaIndex (1,3,9),true,(317159/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[392, 8, 7],⟨areaIndex (1,4,5),true,(76779/250000)⟩⟩, .regular ⟨.polynomial 52,[6, 4, 373],⟨areaIndex (1,4,9),true,(390809/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[6, 384, 9],⟨areaIndex (2,4,5),true,(170793/500000)⟩⟩, .regular ⟨.polynomial 25,[14],⟨areaIndex (2,5,9),false,(659001/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[16],⟨areaIndex (4,5,9),false,(671169/1000000)⟩⟩, .regular ⟨.polynomial 27,[20],⟨areaIndex (1,2,5),true,(6731/20000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(6731/20000)⟩, ⟨areaIndex (4,5,9),false,(671169/1000000)⟩, ⟨areaIndex (2,5,9),false,(659001/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(170793/500000)⟩, ⟨areaIndex (1,4,9),true,(390809/1000000)⟩, ⟨areaIndex (1,4,5),true,(76779/250000)⟩,
   ⟨areaIndex (1,3,9),true,(317159/1000000)⟩, ⟨areaIndex (0,5,9),true,(40611/125000)⟩, ⟨areaIndex (0,8,9),false,(94721/200000)⟩,
   ⟨areaIndex (1,7,9),true,(131159/1000000)⟩, ⟨areaIndex (2,4,8),true,(76131/500000)⟩, ⟨areaIndex (1,4,7),true,(3333/20000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 53,[3],⟨areaIndex (2,3,4),false,(329207/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,9, true⟩,[361, 379, 24, 34, 369, 354],⟨areaIndex (1,7,9),false,(495497/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,0,2, true⟩,[362, 18, 17, 411, 368, 366],⟨areaIndex (0,2,8),false,(269401/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[361, 395, 403, 28, 108, 15, 415],⟨areaIndex (0,7,8),true,(20829/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[362, 396, 404, 29, 9, 7, 389],⟨areaIndex (4,5,7),true,(38751/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[359, 18, 19, 403, 26, 399, 221],⟨areaIndex (2,3,8),true,(20623/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[360, 19, 20, 404, 31, 397, 25],⟨areaIndex (2,7,8),true,(7627/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,9, false⟩,[361, 20, 21, 405, 409, 397, 25],⟨areaIndex (2,8,9),true,(142833/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[7, 392, 399, 400, 8, 409, 13],⟨areaIndex (1,5,7),true,(353499/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[11, 383, 1, 397, 225, 246],⟨areaIndex (3,5,8),true,(7499/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,4,5, false⟩,[12, 384, 2, 398, 13, 27],⟨areaIndex (4,5,8),true,(12041/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,4,9, false⟩,[13, 385, 3, 399, 361, 12],⟨areaIndex (4,8,9),false,(143407/250000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (4,8,9),false,(143407/250000)⟩, ⟨areaIndex (4,5,8),true,(12041/125000)⟩, ⟨areaIndex (3,5,8),true,(7499/50000)⟩,
   ⟨areaIndex (1,5,7),true,(353499/1000000)⟩, ⟨areaIndex (2,8,9),true,(142833/1000000)⟩, ⟨areaIndex (2,7,8),true,(7627/62500)⟩,
   ⟨areaIndex (2,3,8),true,(20623/62500)⟩, ⟨areaIndex (4,5,7),true,(38751/250000)⟩, ⟨areaIndex (0,7,8),true,(20829/200000)⟩,
   ⟨areaIndex (0,2,8),false,(269401/500000)⟩, ⟨areaIndex (1,7,9),false,(495497/1000000)⟩, ⟨areaIndex (2,3,4),false,(329207/500000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,9), 7,0,4, false⟩,[13, 387, 390, 7, 422, 372],⟨areaIndex (0,4,7),false,(31167/50000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,0,9, false⟩,[14, 388, 391, 8, 72, 20],⟨areaIndex (0,7,9),true,(71283/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,0,1, false⟩,[2, 387, 392, 46, 110, 119, 65],⟨areaIndex (0,1,7),true,(72697/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,1,4, false⟩,[3, 388, 393, 47, 413, 368],⟨areaIndex (1,4,7),false,(11559/20000)⟩⟩,
   .regular ⟨.polynomial 29,[12, 389],⟨areaIndex (0,4,9),true,(140799/200000)⟩⟩, .regular ⟨.polynomial 54,[429, 424, 7],⟨areaIndex (0,3,5),true,(16799/50000)⟩⟩,
   .regular ⟨.polynomial 33,[100, 4, 400],⟨areaIndex (0,3,9),true,(354597/1000000)⟩⟩, .regular ⟨.polynomial 46,[29, 407, 8],⟨areaIndex (2,4,5),true,(34159/100000)⟩⟩,
   .regular ⟨.polynomial 35,[408, 13, 396],⟨areaIndex (2,5,7),true,(4813/15625)⟩⟩, .regular ⟨.polynomial 36,[409, 13, 395],⟨areaIndex (2,5,9),true,(328833/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[17, 400, 397],⟨areaIndex (4,5,9),true,(85251/250000)⟩⟩, .regular ⟨.polynomial 44,[432, 9, 6, 19, 10],⟨areaIndex (0,8,9),true,(13889/100000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(13889/100000)⟩, ⟨areaIndex (4,5,9),true,(85251/250000)⟩, ⟨areaIndex (2,5,9),true,(328833/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(4813/15625)⟩, ⟨areaIndex (2,4,5),true,(34159/100000)⟩, ⟨areaIndex (0,3,9),true,(354597/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(16799/50000)⟩, ⟨areaIndex (0,4,9),true,(140799/200000)⟩, ⟨areaIndex (1,4,7),false,(11559/20000)⟩,
   ⟨areaIndex (0,1,7),true,(72697/500000)⟩, ⟨areaIndex (0,7,9),true,(71283/500000)⟩, ⟨areaIndex (0,4,7),false,(31167/50000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 55,[442, 240, 6, 24, 380],⟨areaIndex (0,2,5),true,(180087/1000000)⟩⟩, .regular ⟨.polynomial 39,[25, 15, 426, 413, 343],⟨areaIndex (1,5,8),true,(58897/500000)⟩⟩,
   .regular ⟨.polynomial 47,[6, 400, 414, 3, 28],⟨areaIndex (4,5,8),true,(96329/1000000)⟩⟩, .regular ⟨.polynomial 56,[76, 415, 55, 27, 425, 243, 350],⟨areaIndex (1,3,8),true,(2199/12500)⟩⟩,
   .regular ⟨.polynomial 57,[426, 6, 44, 28, 32, 416, 351],⟨areaIndex (1,8,9),true,(29897/125000)⟩⟩, .regular ⟨.polynomial 12,[125, 415, 12, 54, 80, 420, 382],⟨areaIndex (0,2,7),true,(82599/500000)⟩⟩,
   .regular ⟨.polynomial 42,[30, 46, 8, 428, 432, 3, 382],⟨areaIndex (2,4,8),true,(152263/1000000)⟩⟩, .regular ⟨.polynomial 58,[1, 113, 423],⟨areaIndex (0,2,3),true,(377229/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[439, 8, 406],⟨areaIndex (0,5,9),true,(32489/100000)⟩⟩, .regular ⟨.polynomial 48,[431, 7, 6],⟨areaIndex (1,4,5),true,(307123/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[8, 5, 408],⟨areaIndex (1,5,9),true,(44997/100000)⟩⟩, .regular ⟨.polynomial 45,[4, 423, 8],⟨areaIndex (2,4,5),true,(42699/125000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(42699/125000)⟩, ⟨areaIndex (1,5,9),true,(44997/100000)⟩, ⟨areaIndex (1,4,5),true,(307123/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(32489/100000)⟩, ⟨areaIndex (0,2,3),true,(377229/1000000)⟩, ⟨areaIndex (2,4,8),true,(152263/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(82599/500000)⟩, ⟨areaIndex (1,8,9),true,(29897/125000)⟩, ⟨areaIndex (1,3,8),true,(2199/12500)⟩,
   ⟨areaIndex (4,5,8),true,(96329/1000000)⟩, ⟨areaIndex (1,5,8),true,(58897/500000)⟩, ⟨areaIndex (0,2,5),true,(180087/1000000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 25,[13],⟨areaIndex (2,5,9),false,(164749/250000)⟩⟩, .regular ⟨.polynomial 25,[15],⟨areaIndex (4,5,9),false,(671167/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[400, 28, 445, 450, 23, 438, 29],⟨areaIndex (1,7,8),true,(129453/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,7, true⟩,[26, 71, 35, 448, 74, 23],⟨areaIndex (1,7,8),false,(245621/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[398, 432, 440, 65, 6, 4, 425],⟨areaIndex (4,5,7),true,(77503/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,9, false⟩,[395, 14, 15, 439, 443, 431, 19],⟨areaIndex (2,8,9),true,(71417/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,3, false⟩,[360, 289, 21, 434, 409, 24],⟨areaIndex (0,3,7),false,(455467/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,5,9, false⟩,[361, 33, 431, 37, 6, 280],⟨areaIndex (5,8,9),false,(314643/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,2,9, true⟩,[7, 418, 2, 432, 7],⟨areaIndex (2,8,9),false,(118249/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,4,5, false⟩,[8, 419, 3, 433, 9, 22],⟨areaIndex (4,5,8),true,(9633/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,4,9, false⟩,[9, 420, 4, 434, 396, 8],⟨areaIndex (4,8,9),false,(286813/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,0,9, false⟩,[9, 422, 425, 6, 30, 14],⟨areaIndex (0,7,9),true,(142567/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(142567/1000000)⟩, ⟨areaIndex (4,8,9),false,(286813/500000)⟩, ⟨areaIndex (4,5,8),true,(9633/100000)⟩,
   ⟨areaIndex (2,8,9),false,(118249/250000)⟩, ⟨areaIndex (5,8,9),false,(314643/1000000)⟩, ⟨areaIndex (0,3,7),false,(455467/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(71417/500000)⟩, ⟨areaIndex (4,5,7),true,(77503/500000)⟩, ⟨areaIndex (1,7,8),false,(245621/500000)⟩,
   ⟨areaIndex (1,7,8),true,(129453/1000000)⟩, ⟨areaIndex (4,5,9),false,(671167/1000000)⟩, ⟨areaIndex (2,5,9),false,(164749/250000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(19159/62500)⟩, ⟨areaIndex (0,1,4),false,(35969232139/50000000000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,5),false,(177093245907/500000000000)⟩, ⟨areaIndex (0,1,8),true,(3767/31250)⟩,
   ⟨areaIndex (0,1,9),true,(112693/1000000)⟩, ⟨areaIndex (0,2,3),true,(377229/1000000)⟩, ⟨areaIndex (0,2,3),false,(43911278973/50000000000)⟩,
   ⟨areaIndex (0,2,5),true,(180087/1000000)⟩, ⟨areaIndex (0,2,8),false,(269401/500000)⟩, ⟨areaIndex (0,2,9),true,(110431/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(307967/1000000)⟩, ⟨areaIndex (0,3,4),false,(190232986689/250000000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩,
   ⟨areaIndex (0,3,7),false,(455467/1000000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(354597/1000000)⟩,
   ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(140799/200000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(32489/100000)⟩, ⟨areaIndex (0,5,9),false,(880137/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(142567/1000000)⟩, ⟨areaIndex (0,8,9),true,(13889/100000)⟩, ⟨areaIndex (0,8,9),false,(94721/200000)⟩,
   ⟨areaIndex (1,2,3),true,(6731/20000)⟩, ⟨areaIndex (1,2,5),true,(6731/20000)⟩, ⟨areaIndex (1,2,5),false,(387941/500000)⟩,
   ⟨areaIndex (1,2,7),true,(3011/20000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,8),true,(2199/12500)⟩, ⟨areaIndex (1,3,9),true,(317159/1000000)⟩,
   ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,9),true,(390809/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(58897/500000)⟩, ⟨areaIndex (1,5,9),true,(44997/100000)⟩, ⟨areaIndex (1,5,9),false,(95268647881/100000000000)⟩,
   ⟨areaIndex (1,7,8),true,(129453/1000000)⟩, ⟨areaIndex (1,7,8),false,(245621/500000)⟩, ⟨areaIndex (1,7,9),false,(495497/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(29897/125000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,8),true,(20623/62500)⟩, ⟨areaIndex (2,4,5),true,(42699/125000)⟩, ⟨areaIndex (2,4,5),false,(721/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(152263/1000000)⟩, ⟨areaIndex (2,4,9),true,(279/1000)⟩,
   ⟨areaIndex (2,5,7),true,(4813/15625)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(328833/1000000)⟩,
   ⟨areaIndex (2,5,9),false,(164749/250000)⟩, ⟨areaIndex (2,7,8),true,(7627/62500)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,8,9),true,(71417/500000)⟩, ⟨areaIndex (2,8,9),false,(118249/250000)⟩, ⟨areaIndex (3,4,8),true,(121967/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(180613/500000)⟩, ⟨areaIndex (3,5,9),false,(787137/1000000)⟩, ⟨areaIndex (3,7,8),false,(6143/20000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(77503/500000)⟩, ⟨areaIndex (4,5,8),true,(9633/100000)⟩,
   ⟨areaIndex (4,5,9),true,(85251/250000)⟩, ⟨areaIndex (4,5,9),false,(671167/1000000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩,
   ⟨areaIndex (4,8,9),true,(78383/250000)⟩, ⟨areaIndex (4,8,9),false,(286813/500000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),false,(314643/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩]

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
  have hsub : exported.all (state32.contains) = true := by decide +kernel
  intro e he
  exact hb33 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmmmpppmpStage1
