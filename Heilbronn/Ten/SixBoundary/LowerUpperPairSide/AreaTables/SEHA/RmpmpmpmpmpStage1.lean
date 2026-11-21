module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage SE_HA/rmpmpmpmpmp-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmpmpmpmpStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(256813/500000)), ((21139/200000),(510329/1000000)), ((222839/500000),(881577/1000000)), ((474247/1000000),(907/1000)), ((21139/200000),(263643/500000)), ((130339/250000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((829/2000),(86881/100000)), ((60071/200000),(187353/250000)), ((39739/200000),(63251/100000)), ((148181/500000),(816667/1000000)), ((816039/1000000),(1)), ((119863/1000000),(136341/250000))]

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
   Bracket.fact (2,4,8) true, Bracket.fact (1,4,8) false, Bracket.fact (4,7,9) true,
   Bracket.fact (5,7,9) false, Bracket.fact (5,8,9) true, Bracket.fact (0,4,7) false,
   Bracket.fact (1,3,8) true, Bracket.fact (1,4,7) false, Bracket.fact (4,8,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(345172818999/500000000000)⟩, ⟨areaIndex (2,3,9),false,(218163678057/500000000000)⟩, ⟨areaIndex (2,3,5),false,(479275973/500000000)⟩,
   ⟨areaIndex (1,5,9),false,(47597362399/50000000000)⟩, ⟨areaIndex (1,4,9),false,(178861/200000)⟩, ⟨areaIndex (1,4,5),false,(263643/500000)⟩,
   ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,3,4),false,(178861/200000)⟩,
   ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,5,9),false,(880137/1000000)⟩,
   ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,2,3),false,(430207735399/500000000000)⟩,
   ⟨areaIndex (0,1,3),false,(357188080023/500000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(279/1000)⟩,
   ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(279/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(279/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(279/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,7),true,(279/1000)⟩, ⟨areaIndex (2,4,9),true,(279/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,8),true,(279/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (1,4,9),true,(347/500)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩,
   ⟨areaIndex (1,3,8),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩,
   ⟨areaIndex (1,3,4),true,(347/500)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩,
   ⟨areaIndex (1,2,3),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(279/1000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(279/1000)⟩, ⟨areaIndex (0,4,9),true,(347/500)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,1,9),true,(97812882657/1000000000000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(21139/200000)⟩, ⟨areaIndex (0,1,3),true,(279/1000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (345172818999/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,9) false false
      [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3])] (218163678057/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (479275973/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (47597362399/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (263643/500000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (430207735399/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (357188080023/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,9) true true
      [((-1),[1, 13]), ((1),[0, 1]), ((-1),[0, 12])] (97812882657/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (1,3,4) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (1,4,9) 8

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨1,2,3,4,9⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨3,0,1,5,7⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨4,0,1,5,9⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨4,0,1,8,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨4,1,3,8,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨8,1,2,3,4⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨9,0,4,5,7⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 0 1 2 3 5 7

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 0 3 1 4 8 9

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 0 3 4 5 7 9

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 1 4 0 3 8 9

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 1 4 3 5 8 9

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 2 9 1 3 4 8

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 7 8 0 1 4 9

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .affine (0,1,3,7)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (0,3,4,8)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (0,3,5,8)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (0,3,7,9)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (0,5,8,9)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (1,2,4,8)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (1,3,7,8)

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .affine (2,5,8,9)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (4,5,7,9)

def clause25 : Clause := [(relation25.index facts false).getD []]

def terms26 : SignedPoly := [((1),[]), ((-1),[(0,1,3)]), ((-1),[(0,3,4)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms27 : SignedPoly := [((1),[]), ((-1),[(0,1,4)]), ((-1),[(1,3,4)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms27,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms28 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms29 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms30 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,4,9)]), ((-1),[(4,5,9)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms31 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

def clause31 : Clause := [(terms31.index facts).getD []]

theorem clause31_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause31).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms31 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms31,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms32 : SignedPoly := [((-1),[(0,3,9),(0,1,3)]), ((1023/1000),[(0,3,9)]), ((-1023/1000),[(1,3,9)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 9) (c := 2) (d := 1) (e := 0) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms33 : SignedPoly := [((1),[(0,5,9),(2,5,9)]), ((1023/1000),[(0,5,9)]), ((1023/1000),[(0,2,5)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 0) (c := 1) (d := 2) (e := 9) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms34 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms34 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms34,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms35 : SignedPoly := [((-10137/20000),[]), ((-1),[(1,4,9)]), ((-1),[(1,7,8)]), ((-1),[(7,8,9)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 1 9 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation36 : Relation := .fan (0,1,3) 7

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .fan (0,3,5) 8

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .fan (0,3,9) 7

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .fan (0,5,7) 8

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .fan (1,2,4) 8

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .fan (1,5,9) 8

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .fan (2,5,9) 8

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .fan (4,5,9) 7

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .plucker ⟨0,4,7,8,9⟩

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .plucker ⟨9,0,4,7,8⟩

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .six 0 3 4 7 8 9

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .six 1 4 3 5 7 8

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .six 2 7 0 1 3 5

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .six 3 7 1 4 8 9

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .six 5 9 1 3 7 8

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .affine (0,2,3,7)

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .affine (4,7,8,9)

def clause52 : Clause := [(relation52.index facts true).getD []]

def terms53 : SignedPoly := [((1),[(0,5,7),(2,5,7)]), ((1023/1000),[(0,5,7)]), ((1023/1000),[(0,2,5)])]

def clause53 : Clause := [(terms53.index facts).getD []]

theorem clause53_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause53).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms53 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 0) (c := 1) (d := 2) (e := 7) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms53,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation54 : Relation := .fan (0,3,4) 8

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .plucker ⟨1,0,2,4,5⟩

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .plucker ⟨4,0,1,3,5⟩

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .plucker ⟨7,3,4,8,9⟩

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .six 0 3 1 2 4 8

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .six 0 3 1 4 5 8

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .six 0 3 1 4 7 8

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .six 7 9 1 3 4 8

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .affine (1,4,7,8)

def clause62 : Clause := [(relation62.index facts false).getD []]

def relation63 : Relation := .affine (1,4,7,9)

def clause63 : Clause := [(relation63.index facts true).getD []]

def terms64 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,4)]), ((1),[(3,7,8)]), ((1),[(4,7,8)])]

def clause64 : Clause := [(terms64.index facts).getD []]

theorem clause64_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause64).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms64 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 1 3 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms64,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation65 : Relation := .plucker ⟨1,0,3,4,5⟩

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .affine (1,4,8,9)

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .plucker ⟨1,0,2,4,9⟩

def clause67 : Clause := [(relation67.index facts false).getD []]

def relation68 : Relation := .plucker ⟨0,1,4,5,9⟩

def clause68 : Clause := [(relation68.index facts false).getD []]

def relation69 : Relation := .plucker ⟨3,0,1,4,5⟩

def clause69 : Clause := [(relation69.index facts false).getD []]

def relation70 : Relation := .affine (1,5,7,8)

def clause70 : Clause := [(relation70.index facts false).getD []]

def relation71 : Relation := .affine (1,5,8,9)

def clause71 : Clause := [(relation71.index facts true).getD []]

def relation72 : Relation := .affine (3,5,7,9)

def clause72 : Clause := [(relation72.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   clause26_holds S hbox hs,
   clause27_holds S hbox hs,
   clause28_holds S hbox hs,
   clause29_holds S hbox hs,
   clause30_holds S hbox hs,
   clause31_holds S hbox hs,
   clause32_holds S hs,
   clause33_holds S hs,
   clause34_holds S hs,
   clause35_holds S hs,
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   clause53_holds S hs,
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
   clause64_holds S hs,
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[8, 45, 43],⟨areaIndex (3,4,8),false,(104461/200000)⟩⟩, .regular ⟨.polynomial 1,[5, 44, 21],⟨areaIndex (1,8,9),false,(104461/200000)⟩⟩,
   .regular ⟨.polynomial 2,[68, 49, 65, 53, 17],⟨areaIndex (1,2,5),true,(51227/500000)⟩⟩, .regular ⟨.polynomial 3,[53, 47, 52, 51, 7],⟨areaIndex (1,2,3),true,(101183/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[65, 50, 64, 51, 19],⟨areaIndex (3,5,7),true,(31667/250000)⟩⟩, .regular ⟨.polynomial 5,[69, 28, 62, 47, 17],⟨areaIndex (1,4,5),true,(26709/250000)⟩⟩,
   .regular ⟨.polynomial 6,[70, 26, 62, 49, 10],⟨areaIndex (0,4,8),true,(13143/125000)⟩⟩, .regular ⟨.polynomial 7,[55, 27, 50, 36, 11],⟨areaIndex (3,4,8),true,(226181/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[53, 43, 51, 47, 7],⟨areaIndex (1,2,8),true,(19871/200000)⟩⟩, .regular ⟨.polynomial 9,[65, 27, 62, 30, 9],⟨areaIndex (0,7,9),true,(131077/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[5, 76, 43, 75, 50, 73, 12],⟨areaIndex (0,1,7),true,(102519/1000000)⟩⟩, .regular ⟨.polynomial 11,[54, 69, 31, 76, 53, 70, 9],⟨areaIndex (0,3,4),true,(161141/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(161141/500000)⟩, ⟨areaIndex (0,1,7),true,(102519/1000000)⟩, ⟨areaIndex (0,7,9),true,(131077/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(19871/200000)⟩, ⟨areaIndex (3,4,8),true,(226181/1000000)⟩, ⟨areaIndex (0,4,8),true,(13143/125000)⟩,
   ⟨areaIndex (1,4,5),true,(26709/250000)⟩, ⟨areaIndex (3,5,7),true,(31667/250000)⟩, ⟨areaIndex (1,2,3),true,(101183/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(51227/500000)⟩, ⟨areaIndex (1,8,9),false,(104461/200000)⟩, ⟨areaIndex (3,4,8),false,(104461/200000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[30, 0, 33, 73, 35, 72, 25],⟨areaIndex (4,5,7),true,(20801/200000)⟩⟩, .regular ⟨.polynomial 13,[72, 55, 38, 77, 71, 56, 21],⟨areaIndex (0,8,9),true,(134157/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[31, 62, 39, 8, 42, 57, 18],⟨areaIndex (3,5,8),true,(134513/1000000)⟩⟩, .regular ⟨.polynomial 15,[7, 64, 58, 53, 60, 49, 23],⟨areaIndex (2,8,9),true,(15029/125000)⟩⟩,
   .regular ⟨.polynomial 16,[80, 32, 58, 68, 78, 38, 28],⟨areaIndex (1,7,8),true,(18967/200000)⟩⟩, .regular ⟨.polynomial 17,[6, 77, 63],⟨areaIndex (0,1,3),true,(288519/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[77, 11, 10],⟨areaIndex (0,3,4),true,(16973/40000)⟩⟩, .regular ⟨.polynomial 19,[78, 73, 4],⟨areaIndex (0,3,5),true,(320513/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[80, 10, 46],⟨areaIndex (0,3,9),true,(317077/1000000)⟩⟩, .regular ⟨.polynomial 21,[75, 7, 38],⟨areaIndex (0,5,9),true,(320157/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[13, 65, 57],⟨areaIndex (1,2,4),true,(57071/200000)⟩⟩, .regular ⟨.polynomial 23,[69, 6, 50],⟨areaIndex (1,3,8),true,(56167/200000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(56167/200000)⟩, ⟨areaIndex (1,2,4),true,(57071/200000)⟩, ⟨areaIndex (0,5,9),true,(320157/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(317077/1000000)⟩, ⟨areaIndex (0,3,5),true,(320513/1000000)⟩, ⟨areaIndex (0,3,4),true,(16973/40000)⟩,
   ⟨areaIndex (0,1,3),true,(288519/1000000)⟩, ⟨areaIndex (1,7,8),true,(18967/200000)⟩, ⟨areaIndex (2,8,9),true,(15029/125000)⟩,
   ⟨areaIndex (3,5,8),true,(134513/1000000)⟩, ⟨areaIndex (0,8,9),true,(134157/1000000)⟩, ⟨areaIndex (4,5,7),true,(20801/200000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[56, 8, 41],⟨areaIndex (2,5,9),true,(38279/125000)⟩⟩, .regular ⟨.polynomial 25,[12, 46, 43],⟨areaIndex (4,5,9),true,(58001/200000)⟩⟩,
   .regular ⟨.polynomial 26,[7],⟨areaIndex (0,1,3),false,(23027/40000)⟩⟩, .regular ⟨.polynomial 26,[9],⟨areaIndex (0,3,4),false,(711481/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[76],⟨areaIndex (0,1,4),false,(153/500)⟩⟩, .regular ⟨.polynomial 28,[66],⟨areaIndex (2,4,9),false,(721/1000)⟩⟩,
   .regular ⟨.polynomial 29,[4],⟨areaIndex (2,5,9),false,(141999/200000)⟩⟩, .regular ⟨.polynomial 30,[5],⟨areaIndex (3,4,9),false,(147533/250000)⟩⟩,
   .regular ⟨.polynomial 31,[62],⟨areaIndex (3,5,9),false,(787137/1000000)⟩⟩, .support 32 ⟨areaIndex (0,3,9), areaIndex (0,1,3), areaIndex (1,3,9), (1023/1000)⟩ [12, 6] ⟨areaIndex (1,3,9),true,(138647/1000000)⟩,
   .support 33 ⟨areaIndex (0,5,9), areaIndex (2,5,9), areaIndex (0,2,5), (1023/1000)⟩ [12, 3] ⟨areaIndex (0,2,5),true,(97957/1000000)⟩, .regular ⟨.polynomial 34,[65],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (0,2,5),true,(97957/1000000)⟩, ⟨areaIndex (1,3,9),true,(138647/1000000)⟩,
   ⟨areaIndex (3,5,9),false,(787137/1000000)⟩, ⟨areaIndex (3,4,9),false,(147533/250000)⟩, ⟨areaIndex (2,5,9),false,(141999/200000)⟩,
   ⟨areaIndex (2,4,9),false,(721/1000)⟩, ⟨areaIndex (0,1,4),false,(153/500)⟩, ⟨areaIndex (0,3,4),false,(711481/1000000)⟩,
   ⟨areaIndex (0,1,3),false,(23027/40000)⟩, ⟨areaIndex (4,5,9),true,(58001/200000)⟩, ⟨areaIndex (2,5,9),true,(38279/125000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 34,[77],⟨areaIndex (3,4,5),false,(153/500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,4, false⟩,[10, 83, 97, 26, 8, 9],⟨areaIndex (0,4,7),false,(531037/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,1,4, false⟩,[11, 84, 98, 27, 102, 46],⟨areaIndex (1,4,7),false,(294141/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,5, false⟩,[12, 85, 99, 28, 4, 36, 3],⟨areaIndex (2,5,7),false,(581573/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[13, 86, 100, 29, 20, 87],⟨areaIndex (3,5,7),true,(81947/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[54, 67, 31, 101, 107, 37, 90],⟨areaIndex (1,2,7),true,(47181/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,0,9, false⟩,[4, 64, 94, 35, 98, 32],⟨areaIndex (0,8,9),true,(36873/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,2, false⟩,[5, 65, 95, 36, 109, 20, 1],⟨areaIndex (1,2,8),true,(31739/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,1,5, true⟩,[52, 36, 87, 20, 91, 38],⟨areaIndex (1,5,8),true,(105719/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,1,9, false⟩,[53, 37, 88, 21, 11, 87],⟨areaIndex (1,8,9),true,(7261/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,3,9, false⟩,[54, 38, 89, 22, 52, 14],⟨areaIndex (3,8,9),false,(297499/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,4,9, false⟩,[55, 39, 90, 23, 51, 76],⟨areaIndex (4,8,9),false,(510799/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (4,8,9),false,(510799/1000000)⟩, ⟨areaIndex (3,8,9),false,(297499/500000)⟩, ⟨areaIndex (1,8,9),true,(7261/31250)⟩,
   ⟨areaIndex (1,5,8),true,(105719/1000000)⟩, ⟨areaIndex (1,2,8),true,(31739/250000)⟩, ⟨areaIndex (0,8,9),true,(36873/250000)⟩,
   ⟨areaIndex (1,2,7),true,(47181/500000)⟩, ⟨areaIndex (3,5,7),true,(81947/500000)⟩, ⟨areaIndex (2,5,7),false,(581573/1000000)⟩,
   ⟨areaIndex (1,4,7),false,(294141/500000)⟩, ⟨areaIndex (0,4,7),false,(531037/1000000)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[55, 33, 3, 24, 97, 86, 23],⟨areaIndex (2,8,9),true,(153477/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[10, 71, 32, 92, 112, 106, 104],⟨areaIndex (0,5,8),true,(30601/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,1,3, true⟩,[54, 70, 4, 93, 58, 16],⟨areaIndex (1,3,8),false,(507887/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[15, 10, 84, 91, 117, 33, 114],⟨areaIndex (0,1,7),true,(153143/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[12, 71, 83, 84, 93, 11],⟨areaIndex (3,5,8),true,(68593/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,4,5, false⟩,[6, 69, 79, 80, 83, 77, 27],⟨areaIndex (4,5,7),true,(7737/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,0,9, false⟩,[6, 70, 75, 76, 110, 11],⟨areaIndex (0,7,9),true,(19151/125000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,1,2, false⟩,[7, 71, 76, 77, 32, 11, 104],⟨areaIndex (1,2,7),true,(134203/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[39, 72],⟨areaIndex (1,4,9),true,(138937/200000)⟩⟩, .regular ⟨.polynomial 36,[5, 117, 103],⟨areaIndex (0,1,3),true,(339143/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[117, 8, 5],⟨areaIndex (0,3,5),true,(35259/100000)⟩⟩, .regular ⟨.polynomial 38,[119, 4, 85],⟨areaIndex (0,3,9),true,(42401/125000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(42401/125000)⟩, ⟨areaIndex (0,3,5),true,(35259/100000)⟩, ⟨areaIndex (0,1,3),true,(339143/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(138937/200000)⟩, ⟨areaIndex (1,2,7),true,(134203/1000000)⟩, ⟨areaIndex (0,7,9),true,(19151/125000)⟩,
   ⟨areaIndex (4,5,7),true,(7737/62500)⟩, ⟨areaIndex (3,5,8),true,(68593/500000)⟩, ⟨areaIndex (0,1,7),true,(153143/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(507887/1000000)⟩, ⟨areaIndex (0,5,8),true,(30601/250000)⟩, ⟨areaIndex (2,8,9),true,(153477/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 39,[10, 112, 79],⟨areaIndex (0,5,7),true,(77101/250000)⟩⟩, .regular ⟨.polynomial 40,[17, 104, 96],⟨areaIndex (1,2,4),true,(78239/250000)⟩⟩,
   .regular ⟨.polynomial 41,[17, 16, 79],⟨areaIndex (1,5,9),true,(431071/1000000)⟩⟩, .regular ⟨.polynomial 42,[95, 14, 80],⟨areaIndex (2,5,9),true,(339477/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[10, 85, 82],⟨areaIndex (4,5,9),true,(9681/31250)⟩⟩, .regular ⟨.polynomial 44,[58, 10, 121, 117, 27],⟨areaIndex (0,8,9),true,(75937/500000)⟩⟩,
   .regular ⟨.polynomial 2,[132, 113, 129, 62, 39],⟨areaIndex (1,2,5),true,(128461/1000000)⟩⟩, .regular ⟨.polynomial 4,[8, 113, 127, 114, 40],⟨areaIndex (3,5,7),true,(42269/250000)⟩⟩,
   .regular ⟨.polynomial 5,[132, 3, 125, 11, 80],⟨areaIndex (1,4,5),true,(55303/500000)⟩⟩, .regular ⟨.polynomial 45,[125, 85, 3, 90, 21],⟨areaIndex (0,7,9),true,(77003/500000)⟩⟩,
   .regular ⟨.polynomial 11,[113, 10, 90, 12, 13, 129, 42],⟨areaIndex (1,8,9),true,(134067/500000)⟩⟩, .regular ⟨.polynomial 12,[89, 52, 92, 12, 6, 131, 84],⟨areaIndex (4,5,7),true,(64197/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(64197/500000)⟩, ⟨areaIndex (1,8,9),true,(134067/500000)⟩, ⟨areaIndex (0,7,9),true,(77003/500000)⟩,
   ⟨areaIndex (1,4,5),true,(55303/500000)⟩, ⟨areaIndex (3,5,7),true,(42269/250000)⟩, ⟨areaIndex (1,2,5),true,(128461/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(75937/500000)⟩, ⟨areaIndex (4,5,9),true,(9681/31250)⟩, ⟨areaIndex (2,5,9),true,(339477/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(431071/1000000)⟩, ⟨areaIndex (1,2,4),true,(78239/250000)⟩, ⟨areaIndex (0,5,7),true,(77101/250000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 46,[88, 53, 92, 132, 93, 131, 85],⟨areaIndex (4,7,8),true,(18817/200000)⟩⟩, .regular ⟨.polynomial 47,[5, 116, 92, 121, 100, 4, 34],⟨areaIndex (3,5,8),true,(76963/500000)⟩⟩,
   .regular ⟨.polynomial 48,[16, 107, 15, 18, 137, 114, 81],⟨areaIndex (0,2,7),true,(152083/1000000)⟩⟩, .regular ⟨.polynomial 49,[118, 101, 95, 121, 18, 102, 73],⟨areaIndex (3,4,7),true,(18993/100000)⟩⟩,
   .regular ⟨.polynomial 50,[122, 93, 103, 13, 52, 94, 43],⟨areaIndex (1,7,8),true,(95099/1000000)⟩⟩, .regular ⟨.polynomial 51,[2, 137, 117],⟨areaIndex (0,2,3),true,(338083/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[137, 28, 4],⟨areaIndex (0,3,5),true,(36933/100000)⟩⟩, .regular ⟨.polynomial 20,[139, 9, 105],⟨areaIndex (0,3,9),true,(170003/500000)⟩⟩,
   .regular ⟨.polynomial 23,[126, 3, 107],⟨areaIndex (1,3,8),true,(281099/1000000)⟩⟩, .regular ⟨.polynomial 25,[9, 102, 99],⟨areaIndex (4,5,9),true,(157197/500000)⟩⟩,
   .regular ⟨.polynomial 52,[9, 103, 98],⟨areaIndex (4,8,9),true,(56017/200000)⟩⟩, .regular ⟨.polynomial 26,[25],⟨areaIndex (0,3,4),false,(660857/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,3,4),false,(660857/1000000)⟩, ⟨areaIndex (4,8,9),true,(56017/200000)⟩, ⟨areaIndex (4,5,9),true,(157197/500000)⟩,
   ⟨areaIndex (1,3,8),true,(281099/1000000)⟩, ⟨areaIndex (0,3,9),true,(170003/500000)⟩, ⟨areaIndex (0,3,5),true,(36933/100000)⟩,
   ⟨areaIndex (0,2,3),true,(338083/1000000)⟩, ⟨areaIndex (1,7,8),true,(95099/1000000)⟩, ⟨areaIndex (3,4,7),true,(18993/100000)⟩,
   ⟨areaIndex (0,2,7),true,(152083/1000000)⟩, ⟨areaIndex (3,5,8),true,(76963/500000)⟩, ⟨areaIndex (4,7,8),true,(18817/200000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 30,[2],⟨areaIndex (3,4,9),false,(565743/1000000)⟩⟩, .support 32 ⟨areaIndex (0,3,9), areaIndex (0,1,3), areaIndex (1,3,9), (1023/1000)⟩ [5, 58] ⟨areaIndex (1,3,9),true,(148673/1000000)⟩,
   .support 53 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [25, 46] ⟨areaIndex (0,2,5),true,(133077/1000000)⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,4, false⟩,[60, 133, 147, 35, 58, 3],⟨areaIndex (0,4,7),false,(496769/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,5, false⟩,[61, 134, 148, 36, 1, 21, 52],⟨areaIndex (2,5,7),false,(285849/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[62, 135, 149, 37, 10, 136],⟨areaIndex (3,5,7),true,(8589/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,3,4, true⟩,[6, 82, 83, 149, 6],⟨areaIndex (3,4,8),false,(462713/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,0,9, false⟩,[3, 18, 143, 84, 147, 21],⟨areaIndex (0,8,9),true,(162519/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,1,2, false⟩,[4, 19, 144, 85, 158, 30, 36],⟨areaIndex (1,2,8),true,(71449/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,1,5, true⟩,[101, 85, 136, 12, 140, 24],⟨areaIndex (1,5,8),true,(21387/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,3,9, false⟩,[102, 86, 137, 13, 100, 9],⟨areaIndex (3,8,9),false,(587299/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,4,9, false⟩,[103, 87, 138, 14, 99, 124],⟨areaIndex (4,8,9),false,(102107/200000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (4,8,9),false,(102107/200000)⟩, ⟨areaIndex (3,8,9),false,(587299/1000000)⟩, ⟨areaIndex (1,5,8),true,(21387/200000)⟩,
   ⟨areaIndex (1,2,8),true,(71449/500000)⟩, ⟨areaIndex (0,8,9),true,(162519/1000000)⟩, ⟨areaIndex (3,4,8),false,(462713/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(8589/50000)⟩, ⟨areaIndex (2,5,7),false,(285849/500000)⟩, ⟨areaIndex (0,4,7),false,(496769/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(133077/1000000)⟩, ⟨areaIndex (1,3,9),true,(148673/1000000)⟩, ⟨areaIndex (3,4,9),false,(565743/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[103, 22, 2, 15, 145, 134, 32],⟨areaIndex (2,8,9),true,(40743/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,4,8, true⟩,[46, 124, 20, 143, 140, 6],⟨areaIndex (4,7,8),false,(69057/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[59, 25, 21, 141, 161, 155, 37],⟨areaIndex (0,5,8),true,(31763/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,4, true⟩,[103, 16, 28, 142, 163, 155],⟨areaIndex (0,4,8),true,(13159/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,1,3, true⟩,[104, 17, 29, 143, 108, 14],⟨areaIndex (1,3,8),false,(3161/6250)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,1,9, true⟩,[105, 18, 30, 144, 105],⟨areaIndex (1,8,9),false,(26061/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,3,4, false⟩,[106, 19, 31, 145, 150, 131],⟨areaIndex (3,4,8),true,(227023/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[67, 13, 136, 143, 169, 45, 166],⟨areaIndex (0,1,7),true,(33743/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,1,4, true⟩,[9, 120, 130, 131, 152, 147, 47],⟨areaIndex (1,4,7),true,(283447/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,0,9, false⟩,[9, 121, 126, 32, 161, 13],⟨areaIndex (0,7,9),true,(6241/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,1,2, false⟩,[10, 122, 127, 33, 44, 13, 155],⟨areaIndex (1,2,7),true,(142157/1000000)⟩⟩, .regular ⟨.polynomial 35,[30, 123],⟨areaIndex (1,4,9),true,(694949/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(694949/1000000)⟩, ⟨areaIndex (1,2,7),true,(142157/1000000)⟩, ⟨areaIndex (0,7,9),true,(6241/40000)⟩,
   ⟨areaIndex (1,4,7),true,(283447/1000000)⟩, ⟨areaIndex (0,1,7),true,(33743/200000)⟩, ⟨areaIndex (3,4,8),true,(227023/1000000)⟩,
   ⟨areaIndex (1,8,9),false,(26061/50000)⟩, ⟨areaIndex (1,3,8),false,(3161/6250)⟩, ⟨areaIndex (0,4,8),true,(13159/125000)⟩,
   ⟨areaIndex (0,5,8),true,(31763/250000)⟩, ⟨areaIndex (4,7,8),false,(69057/250000)⟩, ⟨areaIndex (2,8,9),true,(40743/250000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 36,[4, 168, 154],⟨areaIndex (0,1,3),true,(70943/200000)⟩⟩, .regular ⟨.polynomial 54,[168, 9, 6],⟨areaIndex (0,3,4),true,(85059/200000)⟩⟩,
   .regular ⟨.polynomial 54,[26, 169, 10],⟨areaIndex (3,4,8),false,(92517/200000)⟩⟩, .regular ⟨.polynomial 37,[170, 12, 37],⟨areaIndex (0,3,5),true,(186989/500000)⟩⟩,
   .regular ⟨.polynomial 38,[172, 6, 138],⟨areaIndex (0,3,9),true,(13681/40000)⟩⟩, .regular ⟨.polynomial 39,[14, 165, 132],⟨areaIndex (0,5,7),true,(78263/250000)⟩⟩,
   .regular ⟨.polynomial 40,[21, 157, 149],⟨areaIndex (1,2,4),true,(164449/500000)⟩⟩, .regular ⟨.polynomial 42,[147, 18, 132],⟨areaIndex (2,5,9),true,(87243/250000)⟩⟩,
   .regular ⟨.polynomial 44,[16, 10, 172, 168, 28],⟨areaIndex (0,8,9),true,(162987/1000000)⟩⟩, .regular ⟨.polynomial 55,[183, 48, 180, 2, 88],⟨areaIndex (1,2,5),true,(66787/500000)⟩⟩,
   .regular ⟨.polynomial 4,[6, 164, 178, 165, 91],⟨areaIndex (3,5,7),true,(172531/1000000)⟩⟩, .regular ⟨.polynomial 56,[183, 149, 176, 167, 35],⟨areaIndex (1,4,5),true,(56269/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(56269/500000)⟩, ⟨areaIndex (3,5,7),true,(172531/1000000)⟩, ⟨areaIndex (1,2,5),true,(66787/500000)⟩,
   ⟨areaIndex (0,8,9),true,(162987/1000000)⟩, ⟨areaIndex (2,5,9),true,(87243/250000)⟩, ⟨areaIndex (1,2,4),true,(164449/500000)⟩,
   ⟨areaIndex (0,5,7),true,(78263/250000)⟩, ⟨areaIndex (0,3,9),true,(13681/40000)⟩, ⟨areaIndex (0,3,5),true,(186989/500000)⟩,
   ⟨areaIndex (3,4,8),false,(92517/200000)⟩, ⟨areaIndex (0,3,4),true,(85059/200000)⟩, ⟨areaIndex (0,1,3),true,(70943/200000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 57,[44, 136, 147, 141, 22],⟨areaIndex (3,7,9),true,(11907/125000)⟩⟩, .regular ⟨.polynomial 45,[177, 137, 4, 142, 25],⟨areaIndex (0,7,9),true,(15611/100000)⟩⟩,
   .regular ⟨.polynomial 58,[7, 181, 157, 13, 165, 44, 38],⟨areaIndex (1,2,8),true,(143779/1000000)⟩⟩, .regular ⟨.polynomial 59,[3, 182, 147, 14, 166, 11, 39],⟨areaIndex (1,5,8),true,(118383/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[19, 183, 51, 15, 167, 184, 40],⟨areaIndex (1,7,8),true,(25869/250000)⟩⟩, .regular ⟨.polynomial 11,[168, 12, 42, 16, 17, 184, 41],⟨areaIndex (1,8,9),true,(59253/200000)⟩⟩,
   .regular ⟨.polynomial 12,[144, 16, 147, 14, 44, 186, 139],⟨areaIndex (4,5,7),true,(131579/1000000)⟩⟩, .regular ⟨.polynomial 46,[143, 17, 44, 187, 148, 186, 140],⟨areaIndex (4,7,8),true,(11791/125000)⟩⟩,
   .regular ⟨.polynomial 47,[9, 171, 147, 176, 155, 8, 89],⟨areaIndex (3,5,8),true,(77389/500000)⟩⟩, .regular ⟨.polynomial 48,[20, 162, 17, 22, 192, 169, 136],⟨areaIndex (0,2,7),true,(81187/500000)⟩⟩,
   .regular ⟨.polynomial 49,[173, 9, 47, 176, 22, 157, 28],⟨areaIndex (3,4,7),true,(190969/1000000)⟩⟩, .regular ⟨.polynomial 61,[179, 147, 174, 10, 50, 152, 20],⟨areaIndex (1,7,9),true,(53797/250000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(53797/250000)⟩, ⟨areaIndex (3,4,7),true,(190969/1000000)⟩, ⟨areaIndex (0,2,7),true,(81187/500000)⟩,
   ⟨areaIndex (3,5,8),true,(77389/500000)⟩, ⟨areaIndex (4,7,8),true,(11791/125000)⟩, ⟨areaIndex (4,5,7),true,(131579/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(59253/200000)⟩, ⟨areaIndex (1,7,8),true,(25869/250000)⟩, ⟨areaIndex (1,5,8),true,(118383/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(143779/1000000)⟩, ⟨areaIndex (0,7,9),true,(15611/100000)⟩, ⟨areaIndex (3,7,9),true,(11907/125000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 51,[2, 192, 172],⟨areaIndex (0,2,3),true,(174187/500000)⟩⟩, .regular ⟨.polynomial 19,[192, 34, 4],⟨areaIndex (0,3,5),true,(37483/100000)⟩⟩,
   .regular ⟨.polynomial 20,[194, 12, 13],⟨areaIndex (0,3,9),true,(172183/500000)⟩⟩, .regular ⟨.polynomial 22,[12, 178, 170],⟨areaIndex (1,2,4),true,(329779/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[182, 11, 163],⟨areaIndex (1,3,8),true,(72369/250000)⟩⟩, .regular ⟨.polynomial 62,[180, 12, 9],⟨areaIndex (1,4,7),true,(72701/250000)⟩⟩,
   .regular ⟨.polynomial 63,[142, 6, 159],⟨areaIndex (1,4,7),false,(586117/1000000)⟩⟩, .regular ⟨.polynomial 25,[12, 160, 157],⟨areaIndex (4,5,9),true,(317579/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[12, 161, 156],⟨areaIndex (4,8,9),true,(35041/125000)⟩⟩, .regular ⟨.polynomial 26,[31],⟨areaIndex (0,1,3),false,(114941/200000)⟩⟩,
   .regular ⟨.polynomial 26,[33],⟨areaIndex (0,3,4),false,(129057/200000)⟩⟩, .support 32 ⟨areaIndex (0,3,9), areaIndex (0,1,3), areaIndex (1,3,9), (1023/1000)⟩ [8, 1] ⟨areaIndex (1,3,9),true,(75453/500000)⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(75453/500000)⟩, ⟨areaIndex (0,3,4),false,(129057/200000)⟩, ⟨areaIndex (0,1,3),false,(114941/200000)⟩,
   ⟨areaIndex (4,8,9),true,(35041/125000)⟩, ⟨areaIndex (4,5,9),true,(317579/1000000)⟩, ⟨areaIndex (1,4,7),false,(586117/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(72701/250000)⟩, ⟨areaIndex (1,3,8),true,(72369/250000)⟩, ⟨areaIndex (1,2,4),true,(329779/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(172183/500000)⟩, ⟨areaIndex (0,3,5),true,(37483/100000)⟩, ⟨areaIndex (0,2,3),true,(174187/500000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.support 53 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [30, 55] ⟨areaIndex (0,2,5),true,(17263/125000)⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,4, false⟩,[3, 191, 205, 41, 116, 2],⟨areaIndex (0,4,7),false,(12149/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,5, false⟩,[4, 192, 206, 42, 1, 28, 110],⟨areaIndex (2,5,7),false,(142373/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[5, 193, 207, 43, 13, 194],⟨areaIndex (3,5,7),true,(1081/6250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,3,4, true⟩,[5, 45, 48, 207, 5],⟨areaIndex (3,4,8),false,(447013/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,0,9, false⟩,[3, 21, 201, 49, 205, 27],⟨areaIndex (0,8,9),true,(166631/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,1,2, false⟩,[4, 22, 202, 50, 216, 14, 43],⟨areaIndex (1,2,8),true,(74481/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,4,9, false⟩,[159, 48, 194, 14, 155, 180],⟨areaIndex (4,8,9),false,(251079/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[159, 23, 28, 15, 201, 190, 36],⟨areaIndex (2,8,9),true,(167833/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,4,8, true⟩,[52, 180, 28, 199, 196, 4],⟨areaIndex (4,7,8),false,(265517/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[15, 26, 29, 197, 217, 211, 40],⟨areaIndex (0,5,8),true,(25583/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,4, true⟩,[159, 14, 29, 198, 219, 211],⟨areaIndex (0,4,8),true,(105301/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(105301/1000000)⟩, ⟨areaIndex (0,5,8),true,(25583/200000)⟩, ⟨areaIndex (4,7,8),false,(265517/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(167833/1000000)⟩, ⟨areaIndex (4,8,9),false,(251079/500000)⟩, ⟨areaIndex (1,2,8),true,(74481/500000)⟩,
   ⟨areaIndex (0,8,9),true,(166631/1000000)⟩, ⟨areaIndex (3,4,8),false,(447013/1000000)⟩, ⟨areaIndex (3,5,7),true,(1081/6250)⟩,
   ⟨areaIndex (2,5,7),false,(142373/250000)⟩, ⟨areaIndex (0,4,7),false,(12149/25000)⟩, ⟨areaIndex (0,2,5),true,(17263/125000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,4), 8,1,3, true⟩,[160, 15, 30, 199, 164, 12],⟨areaIndex (1,3,8),false,(101057/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,1,9, true⟩,[161, 16, 31, 200, 161],⟨areaIndex (1,8,9),false,(520977/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,3,4, false⟩,[162, 17, 32, 201, 206, 187],⟨areaIndex (3,4,8),true,(227211/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[123, 11, 192, 199, 225, 50, 222],⟨areaIndex (0,1,7),true,(34701/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,0,9, false⟩,[8, 176, 181, 32, 216, 10],⟨areaIndex (0,7,9),true,(159389/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,1,2, false⟩,[9, 177, 182, 33, 25, 10, 210],⟨areaIndex (1,2,7),true,(29443/200000)⟩⟩,
   .regular ⟨.polynomial 64,[189, 34],⟨areaIndex (1,3,4),true,(347089/500000)⟩⟩, .regular ⟨.polynomial 35,[38, 179],⟨areaIndex (1,4,9),true,(351663/500000)⟩⟩,
   .regular ⟨.polynomial 36,[4, 224, 210],⟨areaIndex (0,1,3),true,(71901/200000)⟩⟩, .regular ⟨.polynomial 54,[224, 9, 6],⟨areaIndex (0,3,4),true,(53189/125000)⟩⟩,
   .regular ⟨.polynomial 54,[23, 225, 10],⟨areaIndex (3,4,8),false,(55873/125000)⟩⟩, .regular ⟨.polynomial 37,[226, 12, 38],⟨areaIndex (0,3,5),true,(375693/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(375693/1000000)⟩, ⟨areaIndex (3,4,8),false,(55873/125000)⟩, ⟨areaIndex (0,3,4),true,(53189/125000)⟩,
   ⟨areaIndex (0,1,3),true,(71901/200000)⟩, ⟨areaIndex (1,4,9),true,(351663/500000)⟩, ⟨areaIndex (1,3,4),true,(347089/500000)⟩,
   ⟨areaIndex (1,2,7),true,(29443/200000)⟩, ⟨areaIndex (0,7,9),true,(159389/1000000)⟩, ⟨areaIndex (0,1,7),true,(34701/200000)⟩,
   ⟨areaIndex (3,4,8),true,(227211/1000000)⟩, ⟨areaIndex (1,8,9),false,(520977/1000000)⟩, ⟨areaIndex (1,3,8),false,(101057/200000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 38,[228, 7, 47],⟨areaIndex (0,3,9),true,(69529/200000)⟩⟩, .regular ⟨.polynomial 39,[14, 221, 188],⟨areaIndex (0,5,7),true,(62783/200000)⟩⟩,
   .regular ⟨.polynomial 40,[19, 213, 205],⟨areaIndex (1,2,4),true,(167481/500000)⟩⟩, .regular ⟨.polynomial 42,[203, 18, 188],⟨areaIndex (2,5,9),true,(353833/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[16, 11, 228, 224, 26],⟨areaIndex (0,8,9),true,(3347/20000)⟩⟩, .regular ⟨.polynomial 55,[239, 53, 236, 2, 144],⟨areaIndex (1,2,5),true,(34001/250000)⟩⟩,
   .regular ⟨.polynomial 65,[9, 54, 237, 11, 181],⟨areaIndex (0,1,4),true,(106059/1000000)⟩⟩, .regular ⟨.polynomial 4,[7, 221, 235, 222, 33],⟨areaIndex (3,5,7),true,(1731/10000)⟩⟩,
   .regular ⟨.polynomial 56,[1, 206, 233, 13, 33],⟨areaIndex (1,4,5),true,(28833/250000)⟩⟩, .regular ⟨.polynomial 6,[2, 36, 233, 220, 181],⟨areaIndex (0,4,8),true,(21083/200000)⟩⟩,
   .regular ⟨.polynomial 7,[15, 37, 221, 207, 182],⟨areaIndex (3,4,8),true,(227267/1000000)⟩⟩, .regular ⟨.polynomial 57,[48, 195, 206, 200, 25],⟨areaIndex (3,7,9),true,(49731/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(49731/500000)⟩, ⟨areaIndex (3,4,8),true,(227267/1000000)⟩, ⟨areaIndex (0,4,8),true,(21083/200000)⟩,
   ⟨areaIndex (1,4,5),true,(28833/250000)⟩, ⟨areaIndex (3,5,7),true,(1731/10000)⟩, ⟨areaIndex (0,1,4),true,(106059/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(34001/250000)⟩, ⟨areaIndex (0,8,9),true,(3347/20000)⟩, ⟨areaIndex (2,5,9),true,(353833/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(167481/500000)⟩, ⟨areaIndex (0,5,7),true,(62783/200000)⟩, ⟨areaIndex (0,3,9),true,(69529/200000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 45,[236, 196, 7, 201, 28],⟨areaIndex (0,7,9),true,(79761/500000)⟩⟩, .regular ⟨.polynomial 58,[10, 240, 216, 16, 224, 48, 38],⟨areaIndex (1,2,8),true,(18787/125000)⟩⟩,
   .regular ⟨.polynomial 59,[5, 241, 206, 17, 225, 14, 39],⟨areaIndex (1,5,8),true,(6129/50000)⟩⟩, .regular ⟨.polynomial 60,[45, 242, 55, 18, 226, 243, 40],⟨areaIndex (1,7,8),true,(107867/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[227, 15, 43, 19, 20, 243, 41],⟨areaIndex (1,8,9),true,(153823/500000)⟩⟩, .regular ⟨.polynomial 12,[203, 19, 206, 17, 45, 245, 198],⟨areaIndex (4,5,7),true,(132183/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[202, 20, 45, 246, 207, 245, 199],⟨areaIndex (4,7,8),true,(47191/500000)⟩⟩, .regular ⟨.polynomial 47,[11, 230, 206, 24, 214, 10, 48],⟨areaIndex (3,5,8),true,(19489/125000)⟩⟩,
   .regular ⟨.polynomial 48,[23, 221, 20, 26, 251, 228, 195],⟨areaIndex (0,2,7),true,(165889/1000000)⟩⟩, .regular ⟨.polynomial 49,[232, 9, 48, 235, 25, 216, 31],⟨areaIndex (3,4,7),true,(193347/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[27, 206, 233, 10, 53, 211, 23],⟨areaIndex (1,7,9),true,(112677/500000)⟩⟩, .regular ⟨.polynomial 51,[2, 251, 231],⟨areaIndex (0,2,3),true,(351889/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(351889/1000000)⟩, ⟨areaIndex (1,7,9),true,(112677/500000)⟩, ⟨areaIndex (3,4,7),true,(193347/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(165889/1000000)⟩, ⟨areaIndex (3,5,8),true,(19489/125000)⟩, ⟨areaIndex (4,7,8),true,(47191/500000)⟩,
   ⟨areaIndex (4,5,7),true,(132183/1000000)⟩, ⟨areaIndex (1,8,9),true,(153823/500000)⟩, ⟨areaIndex (1,7,8),true,(107867/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(6129/50000)⟩, ⟨areaIndex (1,2,8),true,(18787/125000)⟩, ⟨areaIndex (0,7,9),true,(79761/500000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 18,[251, 14, 13],⟨areaIndex (0,3,4),true,(212841/500000)⟩⟩, .regular ⟨.polynomial 19,[252, 38, 5],⟨areaIndex (0,3,5),true,(376827/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[254, 13, 14],⟨areaIndex (0,3,9),true,(21999/62500)⟩⟩, .regular ⟨.polynomial 22,[13, 238, 230],⟨areaIndex (1,2,4),true,(42037/125000)⟩⟩,
   .regular ⟨.polynomial 23,[242, 12, 223],⟨areaIndex (1,3,8),true,(293867/1000000)⟩⟩, .regular ⟨.polynomial 62,[240, 13, 10],⟨areaIndex (1,4,7),true,(295249/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[202, 7, 219],⟨areaIndex (1,4,7),false,(575951/1000000)⟩⟩, .regular ⟨.polynomial 66,[242, 203, 14],⟨areaIndex (4,8,9),false,(493659/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[14, 221, 218],⟨areaIndex (4,5,9),true,(318183/1000000)⟩⟩, .regular ⟨.polynomial 52,[14, 222, 217],⟨areaIndex (4,8,9),true,(140191/500000)⟩⟩,
   .regular ⟨.polynomial 26,[9],⟨areaIndex (0,1,3),false,(287159/500000)⟩⟩, .regular ⟨.polynomial 26,[38],⟨areaIndex (0,3,4),false,(128099/200000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,3,4),false,(128099/200000)⟩, ⟨areaIndex (0,1,3),false,(287159/500000)⟩, ⟨areaIndex (4,8,9),true,(140191/500000)⟩,
   ⟨areaIndex (4,5,9),true,(318183/1000000)⟩, ⟨areaIndex (4,8,9),false,(493659/1000000)⟩, ⟨areaIndex (1,4,7),false,(575951/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(295249/1000000)⟩, ⟨areaIndex (1,3,8),true,(293867/1000000)⟩, ⟨areaIndex (1,2,4),true,(42037/125000)⟩,
   ⟨areaIndex (0,3,9),true,(21999/62500)⟩, ⟨areaIndex (0,3,5),true,(376827/1000000)⟩, ⟨areaIndex (0,3,4),true,(212841/500000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 27,[41],⟨areaIndex (0,1,4),false,(152911/500000)⟩⟩, .regular ⟨.polynomial 27,[30],⟨areaIndex (1,3,4),false,(893941/1000000)⟩⟩,
   .support 32 ⟨areaIndex (0,3,9), areaIndex (0,1,3), areaIndex (1,3,9), (1023/1000)⟩ [11, 3] ⟨areaIndex (1,3,9),true,(77189/500000)⟩, .support 53 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [37, 60] ⟨areaIndex (0,2,5),true,(69581/500000)⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,0,4, false⟩,[5, 254, 268, 48, 3, 4],⟨areaIndex (0,4,7),false,(96517/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,5, false⟩,[6, 255, 269, 49, 1, 35, 173],⟨areaIndex (2,5,7),false,(568699/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[7, 256, 270, 50, 16, 257],⟨areaIndex (3,5,7),true,(867/5000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,3,4, true⟩,[7, 32, 33, 270, 7],⟨areaIndex (3,4,8),false,(2763/6250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,0,9, false⟩,[3, 25, 264, 34, 268, 31],⟨areaIndex (0,8,9),true,(168587/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,2, false⟩,[4, 26, 265, 35, 279, 17, 51],⟨areaIndex (1,2,8),true,(9483/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[221, 26, 31, 17, 263, 252, 42],⟨areaIndex (2,8,9),true,(170411/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,4,8, true⟩,[58, 242, 31, 261, 258, 3],⟨areaIndex (4,7,8),false,(26223/100000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (4,7,8),false,(26223/100000)⟩, ⟨areaIndex (2,8,9),true,(170411/1000000)⟩, ⟨areaIndex (1,2,8),true,(9483/62500)⟩,
   ⟨areaIndex (0,8,9),true,(168587/1000000)⟩, ⟨areaIndex (3,4,8),false,(2763/6250)⟩, ⟨areaIndex (3,5,7),true,(867/5000)⟩,
   ⟨areaIndex (2,5,7),false,(568699/1000000)⟩, ⟨areaIndex (0,4,7),false,(96517/200000)⟩, ⟨areaIndex (0,2,5),true,(69581/500000)⟩,
   ⟨areaIndex (1,3,9),true,(77189/500000)⟩, ⟨areaIndex (1,3,4),false,(893941/1000000)⟩, ⟨areaIndex (0,1,4),false,(152911/500000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[17, 29, 32, 259, 279, 273, 46],⟨areaIndex (0,5,8),true,(128671/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,4, true⟩,[221, 15, 32, 260, 42, 273],⟨areaIndex (0,4,8),true,(105421/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,1,3, true⟩,[222, 16, 33, 261, 12, 11],⟨areaIndex (1,3,8),false,(504657/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,1,9, true⟩,[223, 17, 34, 262, 223],⟨areaIndex (1,8,9),false,(520923/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,3,4, false⟩,[224, 18, 35, 263, 57, 249],⟨areaIndex (3,4,8),true,(227309/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[185, 10, 254, 261, 287, 56, 284],⟨areaIndex (0,1,7),true,(87489/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,0,9, false⟩,[22, 238, 243, 35, 278, 9],⟨areaIndex (0,7,9),true,(81251/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,1,2, false⟩,[23, 239, 244, 36, 27, 9, 272],⟨areaIndex (1,2,7),true,(74949/500000)⟩⟩,
   .regular ⟨.polynomial 64,[251, 37],⟨areaIndex (1,3,4),true,(86779/125000)⟩⟩, .regular ⟨.polynomial 35,[41, 241],⟨areaIndex (1,4,9),true,(707717/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[4, 286, 272],⟨areaIndex (0,1,3),true,(180489/500000)⟩⟩, .regular ⟨.polynomial 54,[286, 9, 6],⟨areaIndex (0,3,4),true,(42573/100000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(42573/100000)⟩, ⟨areaIndex (0,1,3),true,(180489/500000)⟩, ⟨areaIndex (1,4,9),true,(707717/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(86779/125000)⟩, ⟨areaIndex (1,2,7),true,(74949/500000)⟩, ⟨areaIndex (0,7,9),true,(81251/500000)⟩,
   ⟨areaIndex (0,1,7),true,(87489/500000)⟩, ⟨areaIndex (3,4,8),true,(227309/1000000)⟩, ⟨areaIndex (1,8,9),false,(520923/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(504657/1000000)⟩, ⟨areaIndex (0,4,8),true,(105421/1000000)⟩, ⟨areaIndex (0,5,8),true,(128671/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 54,[24, 287, 10],⟨areaIndex (3,4,8),false,(221037/500000)⟩⟩, .regular ⟨.polynomial 37,[288, 12, 41],⟨areaIndex (0,3,5),true,(377583/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[290, 7, 50],⟨areaIndex (0,3,9),true,(88741/250000)⟩⟩, .regular ⟨.polynomial 39,[14, 283, 250],⟨areaIndex (0,5,7),true,(314671/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[18, 275, 267],⟨areaIndex (1,2,4),true,(5277/15625)⟩⟩, .regular ⟨.polynomial 42,[265, 18, 250],⟨areaIndex (2,5,9),true,(356411/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[16, 11, 290, 286, 25],⟨areaIndex (0,8,9),true,(4231/25000)⟩⟩, .regular ⟨.polynomial 55,[301, 58, 298, 2, 30],⟨areaIndex (1,2,5),true,(68887/500000)⟩⟩,
   .regular ⟨.polynomial 65,[9, 59, 299, 11, 243],⟨areaIndex (0,1,4),true,(429/4000)⟩⟩, .regular ⟨.polynomial 4,[7, 283, 297, 284, 34],⟨areaIndex (3,5,7),true,(86761/500000)⟩⟩,
   .regular ⟨.polynomial 56,[1, 268, 295, 13, 34],⟨areaIndex (1,4,5),true,(931/8000)⟩⟩, .regular ⟨.polynomial 6,[2, 37, 295, 282, 243],⟨areaIndex (0,4,8),true,(52897/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(52897/500000)⟩, ⟨areaIndex (1,4,5),true,(931/8000)⟩, ⟨areaIndex (3,5,7),true,(86761/500000)⟩,
   ⟨areaIndex (0,1,4),true,(429/4000)⟩, ⟨areaIndex (1,2,5),true,(68887/500000)⟩, ⟨areaIndex (0,8,9),true,(4231/25000)⟩,
   ⟨areaIndex (2,5,9),true,(356411/1000000)⟩, ⟨areaIndex (1,2,4),true,(5277/15625)⟩, ⟨areaIndex (0,5,7),true,(314671/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(88741/250000)⟩, ⟨areaIndex (0,3,5),true,(377583/1000000)⟩, ⟨areaIndex (3,4,8),false,(221037/500000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 7,[15, 38, 283, 269, 244],⟨areaIndex (3,4,8),true,(113663/500000)⟩⟩, .regular ⟨.polynomial 57,[51, 257, 268, 262, 25],⟨areaIndex (3,7,9),true,(101553/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[298, 258, 7, 263, 42],⟨areaIndex (0,7,9),true,(1301/8000)⟩⟩, .regular ⟨.polynomial 58,[10, 302, 278, 16, 286, 51, 39],⟨areaIndex (1,2,8),true,(76273/500000)⟩⟩,
   .regular ⟨.polynomial 59,[5, 303, 268, 17, 287, 14, 40],⟨areaIndex (1,5,8),true,(15517/125000)⟩⟩, .regular ⟨.polynomial 60,[47, 304, 58, 18, 288, 305, 41],⟨areaIndex (1,7,8),true,(54783/500000)⟩⟩,
   .regular ⟨.polynomial 11,[289, 15, 44, 19, 20, 305, 42],⟨areaIndex (1,8,9),true,(156161/500000)⟩⟩, .regular ⟨.polynomial 12,[265, 19, 268, 17, 46, 307, 260],⟨areaIndex (4,5,7),true,(16563/125000)⟩⟩,
   .regular ⟨.polynomial 46,[264, 20, 46, 308, 269, 307, 261],⟨areaIndex (4,7,8),true,(47207/500000)⟩⟩, .regular ⟨.polynomial 47,[11, 292, 268, 24, 276, 10, 50],⟨areaIndex (3,5,8),true,(158909/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[23, 283, 20, 26, 313, 290, 257],⟨areaIndex (0,2,7),true,(20951/125000)⟩⟩, .regular ⟨.polynomial 49,[294, 9, 49, 297, 25, 278, 31],⟨areaIndex (3,4,7),true,(97267/500000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(97267/500000)⟩, ⟨areaIndex (0,2,7),true,(20951/125000)⟩, ⟨areaIndex (3,5,8),true,(158909/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(47207/500000)⟩, ⟨areaIndex (4,5,7),true,(16563/125000)⟩, ⟨areaIndex (1,8,9),true,(156161/500000)⟩,
   ⟨areaIndex (1,7,8),true,(54783/500000)⟩, ⟨areaIndex (1,5,8),true,(15517/125000)⟩, ⟨areaIndex (1,2,8),true,(76273/500000)⟩,
   ⟨areaIndex (0,7,9),true,(1301/8000)⟩, ⟨areaIndex (3,7,9),true,(101553/1000000)⟩, ⟨areaIndex (3,4,8),true,(113663/500000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 61,[27, 268, 295, 10, 55, 273, 23],⟨areaIndex (1,7,9),true,(14327/62500)⟩⟩, .regular ⟨.polynomial 51,[2, 313, 293],⟨areaIndex (0,2,3),true,(44201/125000)⟩⟩,
   .regular ⟨.polynomial 18,[313, 14, 13],⟨areaIndex (0,3,4),true,(10653/25000)⟩⟩, .regular ⟨.polynomial 19,[314, 38, 5],⟨areaIndex (0,3,5),true,(19029/50000)⟩⟩,
   .regular ⟨.polynomial 20,[316, 13, 14],⟨areaIndex (0,3,9),true,(178589/500000)⟩⟩, .regular ⟨.polynomial 22,[13, 300, 292],⟨areaIndex (1,2,4),true,(169273/500000)⟩⟩,
   .regular ⟨.polynomial 23,[304, 12, 285],⟨areaIndex (1,3,8),true,(147783/500000)⟩⟩, .regular ⟨.polynomial 62,[302, 13, 10],⟨areaIndex (1,4,7),true,(14849/50000)⟩⟩,
   .regular ⟨.polynomial 63,[264, 7, 281],⟨areaIndex (1,4,7),false,(572073/1000000)⟩⟩, .regular ⟨.polynomial 66,[304, 265, 14],⟨areaIndex (4,8,9),false,(488983/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[14, 283, 280],⟨areaIndex (4,5,9),true,(39813/125000)⟩⟩, .regular ⟨.polynomial 52,[14, 284, 279],⟨areaIndex (4,8,9),true,(140207/500000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(140207/500000)⟩, ⟨areaIndex (4,5,9),true,(39813/125000)⟩, ⟨areaIndex (4,8,9),false,(488983/1000000)⟩,
   ⟨areaIndex (1,4,7),false,(572073/1000000)⟩, ⟨areaIndex (1,4,7),true,(14849/50000)⟩, ⟨areaIndex (1,3,8),true,(147783/500000)⟩,
   ⟨areaIndex (1,2,4),true,(169273/500000)⟩, ⟨areaIndex (0,3,9),true,(178589/500000)⟩, ⟨areaIndex (0,3,5),true,(19029/50000)⟩,
   ⟨areaIndex (0,3,4),true,(10653/25000)⟩, ⟨areaIndex (0,2,3),true,(44201/125000)⟩, ⟨areaIndex (1,7,9),true,(14327/62500)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 26,[9],⟨areaIndex (0,1,3),false,(14347/25000)⟩⟩, .regular ⟨.polynomial 26,[38],⟨areaIndex (0,3,4),false,(319511/500000)⟩⟩,
   .regular ⟨.polynomial 27,[41],⟨areaIndex (0,1,4),false,(38221/125000)⟩⟩, .regular ⟨.polynomial 27,[30],⟨areaIndex (1,3,4),false,(3571/4000)⟩⟩,
   .support 32 ⟨areaIndex (0,3,9), areaIndex (0,1,3), areaIndex (1,3,9), (1023/1000)⟩ [11, 3] ⟨areaIndex (1,3,9),true,(156809/1000000)⟩, .support 53 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [37, 59] ⟨areaIndex (0,2,5),true,(139741/1000000)⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,0,4, false⟩,[5, 316, 330, 48, 3, 4],⟨areaIndex (0,4,7),false,(481461/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,5, false⟩,[6, 317, 331, 49, 1, 35, 235],⟨areaIndex (2,5,7),false,(28403/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[7, 318, 332, 50, 16, 319],⟨areaIndex (3,5,7),true,(8707/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,3,4, true⟩,[7, 32, 33, 332, 7],⟨areaIndex (3,4,8),false,(110057/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,0,9, false⟩,[3, 25, 326, 34, 330, 31],⟨areaIndex (0,8,9),true,(42447/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,2, false⟩,[4, 26, 327, 35, 341, 17, 51],⟨areaIndex (1,2,8),true,(38233/250000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(38233/250000)⟩, ⟨areaIndex (0,8,9),true,(42447/250000)⟩, ⟨areaIndex (3,4,8),false,(110057/250000)⟩,
   ⟨areaIndex (3,5,7),true,(8707/50000)⟩, ⟨areaIndex (2,5,7),false,(28403/50000)⟩, ⟨areaIndex (0,4,7),false,(481461/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(139741/1000000)⟩, ⟨areaIndex (1,3,9),true,(156809/1000000)⟩, ⟨areaIndex (1,3,4),false,(3571/4000)⟩,
   ⟨areaIndex (0,1,4),false,(38221/125000)⟩, ⟨areaIndex (0,3,4),false,(319511/500000)⟩, ⟨areaIndex (0,1,3),false,(14347/25000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[283, 26, 31, 17, 325, 314, 42],⟨areaIndex (2,8,9),true,(42907/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,4,8, true⟩,[58, 304, 31, 323, 320, 3],⟨areaIndex (4,7,8),false,(260837/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[17, 29, 32, 321, 341, 335, 46],⟨areaIndex (0,5,8),true,(32259/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,4, true⟩,[283, 15, 32, 322, 42, 335],⟨areaIndex (0,4,8),true,(52899/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,1,3, true⟩,[284, 16, 33, 323, 12, 11],⟨areaIndex (1,3,8),false,(503679/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,1,9, true⟩,[285, 17, 34, 324, 285],⟨areaIndex (1,8,9),false,(520891/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,3,4, false⟩,[286, 18, 35, 325, 57, 311],⟨areaIndex (3,4,8),true,(227351/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[247, 10, 316, 323, 349, 56, 346],⟨areaIndex (0,1,7),true,(21929/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,0,9, false⟩,[22, 300, 305, 35, 340, 9],⟨areaIndex (0,7,9),true,(41071/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,1,2, false⟩,[23, 301, 306, 36, 27, 9, 334],⟨areaIndex (1,2,7),true,(151099/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[313, 37],⟨areaIndex (1,3,4),true,(86783/125000)⟩⟩, .regular ⟨.polynomial 35,[41, 303],⟨areaIndex (1,4,9),true,(88677/125000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(88677/125000)⟩, ⟨areaIndex (1,3,4),true,(86783/125000)⟩, ⟨areaIndex (1,2,7),true,(151099/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(41071/250000)⟩, ⟨areaIndex (0,1,7),true,(21929/125000)⟩, ⟨areaIndex (3,4,8),true,(227351/1000000)⟩,
   ⟨areaIndex (1,8,9),false,(520891/1000000)⟩, ⟨areaIndex (1,3,8),false,(503679/1000000)⟩, ⟨areaIndex (0,4,8),true,(52899/500000)⟩,
   ⟨areaIndex (0,5,8),true,(32259/250000)⟩, ⟨areaIndex (4,7,8),false,(260837/1000000)⟩, ⟨areaIndex (2,8,9),true,(42907/250000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 36,[4, 348, 334],⟨areaIndex (0,1,3),true,(45179/125000)⟩⟩, .regular ⟨.polynomial 54,[348, 9, 6],⟨areaIndex (0,3,4),true,(426149/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[24, 349, 10],⟨areaIndex (3,4,8),false,(13757/31250)⟩⟩, .regular ⟨.polynomial 37,[350, 12, 41],⟨areaIndex (0,3,5),true,(76189/200000)⟩⟩,
   .regular ⟨.polynomial 38,[352, 7, 50],⟨areaIndex (0,3,9),true,(358837/1000000)⟩⟩, .regular ⟨.polynomial 39,[14, 345, 312],⟨areaIndex (0,5,7),true,(78759/250000)⟩⟩,
   .regular ⟨.polynomial 40,[18, 337, 329],⟨areaIndex (1,2,4),true,(84733/250000)⟩⟩, .regular ⟨.polynomial 42,[327, 18, 312],⟨areaIndex (2,5,9),true,(89407/250000)⟩⟩,
   .regular ⟨.polynomial 44,[16, 11, 352, 348, 25],⟨areaIndex (0,8,9),true,(85077/500000)⟩⟩, .regular ⟨.polynomial 55,[363, 58, 360, 2, 30],⟨areaIndex (1,2,5),true,(69241/500000)⟩⟩,
   .regular ⟨.polynomial 65,[9, 59, 361, 11, 305],⟨areaIndex (0,1,4),true,(53843/500000)⟩⟩, .regular ⟨.polynomial 4,[7, 345, 359, 346, 34],⟨areaIndex (3,5,7),true,(174199/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(174199/1000000)⟩, ⟨areaIndex (0,1,4),true,(53843/500000)⟩, ⟨areaIndex (1,2,5),true,(69241/500000)⟩,
   ⟨areaIndex (0,8,9),true,(85077/500000)⟩, ⟨areaIndex (2,5,9),true,(89407/250000)⟩, ⟨areaIndex (1,2,4),true,(84733/250000)⟩,
   ⟨areaIndex (0,5,7),true,(78759/250000)⟩, ⟨areaIndex (0,3,9),true,(358837/1000000)⟩, ⟨areaIndex (0,3,5),true,(76189/200000)⟩,
   ⟨areaIndex (3,4,8),false,(13757/31250)⟩, ⟨areaIndex (0,3,4),true,(426149/1000000)⟩, ⟨areaIndex (0,1,3),true,(45179/125000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 56,[1, 330, 357, 13, 34],⟨areaIndex (1,4,5),true,(116711/1000000)⟩⟩, .regular ⟨.polynomial 6,[2, 37, 357, 344, 305],⟨areaIndex (0,4,8),true,(21187/200000)⟩⟩,
   .regular ⟨.polynomial 7,[15, 38, 345, 331, 306],⟨areaIndex (3,4,8),true,(227361/1000000)⟩⟩, .regular ⟨.polynomial 57,[51, 319, 330, 324, 25],⟨areaIndex (3,7,9),true,(51259/500000)⟩⟩,
   .regular ⟨.polynomial 45,[360, 320, 7, 325, 42],⟨areaIndex (0,7,9),true,(82177/500000)⟩⟩, .regular ⟨.polynomial 58,[10, 364, 340, 16, 348, 51, 39],⟨areaIndex (1,2,8),true,(153389/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[5, 365, 330, 17, 349, 14, 40],⟨areaIndex (1,5,8),true,(125027/1000000)⟩⟩, .regular ⟨.polynomial 60,[47, 366, 58, 18, 350, 367, 41],⟨areaIndex (1,7,8),true,(27539/250000)⟩⟩,
   .regular ⟨.polynomial 11,[351, 15, 44, 19, 20, 367, 42],⟨areaIndex (1,8,9),true,(31407/100000)⟩⟩, .regular ⟨.polynomial 12,[327, 19, 330, 17, 46, 369, 322],⟨areaIndex (4,5,7),true,(132989/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[326, 20, 46, 370, 331, 369, 323],⟨areaIndex (4,7,8),true,(23617/250000)⟩⟩, .regular ⟨.polynomial 47,[11, 354, 330, 24, 338, 10, 50],⟨areaIndex (3,5,8),true,(40039/250000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(40039/250000)⟩, ⟨areaIndex (4,7,8),true,(23617/250000)⟩, ⟨areaIndex (4,5,7),true,(132989/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(31407/100000)⟩, ⟨areaIndex (1,7,8),true,(27539/250000)⟩, ⟨areaIndex (1,5,8),true,(125027/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(153389/1000000)⟩, ⟨areaIndex (0,7,9),true,(82177/500000)⟩, ⟨areaIndex (3,7,9),true,(51259/500000)⟩,
   ⟨areaIndex (3,4,8),true,(227361/1000000)⟩, ⟨areaIndex (0,4,8),true,(21187/200000)⟩, ⟨areaIndex (1,4,5),true,(116711/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 48,[23, 345, 20, 26, 375, 352, 319],⟨areaIndex (0,2,7),true,(168707/1000000)⟩⟩, .regular ⟨.polynomial 49,[356, 9, 49, 359, 25, 340, 31],⟨areaIndex (3,4,7),true,(48757/250000)⟩⟩,
   .regular ⟨.polynomial 61,[27, 330, 357, 10, 55, 335, 23],⟨areaIndex (1,7,9),true,(46153/200000)⟩⟩, .regular ⟨.polynomial 51,[2, 375, 355],⟨areaIndex (0,2,3),true,(354707/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[375, 14, 13],⟨areaIndex (0,3,4),true,(53287/125000)⟩⟩, .regular ⟨.polynomial 19,[376, 38, 5],⟨areaIndex (0,3,5),true,(23887/62500)⟩⟩,
   .regular ⟨.polynomial 20,[378, 13, 14],⟨areaIndex (0,3,9),true,(5623/15625)⟩⟩, .regular ⟨.polynomial 22,[13, 362, 354],⟨areaIndex (1,2,4),true,(339389/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[366, 12, 347],⟨areaIndex (1,3,8),true,(74039/250000)⟩⟩, .regular ⟨.polynomial 62,[364, 13, 10],⟨areaIndex (1,4,7),true,(37203/125000)⟩⟩,
   .regular ⟨.polynomial 63,[326, 7, 343],⟨areaIndex (1,4,7),false,(28527/50000)⟩⟩, .regular ⟨.polynomial 66,[366, 327, 14],⟨areaIndex (4,8,9),false,(97447/200000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (4,8,9),false,(97447/200000)⟩, ⟨areaIndex (1,4,7),false,(28527/50000)⟩, ⟨areaIndex (1,4,7),true,(37203/125000)⟩,
   ⟨areaIndex (1,3,8),true,(74039/250000)⟩, ⟨areaIndex (1,2,4),true,(339389/1000000)⟩, ⟨areaIndex (0,3,9),true,(5623/15625)⟩,
   ⟨areaIndex (0,3,5),true,(23887/62500)⟩, ⟨areaIndex (0,3,4),true,(53287/125000)⟩, ⟨areaIndex (0,2,3),true,(354707/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(46153/200000)⟩, ⟨areaIndex (3,4,7),true,(48757/250000)⟩, ⟨areaIndex (0,2,7),true,(168707/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 25,[14, 345, 342],⟨areaIndex (4,5,9),true,(318989/1000000)⟩⟩, .regular ⟨.polynomial 52,[14, 346, 341],⟨areaIndex (4,8,9),true,(70117/250000)⟩⟩,
   .regular ⟨.polynomial 26,[9],⟨areaIndex (0,1,3),false,(71713/125000)⟩⟩, .regular ⟨.polynomial 26,[38],⟨areaIndex (0,3,4),false,(79821/125000)⟩⟩,
   .regular ⟨.polynomial 27,[41],⟨areaIndex (0,1,4),false,(38217/125000)⟩⟩, .regular ⟨.polynomial 27,[30],⟨areaIndex (1,3,4),false,(446157/500000)⟩⟩,
   .support 32 ⟨areaIndex (0,3,9), areaIndex (0,1,3), areaIndex (1,3,9), (1023/1000)⟩ [11, 3] ⟨areaIndex (1,3,9),true,(158053/1000000)⟩, .support 53 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [37, 59] ⟨areaIndex (0,2,5),true,(1401/10000)⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,0,4, false⟩,[5, 378, 392, 48, 3, 4],⟨areaIndex (0,4,7),false,(4811/10000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,5, false⟩,[6, 379, 393, 49, 1, 35, 297],⟨areaIndex (2,5,7),false,(70973/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[7, 380, 394, 50, 16, 381],⟨areaIndex (3,5,7),true,(34891/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,3,4, true⟩,[7, 32, 33, 394, 7],⟨areaIndex (3,4,8),false,(439633/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (3,4,8),false,(439633/1000000)⟩, ⟨areaIndex (3,5,7),true,(34891/200000)⟩, ⟨areaIndex (2,5,7),false,(70973/125000)⟩,
   ⟨areaIndex (0,4,7),false,(4811/10000)⟩, ⟨areaIndex (0,2,5),true,(1401/10000)⟩, ⟨areaIndex (1,3,9),true,(158053/1000000)⟩,
   ⟨areaIndex (1,3,4),false,(446157/500000)⟩, ⟨areaIndex (0,1,4),false,(38217/125000)⟩, ⟨areaIndex (0,3,4),false,(79821/125000)⟩,
   ⟨areaIndex (0,1,3),false,(71713/125000)⟩, ⟨areaIndex (4,8,9),true,(70117/250000)⟩, ⟨areaIndex (4,5,9),true,(318989/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,4), 8,0,9, false⟩,[3, 25, 388, 34, 392, 31],⟨areaIndex (0,8,9),true,(21293/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,2, false⟩,[4, 26, 389, 35, 403, 17, 51],⟨areaIndex (1,2,8),true,(153421/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[345, 26, 31, 17, 387, 376, 42],⟨areaIndex (2,8,9),true,(172149/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,4,8, true⟩,[58, 366, 31, 385, 382, 3],⟨areaIndex (4,7,8),false,(260113/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[17, 29, 32, 383, 403, 397, 46],⟨areaIndex (0,5,8),true,(16149/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,4, true⟩,[345, 15, 32, 384, 42, 397],⟨areaIndex (0,4,8),true,(52971/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,1,3, true⟩,[346, 16, 33, 385, 12, 11],⟨areaIndex (1,3,8),false,(251621/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,1,9, true⟩,[347, 17, 34, 386, 347],⟨areaIndex (1,8,9),false,(520837/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,3,4, false⟩,[348, 18, 35, 387, 57, 373],⟨areaIndex (3,4,8),true,(227403/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[309, 10, 378, 385, 411, 56, 408],⟨areaIndex (0,1,7),true,(175571/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,0,9, false⟩,[22, 362, 367, 35, 402, 9],⟨areaIndex (0,7,9),true,(164979/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,1,2, false⟩,[23, 363, 368, 36, 27, 9, 396],⟨areaIndex (1,2,7),true,(151561/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(151561/1000000)⟩, ⟨areaIndex (0,7,9),true,(164979/1000000)⟩, ⟨areaIndex (0,1,7),true,(175571/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(227403/1000000)⟩, ⟨areaIndex (1,8,9),false,(520837/1000000)⟩, ⟨areaIndex (1,3,8),false,(251621/500000)⟩,
   ⟨areaIndex (0,4,8),true,(52971/500000)⟩, ⟨areaIndex (0,5,8),true,(16149/125000)⟩, ⟨areaIndex (4,7,8),false,(260113/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(172149/1000000)⟩, ⟨areaIndex (1,2,8),true,(153421/1000000)⟩, ⟨areaIndex (0,8,9),true,(21293/125000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 64,[375, 37],⟨areaIndex (1,3,4),true,(347159/500000)⟩⟩, .regular ⟨.polynomial 35,[41, 365],⟨areaIndex (1,4,9),true,(355003/500000)⟩⟩,
   .regular ⟨.polynomial 36,[4, 410, 396],⟨areaIndex (0,1,3),true,(361571/1000000)⟩⟩, .regular ⟨.polynomial 54,[410, 9, 6],⟨areaIndex (0,3,4),true,(85269/200000)⟩⟩,
   .regular ⟨.polynomial 54,[24, 411, 10],⟨areaIndex (3,4,8),false,(219813/500000)⟩⟩, .regular ⟨.polynomial 37,[412, 12, 41],⟨areaIndex (0,3,5),true,(95587/250000)⟩⟩,
   .regular ⟨.polynomial 38,[414, 7, 50],⟨areaIndex (0,3,9),true,(360497/1000000)⟩⟩, .regular ⟨.polynomial 39,[14, 407, 374],⟨areaIndex (0,5,7),true,(39399/125000)⟩⟩,
   .regular ⟨.polynomial 40,[18, 399, 391],⟨areaIndex (1,2,4),true,(339421/1000000)⟩⟩, .regular ⟨.polynomial 42,[389, 18, 374],⟨areaIndex (2,5,9),true,(358149/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[16, 11, 414, 410, 25],⟨areaIndex (0,8,9),true,(42621/250000)⟩⟩, .regular ⟨.polynomial 55,[425, 58, 422, 2, 30],⟨areaIndex (1,2,5),true,(34687/250000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(34687/250000)⟩, ⟨areaIndex (0,8,9),true,(42621/250000)⟩, ⟨areaIndex (2,5,9),true,(358149/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(339421/1000000)⟩, ⟨areaIndex (0,5,7),true,(39399/125000)⟩, ⟨areaIndex (0,3,9),true,(360497/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(95587/250000)⟩, ⟨areaIndex (3,4,8),false,(219813/500000)⟩, ⟨areaIndex (0,3,4),true,(85269/200000)⟩,
   ⟨areaIndex (0,1,3),true,(361571/1000000)⟩, ⟨areaIndex (1,4,9),true,(355003/500000)⟩, ⟨areaIndex (1,3,4),true,(347159/500000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 65,[9, 59, 423, 11, 367],⟨areaIndex (0,1,4),true,(10783/100000)⟩⟩, .regular ⟨.polynomial 4,[7, 407, 421, 408, 34],⟨areaIndex (3,5,7),true,(2181/12500)⟩⟩,
   .regular ⟨.polynomial 56,[1, 392, 419, 13, 34],⟨areaIndex (1,4,5),true,(116823/1000000)⟩⟩, .regular ⟨.polynomial 6,[2, 37, 419, 406, 367],⟨areaIndex (0,4,8),true,(105987/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[15, 38, 407, 393, 368],⟨areaIndex (3,4,8),true,(11371/50000)⟩⟩, .regular ⟨.polynomial 57,[51, 381, 392, 386, 25],⟨areaIndex (3,7,9),true,(5149/50000)⟩⟩,
   .regular ⟨.polynomial 45,[422, 382, 7, 387, 42],⟨areaIndex (0,7,9),true,(82503/500000)⟩⟩, .regular ⟨.polynomial 58,[10, 426, 402, 16, 410, 51, 39],⟨areaIndex (1,2,8),true,(123/800)⟩⟩,
   .regular ⟨.polynomial 59,[5, 427, 392, 17, 411, 14, 40],⟨areaIndex (1,5,8),true,(125357/1000000)⟩⟩, .regular ⟨.polynomial 60,[47, 428, 58, 18, 412, 429, 41],⟨areaIndex (1,7,8),true,(110379/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[413, 15, 44, 19, 20, 429, 42],⟨areaIndex (1,8,9),true,(314713/1000000)⟩⟩, .regular ⟨.polynomial 12,[389, 19, 392, 17, 46, 431, 384],⟨areaIndex (4,5,7),true,(26647/200000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(26647/200000)⟩, ⟨areaIndex (1,8,9),true,(314713/1000000)⟩, ⟨areaIndex (1,7,8),true,(110379/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(125357/1000000)⟩, ⟨areaIndex (1,2,8),true,(123/800)⟩, ⟨areaIndex (0,7,9),true,(82503/500000)⟩,
   ⟨areaIndex (3,7,9),true,(5149/50000)⟩, ⟨areaIndex (3,4,8),true,(11371/50000)⟩, ⟨areaIndex (0,4,8),true,(105987/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(116823/1000000)⟩, ⟨areaIndex (3,5,7),true,(2181/12500)⟩, ⟨areaIndex (0,1,4),true,(10783/100000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 46,[388, 20, 46, 432, 393, 431, 385],⟨areaIndex (4,7,8),true,(94497/1000000)⟩⟩, .regular ⟨.polynomial 47,[11, 416, 392, 24, 400, 10, 50],⟨areaIndex (3,5,8),true,(160659/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[23, 407, 20, 26, 437, 414, 381],⟨areaIndex (0,2,7),true,(84569/500000)⟩⟩, .regular ⟨.polynomial 49,[418, 9, 49, 421, 25, 402, 31],⟨areaIndex (3,4,7),true,(39049/200000)⟩⟩,
   .regular ⟨.polynomial 61,[27, 392, 419, 10, 55, 397, 23],⟨areaIndex (1,7,9),true,(231313/1000000)⟩⟩, .regular ⟨.polynomial 51,[2, 437, 417],⟨areaIndex (0,2,3),true,(177569/500000)⟩⟩,
   .regular ⟨.polynomial 18,[437, 14, 13],⟨areaIndex (0,3,4),true,(426407/1000000)⟩⟩, .regular ⟨.polynomial 19,[438, 38, 5],⟨areaIndex (0,3,5),true,(382851/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[440, 13, 14],⟨areaIndex (0,3,9),true,(180493/500000)⟩⟩, .regular ⟨.polynomial 22,[13, 424, 416],⟨areaIndex (1,2,4),true,(1359/4000)⟩⟩,
   .regular ⟨.polynomial 23,[428, 12, 409],⟨areaIndex (1,3,8),true,(296379/1000000)⟩⟩, .regular ⟨.polynomial 62,[426, 13, 10],⟨areaIndex (1,4,7),true,(74469/250000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(74469/250000)⟩, ⟨areaIndex (1,3,8),true,(296379/1000000)⟩, ⟨areaIndex (1,2,4),true,(1359/4000)⟩,
   ⟨areaIndex (0,3,9),true,(180493/500000)⟩, ⟨areaIndex (0,3,5),true,(382851/1000000)⟩, ⟨areaIndex (0,3,4),true,(426407/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(177569/500000)⟩, ⟨areaIndex (1,7,9),true,(231313/1000000)⟩, ⟨areaIndex (3,4,7),true,(39049/200000)⟩,
   ⟨areaIndex (0,2,7),true,(84569/500000)⟩, ⟨areaIndex (3,5,8),true,(160659/1000000)⟩, ⟨areaIndex (4,7,8),true,(94497/1000000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 63,[388, 7, 405],⟨areaIndex (1,4,7),false,(71249/125000)⟩⟩, .regular ⟨.polynomial 66,[428, 389, 14],⟨areaIndex (4,8,9),false,(7603/15625)⟩⟩,
   .regular ⟨.polynomial 25,[14, 407, 404],⟨areaIndex (4,5,9),true,(63847/200000)⟩⟩, .regular ⟨.polynomial 52,[14, 408, 403],⟨areaIndex (4,8,9),true,(280497/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[9],⟨areaIndex (0,1,3),false,(573593/1000000)⟩⟩, .regular ⟨.polynomial 26,[38],⟨areaIndex (0,3,4),false,(638429/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[41],⟨areaIndex (0,1,4),false,(152841/500000)⟩⟩, .regular ⟨.polynomial 27,[30],⟨areaIndex (1,3,4),false,(89217/100000)⟩⟩,
   .support 32 ⟨areaIndex (0,3,9), areaIndex (0,1,3), areaIndex (1,3,9), (1023/1000)⟩ [11, 3] ⟨areaIndex (1,3,9),true,(79291/500000)⟩, .support 53 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [37, 59] ⟨areaIndex (0,2,5),true,(70127/500000)⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,0,4, false⟩,[5, 440, 454, 48, 3, 4],⟨areaIndex (0,4,7),false,(480967/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,5, false⟩,[6, 441, 455, 49, 1, 35, 359],⟨areaIndex (2,5,7),false,(11353/20000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (2,5,7),false,(11353/20000)⟩, ⟨areaIndex (0,4,7),false,(480967/1000000)⟩, ⟨areaIndex (0,2,5),true,(70127/500000)⟩,
   ⟨areaIndex (1,3,9),true,(79291/500000)⟩, ⟨areaIndex (1,3,4),false,(89217/100000)⟩, ⟨areaIndex (0,1,4),false,(152841/500000)⟩,
   ⟨areaIndex (0,3,4),false,(638429/1000000)⟩, ⟨areaIndex (0,1,3),false,(573593/1000000)⟩, ⟨areaIndex (4,8,9),true,(280497/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(63847/200000)⟩, ⟨areaIndex (4,8,9),false,(7603/15625)⟩, ⟨areaIndex (1,4,7),false,(71249/125000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[7, 442, 456, 50, 16, 443],⟨areaIndex (3,5,7),true,(43649/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,3,4, true⟩,[7, 32, 33, 456, 7],⟨areaIndex (3,4,8),false,(219721/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,0,9, false⟩,[3, 25, 450, 34, 454, 31],⟨areaIndex (0,8,9),true,(170553/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[406, 25, 30, 16, 448, 437, 41],⟨areaIndex (2,8,9),true,(43091/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,4,8, true⟩,[57, 427, 30, 446, 443, 2],⟨areaIndex (4,7,8),false,(259837/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[16, 28, 31, 444, 464, 458, 45],⟨areaIndex (0,5,8),true,(32313/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,4, true⟩,[406, 14, 31, 445, 41, 458],⟨areaIndex (0,4,8),true,(10599/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,1,3, true⟩,[407, 15, 32, 446, 11, 10],⟨areaIndex (1,3,8),false,(251537/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,1,9, true⟩,[408, 16, 33, 447, 408],⟨areaIndex (1,8,9),false,(65101/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,3,4, false⟩,[409, 17, 34, 448, 56, 434],⟨areaIndex (3,4,8),true,(113721/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[370, 9, 439, 446, 472, 55, 469],⟨areaIndex (0,1,7),true,(87807/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,0,9, false⟩,[21, 423, 428, 34, 463, 8],⟨areaIndex (0,7,9),true,(165237/1000000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(165237/1000000)⟩, ⟨areaIndex (0,1,7),true,(87807/500000)⟩, ⟨areaIndex (3,4,8),true,(113721/500000)⟩,
   ⟨areaIndex (1,8,9),false,(65101/125000)⟩, ⟨areaIndex (1,3,8),false,(251537/500000)⟩, ⟨areaIndex (0,4,8),true,(10599/100000)⟩,
   ⟨areaIndex (0,5,8),true,(32313/250000)⟩, ⟨areaIndex (4,7,8),false,(259837/1000000)⟩, ⟨areaIndex (2,8,9),true,(43091/250000)⟩,
   ⟨areaIndex (0,8,9),true,(170553/1000000)⟩, ⟨areaIndex (3,4,8),false,(219721/500000)⟩, ⟨areaIndex (3,5,7),true,(43649/250000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.barycentric ⟨(4,8,9), 7,1,2, false⟩,[22, 424, 429, 35, 26, 40, 457],⟨areaIndex (1,2,7),true,(151771/1000000)⟩⟩, .regular ⟨.polynomial 64,[436, 36],⟨areaIndex (1,3,4),true,(694347/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[40, 426],⟨areaIndex (1,4,9),true,(710229/1000000)⟩⟩, .regular ⟨.polynomial 36,[4, 471, 457],⟨areaIndex (0,1,3),true,(180807/500000)⟩⟩,
   .regular ⟨.polynomial 54,[471, 9, 6],⟨areaIndex (0,3,4),true,(6663/15625)⟩⟩, .regular ⟨.polynomial 54,[23, 472, 10],⟨areaIndex (3,4,8),false,(439439/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[473, 12, 40],⟨areaIndex (0,3,5),true,(382911/1000000)⟩⟩, .regular ⟨.polynomial 38,[475, 7, 49],⟨areaIndex (0,3,9),true,(361217/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[14, 468, 435],⟨areaIndex (0,5,7),true,(78813/250000)⟩⟩, .regular ⟨.polynomial 42,[449, 17, 434],⟨areaIndex (2,5,9),true,(89591/250000)⟩⟩,
   .regular ⟨.polynomial 44,[15, 10, 474, 470, 23],⟨areaIndex (0,8,9),true,(34121/200000)⟩⟩, .regular ⟨.polynomial 55,[485, 56, 482, 37, 28],⟨areaIndex (1,2,5),true,(69453/500000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(69453/500000)⟩, ⟨areaIndex (0,8,9),true,(34121/200000)⟩, ⟨areaIndex (2,5,9),true,(89591/250000)⟩,
   ⟨areaIndex (0,5,7),true,(78813/250000)⟩, ⟨areaIndex (0,3,9),true,(361217/1000000)⟩, ⟨areaIndex (0,3,5),true,(382911/1000000)⟩,
   ⟨areaIndex (3,4,8),false,(439439/1000000)⟩, ⟨areaIndex (0,3,4),true,(6663/15625)⟩, ⟨areaIndex (0,1,3),true,(180807/500000)⟩,
   ⟨areaIndex (1,4,9),true,(710229/1000000)⟩, ⟨areaIndex (1,3,4),true,(694347/1000000)⟩, ⟨areaIndex (1,2,7),true,(151771/1000000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 65,[8, 57, 483, 10, 427],⟨areaIndex (0,1,4),true,(107879/1000000)⟩⟩, .regular ⟨.polynomial 4,[6, 467, 481, 468, 32],⟨areaIndex (3,5,7),true,(34921/200000)⟩⟩,
   .regular ⟨.polynomial 56,[1, 452, 479, 12, 32],⟨areaIndex (1,4,5),true,(5843/50000)⟩⟩, .regular ⟨.polynomial 6,[2, 35, 479, 466, 427],⟨areaIndex (0,4,8),true,(53003/500000)⟩⟩,
   .regular ⟨.polynomial 7,[14, 36, 467, 453, 428],⟨areaIndex (3,4,8),true,(227451/1000000)⟩⟩, .regular ⟨.polynomial 57,[49, 441, 452, 446, 24],⟨areaIndex (3,7,9),true,(103167/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[482, 442, 7, 447, 40],⟨areaIndex (0,7,9),true,(165247/1000000)⟩⟩, .regular ⟨.polynomial 58,[45, 486, 462, 15, 470, 49, 37],⟨areaIndex (1,2,8),true,(1539/10000)⟩⟩,
   .regular ⟨.polynomial 59,[5, 487, 452, 16, 471, 13, 38],⟨areaIndex (1,5,8),true,(62739/500000)⟩⟩, .regular ⟨.polynomial 60,[45, 488, 56, 17, 472, 489, 39],⟨areaIndex (1,7,8),true,(110463/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[473, 14, 42, 18, 19, 489, 40],⟨areaIndex (1,8,9),true,(157477/500000)⟩⟩, .regular ⟨.polynomial 12,[449, 18, 452, 16, 44, 491, 444],⟨areaIndex (4,5,7),true,(133341/1000000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(133341/1000000)⟩, ⟨areaIndex (1,8,9),true,(157477/500000)⟩, ⟨areaIndex (1,7,8),true,(110463/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(62739/500000)⟩, ⟨areaIndex (1,2,8),true,(1539/10000)⟩, ⟨areaIndex (0,7,9),true,(165247/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(103167/1000000)⟩, ⟨areaIndex (3,4,8),true,(227451/1000000)⟩, ⟨areaIndex (0,4,8),true,(53003/500000)⟩,
   ⟨areaIndex (1,4,5),true,(5843/50000)⟩, ⟨areaIndex (3,5,7),true,(34921/200000)⟩, ⟨areaIndex (0,1,4),true,(107879/1000000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 46,[448, 19, 44, 492, 453, 491, 445],⟨areaIndex (4,7,8),true,(94511/1000000)⟩⟩, .regular ⟨.polynomial 47,[11, 476, 452, 23, 460, 10, 48],⟨areaIndex (3,5,8),true,(32169/200000)⟩⟩,
   .regular ⟨.polynomial 48,[22, 467, 19, 25, 497, 474, 441],⟨areaIndex (0,2,7),true,(84659/500000)⟩⟩, .regular ⟨.polynomial 49,[478, 9, 47, 481, 24, 462, 30],⟨areaIndex (3,4,7),true,(39067/200000)⟩⟩,
   .regular ⟨.polynomial 61,[26, 452, 479, 10, 53, 457, 22],⟨areaIndex (1,7,9),true,(14469/62500)⟩⟩, .regular ⟨.polynomial 51,[2, 497, 477],⟨areaIndex (0,2,3),true,(177659/500000)⟩⟩,
   .regular ⟨.polynomial 18,[497, 14, 13],⟨areaIndex (0,3,4),true,(426457/1000000)⟩⟩, .regular ⟨.polynomial 19,[498, 37, 5],⟨areaIndex (0,3,5),true,(383097/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[500, 13, 14],⟨areaIndex (0,3,9),true,(180707/500000)⟩⟩, .regular ⟨.polynomial 22,[13, 484, 476],⟨areaIndex (1,2,4),true,(3399/10000)⟩⟩,
   .regular ⟨.polynomial 23,[488, 12, 469],⟨areaIndex (1,3,8),true,(296463/1000000)⟩⟩, .regular ⟨.polynomial 62,[486, 13, 10],⟨areaIndex (1,4,7),true,(148987/500000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(148987/500000)⟩, ⟨areaIndex (1,3,8),true,(296463/1000000)⟩, ⟨areaIndex (1,2,4),true,(3399/10000)⟩,
   ⟨areaIndex (0,3,9),true,(180707/500000)⟩, ⟨areaIndex (0,3,5),true,(383097/1000000)⟩, ⟨areaIndex (0,3,4),true,(426457/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(177659/500000)⟩, ⟨areaIndex (1,7,9),true,(14469/62500)⟩, ⟨areaIndex (3,4,7),true,(39067/200000)⟩,
   ⟨areaIndex (0,2,7),true,(84659/500000)⟩, ⟨areaIndex (3,5,8),true,(32169/200000)⟩, ⟨areaIndex (4,7,8),true,(94511/1000000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 63,[448, 7, 465],⟨areaIndex (1,4,7),false,(569801/1000000)⟩⟩, .regular ⟨.polynomial 66,[488, 449, 14],⟨areaIndex (4,8,9),false,(486351/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[14, 467, 464],⟨areaIndex (4,5,9),true,(319341/1000000)⟩⟩, .regular ⟨.polynomial 52,[14, 468, 463],⟨areaIndex (4,8,9),true,(280511/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[9],⟨areaIndex (0,1,3),false,(573543/1000000)⟩⟩, .regular ⟨.polynomial 26,[37],⟨areaIndex (0,3,4),false,(319193/500000)⟩⟩,
   .regular ⟨.polynomial 27,[40],⟨areaIndex (0,1,4),false,(305653/1000000)⟩⟩, .regular ⟨.polynomial 27,[30],⟨areaIndex (1,3,4),false,(892121/1000000)⟩⟩,
   .support 32 ⟨areaIndex (0,3,9), areaIndex (0,1,3), areaIndex (1,3,9), (1023/1000)⟩ [11, 3] ⟨areaIndex (1,3,9),true,(158787/1000000)⟩, .support 53 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [36, 57] ⟨areaIndex (0,2,5),true,(70161/500000)⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,0,4, false⟩,[5, 500, 514, 47, 3, 4],⟨areaIndex (0,4,7),false,(12023/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,5, false⟩,[6, 501, 515, 48, 1, 35, 419],⟨areaIndex (2,5,7),false,(17737/31250)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (2,5,7),false,(17737/31250)⟩, ⟨areaIndex (0,4,7),false,(12023/25000)⟩, ⟨areaIndex (0,2,5),true,(70161/500000)⟩,
   ⟨areaIndex (1,3,9),true,(158787/1000000)⟩, ⟨areaIndex (1,3,4),false,(892121/1000000)⟩, ⟨areaIndex (0,1,4),false,(305653/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(319193/500000)⟩, ⟨areaIndex (0,1,3),false,(573543/1000000)⟩, ⟨areaIndex (4,8,9),true,(280511/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(319341/1000000)⟩, ⟨areaIndex (4,8,9),false,(486351/1000000)⟩, ⟨areaIndex (1,4,7),false,(569801/1000000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[7, 502, 516, 49, 16, 503],⟨areaIndex (3,5,7),true,(174651/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,3,4, true⟩,[7, 32, 33, 516, 7],⟨areaIndex (3,4,8),false,(21969/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,0,9, false⟩,[3, 25, 510, 34, 514, 31],⟨areaIndex (0,8,9),true,(170629/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[466, 25, 30, 16, 508, 497, 41],⟨areaIndex (2,8,9),true,(172451/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,4,8, true⟩,[56, 487, 30, 506, 503, 2],⟨areaIndex (4,7,8),false,(129869/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[16, 28, 31, 504, 524, 518, 44],⟨areaIndex (0,5,8),true,(64637/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,4, true⟩,[466, 14, 31, 505, 41, 518],⟨areaIndex (0,4,8),true,(106007/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,1,3, true⟩,[467, 15, 32, 506, 11, 10],⟨areaIndex (1,3,8),false,(50301/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,1,9, true⟩,[468, 16, 33, 507, 468],⟨areaIndex (1,8,9),false,(260397/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,3,4, false⟩,[469, 17, 34, 508, 55, 494],⟨areaIndex (3,4,8),true,(113731/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[430, 9, 499, 506, 532, 54, 529],⟨areaIndex (0,1,7),true,(175627/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,0,9, false⟩,[21, 483, 488, 34, 523, 8],⟨areaIndex (0,7,9),true,(82667/500000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(82667/500000)⟩, ⟨areaIndex (0,1,7),true,(175627/1000000)⟩, ⟨areaIndex (3,4,8),true,(113731/500000)⟩,
   ⟨areaIndex (1,8,9),false,(260397/500000)⟩, ⟨areaIndex (1,3,8),false,(50301/100000)⟩, ⟨areaIndex (0,4,8),true,(106007/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(64637/500000)⟩, ⟨areaIndex (4,7,8),false,(129869/500000)⟩, ⟨areaIndex (2,8,9),true,(172451/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(170629/1000000)⟩, ⟨areaIndex (3,4,8),false,(21969/50000)⟩, ⟨areaIndex (3,5,7),true,(174651/1000000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 64,[495, 35],⟨areaIndex (1,3,4),true,(694361/1000000)⟩⟩, .regular ⟨.polynomial 35,[39, 485],⟨areaIndex (1,4,9),true,(710313/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[3, 530, 516],⟨areaIndex (0,1,3),true,(361627/1000000)⟩⟩, .regular ⟨.polynomial 54,[530, 8, 5],⟨areaIndex (0,3,4),true,(426469/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[22, 531, 9],⟨areaIndex (3,4,8),false,(439379/1000000)⟩⟩, .regular ⟨.polynomial 37,[532, 11, 39],⟨areaIndex (0,3,5),true,(383119/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[534, 6, 48],⟨areaIndex (0,3,9),true,(361501/1000000)⟩⟩, .regular ⟨.polynomial 39,[13, 527, 494],⟨areaIndex (0,5,7),true,(157637/500000)⟩⟩,
   .regular ⟨.polynomial 42,[508, 16, 493],⟨areaIndex (2,5,9),true,(358451/1000000)⟩⟩, .regular ⟨.polynomial 44,[14, 9, 533, 529, 22],⟨areaIndex (0,8,9),true,(170649/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[544, 55, 541, 36, 27],⟨areaIndex (1,2,5),true,(4343/31250)⟩⟩, .regular ⟨.polynomial 67,[545, 9, 58, 528, 488],⟨areaIndex (0,1,9),true,(98071/1000000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(98071/1000000)⟩, ⟨areaIndex (1,2,5),true,(4343/31250)⟩, ⟨areaIndex (0,8,9),true,(170649/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(358451/1000000)⟩, ⟨areaIndex (0,5,7),true,(157637/500000)⟩, ⟨areaIndex (0,3,9),true,(361501/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(383119/1000000)⟩, ⟨areaIndex (3,4,8),false,(439379/1000000)⟩, ⟨areaIndex (0,3,4),true,(426469/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(361627/1000000)⟩, ⟨areaIndex (1,4,9),true,(710313/1000000)⟩, ⟨areaIndex (1,3,4),true,(694361/1000000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 65,[9, 57, 543, 11, 487],⟨areaIndex (0,1,4),true,(21579/200000)⟩⟩, .regular ⟨.polynomial 4,[7, 527, 541, 528, 32],⟨areaIndex (3,5,7),true,(87327/500000)⟩⟩,
   .regular ⟨.polynomial 56,[1, 512, 539, 13, 32],⟨areaIndex (1,4,5),true,(14609/125000)⟩⟩, .regular ⟨.polynomial 6,[2, 35, 539, 526, 487],⟨areaIndex (0,4,8),true,(26503/250000)⟩⟩,
   .regular ⟨.polynomial 7,[15, 36, 527, 513, 488],⟨areaIndex (3,4,8),true,(227467/1000000)⟩⟩, .regular ⟨.polynomial 57,[49, 501, 512, 506, 24],⟨areaIndex (3,7,9),true,(103239/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[542, 502, 8, 507, 40],⟨areaIndex (0,7,9),true,(82669/500000)⟩⟩, .regular ⟨.polynomial 58,[45, 546, 522, 16, 530, 49, 37],⟨areaIndex (1,2,8),true,(153961/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[5, 547, 512, 17, 531, 14, 38],⟨areaIndex (1,5,8),true,(1569/12500)⟩⟩, .regular ⟨.polynomial 60,[45, 548, 56, 18, 532, 549, 39],⟨areaIndex (1,7,8),true,(55247/500000)⟩⟩,
   .regular ⟨.polynomial 11,[533, 15, 42, 19, 20, 549, 40],⟨areaIndex (1,8,9),true,(315043/1000000)⟩⟩, .regular ⟨.polynomial 12,[509, 19, 512, 17, 44, 551, 504],⟨areaIndex (4,5,7),true,(66691/500000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(66691/500000)⟩, ⟨areaIndex (1,8,9),true,(315043/1000000)⟩, ⟨areaIndex (1,7,8),true,(55247/500000)⟩,
   ⟨areaIndex (1,5,8),true,(1569/12500)⟩, ⟨areaIndex (1,2,8),true,(153961/1000000)⟩, ⟨areaIndex (0,7,9),true,(82669/500000)⟩,
   ⟨areaIndex (3,7,9),true,(103239/1000000)⟩, ⟨areaIndex (3,4,8),true,(227467/1000000)⟩, ⟨areaIndex (0,4,8),true,(26503/250000)⟩,
   ⟨areaIndex (1,4,5),true,(14609/125000)⟩, ⟨areaIndex (3,5,7),true,(87327/500000)⟩, ⟨areaIndex (0,1,4),true,(21579/200000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 46,[508, 20, 44, 552, 513, 551, 505],⟨areaIndex (4,7,8),true,(94517/1000000)⟩⟩, .regular ⟨.polynomial 47,[11, 536, 512, 24, 520, 10, 48],⟨areaIndex (3,5,8),true,(160911/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[537, 8, 46, 540, 24, 521, 29],⟨areaIndex (3,4,7),true,(19537/100000)⟩⟩, .regular ⟨.polynomial 61,[26, 511, 538, 9, 52, 516, 22],⟨areaIndex (1,7,9),true,(231571/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[555, 12, 11],⟨areaIndex (0,3,4),true,(426479/1000000)⟩⟩, .regular ⟨.polynomial 19,[556, 35, 3],⟨areaIndex (0,3,5),true,(76637/200000)⟩⟩,
   .regular ⟨.polynomial 20,[558, 11, 12],⟨areaIndex (0,3,9),true,(361577/1000000)⟩⟩, .regular ⟨.polynomial 22,[11, 542, 534],⟨areaIndex (1,2,4),true,(339961/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[546, 10, 527],⟨areaIndex (1,3,8),true,(148247/500000)⟩⟩, .regular ⟨.polynomial 62,[544, 11, 8],⟨areaIndex (1,4,7),true,(298011/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[506, 6, 523],⟨areaIndex (1,4,7),false,(284867/500000)⟩⟩, .regular ⟨.polynomial 66,[546, 507, 12],⟨areaIndex (4,8,9),false,(243131/500000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (4,8,9),false,(243131/500000)⟩, ⟨areaIndex (1,4,7),false,(284867/500000)⟩, ⟨areaIndex (1,4,7),true,(298011/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(148247/500000)⟩, ⟨areaIndex (1,2,4),true,(339961/1000000)⟩, ⟨areaIndex (0,3,9),true,(361577/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(76637/200000)⟩, ⟨areaIndex (0,3,4),true,(426479/1000000)⟩, ⟨areaIndex (1,7,9),true,(231571/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(19537/100000)⟩, ⟨areaIndex (3,5,8),true,(160911/1000000)⟩, ⟨areaIndex (4,7,8),true,(94517/1000000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.polynomial 25,[12, 525, 522],⟨areaIndex (4,5,9),true,(159691/500000)⟩⟩, .regular ⟨.polynomial 52,[12, 526, 521],⟨areaIndex (4,8,9),true,(280517/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[9],⟨areaIndex (0,1,3),false,(573521/1000000)⟩⟩, .regular ⟨.polynomial 26,[36],⟨areaIndex (0,3,4),false,(638373/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[39],⟨areaIndex (0,1,4),false,(305639/1000000)⟩⟩, .regular ⟨.polynomial 27,[28],⟨areaIndex (1,3,4),false,(178421/200000)⟩⟩,
   .regular ⟨.polynomial 30,[5],⟨areaIndex (3,4,9),false,(112151/200000)⟩⟩, .support 32 ⟨areaIndex (0,3,9), areaIndex (0,1,3), areaIndex (1,3,9), (1023/1000)⟩ [12, 4] ⟨areaIndex (1,3,9),true,(158867/1000000)⟩,
   .support 53 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [36, 56] ⟨areaIndex (0,2,5),true,(2193/15625)⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,4, false⟩,[6, 559, 573, 46, 4, 5],⟨areaIndex (0,4,7),false,(240451/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,5, false⟩,[7, 560, 574, 47, 1, 35, 478],⟨areaIndex (2,5,7),false,(283777/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[8, 561, 575, 48, 17, 562],⟨areaIndex (3,5,7),true,(10917/62500)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(10917/62500)⟩, ⟨areaIndex (2,5,7),false,(283777/500000)⟩, ⟨areaIndex (0,4,7),false,(240451/500000)⟩,
   ⟨areaIndex (0,2,5),true,(2193/15625)⟩, ⟨areaIndex (1,3,9),true,(158867/1000000)⟩, ⟨areaIndex (3,4,9),false,(112151/200000)⟩,
   ⟨areaIndex (1,3,4),false,(178421/200000)⟩, ⟨areaIndex (0,1,4),false,(305639/1000000)⟩, ⟨areaIndex (0,3,4),false,(638373/1000000)⟩,
   ⟨areaIndex (0,1,3),false,(573521/1000000)⟩, ⟨areaIndex (4,8,9),true,(280517/1000000)⟩, ⟨areaIndex (4,5,9),true,(159691/500000)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,3,4, true⟩,[8, 31, 32, 575, 8],⟨areaIndex (3,4,8),false,(439361/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,0,9, false⟩,[3, 24, 569, 33, 573, 30],⟨areaIndex (0,8,9),true,(85329/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[525, 24, 29, 17, 567, 556, 41],⟨areaIndex (2,8,9),true,(34497/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,4,8, true⟩,[55, 546, 29, 565, 562, 2],⟨areaIndex (4,7,8),false,(259703/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[17, 27, 30, 563, 583, 577, 44],⟨areaIndex (0,5,8),true,(64641/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,4, true⟩,[525, 15, 30, 564, 40, 577],⟨areaIndex (0,4,8),true,(106013/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,1,3, true⟩,[526, 16, 31, 565, 12, 10],⟨areaIndex (1,3,8),false,(502987/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,1,9, true⟩,[527, 17, 32, 566, 527],⟨areaIndex (1,8,9),false,(130197/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,3,4, false⟩,[528, 18, 33, 567, 55, 553],⟨areaIndex (3,4,8),true,(227471/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[489, 9, 558, 565, 591, 54, 588],⟨areaIndex (0,1,7),true,(175631/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,0,9, false⟩,[22, 542, 547, 33, 582, 8],⟨areaIndex (0,7,9),true,(16537/100000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,1,2, false⟩,[23, 543, 548, 34, 27, 39, 576],⟨areaIndex (1,2,7),true,(151891/1000000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(151891/1000000)⟩, ⟨areaIndex (0,7,9),true,(16537/100000)⟩, ⟨areaIndex (0,1,7),true,(175631/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(227471/1000000)⟩, ⟨areaIndex (1,8,9),false,(130197/250000)⟩, ⟨areaIndex (1,3,8),false,(502987/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(106013/1000000)⟩, ⟨areaIndex (0,5,8),true,(64641/500000)⟩, ⟨areaIndex (4,7,8),false,(259703/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(34497/200000)⟩, ⟨areaIndex (0,8,9),true,(85329/500000)⟩, ⟨areaIndex (3,4,8),false,(439361/1000000)⟩] ++ state42

theorem steps43_checked : replay facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.barycentric ⟨(4,8,9), 7,3,4, true⟩,[24, 544, 549, 35, 11, 17],⟨areaIndex (3,4,7),false,(430291/1000000)⟩⟩, .regular ⟨.polynomial 64,[556, 36],⟨areaIndex (1,3,4),true,(694367/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[40, 546],⟨areaIndex (1,4,9),true,(88793/125000)⟩⟩, .regular ⟨.polynomial 36,[5, 591, 577],⟨areaIndex (0,1,3),true,(361631/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[591, 10, 7],⟨areaIndex (0,3,4),true,(106621/250000)⟩⟩, .regular ⟨.polynomial 54,[25, 592, 11],⟨areaIndex (3,4,8),false,(1373/3125)⟩⟩,
   .regular ⟨.polynomial 37,[593, 13, 40],⟨areaIndex (0,3,5),true,(383193/1000000)⟩⟩, .regular ⟨.polynomial 38,[595, 8, 49],⟨areaIndex (0,3,9),true,(361609/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[15, 588, 555],⟨areaIndex (0,5,7),true,(157641/500000)⟩⟩, .regular ⟨.polynomial 42,[569, 18, 554],⟨areaIndex (2,5,9),true,(71697/200000)⟩⟩,
   .regular ⟨.polynomial 68,[29, 549, 58, 595, 594],⟨areaIndex (0,1,5),false,(374473/1000000)⟩⟩, .regular ⟨.polynomial 44,[17, 12, 595, 591, 25],⟨areaIndex (0,8,9),true,(34133/200000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(34133/200000)⟩, ⟨areaIndex (0,1,5),false,(374473/1000000)⟩, ⟨areaIndex (2,5,9),true,(71697/200000)⟩,
   ⟨areaIndex (0,5,7),true,(157641/500000)⟩, ⟨areaIndex (0,3,9),true,(361609/1000000)⟩, ⟨areaIndex (0,3,5),true,(383193/1000000)⟩,
   ⟨areaIndex (3,4,8),false,(1373/3125)⟩, ⟨areaIndex (0,3,4),true,(106621/250000)⟩, ⟨areaIndex (0,1,3),true,(361631/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(88793/125000)⟩, ⟨areaIndex (1,3,4),true,(694367/1000000)⟩, ⟨areaIndex (3,4,7),false,(430291/1000000)⟩] ++ state43

theorem steps44_checked : replay facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.polynomial 55,[606, 57, 603, 40, 31],⟨areaIndex (1,2,5),true,(27801/200000)⟩⟩, .regular ⟨.polynomial 65,[9, 58, 604, 11, 548],⟨areaIndex (0,1,4),true,(107901/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[42, 30, 591, 12, 546],⟨areaIndex (1,2,3),true,(132599/1000000)⟩⟩, .regular ⟨.polynomial 69,[35, 550, 11, 573, 13],⟨areaIndex (0,3,5),false,(13467/15625)⟩⟩,
   .regular ⟨.polynomial 4,[9, 590, 604, 591, 37],⟨areaIndex (3,5,7),true,(174673/1000000)⟩⟩, .regular ⟨.polynomial 56,[3, 575, 602, 15, 37],⟨areaIndex (1,4,5),true,(29219/250000)⟩⟩,
   .regular ⟨.polynomial 6,[4, 40, 602, 589, 550],⟨areaIndex (0,4,8),true,(21203/200000)⟩⟩, .regular ⟨.polynomial 7,[17, 41, 590, 576, 551],⟨areaIndex (3,4,8),true,(227473/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[53, 564, 575, 569, 28],⟨areaIndex (3,7,9),true,(20653/200000)⟩⟩, .regular ⟨.polynomial 45,[605, 565, 9, 570, 45],⟨areaIndex (0,7,9),true,(165371/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[4, 609, 574, 18, 593, 15, 42],⟨areaIndex (1,5,8),true,(62767/500000)⟩⟩, .regular ⟨.polynomial 60,[49, 610, 58, 19, 594, 611, 43],⟨areaIndex (1,7,8),true,(55253/500000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(55253/500000)⟩, ⟨areaIndex (1,5,8),true,(62767/500000)⟩, ⟨areaIndex (0,7,9),true,(165371/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(20653/200000)⟩, ⟨areaIndex (3,4,8),true,(227473/1000000)⟩, ⟨areaIndex (0,4,8),true,(21203/200000)⟩,
   ⟨areaIndex (1,4,5),true,(29219/250000)⟩, ⟨areaIndex (3,5,7),true,(174673/1000000)⟩, ⟨areaIndex (0,3,5),false,(13467/15625)⟩,
   ⟨areaIndex (1,2,3),true,(132599/1000000)⟩, ⟨areaIndex (0,1,4),true,(107901/1000000)⟩, ⟨areaIndex (1,2,5),true,(27801/200000)⟩] ++ state44

theorem steps45_checked : replay facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step :=
  [.regular ⟨.polynomial 11,[595, 16, 46, 20, 21, 611, 44],⟨areaIndex (1,8,9),true,(157537/500000)⟩⟩, .regular ⟨.polynomial 12,[571, 20, 574, 18, 48, 613, 566],⟨areaIndex (4,5,7),true,(133397/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[570, 21, 48, 614, 575, 613, 567],⟨areaIndex (4,7,8),true,(94519/1000000)⟩⟩, .regular ⟨.polynomial 47,[10, 598, 574, 25, 582, 9, 52],⟨areaIndex (3,5,8),true,(32187/200000)⟩⟩,
   .regular ⟨.polynomial 48,[24, 589, 21, 28, 619, 596, 563],⟨areaIndex (0,2,7),true,(42353/250000)⟩⟩, .regular ⟨.polynomial 49,[600, 8, 51, 603, 26, 584, 33],⟨areaIndex (3,4,7),true,(24423/125000)⟩⟩,
   .regular ⟨.polynomial 61,[28, 574, 601, 9, 57, 579, 24],⟨areaIndex (1,7,9),true,(46319/200000)⟩⟩, .regular ⟨.polynomial 18,[618, 12, 11],⟨areaIndex (0,3,4),true,(53311/125000)⟩⟩,
   .regular ⟨.polynomial 19,[619, 39, 4],⟨areaIndex (0,3,5),true,(383217/1000000)⟩⟩, .regular ⟨.polynomial 20,[621, 11, 12],⟨areaIndex (0,3,9),true,(90409/250000)⟩⟩,
   .regular ⟨.polynomial 21,[41, 22, 579],⟨areaIndex (0,5,9),true,(392947/1000000)⟩⟩, .regular ⟨.polynomial 23,[609, 11, 590],⟨areaIndex (1,3,8),true,(148253/500000)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(148253/500000)⟩, ⟨areaIndex (0,5,9),true,(392947/1000000)⟩, ⟨areaIndex (0,3,9),true,(90409/250000)⟩,
   ⟨areaIndex (0,3,5),true,(383217/1000000)⟩, ⟨areaIndex (0,3,4),true,(53311/125000)⟩, ⟨areaIndex (1,7,9),true,(46319/200000)⟩,
   ⟨areaIndex (3,4,7),true,(24423/125000)⟩, ⟨areaIndex (0,2,7),true,(42353/250000)⟩, ⟨areaIndex (3,5,8),true,(32187/200000)⟩,
   ⟨areaIndex (4,7,8),true,(94519/1000000)⟩, ⟨areaIndex (4,5,7),true,(133397/1000000)⟩, ⟨areaIndex (1,8,9),true,(157537/500000)⟩] ++ state45

theorem steps46_checked : replay facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step :=
  [.regular ⟨.polynomial 62,[607, 12, 9],⟨areaIndex (1,4,7),true,(11921/40000)⟩⟩, .regular ⟨.polynomial 63,[569, 6, 586],⟨areaIndex (1,4,7),false,(56971/100000)⟩⟩,
   .regular ⟨.polynomial 70,[15, 14, 585],⟨areaIndex (1,5,7),true,(4113/12500)⟩⟩, .regular ⟨.polynomial 71,[16, 14, 584],⟨areaIndex (1,5,9),true,(66701/125000)⟩⟩,
   .regular ⟨.polynomial 72,[23, 19, 586],⟨areaIndex (3,5,9),true,(185469/500000)⟩⟩, .regular ⟨.polynomial 25,[15, 590, 587],⟨areaIndex (4,5,9),true,(319397/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[15, 591, 586],⟨areaIndex (4,8,9),true,(280519/1000000)⟩⟩, .regular ⟨.polynomial 26,[11],⟨areaIndex (0,1,3),false,(71689/125000)⟩⟩,
   .regular ⟨.polynomial 26,[40],⟨areaIndex (0,3,4),false,(638369/1000000)⟩⟩, .regular ⟨.polynomial 27,[31],⟨areaIndex (1,3,4),false,(892099/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[4],⟨areaIndex (2,5,9),false,(680603/1000000)⟩⟩, .regular ⟨.polynomial 30,[5],⟨areaIndex (3,4,9),false,(28037/50000)⟩⟩]

def state47 : List Endpoint :=
  [⟨areaIndex (3,4,9),false,(28037/50000)⟩, ⟨areaIndex (2,5,9),false,(680603/1000000)⟩, ⟨areaIndex (1,3,4),false,(892099/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(638369/1000000)⟩, ⟨areaIndex (0,1,3),false,(71689/125000)⟩, ⟨areaIndex (4,8,9),true,(280519/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(319397/1000000)⟩, ⟨areaIndex (3,5,9),true,(185469/500000)⟩, ⟨areaIndex (1,5,9),true,(66701/125000)⟩,
   ⟨areaIndex (1,5,7),true,(4113/12500)⟩, ⟨areaIndex (1,4,7),false,(56971/100000)⟩, ⟨areaIndex (1,4,7),true,(11921/40000)⟩] ++ state46

theorem steps47_checked : replay facts clauses state46 steps47 = some state47 := by decide +kernel

def steps48 : List Step :=
  [.support 32 ⟨areaIndex (0,3,9), areaIndex (0,1,3), areaIndex (1,3,9), (1023/1000)⟩ [14, 4] ⟨areaIndex (1,3,9),true,(9931/62500)⟩, .support 53 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [40, 62] ⟨areaIndex (0,2,5),true,(28073/200000)⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,0,1, true⟩,[6, 624, 638, 52, 6],⟨areaIndex (0,1,7),false,(48439/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,2, true⟩,[7, 625, 639, 53, 645, 593],⟨areaIndex (0,2,7),false,(566287/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,0,5, false⟩,[8, 626, 640, 54, 41, 36],⟨areaIndex (0,5,7),false,(643087/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,1,5, false⟩,[9, 627, 641, 55, 644, 588],⟨areaIndex (1,5,7),false,(16349/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,5, false⟩,[10, 628, 642, 56, 4, 41, 546],⟨areaIndex (2,5,7),false,(283771/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[11, 629, 643, 57, 22, 630],⟨areaIndex (3,5,7),true,(4367/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,3,4, true⟩,[11, 36, 37, 643, 11],⟨areaIndex (3,4,8),false,(219677/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,4,5, true⟩,[11, 27, 20, 631, 590, 548],⟨areaIndex (4,5,7),false,(49799/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[593, 2, 19, 632, 635, 624, 48],⟨areaIndex (2,7,9),true,(23587/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[594, 31, 36, 23, 636, 625, 49],⟨areaIndex (2,8,9),true,(172499/1000000)⟩⟩]

def state48 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(172499/1000000)⟩, ⟨areaIndex (2,7,9),true,(23587/200000)⟩, ⟨areaIndex (4,5,7),false,(49799/125000)⟩,
   ⟨areaIndex (3,4,8),false,(219677/500000)⟩, ⟨areaIndex (3,5,7),true,(4367/25000)⟩, ⟨areaIndex (2,5,7),false,(283771/500000)⟩,
   ⟨areaIndex (1,5,7),false,(16349/25000)⟩, ⟨areaIndex (0,5,7),false,(643087/1000000)⟩, ⟨areaIndex (0,2,7),false,(566287/1000000)⟩,
   ⟨areaIndex (0,1,7),false,(48439/125000)⟩, ⟨areaIndex (0,2,5),true,(28073/200000)⟩, ⟨areaIndex (1,3,9),true,(9931/62500)⟩] ++ state47

theorem steps48_checked : replay facts clauses state47 steps48 = some state48 := by decide +kernel

def steps49 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,8), 7,4,8, true⟩,[65, 615, 36, 634, 631, 3],⟨areaIndex (4,7,8),false,(25969/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[23, 34, 37, 632, 652, 646, 52],⟨areaIndex (0,5,8),true,(25857/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,1,3, true⟩,[594, 19, 37, 633, 16, 13],⟨areaIndex (1,3,8),false,(251489/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,3,4, false⟩,[595, 20, 38, 634, 61, 620],⟨areaIndex (3,4,8),true,(9099/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,3,7, false⟩,[596, 21, 39, 635, 638, 63, 43],⟨areaIndex (3,7,8),false,(26333/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,3,9, false⟩,[597, 22, 40, 636, 599, 17],⟨areaIndex (3,8,9),false,(290143/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,2,5, false⟩,[12, 613, 42, 43, 53, 11],⟨areaIndex (2,5,8),false,(371161/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[559, 11, 628, 635, 661, 63, 658],⟨areaIndex (0,1,7),true,(10977/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,2,9, true⟩,[21, 613, 8, 628, 21],⟨areaIndex (2,8,9),false,(494603/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,2,9, true⟩,[3, 613, 48, 624, 598, 0],⟨areaIndex (2,7,9),false,(101499/250000)⟩⟩]

def state49 : List Endpoint :=
  [⟨areaIndex (2,7,9),false,(101499/250000)⟩, ⟨areaIndex (2,8,9),false,(494603/1000000)⟩, ⟨areaIndex (0,1,7),true,(10977/62500)⟩,
   ⟨areaIndex (2,5,8),false,(371161/1000000)⟩, ⟨areaIndex (3,8,9),false,(290143/500000)⟩, ⟨areaIndex (3,7,8),false,(26333/125000)⟩,
   ⟨areaIndex (3,4,8),true,(9099/40000)⟩, ⟨areaIndex (1,3,8),false,(251489/500000)⟩, ⟨areaIndex (0,5,8),true,(25857/200000)⟩,
   ⟨areaIndex (4,7,8),false,(25969/100000)⟩] ++ state48

theorem steps49_checked : replay facts clauses state48 steps49 = some state49 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(361631/1000000)⟩, ⟨areaIndex (0,1,3),false,(71689/125000)⟩, ⟨areaIndex (0,1,4),true,(107901/1000000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,7),true,(10977/62500)⟩, ⟨areaIndex (0,1,7),false,(48439/125000)⟩,
   ⟨areaIndex (0,2,5),true,(28073/200000)⟩, ⟨areaIndex (0,2,7),true,(42353/250000)⟩, ⟨areaIndex (0,2,7),false,(566287/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(53311/125000)⟩, ⟨areaIndex (0,3,4),false,(638369/1000000)⟩, ⟨areaIndex (0,3,5),true,(383217/1000000)⟩,
   ⟨areaIndex (0,3,5),false,(13467/15625)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,9),true,(90409/250000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,5,7),true,(157641/500000)⟩,
   ⟨areaIndex (0,5,7),false,(643087/1000000)⟩, ⟨areaIndex (0,5,8),true,(25857/200000)⟩, ⟨areaIndex (0,5,9),true,(392947/1000000)⟩,
   ⟨areaIndex (0,5,9),false,(880137/1000000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(132599/1000000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (1,2,5),true,(27801/200000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,3,4),true,(694367/1000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,8),true,(148253/500000)⟩, ⟨areaIndex (1,3,8),false,(251489/500000)⟩, ⟨areaIndex (1,3,9),true,(9931/62500)⟩,
   ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩, ⟨areaIndex (1,4,5),true,(29219/250000)⟩, ⟨areaIndex (1,4,5),false,(263643/500000)⟩,
   ⟨areaIndex (1,4,7),false,(56971/100000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,9),true,(88793/125000)⟩,
   ⟨areaIndex (1,4,9),false,(178861/200000)⟩, ⟨areaIndex (1,5,9),true,(66701/125000)⟩, ⟨areaIndex (1,5,9),false,(47597362399/50000000000)⟩,
   ⟨areaIndex (1,7,8),true,(55253/500000)⟩, ⟨areaIndex (1,8,9),true,(157537/500000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,9),false,(721/1000)⟩,
   ⟨areaIndex (2,5,7),true,(279/1000)⟩, ⟨areaIndex (2,5,8),false,(371161/1000000)⟩, ⟨areaIndex (2,5,9),true,(71697/200000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(23587/200000)⟩, ⟨areaIndex (2,7,9),false,(101499/250000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(9099/40000)⟩, ⟨areaIndex (3,4,8),false,(219677/500000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,9),false,(28037/50000)⟩, ⟨areaIndex (3,5,9),true,(185469/500000)⟩,
   ⟨areaIndex (3,5,9),false,(787137/1000000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,7,8),false,(26333/125000)⟩,
   ⟨areaIndex (4,5,7),true,(133397/1000000)⟩, ⟨areaIndex (4,5,7),false,(49799/125000)⟩, ⟨areaIndex (4,5,9),true,(319397/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(94519/1000000)⟩, ⟨areaIndex (4,7,8),false,(25969/100000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩,
   ⟨areaIndex (4,8,9),true,(280519/1000000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩]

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
  have hb41 := replay_sound hs hx hr hb40 steps40_checked
  have hb42 := replay_sound hs hx hr hb41 steps41_checked
  have hb43 := replay_sound hs hx hr hb42 steps42_checked
  have hb44 := replay_sound hs hx hr hb43 steps43_checked
  have hb45 := replay_sound hs hx hr hb44 steps44_checked
  have hb46 := replay_sound hs hx hr hb45 steps45_checked
  have hb47 := replay_sound hs hx hr hb46 steps46_checked
  have hb48 := replay_sound hs hx hr hb47 steps47_checked
  have hb49 := replay_sound hs hx hr hb48 steps48_checked
  have hb50 := replay_sound hs hx hr hb49 steps49_checked
  have hsub : exported.all (state49.contains) = true := by decide +kernel
  intro e he
  exact hb50 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmpmpmpmpStage1
