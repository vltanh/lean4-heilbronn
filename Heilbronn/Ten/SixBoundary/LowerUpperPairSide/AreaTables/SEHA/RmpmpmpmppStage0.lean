module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage SE_HA/rmpmpmpmpp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmpmpmppStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(515149/1000000)), ((21139/200000),(510329/1000000)), ((222839/500000),(881577/1000000)), ((118469/250000),(907/1000)), ((21139/200000),(8244/15625)), ((12577/25000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((829/2000),(86881/100000)), ((60071/200000),(187353/250000)), ((39739/200000),(63251/100000)), ((148181/500000),(820587/1000000)), ((816039/1000000),(1)), ((119863/1000000),(136341/250000))]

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
   Bracket.fact (5,7,9) true, Bracket.fact (0,4,7) false, Bracket.fact (1,3,8) true,
   Bracket.fact (1,4,7) false, Bracket.fact (4,8,9) true, Bracket.fact (5,8,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(99672342099/125000000000)⟩, ⟨areaIndex (2,3,9),false,(218163678057/500000000000)⟩, ⟨areaIndex (2,3,5),false,(479275973/500000000)⟩,
   ⟨areaIndex (1,5,9),false,(47597362399/50000000000)⟩, ⟨areaIndex (1,4,9),false,(178861/200000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (1,3,4),false,(178861/200000)⟩, ⟨areaIndex (1,2,9),false,(52892263881/125000000000)⟩, ⟨areaIndex (0,5,9),false,(880137/1000000)⟩,
   ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,2,9),false,(108357169811/200000000000)⟩,
   ⟨areaIndex (0,1,9),false,(106113718147/200000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(279/1000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(279/1000)⟩,
   ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(279/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(347/500)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,7),true,(279/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(279/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (1,5,9),true,(347/500)⟩, ⟨areaIndex (1,4,9),true,(347/500)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(21139/200000)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩,
   ⟨areaIndex (1,3,8),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,4),true,(347/500)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,9),true,(347/500)⟩, ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,8),true,(93/1000)⟩, ⟨areaIndex (0,1,9),true,(97812882657/1000000000000)⟩,
   ⟨areaIndex (0,1,8),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(21139/200000)⟩,
   ⟨areaIndex (0,1,3),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (99672342099/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,2,9) true false
      [((1),[2, 13]), ((-1),[1, 13])] (52892263881/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (108357169811/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (106113718147/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,9) true true
      [((-1),[1, 13]), ((1),[0, 1]), ((-1),[0, 12])] (97812882657/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (21139/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def terms0 : SignedPoly := [((-10137/20000),[]), ((-1),[(2,5,9)]), ((-1),[(2,7,8)]), ((-1),[(7,8,9)])]

def clause0 : Clause := [(terms0.index facts).getD []]

theorem clause0_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause0).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms0 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 9 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms0,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation1 : Relation := .fan (1,3,4) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (2,5,9) 7

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .fan (2,5,9) 8

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨0,1,2,5,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨1,2,3,4,9⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨1,3,4,8,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨2,0,1,5,9⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨2,3,5,8,9⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨5,0,1,2,9⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨5,1,2,8,9⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨5,2,3,4,9⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨7,2,3,5,8⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .plucker ⟨8,0,2,7,9⟩

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .plucker ⟨8,1,2,3,4⟩

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .plucker ⟨8,2,4,5,9⟩

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .plucker ⟨9,0,1,2,5⟩

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .plucker ⟨9,0,3,4,5⟩

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .plucker ⟨9,0,5,7,8⟩

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .plucker ⟨9,1,2,3,8⟩

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 1 3 2 5 8 9

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .six 1 4 3 5 8 9

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .six 2 5 0 1 3 7

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .six 2 5 0 7 8 9

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .six 2 5 1 3 8 9

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .six 2 8 0 1 5 9

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .six 3 7 1 2 5 9

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .six 3 7 2 5 8 9

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .six 5 9 0 1 4 8

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .six 5 9 1 3 4 8

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .six 7 8 0 1 4 9

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .six 7 8 0 2 5 9

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .affine (0,1,3,7)

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .affine (0,2,4,8)

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .affine (0,3,4,8)

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .affine (0,3,7,9)

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .affine (1,2,4,8)

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .affine (1,2,5,9)

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .affine (1,3,7,8)

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .affine (2,3,5,9)

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .affine (2,3,7,8)

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .affine (2,4,5,8)

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .affine (2,5,7,8)

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .affine (2,5,8,9)

def clause43 : Clause := [(relation43.index facts true).getD []]

def terms44 : SignedPoly := [((1),[]), ((-1),[(0,1,3)]), ((-1),[(0,3,4)])]

def clause44 : Clause := [(terms44.index facts).getD []]

theorem clause44_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause44).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms44 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms44,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms45 : SignedPoly := [((1),[]), ((-1),[(0,1,4)]), ((-1),[(1,3,4)])]

def clause45 : Clause := [(terms45.index facts).getD []]

theorem clause45_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause45).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms45 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms45,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms46 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause46 : Clause := [(terms46.index facts).getD []]

theorem clause46_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause46).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms46 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms46,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms47 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause47 : Clause := [(terms47.index facts).getD []]

theorem clause47_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause47).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms47 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms47,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms48 : SignedPoly := [((-1),[(0,3,9),(0,1,3)]), ((1023/1000),[(0,3,9)]), ((-1023/1000),[(1,3,9)])]

def clause48 : Clause := [(terms48.index facts).getD []]

theorem clause48_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause48).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms48 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 9) (c := 2) (d := 1) (e := 0) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms48,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms49 : SignedPoly := [((1),[(3,8,9),(5,8,9)]), ((-1023/1000),[(3,8,9)]), ((1023/1000),[(3,5,9)])]

def clause49 : Clause := [(terms49.index facts).getD []]

theorem clause49_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause49).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms49 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 9) (b := 3) (c := 4) (d := 5) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms49,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms50 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause50 : Clause := [(terms50.index facts).getD []]

theorem clause50_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause50).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms50 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms50,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms51 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,4)]), ((1),[(3,7,8)]), ((1),[(4,7,8)])]

def clause51 : Clause := [(terms51.index facts).getD []]

theorem clause51_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause51).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms51 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 1 3 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms51,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms52 : SignedPoly := [((-10137/20000),[]), ((-1),[(1,4,9)]), ((-1),[(1,7,8)]), ((-1),[(7,8,9)])]

def clause52 : Clause := [(terms52.index facts).getD []]

theorem clause52_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause52).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms52 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 1 9 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms52,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms53 : SignedPoly := [((-10137/20000),[]), ((-1),[(1,5,9)]), ((-1),[(1,7,8)]), ((-1),[(7,8,9)])]

def clause53 : Clause := [(terms53.index facts).getD []]

theorem clause53_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause53).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms53 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 1 9 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms53,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms54 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(3,7,8)]), ((1),[(5,7,8)])]

def clause54 : Clause := [(terms54.index facts).getD []]

theorem clause54_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause54).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms54 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 3 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms54,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation55 : Relation := .fan (0,1,3) 7

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .fan (0,2,3) 7

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .fan (0,3,4) 8

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .fan (0,3,5) 8

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .fan (1,2,4) 8

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .fan (4,8,9) 7

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .fan (5,8,9) 7

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .plucker ⟨0,4,7,8,9⟩

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .plucker ⟨1,0,2,5,9⟩

def clause63 : Clause := [(relation63.index facts false).getD []]

def relation64 : Relation := .plucker ⟨4,0,1,3,5⟩

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .plucker ⟨4,0,3,5,9⟩

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .plucker ⟨7,2,3,8,9⟩

def clause66 : Clause := [(relation66.index facts false).getD []]

def relation67 : Relation := .plucker ⟨7,2,5,8,9⟩

def clause67 : Clause := [(relation67.index facts true).getD []]

def relation68 : Relation := .plucker ⟨8,0,1,2,9⟩

def clause68 : Clause := [(relation68.index facts false).getD []]

def relation69 : Relation := .plucker ⟨8,3,4,7,9⟩

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .plucker ⟨9,0,4,5,7⟩

def clause70 : Clause := [(relation70.index facts true).getD []]

def relation71 : Relation := .plucker ⟨9,2,5,7,8⟩

def clause71 : Clause := [(relation71.index facts true).getD []]

def relation72 : Relation := .six 0 3 1 2 4 8

def clause72 : Clause := [(relation72.index facts false).getD []]

def relation73 : Relation := .six 0 3 1 4 5 8

def clause73 : Clause := [(relation73.index facts false).getD []]

def relation74 : Relation := .six 0 3 1 4 7 8

def clause74 : Clause := [(relation74.index facts true).getD []]

def relation75 : Relation := .six 0 3 4 7 8 9

def clause75 : Clause := [(relation75.index facts true).getD []]

def relation76 : Relation := .six 2 7 0 1 3 5

def clause76 : Clause := [(relation76.index facts false).getD []]

def relation77 : Relation := .six 3 4 1 2 5 9

def clause77 : Clause := [(relation77.index facts false).getD []]

def relation78 : Relation := .six 4 8 0 1 3 5

def clause78 : Clause := [(relation78.index facts true).getD []]

def relation79 : Relation := .six 7 9 2 3 4 5

def clause79 : Clause := [(relation79.index facts false).getD []]

def relation80 : Relation := .six 7 9 2 3 5 8

def clause80 : Clause := [(relation80.index facts true).getD []]

def relation81 : Relation := .six 7 9 2 4 5 8

def clause81 : Clause := [(relation81.index facts true).getD []]

def relation82 : Relation := .affine (0,2,3,7)

def clause82 : Clause := [(relation82.index facts true).getD []]

def relation83 : Relation := .affine (0,3,5,8)

def clause83 : Clause := [(relation83.index facts true).getD []]

def relation84 : Relation := .affine (0,5,7,8)

def clause84 : Clause := [(relation84.index facts false).getD []]

def relation85 : Relation := .affine (2,5,7,9)

def clause85 : Clause := [(relation85.index facts true).getD []]

def relation86 : Relation := .affine (3,7,8,9)

def clause86 : Clause := [(relation86.index facts true).getD []]

def relation87 : Relation := .affine (4,7,8,9)

def clause87 : Clause := [(relation87.index facts true).getD []]

def relation88 : Relation := .affine (5,7,8,9)

def clause88 : Clause := [(relation88.index facts true).getD []]

def terms89 : SignedPoly := [((1),[(0,5,7),(2,5,7)]), ((1023/1000),[(0,5,7)]), ((1023/1000),[(0,2,5)])]

def clause89 : Clause := [(terms89.index facts).getD []]

theorem clause89_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause89).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms89 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 0) (c := 1) (d := 2) (e := 7) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms89,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms90 : SignedPoly := [((1),[(2,8,9),(0,8,9)]), ((1023/1000),[(2,8,9)]), ((1023/1000),[(0,2,9)])]

def clause90 : Clause := [(terms90.index facts).getD []]

theorem clause90_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause90).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms90 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 9) (b := 2) (c := 1) (d := 0) (e := 8) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms90,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation91 : Relation := .fan (0,3,9) 7

def clause91 : Clause := [(relation91.index facts false).getD []]

def relation92 : Relation := .fan (1,3,8) 7

def clause92 : Clause := [(relation92.index facts true).getD []]

def relation93 : Relation := .fan (2,3,8) 7

def clause93 : Clause := [(relation93.index facts true).getD []]

def relation94 : Relation := .plucker ⟨1,0,3,4,5⟩

def clause94 : Clause := [(relation94.index facts true).getD []]

def relation95 : Relation := .six 0 3 1 2 5 9

def clause95 : Clause := [(relation95.index facts true).getD []]

def relation96 : Relation := .six 0 3 1 4 8 9

def clause96 : Clause := [(relation96.index facts false).getD []]

def relation97 : Relation := .six 0 3 2 5 8 9

def clause97 : Clause := [(relation97.index facts false).getD []]

def relation98 : Relation := .six 3 7 1 2 8 9

def clause98 : Clause := [(relation98.index facts false).getD []]

def relation99 : Relation := .six 7 8 1 2 5 9

def clause99 : Clause := [(relation99.index facts false).getD []]

def relation100 : Relation := .affine (1,4,8,9)

def clause100 : Clause := [(relation100.index facts true).getD []]

def relation101 : Relation := .affine (2,3,5,7)

def clause101 : Clause := [(relation101.index facts true).getD []]

def relation102 : Relation := .affine (2,3,8,9)

def clause102 : Clause := [(relation102.index facts true).getD []]

def relation103 : Relation := .affine (3,4,8,9)

def clause103 : Clause := [(relation103.index facts false).getD []]

def relation104 : Relation := .affine (3,5,7,9)

def clause104 : Clause := [(relation104.index facts false).getD []]

def relation105 : Relation := .fan (1,3,5) 8

def clause105 : Clause := [(relation105.index facts true).getD []]

def relation106 : Relation := .fan (1,4,7) 8

def clause106 : Clause := [(relation106.index facts false).getD []]

def relation107 : Relation := .fan (1,4,9) 8

def clause107 : Clause := [(relation107.index facts false).getD []]

def relation108 : Relation := .fan (1,5,9) 8

def clause108 : Clause := [(relation108.index facts false).getD []]

def relation109 : Relation := .fan (2,3,5) 7

def clause109 : Clause := [(relation109.index facts true).getD []]

def relation110 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause110 : Clause := [(relation110.index facts true).getD []]

def relation111 : Relation := .plucker ⟨3,0,1,4,5⟩

def clause111 : Clause := [(relation111.index facts false).getD []]

def relation112 : Relation := .plucker ⟨3,1,2,8,9⟩

def clause112 : Clause := [(relation112.index facts false).getD []]

def relation113 : Relation := .plucker ⟨7,1,2,3,8⟩

def clause113 : Clause := [(relation113.index facts false).getD []]

def relation114 : Relation := .plucker ⟨8,1,2,5,9⟩

def clause114 : Clause := [(relation114.index facts true).getD []]

def relation115 : Relation := .plucker ⟨8,1,3,4,9⟩

def clause115 : Clause := [(relation115.index facts true).getD []]

def relation116 : Relation := .plucker ⟨8,1,3,5,9⟩

def clause116 : Clause := [(relation116.index facts true).getD []]

def relation117 : Relation := .plucker ⟨8,3,5,7,9⟩

def clause117 : Clause := [(relation117.index facts true).getD []]

def relation118 : Relation := .plucker ⟨9,1,5,7,8⟩

def clause118 : Clause := [(relation118.index facts true).getD []]

def relation119 : Relation := .six 0 3 1 2 8 9

def clause119 : Clause := [(relation119.index facts true).getD []]

def relation120 : Relation := .six 0 3 1 7 8 9

def clause120 : Clause := [(relation120.index facts false).getD []]

def relation121 : Relation := .six 5 9 1 2 3 4

def clause121 : Clause := [(relation121.index facts true).getD []]

def relation122 : Relation := .affine (1,5,8,9)

def clause122 : Clause := [(relation122.index facts true).getD []]

def relation123 : Relation := .affine (2,3,7,9)

def clause123 : Clause := [(relation123.index facts true).getD []]

def relation124 : Relation := .affine (3,5,8,9)

def clause124 : Clause := [(relation124.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90, clause91, clause92, clause93, clause94, clause95, clause96, clause97, clause98, clause99, clause100, clause101, clause102, clause103, clause104, clause105, clause106, clause107, clause108, clause109, clause110, clause111, clause112, clause113, clause114, clause115, clause116, clause117, clause118, clause119, clause120, clause121, clause122, clause123, clause124]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   clause44_holds S hbox hs,
   clause45_holds S hbox hs,
   clause46_holds S hbox hs,
   clause47_holds S hbox hs,
   clause48_holds S hs,
   clause49_holds S hs,
   clause50_holds S hs,
   clause51_holds S hs,
   clause52_holds S hs,
   clause53_holds S hs,
   clause54_holds S hs,
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation86 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation87 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation88 true (by decide) (by decide +kernel),
   clause89_holds S hs,
   clause90_holds S hs,
   UpperPairSidePair.equation_clause hs relation91 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation92 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation93 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation94 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation95 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation96 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation97 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation98 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation99 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation100 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation101 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation102 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation103 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation104 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation105 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation106 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation107 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation108 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation109 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation110 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation111 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation112 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation113 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation114 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation115 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation116 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation117 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation118 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation119 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation120 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation121 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation122 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation123 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation124 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[0, 13],⟨areaIndex (2,7,8),false,(197529/1000000)⟩⟩, .regular ⟨.polynomial 1,[7, 43, 40],⟨areaIndex (3,4,8),false,(104461/200000)⟩⟩,
   .regular ⟨.polynomial 2,[2, 29, 17],⟨areaIndex (2,5,7),false,(611379/1000000)⟩⟩, .regular ⟨.polynomial 3,[3, 32, 17],⟨areaIndex (2,8,9),false,(425379/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[4, 33, 30],⟨areaIndex (5,8,9),false,(611379/1000000)⟩⟩, .regular ⟨.polynomial 4,[66, 53, 63, 59, 17],⟨areaIndex (0,2,5),true,(34487/250000)⟩⟩,
   .regular ⟨.polynomial 5,[52, 47, 51, 50, 10],⟨areaIndex (1,2,3),true,(101183/1000000)⟩⟩, .regular ⟨.polynomial 6,[49, 45, 48, 46, 13],⟨areaIndex (1,8,9),true,(226181/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[69, 36, 2, 53, 19],⟨areaIndex (1,2,5),true,(142807/1000000)⟩⟩, .regular ⟨.polynomial 8,[43, 37, 42, 38, 11],⟨areaIndex (2,8,9),true,(211021/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[68, 38, 58, 1, 13],⟨areaIndex (0,2,5),true,(17191/100000)⟩⟩, .regular ⟨.polynomial 10,[2, 25, 48, 40, 11],⟨areaIndex (1,5,8),true,(13091/100000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(13091/100000)⟩, ⟨areaIndex (0,2,5),true,(17191/100000)⟩, ⟨areaIndex (2,8,9),true,(211021/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(142807/1000000)⟩, ⟨areaIndex (1,8,9),true,(226181/1000000)⟩, ⟨areaIndex (1,2,3),true,(101183/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(34487/250000)⟩, ⟨areaIndex (5,8,9),false,(611379/1000000)⟩, ⟨areaIndex (2,8,9),false,(425379/1000000)⟩,
   ⟨areaIndex (2,5,7),false,(611379/1000000)⟩, ⟨areaIndex (3,4,8),false,(104461/200000)⟩, ⟨areaIndex (2,7,8),false,(197529/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[44, 35, 40, 37, 14],⟨areaIndex (4,5,9),true,(94401/1000000)⟩⟩, .regular ⟨.polynomial 12,[48, 29, 43, 35, 12],⟨areaIndex (3,5,7),true,(175143/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[69, 27, 61, 4, 13],⟨areaIndex (0,8,9),true,(71569/500000)⟩⟩, .regular ⟨.polynomial 14,[57, 46, 54, 49, 13],⟨areaIndex (1,2,8),true,(19871/200000)⟩⟩,
   .regular ⟨.polynomial 15,[47, 30, 45, 33, 12],⟨areaIndex (4,5,8),true,(60997/500000)⟩⟩, .regular ⟨.polynomial 16,[73, 45, 65, 62, 20],⟨areaIndex (0,2,9),true,(34777/250000)⟩⟩,
   .regular ⟨.polynomial 17,[69, 5, 66, 42, 27],⟨areaIndex (3,5,9),true,(12907/125000)⟩⟩, .regular ⟨.polynomial 18,[67, 32, 4, 34, 14],⟨areaIndex (0,7,9),true,(127341/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[65, 40, 12, 53, 16],⟨areaIndex (1,3,9),true,(55223/500000)⟩⟩, .regular ⟨.polynomial 20,[50, 0, 35, 14, 49, 63, 26],⟨areaIndex (2,8,9),true,(234431/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[36, 66, 42, 62, 3, 61, 26],⟨areaIndex (3,5,8),true,(260221/1000000)⟩⟩, .regular ⟨.polynomial 22,[83, 53, 66, 12, 76, 14, 25],⟨areaIndex (0,1,7),true,(111741/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(111741/1000000)⟩, ⟨areaIndex (3,5,8),true,(260221/1000000)⟩, ⟨areaIndex (2,8,9),true,(234431/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(55223/500000)⟩, ⟨areaIndex (0,7,9),true,(127341/1000000)⟩, ⟨areaIndex (3,5,9),true,(12907/125000)⟩,
   ⟨areaIndex (0,2,9),true,(34777/250000)⟩, ⟨areaIndex (4,5,8),true,(60997/500000)⟩, ⟨areaIndex (1,2,8),true,(19871/200000)⟩,
   ⟨areaIndex (0,8,9),true,(71569/500000)⟩, ⟨areaIndex (3,5,7),true,(175143/1000000)⟩, ⟨areaIndex (4,5,9),true,(94401/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[71, 52, 37, 13, 4, 53, 21],⟨areaIndex (0,8,9),true,(9443/62500)⟩⟩, .regular ⟨.polynomial 24,[67, 53, 45, 16, 4, 54, 27],⟨areaIndex (1,8,9),true,(6357/25000)⟩⟩,
   .regular ⟨.polynomial 25,[84, 4, 74, 10, 82, 55, 29],⟨areaIndex (0,2,8),true,(104891/1000000)⟩⟩, .regular ⟨.polynomial 26,[18, 48, 55, 70, 72, 13, 30],⟨areaIndex (2,3,7),true,(98861/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[57, 49, 42, 0, 56, 50, 24],⟨areaIndex (3,5,7),true,(118451/500000)⟩⟩, .regular ⟨.polynomial 28,[88, 43, 68, 77, 86, 16, 32],⟨areaIndex (0,4,8),true,(107999/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[74, 44, 69, 11, 72, 17, 33],⟨areaIndex (3,4,8),true,(120577/500000)⟩⟩, .regular ⟨.polynomial 30,[90, 44, 69, 78, 87, 50, 40],⟨areaIndex (1,7,8),true,(18967/200000)⟩⟩,
   .regular ⟨.polynomial 31,[21, 45, 60, 79, 14, 48, 40],⟨areaIndex (2,7,8),true,(21239/200000)⟩⟩, .regular ⟨.polynomial 32,[9, 86, 76],⟨areaIndex (0,1,3),true,(297741/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[7, 4, 65],⟨areaIndex (0,2,4),true,(30589/100000)⟩⟩, .regular ⟨.polynomial 34,[87, 5, 4],⟨areaIndex (0,3,4),true,(442153/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(442153/1000000)⟩, ⟨areaIndex (0,2,4),true,(30589/100000)⟩, ⟨areaIndex (0,1,3),true,(297741/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(21239/200000)⟩, ⟨areaIndex (1,7,8),true,(18967/200000)⟩, ⟨areaIndex (3,4,8),true,(120577/500000)⟩,
   ⟨areaIndex (0,4,8),true,(107999/1000000)⟩, ⟨areaIndex (3,5,7),true,(118451/500000)⟩, ⟨areaIndex (2,3,7),true,(98861/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(104891/1000000)⟩, ⟨areaIndex (1,8,9),true,(6357/25000)⟩, ⟨areaIndex (0,8,9),true,(9443/62500)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 35,[89, 16, 57],⟨areaIndex (0,3,9),true,(313341/1000000)⟩⟩, .regular ⟨.polynomial 36,[21, 76, 68],⟨areaIndex (1,2,4),true,(57071/200000)⟩⟩,
   .regular ⟨.polynomial 37,[45, 41, 66],⟨areaIndex (1,2,5),false,(340543/500000)⟩⟩, .regular ⟨.polynomial 38,[82, 7, 61],⟨areaIndex (1,3,8),true,(56167/200000)⟩⟩,
   .regular ⟨.polynomial 39,[42, 41, 68],⟨areaIndex (3,5,9),false,(8761/12500)⟩⟩, .regular ⟨.polynomial 40,[13, 8, 63],⟨areaIndex (2,3,8),true,(37257/125000)⟩⟩,
   .regular ⟨.polynomial 41,[73, 71, 25],⟨areaIndex (2,4,5),true,(153997/500000)⟩⟩, .regular ⟨.polynomial 42,[72, 10, 59],⟨areaIndex (2,5,7),true,(58439/200000)⟩⟩,
   .regular ⟨.polynomial 43,[73, 44, 22],⟨areaIndex (5,8,9),false,(117487/250000)⟩⟩, .regular ⟨.polynomial 44,[9],⟨areaIndex (0,1,3),false,(557847/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[12],⟨areaIndex (0,3,4),false,(702259/1000000)⟩⟩, .regular ⟨.polynomial 45,[91],⟨areaIndex (0,1,4),false,(153/500)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,1,4),false,(153/500)⟩, ⟨areaIndex (0,3,4),false,(702259/1000000)⟩, ⟨areaIndex (0,1,3),false,(557847/1000000)⟩,
   ⟨areaIndex (5,8,9),false,(117487/250000)⟩, ⟨areaIndex (2,5,7),true,(58439/200000)⟩, ⟨areaIndex (2,4,5),true,(153997/500000)⟩,
   ⟨areaIndex (2,3,8),true,(37257/125000)⟩, ⟨areaIndex (3,5,9),false,(8761/12500)⟩, ⟨areaIndex (1,3,8),true,(56167/200000)⟩,
   ⟨areaIndex (1,2,5),false,(340543/500000)⟩, ⟨areaIndex (1,2,4),true,(57071/200000)⟩, ⟨areaIndex (0,3,9),true,(313341/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 46,[5],⟨areaIndex (2,4,9),false,(346003/500000)⟩⟩, .regular ⟨.polynomial 47,[77],⟨areaIndex (4,5,9),false,(153/500)⟩⟩,
   .support 48 ⟨areaIndex (0,3,9), areaIndex (0,1,3), areaIndex (1,3,9), (1023/1000)⟩ [13, 4] ⟨areaIndex (1,3,9),true,(71237/500000)⟩, .support 49 ⟨areaIndex (3,8,9), areaIndex (5,8,9), areaIndex (3,5,9), (1023/1000)⟩ [71, 6] ⟨areaIndex (3,5,9),true,(9427/62500)⟩,
   .regular ⟨.polynomial 50,[77],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,4, false⟩,[7, 96, 106, 29, 5, 6],⟨areaIndex (0,4,7),false,(519123/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[64, 75, 34, 107, 115, 47, 99],⟨areaIndex (1,2,7),true,(94323/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,2, false⟩,[1, 74, 102, 25, 116, 17, 0],⟨areaIndex (1,2,8),true,(25547/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[61, 33, 44, 16, 101, 89, 84],⟨areaIndex (2,8,9),true,(263457/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,5, true⟩,[61, 74, 31, 96, 115, 107, 105],⟨areaIndex (0,5,8),true,(77749/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 8,3,4, false⟩,[61, 72, 32, 46, 102, 83, 82],⟨areaIndex (3,4,8),true,(269143/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[6, 30, 15, 31, 120, 25, 117],⟨areaIndex (0,1,7),true,(79479/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(79479/500000)⟩, ⟨areaIndex (3,4,8),true,(269143/1000000)⟩, ⟨areaIndex (0,5,8),true,(77749/500000)⟩,
   ⟨areaIndex (2,8,9),true,(263457/1000000)⟩, ⟨areaIndex (1,2,8),true,(25547/200000)⟩, ⟨areaIndex (1,2,7),true,(94323/1000000)⟩,
   ⟨areaIndex (0,4,7),false,(519123/1000000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (3,5,9),true,(9427/62500)⟩,
   ⟨areaIndex (1,3,9),true,(71237/500000)⟩, ⟨areaIndex (4,5,9),false,(153/500)⟩, ⟨areaIndex (2,4,9),false,(346003/500000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[7, 37, 89, 18, 121, 26, 118],⟨areaIndex (0,1,8),true,(113993/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,5,9, false⟩,[8, 38, 90, 19, 61, 9],⟨areaIndex (5,8,9),false,(438121/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,0,9, true⟩,[62, 76, 5, 91, 44, 70],⟨areaIndex (0,8,9),false,(84171/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,1,9, true⟩,[63, 77, 6, 92, 108, 66],⟨areaIndex (1,8,9),false,(475297/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[64, 78, 7, 93, 100, 12],⟨areaIndex (3,5,8),true,(13021/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,9, false⟩,[65, 79, 8, 94, 66, 24],⟨areaIndex (3,8,9),false,(526569/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,4,9, false⟩,[66, 80, 9, 95, 17, 16],⟨areaIndex (4,8,9),false,(241879/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,1,4, true⟩,[1, 80, 88, 89, 111, 106, 105],⟨areaIndex (1,4,7),true,(305291/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,2,5, true⟩,[2, 81, 89, 90, 104, 97, 96],⟨areaIndex (2,5,7),true,(305291/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,2,9, true⟩,[3, 82, 90, 91, 70, 65],⟨areaIndex (2,7,9),false,(89333/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,4,8, false⟩,[4, 83, 91, 92, 11, 87],⟨areaIndex (4,7,8),true,(9681/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,5,8, false⟩,[5, 84, 92, 93, 6, 85],⟨areaIndex (5,7,8),true,(95269/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(95269/1000000)⟩, ⟨areaIndex (4,7,8),true,(9681/100000)⟩, ⟨areaIndex (2,7,9),false,(89333/250000)⟩,
   ⟨areaIndex (2,5,7),true,(305291/1000000)⟩, ⟨areaIndex (1,4,7),true,(305291/1000000)⟩, ⟨areaIndex (4,8,9),false,(241879/500000)⟩,
   ⟨areaIndex (3,8,9),false,(526569/1000000)⟩, ⟨areaIndex (3,5,8),true,(13021/50000)⟩, ⟨areaIndex (1,8,9),false,(475297/1000000)⟩,
   ⟨areaIndex (0,8,9),false,(84171/200000)⟩, ⟨areaIndex (5,8,9),false,(438121/1000000)⟩, ⟨areaIndex (0,1,8),true,(113993/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(4,8,9), 7,0,2, false⟩,[5, 85, 90, 1, 37, 45, 54],⟨areaIndex (0,2,7),true,(150379/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,1,2, false⟩,[6, 86, 91, 2, 35, 17, 118],⟨areaIndex (1,2,7),true,(8541/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(5,8,9), 7,0,9, false⟩,[12, 87, 89, 2, 122, 49],⟨areaIndex (0,7,9),true,(89693/500000)⟩⟩, .regular ⟨.barycentric ⟨(5,8,9), 7,2,9, false⟩,[13, 88, 90, 3, 103, 18],⟨areaIndex (2,7,9),true,(203239/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[98, 5],⟨areaIndex (1,3,4),true,(34833/50000)⟩⟩, .regular ⟨.polynomial 52,[45, 90],⟨areaIndex (1,4,9),true,(138937/200000)⟩⟩,
   .regular ⟨.polynomial 53,[46, 91],⟨areaIndex (1,5,9),true,(138937/200000)⟩⟩, .regular ⟨.polynomial 54,[101, 7],⟨areaIndex (2,3,5),true,(695119/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[47, 93],⟨areaIndex (2,5,9),true,(141209/200000)⟩⟩, .regular ⟨.polynomial 55,[21, 134, 124],⟨areaIndex (0,1,3),true,(172479/500000)⟩⟩,
   .regular ⟨.polynomial 56,[9, 135, 54],⟨areaIndex (0,2,3),true,(2139/6250)⟩⟩, .regular ⟨.polynomial 57,[135, 53, 24],⟨areaIndex (0,3,4),true,(235071/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(235071/500000)⟩, ⟨areaIndex (0,2,3),true,(2139/6250)⟩, ⟨areaIndex (0,1,3),true,(172479/500000)⟩,
   ⟨areaIndex (2,5,9),true,(141209/200000)⟩, ⟨areaIndex (2,3,5),true,(695119/1000000)⟩, ⟨areaIndex (1,5,9),true,(138937/200000)⟩,
   ⟨areaIndex (1,4,9),true,(138937/200000)⟩, ⟨areaIndex (1,3,4),true,(34833/50000)⟩, ⟨areaIndex (2,7,9),true,(203239/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(89693/500000)⟩, ⟨areaIndex (1,2,7),true,(8541/62500)⟩, ⟨areaIndex (0,2,7),true,(150379/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 58,[136, 26, 19],⟨areaIndex (0,3,5),true,(254459/500000)⟩⟩, .regular ⟨.polynomial 59,[29, 124, 116],⟨areaIndex (1,2,4),true,(62747/200000)⟩⟩,
   .regular ⟨.polynomial 2,[86, 10, 101],⟨areaIndex (2,5,7),false,(25057/50000)⟩⟩, .regular ⟨.polynomial 60,[16, 105, 100],⟨areaIndex (4,8,9),true,(28281/100000)⟩⟩,
   .regular ⟨.polynomial 61,[16, 103, 101],⟨areaIndex (5,8,9),true,(281269/1000000)⟩⟩, .regular ⟨.polynomial 62,[59, 14, 138, 136, 35],⟨areaIndex (0,8,9),true,(10103/62500)⟩⟩,
   .regular ⟨.polynomial 63,[151, 11, 148, 135, 51],⟨areaIndex (0,1,9),true,(21511/200000)⟩⟩, .regular ⟨.polynomial 7,[152, 10, 80, 136, 102],⟨areaIndex (1,2,5),true,(9419/62500)⟩⟩,
   .regular ⟨.polynomial 64,[151, 117, 142, 15, 45],⟨areaIndex (1,4,5),true,(21251/200000)⟩⟩, .regular ⟨.polynomial 65,[46, 43, 143, 117, 142],⟨areaIndex (3,4,5),false,(14859/50000)⟩⟩,
   .regular ⟨.polynomial 9,[152, 13, 142, 2, 97],⟨areaIndex (0,2,5),true,(44711/250000)⟩⟩, .regular ⟨.polynomial 11,[52, 43, 14, 120, 42],⟨areaIndex (4,5,9),true,(123613/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(123613/1000000)⟩, ⟨areaIndex (0,2,5),true,(44711/250000)⟩, ⟨areaIndex (3,4,5),false,(14859/50000)⟩,
   ⟨areaIndex (1,4,5),true,(21251/200000)⟩, ⟨areaIndex (1,2,5),true,(9419/62500)⟩, ⟨areaIndex (0,1,9),true,(21511/200000)⟩,
   ⟨areaIndex (0,8,9),true,(10103/62500)⟩, ⟨areaIndex (5,8,9),true,(281269/1000000)⟩, ⟨areaIndex (4,8,9),true,(28281/100000)⟩,
   ⟨areaIndex (2,5,7),false,(25057/50000)⟩, ⟨areaIndex (1,2,4),true,(62747/200000)⟩, ⟨areaIndex (0,3,5),true,(254459/500000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 66,[68, 109, 20, 118, 95],⟨areaIndex (3,7,9),true,(142233/1000000)⟩⟩, .regular ⟨.polynomial 67,[28, 110, 64, 112, 27],⟨areaIndex (5,7,8),true,(53547/500000)⟩⟩,
   .regular ⟨.polynomial 68,[37, 41, 8, 42, 34],⟨areaIndex (0,2,8),true,(26657/250000)⟩⟩, .regular ⟨.polynomial 13,[0, 112, 146, 42, 98],⟨areaIndex (0,8,9),true,(87121/500000)⟩⟩,
   .regular ⟨.polynomial 15,[131, 11, 129, 12, 96],⟨areaIndex (4,5,8),true,(123323/1000000)⟩⟩, .regular ⟨.polynomial 69,[42, 114, 123, 13, 35],⟨areaIndex (4,7,8),true,(97483/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[11, 21, 150, 147, 105],⟨areaIndex (0,2,9),true,(147571/1000000)⟩⟩, .regular ⟨.polynomial 70,[152, 118, 28, 7, 111],⟨areaIndex (4,7,9),true,(49263/500000)⟩⟩,
   .regular ⟨.polynomial 18,[152, 117, 4, 119, 42],⟨areaIndex (0,7,9),true,(184301/1000000)⟩⟩, .regular ⟨.polynomial 71,[24, 118, 48, 120, 43],⟨areaIndex (2,7,9),true,(51449/250000)⟩⟩,
   .regular ⟨.polynomial 72,[20, 158, 137, 24, 145, 23, 59],⟨areaIndex (1,2,8),true,(132553/1000000)⟩⟩, .regular ⟨.polynomial 73,[14, 159, 6, 25, 146, 22, 60],⟨areaIndex (1,5,8),true,(35511/250000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(35511/250000)⟩, ⟨areaIndex (1,2,8),true,(132553/1000000)⟩, ⟨areaIndex (2,7,9),true,(51449/250000)⟩,
   ⟨areaIndex (0,7,9),true,(184301/1000000)⟩, ⟨areaIndex (4,7,9),true,(49263/500000)⟩, ⟨areaIndex (0,2,9),true,(147571/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(97483/1000000)⟩, ⟨areaIndex (4,5,8),true,(123323/1000000)⟩, ⟨areaIndex (0,8,9),true,(87121/500000)⟩,
   ⟨areaIndex (0,2,8),true,(26657/250000)⟩, ⟨areaIndex (5,7,8),true,(53547/500000)⟩, ⟨areaIndex (3,7,9),true,(142233/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 74,[40, 160, 6, 26, 147, 161, 61],⟨areaIndex (1,7,8),true,(10063/100000)⟩⟩, .regular ⟨.polynomial 75,[122, 25, 21, 162, 5, 161, 119],⟨areaIndex (4,7,8),true,(100601/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[157, 29, 123, 15, 5, 139, 23],⟨areaIndex (0,8,9),true,(12401/62500)⟩⟩, .regular ⟨.polynomial 24,[71, 30, 131, 19, 60, 140, 58],⟨areaIndex (1,8,9),true,(279579/1000000)⟩⟩,
   .regular ⟨.polynomial 76,[30, 43, 27, 38, 170, 84, 117],⟨areaIndex (0,2,7),true,(4647/25000)⟩⟩, .regular ⟨.polynomial 25,[171, 56, 161, 6, 22, 142, 116],⟨areaIndex (0,2,8),true,(132881/1000000)⟩⟩,
   .regular ⟨.polynomial 77,[22, 138, 33, 37, 121, 20, 117],⟨areaIndex (2,3,4),true,(399329/1000000)⟩⟩, .regular ⟨.polynomial 26,[23, 18, 34, 158, 160, 86, 118],⟨areaIndex (2,3,7),true,(114637/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[145, 19, 27, 0, 35, 138, 112],⟨areaIndex (3,5,7),true,(130629/500000)⟩⟩, .regular ⟨.polynomial 78,[35, 16, 32, 156, 175, 58, 122],⟨areaIndex (0,4,8),true,(116041/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[23, 131, 37, 165, 15, 20, 126],⟨areaIndex (2,7,8),true,(55729/500000)⟩⟩, .regular ⟨.polynomial 79,[4, 134, 144, 13, 76, 22, 66],⟨areaIndex (4,7,9),true,(22069/200000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(22069/200000)⟩, ⟨areaIndex (2,7,8),true,(55729/500000)⟩, ⟨areaIndex (0,4,8),true,(116041/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(130629/500000)⟩, ⟨areaIndex (2,3,7),true,(114637/1000000)⟩, ⟨areaIndex (2,3,4),true,(399329/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(132881/1000000)⟩, ⟨areaIndex (0,2,7),true,(4647/25000)⟩, ⟨areaIndex (1,8,9),true,(279579/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(12401/62500)⟩, ⟨areaIndex (4,7,8),true,(100601/1000000)⟩, ⟨areaIndex (1,7,8),true,(10063/100000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 80,[40, 133, 149, 23, 78, 135, 50],⟨areaIndex (3,5,8),true,(295503/1000000)⟩⟩, .regular ⟨.polynomial 81,[78, 134, 150, 1, 152, 136, 51],⟨areaIndex (4,5,8),true,(66541/500000)⟩⟩,
   .regular ⟨.polynomial 82,[9, 175, 6],⟨areaIndex (0,2,3),true,(393517/1000000)⟩⟩, .regular ⟨.polynomial 34,[175, 5, 64],⟨areaIndex (0,3,4),true,(59773/125000)⟩⟩,
   .regular ⟨.polynomial 83,[176, 66, 3],⟨areaIndex (0,3,5),true,(544001/1000000)⟩⟩, .regular ⟨.polynomial 35,[178, 20, 28],⟨areaIndex (0,3,9),true,(209767/500000)⟩⟩,
   .regular ⟨.polynomial 84,[68, 173, 28],⟨areaIndex (0,5,7),true,(44449/125000)⟩⟩, .regular ⟨.polynomial 36,[20, 166, 158],⟨areaIndex (1,2,4),true,(318553/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[171, 19, 150],⟨areaIndex (1,3,8),true,(28663/100000)⟩⟩, .regular ⟨.polynomial 39,[76, 130, 48],⟨areaIndex (3,5,9),false,(637283/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[14, 11, 152],⟨areaIndex (2,3,8),true,(63819/200000)⟩⟩, .regular ⟨.polynomial 41,[162, 160, 9],⟨areaIndex (2,4,5),true,(159541/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(159541/500000)⟩, ⟨areaIndex (2,3,8),true,(63819/200000)⟩, ⟨areaIndex (3,5,9),false,(637283/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(28663/100000)⟩, ⟨areaIndex (1,2,4),true,(318553/1000000)⟩, ⟨areaIndex (0,5,7),true,(44449/125000)⟩,
   ⟨areaIndex (0,3,9),true,(209767/500000)⟩, ⟨areaIndex (0,3,5),true,(544001/1000000)⟩, ⟨areaIndex (0,3,4),true,(59773/125000)⟩,
   ⟨areaIndex (0,2,3),true,(393517/1000000)⟩, ⟨areaIndex (4,5,8),true,(66541/500000)⟩, ⟨areaIndex (3,5,8),true,(295503/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 42,[161, 13, 34],⟨areaIndex (2,5,7),true,(4868/15625)⟩⟩, .regular ⟨.polynomial 85,[133, 27, 148],⟨areaIndex (2,5,7),false,(498583/1000000)⟩⟩,
   .regular ⟨.polynomial 86,[156, 37, 147],⟨areaIndex (3,8,9),true,(328233/1000000)⟩⟩, .regular ⟨.polynomial 87,[25, 15, 148],⟨areaIndex (4,8,9),true,(151973/500000)⟩⟩,
   .regular ⟨.polynomial 88,[38, 151, 149],⟨areaIndex (5,8,9),true,(146547/500000)⟩⟩, .regular ⟨.polynomial 44,[13],⟨areaIndex (0,1,3),false,(65227/125000)⟩⟩,
   .regular ⟨.polynomial 44,[56],⟨areaIndex (0,3,4),false,(327521/500000)⟩⟩, .regular ⟨.polynomial 45,[62],⟨areaIndex (0,1,4),false,(15167/50000)⟩⟩,
   .regular ⟨.polynomial 46,[8],⟨areaIndex (2,4,9),false,(340459/500000)⟩⟩, .regular ⟨.polynomial 47,[60],⟨areaIndex (4,5,9),false,(58791/200000)⟩⟩,
   .support 48 ⟨areaIndex (0,3,9), areaIndex (0,1,3), areaIndex (1,3,9), (1023/1000)⟩ [16, 4] ⟨areaIndex (1,3,9),true,(6423/31250)⟩, .support 89 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [16, 9] ⟨areaIndex (0,2,5),true,(36457/200000)⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(36457/200000)⟩, ⟨areaIndex (1,3,9),true,(6423/31250)⟩, ⟨areaIndex (4,5,9),false,(58791/200000)⟩,
   ⟨areaIndex (2,4,9),false,(340459/500000)⟩, ⟨areaIndex (0,1,4),false,(15167/50000)⟩, ⟨areaIndex (0,3,4),false,(327521/500000)⟩,
   ⟨areaIndex (0,1,3),false,(65227/125000)⟩, ⟨areaIndex (5,8,9),true,(146547/500000)⟩, ⟨areaIndex (4,8,9),true,(151973/500000)⟩,
   ⟨areaIndex (3,8,9),true,(328233/1000000)⟩, ⟨areaIndex (2,5,7),false,(498583/1000000)⟩, ⟨areaIndex (2,5,7),true,(4868/15625)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.support 90 ⟨areaIndex (2,8,9), areaIndex (0,8,9), areaIndex (0,2,9), (1023/1000)⟩ [87, 81] ⟨areaIndex (0,2,9),true,(2423/15625)⟩, .support 49 ⟨areaIndex (3,8,9), areaIndex (5,8,9), areaIndex (3,5,9), (1023/1000)⟩ [10, 83] ⟨areaIndex (3,5,9),true,(9383/50000)⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,0,4, false⟩,[8, 189, 199, 86, 6, 7],⟨areaIndex (0,4,7),false,(475617/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,2, false⟩,[0, 37, 194, 29, 208, 19, 73],⟨areaIndex (1,2,8),true,(73877/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[153, 27, 40, 19, 193, 181, 67],⟨areaIndex (2,8,9),true,(270461/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,3,4, false⟩,[152, 12, 37, 41, 72, 174, 173],⟨areaIndex (3,4,8),true,(13943/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[97, 33, 17, 34, 211, 68, 208],⟨areaIndex (0,1,7),true,(89773/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,9, false⟩,[98, 30, 180, 20, 10, 175, 9],⟨areaIndex (4,8,9),false,(18617/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,5,9, false⟩,[99, 31, 181, 21, 152, 6],⟨areaIndex (5,8,9),false,(415849/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,1,9, true⟩,[153, 16, 4, 182, 198, 156],⟨areaIndex (1,8,9),false,(456827/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,2,3, true⟩,[154, 17, 5, 183, 101, 187],⟨areaIndex (2,3,8),false,(456981/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,2,9, true⟩,[155, 18, 6, 184, 155],⟨areaIndex (2,8,9),false,(82257/200000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,8,9),false,(82257/200000)⟩, ⟨areaIndex (2,3,8),false,(456981/1000000)⟩, ⟨areaIndex (1,8,9),false,(456827/1000000)⟩,
   ⟨areaIndex (5,8,9),false,(415849/1000000)⟩, ⟨areaIndex (4,8,9),false,(18617/40000)⟩, ⟨areaIndex (0,1,7),true,(89773/500000)⟩,
   ⟨areaIndex (3,4,8),true,(13943/50000)⟩, ⟨areaIndex (2,8,9),true,(270461/1000000)⟩, ⟨areaIndex (1,2,8),true,(73877/500000)⟩,
   ⟨areaIndex (0,4,7),false,(475617/1000000)⟩, ⟨areaIndex (3,5,9),true,(9383/50000)⟩, ⟨areaIndex (0,2,9),true,(2423/15625)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,5), 8,3,9, false⟩,[156, 19, 7, 185, 157, 26],⟨areaIndex (3,8,9),false,(48909/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,0,2, false⟩,[0, 170, 60, 179, 34, 43, 12],⟨areaIndex (0,2,7),true,(9333/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,1,4, true⟩,[1, 171, 61, 180, 81, 197, 80],⟨areaIndex (1,4,7),true,(64439/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,1,8, true⟩,[2, 172, 62, 181, 30, 47],⟨areaIndex (1,7,8),true,(6729/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,2,5, true⟩,[3, 173, 63, 182, 80, 189, 79],⟨areaIndex (2,5,7),true,(162031/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,2,8, true⟩,[4, 174, 64, 183, 30, 12],⟨areaIndex (2,7,8),true,(112103/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,2,9, true⟩,[5, 175, 65, 184, 163, 6],⟨areaIndex (2,7,9),false,(173039/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,4,8, false⟩,[6, 176, 66, 185, 13, 27],⟨areaIndex (4,7,8),true,(5541/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,5,8, false⟩,[7, 177, 67, 186, 43, 27],⟨areaIndex (5,7,8),true,(111921/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,1,2, false⟩,[13, 178, 45, 1, 37, 17, 210],⟨areaIndex (1,2,7),true,(3021/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,5,9, false⟩,[14, 179, 46, 2, 70, 13],⟨areaIndex (5,7,9),false,(2613/12500)⟩⟩, .regular ⟨.barycentric ⟨(5,8,9), 7,0,9, false⟩,[14, 180, 182, 2, 215, 56],⟨areaIndex (0,7,9),true,(99789/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(99789/500000)⟩, ⟨areaIndex (5,7,9),false,(2613/12500)⟩, ⟨areaIndex (1,2,7),true,(3021/20000)⟩,
   ⟨areaIndex (5,7,8),true,(111921/1000000)⟩, ⟨areaIndex (4,7,8),true,(5541/50000)⟩, ⟨areaIndex (2,7,9),false,(173039/500000)⟩,
   ⟨areaIndex (2,7,8),true,(112103/1000000)⟩, ⟨areaIndex (2,5,7),true,(162031/500000)⟩, ⟨areaIndex (1,7,8),true,(6729/62500)⟩,
   ⟨areaIndex (1,4,7),true,(64439/200000)⟩, ⟨areaIndex (0,2,7),true,(9333/50000)⟩, ⟨areaIndex (3,8,9),false,(48909/100000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(5,8,9), 7,2,9, false⟩,[15, 181, 183, 3, 87, 19],⟨areaIndex (2,7,9),true,(13649/62500)⟩⟩, .regular ⟨.polynomial 51,[191, 5],⟨areaIndex (1,3,4),true,(71067/100000)⟩⟩,
   .regular ⟨.polynomial 52,[10, 183],⟨areaIndex (1,4,9),true,(353757/500000)⟩⟩, .regular ⟨.polynomial 54,[193, 6],⟨areaIndex (2,3,5),true,(711771/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[10, 185],⟨areaIndex (2,5,9),true,(711953/1000000)⟩⟩, .regular ⟨.polynomial 55,[22, 226, 216],⟨areaIndex (0,1,3),true,(182773/500000)⟩⟩,
   .regular ⟨.polynomial 56,[16, 227, 58],⟨areaIndex (0,2,3),true,(394297/1000000)⟩⟩, .regular ⟨.polynomial 91,[228, 7, 78],⟨areaIndex (0,3,9),true,(434811/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[28, 215, 207],⟨areaIndex (1,2,4),true,(166877/500000)⟩⟩, .regular ⟨.polynomial 92,[220, 17, 199],⟨areaIndex (1,3,8),true,(9177/31250)⟩⟩,
   .regular ⟨.polynomial 93,[62, 16, 200],⟨areaIndex (2,3,8),true,(15987/50000)⟩⟩, .regular ⟨.polynomial 2,[179, 10, 194],⟨areaIndex (2,5,7),false,(97199/200000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,5,7),false,(97199/200000)⟩, ⟨areaIndex (2,3,8),true,(15987/50000)⟩, ⟨areaIndex (1,3,8),true,(9177/31250)⟩,
   ⟨areaIndex (1,2,4),true,(166877/500000)⟩, ⟨areaIndex (0,3,9),true,(434811/1000000)⟩, ⟨areaIndex (0,2,3),true,(394297/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(182773/500000)⟩, ⟨areaIndex (2,5,9),true,(711953/1000000)⟩, ⟨areaIndex (2,3,5),true,(711771/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(353757/500000)⟩, ⟨areaIndex (1,3,4),true,(71067/100000)⟩, ⟨areaIndex (2,7,9),true,(13649/62500)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 60,[16, 60, 193],⟨areaIndex (4,8,9),true,(62833/200000)⟩⟩, .regular ⟨.polynomial 61,[16, 196, 194],⟨areaIndex (5,8,9),true,(297921/1000000)⟩⟩,
   .regular ⟨.polynomial 94,[8, 89, 240, 12, 187],⟨areaIndex (0,1,4),true,(4239/40000)⟩⟩, .regular ⟨.polynomial 5,[6, 40, 228, 13, 187],⟨areaIndex (1,2,3),true,(150609/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[245, 11, 40, 229, 195],⟨areaIndex (1,2,5),true,(307/2000)⟩⟩, .regular ⟨.polynomial 64,[2, 210, 235, 15, 46],⟨areaIndex (1,4,5),true,(115943/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[47, 44, 236, 210, 235],⟨areaIndex (3,4,5),false,(8281/31250)⟩⟩, .regular ⟨.polynomial 11,[55, 41, 14, 212, 134],⟨areaIndex (4,5,9),true,(139019/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[135, 46, 15, 213, 56],⟨areaIndex (3,5,9),false,(62807/100000)⟩⟩, .regular ⟨.polynomial 66,[73, 202, 20, 211, 188],⟨areaIndex (3,7,9),true,(156791/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[29, 203, 28, 205, 27],⟨areaIndex (5,7,8),true,(14651/125000)⟩⟩, .regular ⟨.polynomial 15,[222, 9, 220, 10, 35],⟨areaIndex (4,5,8),true,(27681/200000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(27681/200000)⟩, ⟨areaIndex (5,7,8),true,(14651/125000)⟩, ⟨areaIndex (3,7,9),true,(156791/1000000)⟩,
   ⟨areaIndex (3,5,9),false,(62807/100000)⟩, ⟨areaIndex (4,5,9),true,(139019/1000000)⟩, ⟨areaIndex (3,4,5),false,(8281/31250)⟩,
   ⟨areaIndex (1,4,5),true,(115943/1000000)⟩, ⟨areaIndex (1,2,5),true,(307/2000)⟩, ⟨areaIndex (1,2,3),true,(150609/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(4239/40000)⟩, ⟨areaIndex (5,8,9),true,(297921/1000000)⟩, ⟨areaIndex (4,8,9),true,(62833/200000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 69,[42, 205, 214, 11, 35],⟨areaIndex (4,7,8),true,(112763/1000000)⟩⟩, .regular ⟨.polynomial 71,[20, 206, 44, 208, 40],⟨areaIndex (2,7,9),true,(43941/200000)⟩⟩,
   .regular ⟨.polynomial 72,[17, 246, 225, 20, 233, 19, 55],⟨areaIndex (1,2,8),true,(2426/15625)⟩⟩, .regular ⟨.polynomial 95,[10, 19, 22, 21, 240, 70, 198],⟨areaIndex (0,2,3),true,(396647/1000000)⟩⟩,
   .regular ⟨.polynomial 73,[10, 248, 4, 22, 235, 71, 57],⟨areaIndex (1,5,8),true,(42733/250000)⟩⟩, .regular ⟨.polynomial 74,[38, 249, 4, 23, 236, 250, 58],⟨areaIndex (1,7,8),true,(60937/500000)⟩⟩,
   .regular ⟨.polynomial 96,[237, 22, 17, 24, 27, 250, 59],⟨areaIndex (1,8,9),true,(337501/1000000)⟩⟩, .regular ⟨.polynomial 97,[228, 23, 17, 3, 26, 251, 43],⟨areaIndex (0,3,5),true,(8541/15625)⟩⟩,
   .regular ⟨.polynomial 20,[229, 57, 18, 16, 27, 22, 205],⟨areaIndex (2,8,9),true,(27577/100000)⟩⟩, .regular ⟨.polynomial 23,[248, 28, 214, 57, 33, 230, 21],⟨areaIndex (0,8,9),true,(6541/31250)⟩⟩,
   .regular ⟨.polynomial 76,[28, 41, 2, 36, 260, 86, 207],⟨areaIndex (0,2,7),true,(213789/1000000)⟩⟩, .regular ⟨.polynomial 77,[18, 227, 30, 33, 210, 16, 206],⟨areaIndex (2,3,4),true,(428711/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(428711/1000000)⟩, ⟨areaIndex (0,2,7),true,(213789/1000000)⟩, ⟨areaIndex (0,8,9),true,(6541/31250)⟩,
   ⟨areaIndex (2,8,9),true,(27577/100000)⟩, ⟨areaIndex (0,3,5),true,(8541/15625)⟩, ⟨areaIndex (1,8,9),true,(337501/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(60937/500000)⟩, ⟨areaIndex (1,5,8),true,(42733/250000)⟩, ⟨areaIndex (0,2,3),true,(396647/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(2426/15625)⟩, ⟨areaIndex (2,7,9),true,(43941/200000)⟩, ⟨areaIndex (4,7,8),true,(112763/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 98,[9, 14, 3, 247, 249, 226, 50],⟨areaIndex (2,3,7),true,(64181/500000)⟩⟩, .regular ⟨.polynomial 27,[234, 15, 23, 0, 32, 227, 49],⟨areaIndex (3,5,7),true,(144711/500000)⟩⟩,
   .regular ⟨.polynomial 78,[32, 14, 6, 245, 264, 56, 211],⟨areaIndex (0,4,8),true,(128627/1000000)⟩⟩, .regular ⟨.polynomial 29,[37, 25, 246, 61, 29, 19, 210],⟨areaIndex (3,4,8),true,(283629/1000000)⟩⟩,
   .regular ⟨.polynomial 99,[23, 221, 35, 10, 253, 17, 211],⟨areaIndex (2,7,8),true,(23519/200000)⟩⟩, .regular ⟨.polynomial 79,[5, 224, 234, 15, 77, 19, 156],⟨areaIndex (4,7,9),true,(30411/250000)⟩⟩,
   .regular ⟨.polynomial 80,[38, 223, 239, 20, 31, 225, 47],⟨areaIndex (3,5,8),true,(319327/1000000)⟩⟩, .regular ⟨.polynomial 81,[79, 224, 240, 1, 242, 226, 48],⟨areaIndex (4,5,8),true,(5737/40000)⟩⟩,
   .regular ⟨.polynomial 82,[9, 265, 7],⟨areaIndex (0,2,3),true,(435151/1000000)⟩⟩, .regular ⟨.polynomial 34,[265, 6, 5],⟨areaIndex (0,3,4),true,(63157/125000)⟩⟩,
   .regular ⟨.polynomial 35,[267, 46, 24],⟨areaIndex (0,3,9),true,(449369/1000000)⟩⟩, .regular ⟨.polynomial 36,[20, 254, 246],⟨areaIndex (1,2,4),true,(21329/62500)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(21329/62500)⟩, ⟨areaIndex (0,3,9),true,(449369/1000000)⟩, ⟨areaIndex (0,3,4),true,(63157/125000)⟩,
   ⟨areaIndex (0,2,3),true,(435151/1000000)⟩, ⟨areaIndex (4,5,8),true,(5737/40000)⟩, ⟨areaIndex (3,5,8),true,(319327/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(30411/250000)⟩, ⟨areaIndex (2,7,8),true,(23519/200000)⟩, ⟨areaIndex (3,4,8),true,(283629/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(128627/1000000)⟩, ⟨areaIndex (3,5,7),true,(144711/500000)⟩, ⟨areaIndex (2,3,7),true,(64181/500000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 38,[259, 18, 238],⟨areaIndex (1,3,8),true,(153937/500000)⟩⟩, .regular ⟨.polynomial 100,[256, 221, 18],⟨areaIndex (4,8,9),false,(115951/250000)⟩⟩,
   .regular ⟨.polynomial 101,[13, 57, 12],⟨areaIndex (2,3,5),true,(370923/500000)⟩⟩, .regular ⟨.polynomial 40,[14, 10, 241],⟨areaIndex (2,3,8),true,(338957/1000000)⟩⟩,
   .regular ⟨.polynomial 102,[65, 19, 85],⟨areaIndex (2,3,9),true,(73511/500000)⟩⟩, .regular ⟨.polynomial 41,[252, 250, 9],⟨areaIndex (2,4,5),true,(13177/40000)⟩⟩,
   .regular ⟨.polynomial 42,[251, 13, 31],⟨areaIndex (2,5,7),true,(327803/1000000)⟩⟩, .regular ⟨.polynomial 43,[252, 223, 41],⟨areaIndex (2,8,9),false,(203229/500000)⟩⟩,
   .regular ⟨.polynomial 103,[16, 89, 6],⟨areaIndex (3,4,9),true,(74029/500000)⟩⟩, .regular ⟨.polynomial 104,[19, 35, 58],⟨areaIndex (3,5,9),true,(237173/1000000)⟩⟩,
   .regular ⟨.polynomial 86,[248, 36, 239],⟨areaIndex (3,8,9),true,(342791/1000000)⟩⟩, .regular ⟨.polynomial 87,[34, 17, 240],⟨areaIndex (4,8,9),true,(327407/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(327407/1000000)⟩, ⟨areaIndex (3,8,9),true,(342791/1000000)⟩, ⟨areaIndex (3,5,9),true,(237173/1000000)⟩,
   ⟨areaIndex (3,4,9),true,(74029/500000)⟩, ⟨areaIndex (2,8,9),false,(203229/500000)⟩, ⟨areaIndex (2,5,7),true,(327803/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(13177/40000)⟩, ⟨areaIndex (2,3,9),true,(73511/500000)⟩, ⟨areaIndex (2,3,8),true,(338957/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(370923/500000)⟩, ⟨areaIndex (4,8,9),false,(115951/250000)⟩, ⟨areaIndex (1,3,8),true,(153937/500000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 88,[37, 243, 241],⟨areaIndex (5,8,9),true,(37901/125000)⟩⟩, .regular ⟨.polynomial 44,[15],⟨areaIndex (0,1,3),false,(61843/125000)⟩⟩,
   .regular ⟨.polynomial 44,[56],⟨areaIndex (0,3,4),false,(317227/500000)⟩⟩, .regular ⟨.polynomial 45,[61],⟨areaIndex (0,1,4),false,(28933/100000)⟩⟩,
   .regular ⟨.polynomial 46,[10],⟨areaIndex (2,4,9),false,(26823/40000)⟩⟩, .regular ⟨.polynomial 47,[60],⟨areaIndex (4,5,9),false,(288047/1000000)⟩⟩,
   .support 48 ⟨areaIndex (0,3,9), areaIndex (0,1,3), areaIndex (1,3,9), (1023/1000)⟩ [19, 4] ⟨areaIndex (1,3,9),true,(58011/250000)⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,4, false⟩,[5, 278, 288, 84, 3, 4],⟨areaIndex (0,4,7),false,(450317/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,1,2, false⟩,[0, 43, 283, 29, 297, 20, 70],⟨areaIndex (1,2,8),true,(40213/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[242, 26, 40, 20, 282, 16, 64],⟨areaIndex (2,8,9),true,(294777/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 8,3,4, false⟩,[241, 9, 39, 41, 68, 263, 13],⟨areaIndex (3,4,8),true,(149811/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[186, 33, 16, 34, 300, 65, 297],⟨areaIndex (0,1,7),true,(95751/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(95751/500000)⟩, ⟨areaIndex (3,4,8),true,(149811/500000)⟩, ⟨areaIndex (2,8,9),true,(294777/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(40213/250000)⟩, ⟨areaIndex (0,4,7),false,(450317/1000000)⟩, ⟨areaIndex (1,3,9),true,(58011/250000)⟩,
   ⟨areaIndex (4,5,9),false,(288047/1000000)⟩, ⟨areaIndex (2,4,9),false,(26823/40000)⟩, ⟨areaIndex (0,1,4),false,(28933/100000)⟩,
   ⟨areaIndex (0,3,4),false,(317227/500000)⟩, ⟨areaIndex (0,1,3),false,(61843/125000)⟩, ⟨areaIndex (5,8,9),true,(37901/125000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,3,5, true⟩,[187, 29, 269, 20, 187],⟨areaIndex (3,5,8),false,(475043/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,9, false⟩,[188, 30, 270, 21, 8, 16, 7],⟨areaIndex (4,8,9),false,(443681/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,5,9, false⟩,[189, 31, 271, 22, 242, 16],⟨areaIndex (5,8,9),false,(39331/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,2,9, true⟩,[88, 265, 34, 38, 244, 19],⟨areaIndex (2,7,9),false,(339141/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,1,9, true⟩,[244, 15, 6, 273, 289, 247],⟨areaIndex (1,8,9),false,(443573/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,2,3, true⟩,[245, 16, 7, 274, 192, 24],⟨areaIndex (2,3,8),false,(54897/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,2,9, true⟩,[246, 17, 8, 275, 246],⟨areaIndex (2,8,9),false,(401171/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,9, false⟩,[247, 18, 9, 276, 248, 58],⟨areaIndex (3,8,9),false,(240953/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,1,8, true⟩,[0, 261, 58, 270, 31, 49],⟨areaIndex (1,7,8),true,(62273/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,2,5, true⟩,[1, 262, 59, 271, 30, 278, 76],⟨areaIndex (2,5,7),true,(5276/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,2,8, true⟩,[2, 263, 60, 272, 30, 12],⟨areaIndex (2,7,8),true,(1223/10000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,4,8, false⟩,[3, 264, 61, 273, 12, 23],⟨areaIndex (4,7,8),true,(60503/500000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(60503/500000)⟩, ⟨areaIndex (2,7,8),true,(1223/10000)⟩, ⟨areaIndex (2,5,7),true,(5276/15625)⟩,
   ⟨areaIndex (1,7,8),true,(62273/500000)⟩, ⟨areaIndex (3,8,9),false,(240953/500000)⟩, ⟨areaIndex (2,8,9),false,(401171/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(54897/125000)⟩, ⟨areaIndex (1,8,9),false,(443573/1000000)⟩, ⟨areaIndex (2,7,9),false,(339141/1000000)⟩,
   ⟨areaIndex (5,8,9),false,(39331/100000)⟩, ⟨areaIndex (4,8,9),false,(443681/1000000)⟩, ⟨areaIndex (3,5,8),false,(475043/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(3,8,9), 7,5,8, false⟩,[4, 265, 62, 274, 41, 23],⟨areaIndex (5,7,8),true,(120139/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,1,2, false⟩,[11, 266, 43, 1, 37, 16, 298],⟨areaIndex (1,2,7),true,(163641/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,8,9), 7,0,9, false⟩,[11, 267, 269, 1, 302, 52],⟨areaIndex (0,7,9),true,(26699/125000)⟩⟩, .regular ⟨.barycentric ⟨(5,8,9), 7,1,8, false⟩,[12, 268, 270, 2, 58, 10],⟨areaIndex (1,7,8),false,(96693/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,8,9), 7,2,8, false⟩,[13, 269, 271, 3, 285, 9],⟨areaIndex (2,7,8),false,(23683/125000)⟩⟩, .regular ⟨.barycentric ⟨(5,8,9), 7,2,9, false⟩,[14, 270, 272, 4, 84, 19],⟨areaIndex (2,7,9),true,(119023/500000)⟩⟩,
   .regular ⟨.polynomial 51,[280, 6],⟨areaIndex (1,3,4),true,(90107/125000)⟩⟩, .regular ⟨.polynomial 0,[8, 272],⟨areaIndex (2,5,9),true,(14443/20000)⟩⟩,
   .regular ⟨.polynomial 55,[20, 313, 303],⟨areaIndex (0,1,3),true,(188751/500000)⟩⟩, .regular ⟨.polynomial 91,[314, 6, 71],⟨areaIndex (0,3,9),true,(463383/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[25, 301, 293],⟨areaIndex (1,2,4),true,(86713/250000)⟩⟩, .regular ⟨.polynomial 105,[46, 66, 52],⟨areaIndex (1,3,5),true,(798133/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (1,3,5),true,(798133/1000000)⟩, ⟨areaIndex (1,2,4),true,(86713/250000)⟩, ⟨areaIndex (0,3,9),true,(463383/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(188751/500000)⟩, ⟨areaIndex (2,5,9),true,(14443/20000)⟩, ⟨areaIndex (1,3,4),true,(90107/125000)⟩,
   ⟨areaIndex (2,7,9),true,(119023/500000)⟩, ⟨areaIndex (2,7,8),false,(23683/125000)⟩, ⟨areaIndex (1,7,8),false,(96693/500000)⟩,
   ⟨areaIndex (0,7,9),true,(26699/125000)⟩, ⟨areaIndex (1,2,7),true,(163641/1000000)⟩, ⟨areaIndex (5,7,8),true,(120139/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 92,[307, 15, 286],⟨areaIndex (1,3,8),true,(155273/500000)⟩⟩, .regular ⟨.polynomial 106,[304, 16, 13],⟨areaIndex (1,4,7),true,(42319/125000)⟩⟩,
   .regular ⟨.polynomial 107,[305, 67, 38],⟨areaIndex (1,4,9),true,(189477/250000)⟩⟩, .regular ⟨.polynomial 108,[70, 68, 38],⟨areaIndex (1,5,9),true,(811641/1000000)⟩⟩,
   .regular ⟨.polynomial 109,[63, 18, 62],⟨areaIndex (2,3,5),true,(94431/125000)⟩⟩, .regular ⟨.polynomial 93,[64, 18, 291],⟨areaIndex (2,3,8),true,(171831/500000)⟩⟩,
   .regular ⟨.polynomial 60,[18, 60, 283],⟨areaIndex (4,8,9),true,(6713/20000)⟩⟩, .regular ⟨.polynomial 61,[18, 286, 284],⟨areaIndex (5,8,9),true,(306139/1000000)⟩⟩,
   .regular ⟨.polynomial 110,[333, 8, 330, 88, 42],⟨areaIndex (1,2,5),true,(8917/50000)⟩⟩, .regular ⟨.polynomial 5,[10, 38, 318, 14, 277],⟨areaIndex (1,2,3),true,(164959/1000000)⟩⟩,
   .regular ⟨.polynomial 111,[43, 279, 13, 299, 15],⟨areaIndex (0,3,5),false,(411393/500000)⟩⟩, .regular ⟨.polynomial 112,[1, 48, 10, 54, 29],⟨areaIndex (1,3,9),true,(58179/250000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(58179/250000)⟩, ⟨areaIndex (0,3,5),false,(411393/500000)⟩, ⟨areaIndex (1,2,3),true,(164959/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(8917/50000)⟩, ⟨areaIndex (5,8,9),true,(306139/1000000)⟩, ⟨areaIndex (4,8,9),true,(6713/20000)⟩,
   ⟨areaIndex (2,3,8),true,(171831/500000)⟩, ⟨areaIndex (2,3,5),true,(94431/125000)⟩, ⟨areaIndex (1,5,9),true,(811641/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(189477/250000)⟩, ⟨areaIndex (1,4,7),true,(42319/125000)⟩, ⟨areaIndex (1,3,8),true,(155273/500000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 11,[54, 50, 16, 301, 223],⟨areaIndex (4,5,9),true,(40047/250000)⟩⟩, .regular ⟨.polynomial 11,[224, 43, 17, 302, 55],⟨areaIndex (3,5,9),false,(117841/200000)⟩⟩,
   .regular ⟨.polynomial 113,[24, 300, 321, 27, 22],⟨areaIndex (2,3,7),true,(13751/100000)⟩⟩, .regular ⟨.polynomial 66,[0, 292, 21, 301, 22],⟨areaIndex (3,7,9),true,(23043/125000)⟩⟩,
   .regular ⟨.polynomial 114,[43, 8, 81, 309, 33],⟨areaIndex (1,5,8),true,(50247/250000)⟩⟩, .regular ⟨.polynomial 115,[16, 10, 320, 54, 36],⟨areaIndex (3,4,8),true,(153429/500000)⟩⟩,
   .regular ⟨.polynomial 116,[17, 10, 1, 55, 41],⟨areaIndex (1,8,9),true,(172581/500000)⟩⟩, .regular ⟨.polynomial 116,[18, 11, 2, 56, 38],⟨areaIndex (3,5,8),true,(7393/20000)⟩⟩,
   .regular ⟨.polynomial 69,[2, 297, 306, 13, 36],⟨areaIndex (4,7,8),true,(123993/1000000)⟩⟩, .regular ⟨.polynomial 117,[1, 298, 307, 13, 37],⟨areaIndex (5,7,8),true,(8151/62500)⟩⟩,
   .regular ⟨.polynomial 118,[18, 299, 3, 301, 43],⟨areaIndex (1,7,9),true,(273531/1000000)⟩⟩, .regular ⟨.polynomial 71,[27, 300, 49, 302, 44],⟨areaIndex (2,7,9),true,(240457/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(240457/1000000)⟩, ⟨areaIndex (1,7,9),true,(273531/1000000)⟩, ⟨areaIndex (5,7,8),true,(8151/62500)⟩,
   ⟨areaIndex (4,7,8),true,(123993/1000000)⟩, ⟨areaIndex (3,5,8),true,(7393/20000)⟩, ⟨areaIndex (1,8,9),true,(172581/500000)⟩,
   ⟨areaIndex (3,4,8),true,(153429/500000)⟩, ⟨areaIndex (1,5,8),true,(50247/250000)⟩, ⟨areaIndex (3,7,9),true,(23043/125000)⟩,
   ⟨areaIndex (2,3,7),true,(13751/100000)⟩, ⟨areaIndex (3,5,9),false,(117841/200000)⟩, ⟨areaIndex (4,5,9),true,(40047/250000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 72,[25, 340, 319, 27, 327, 75, 57],⟨areaIndex (1,2,8),true,(169963/1000000)⟩⟩, .regular ⟨.polynomial 119,[0, 27, 51, 28, 334, 341, 44],⟨areaIndex (0,2,3),true,(447921/1000000)⟩⟩,
   .regular ⟨.polynomial 74,[24, 342, 5, 29, 329, 343, 59],⟨areaIndex (1,7,8),true,(68517/500000)⟩⟩, .regular ⟨.polynomial 96,[330, 29, 20, 30, 24, 343, 60],⟨areaIndex (1,8,9),true,(94683/250000)⟩⟩,
   .regular ⟨.polynomial 120,[305, 31, 0, 345, 5, 344, 36],⟨areaIndex (0,3,9),true,(495217/1000000)⟩⟩, .regular ⟨.polynomial 97,[322, 0, 21, 3, 33, 345, 18],⟨areaIndex (2,8,9),true,(15213/50000)⟩⟩,
   .regular ⟨.polynomial 20,[47, 299, 323, 18, 34, 29, 22],⟨areaIndex (1,2,3),false,(4943/10000)⟩⟩, .regular ⟨.polynomial 98,[6, 15, 1, 338, 340, 317, 50],⟨areaIndex (2,3,7),true,(38481/250000)⟩⟩,
   .regular ⟨.polynomial 121,[37, 36, 33, 70, 1, 62, 299],⟨areaIndex (2,3,4),true,(483691/1000000)⟩⟩, .regular ⟨.polynomial 29,[38, 25, 336, 71, 32, 20, 300],⟨areaIndex (3,4,8),true,(307249/1000000)⟩⟩,
   .regular ⟨.polynomial 99,[25, 311, 38, 7, 343, 12, 301],⟨areaIndex (2,7,8),true,(67059/500000)⟩⟩, .regular ⟨.polynomial 79,[2, 314, 324, 11, 77, 19, 246],⟨areaIndex (4,7,9),true,(28241/200000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(28241/200000)⟩, ⟨areaIndex (2,7,8),true,(67059/500000)⟩, ⟨areaIndex (3,4,8),true,(307249/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(483691/1000000)⟩, ⟨areaIndex (2,3,7),true,(38481/250000)⟩, ⟨areaIndex (1,2,3),false,(4943/10000)⟩,
   ⟨areaIndex (2,8,9),true,(15213/50000)⟩, ⟨areaIndex (0,3,9),true,(495217/1000000)⟩, ⟨areaIndex (1,8,9),true,(94683/250000)⟩,
   ⟨areaIndex (1,7,8),true,(68517/500000)⟩, ⟨areaIndex (0,2,3),true,(447921/1000000)⟩, ⟨areaIndex (1,2,8),true,(169963/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 80,[31, 313, 329, 20, 30, 315, 59],⟨areaIndex (2,7,9),true,(3926/15625)⟩⟩, .regular ⟨.polynomial 81,[79, 314, 330, 1, 332, 316, 57],⟨areaIndex (4,5,8),true,(154559/1000000)⟩⟩,
   .regular ⟨.polynomial 100,[341, 306, 10],⟨areaIndex (4,8,9),false,(422573/1000000)⟩⟩, .regular ⟨.polynomial 122,[22, 306, 11],⟨areaIndex (5,8,9),false,(93057/250000)⟩⟩,
   .regular ⟨.polynomial 40,[58, 5, 326],⟨areaIndex (2,3,7),false,(106029/500000)⟩⟩, .regular ⟨.polynomial 40,[9, 6, 327],⟨areaIndex (2,3,8),true,(190521/500000)⟩⟩,
   .regular ⟨.polynomial 123,[1, 5, 26],⟨areaIndex (2,3,9),true,(4471/20000)⟩⟩, .regular ⟨.polynomial 41,[338, 336, 5],⟨areaIndex (2,4,5),true,(340559/1000000)⟩⟩,
   .regular ⟨.polynomial 103,[10, 81, 5],⟨areaIndex (3,4,9),true,(227467/1000000)⟩⟩, .regular ⟨.polynomial 124,[25, 82, 5],⟨areaIndex (3,5,9),true,(340213/1000000)⟩⟩,
   .regular ⟨.polynomial 87,[25, 10, 323],⟨areaIndex (4,8,9),true,(179099/500000)⟩⟩, .regular ⟨.polynomial 88,[25, 326, 324],⟨areaIndex (5,8,9),true,(4944/15625)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(4944/15625)⟩, ⟨areaIndex (4,8,9),true,(179099/500000)⟩, ⟨areaIndex (3,5,9),true,(340213/1000000)⟩,
   ⟨areaIndex (3,4,9),true,(227467/1000000)⟩, ⟨areaIndex (2,4,5),true,(340559/1000000)⟩, ⟨areaIndex (2,3,9),true,(4471/20000)⟩,
   ⟨areaIndex (2,3,8),true,(190521/500000)⟩, ⟨areaIndex (2,3,7),false,(106029/500000)⟩, ⟨areaIndex (5,8,9),false,(93057/250000)⟩,
   ⟨areaIndex (4,8,9),false,(422573/1000000)⟩, ⟨areaIndex (4,5,8),true,(154559/1000000)⟩, ⟨areaIndex (2,7,9),true,(3926/15625)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 46,[4],⟨areaIndex (2,4,9),false,(659441/1000000)⟩⟩, .regular ⟨.polynomial 47,[53],⟨areaIndex (4,5,9),false,(5557/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 8,3,4, false⟩,[317, 2, 22, 33, 55, 339, 5],⟨areaIndex (3,4,8),true,(165041/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,9, false⟩,[262, 31, 344, 9, 8, 55],⟨areaIndex (2,8,9),true,(163153/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,9, false⟩,[263, 32, 345, 10, 3, 7, 2],⟨areaIndex (4,8,9),false,(408191/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,5,9, false⟩,[264, 33, 346, 11, 317, 7],⟨areaIndex (5,8,9),false,(345747/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[72, 340, 19, 22, 10, 343, 16],⟨areaIndex (4,5,7),true,(83499/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,9, false⟩,[319, 7, 3, 348, 320, 41],⟨areaIndex (3,8,9),false,(22991/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,4,8, false⟩,[0, 333, 40, 342, 5, 9],⟨areaIndex (4,7,8),true,(69603/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,4,9, false⟩,[4, 334, 21, 0, 4],⟨areaIndex (4,7,9),false,(35197/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,5,8, false⟩,[5, 335, 22, 1, 20, 10],⟨areaIndex (5,7,8),true,(143121/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(143121/1000000)⟩, ⟨areaIndex (4,7,9),false,(35197/200000)⟩, ⟨areaIndex (4,7,8),true,(69603/500000)⟩,
   ⟨areaIndex (3,8,9),false,(22991/50000)⟩, ⟨areaIndex (4,5,7),true,(83499/500000)⟩, ⟨areaIndex (5,8,9),false,(345747/1000000)⟩,
   ⟨areaIndex (4,8,9),false,(408191/1000000)⟩, ⟨areaIndex (2,8,9),true,(163153/500000)⟩, ⟨areaIndex (3,4,8),true,(165041/500000)⟩,
   ⟨areaIndex (4,5,9),false,(5557/20000)⟩, ⟨areaIndex (2,4,9),false,(659441/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def zeroTest : BaryTest := ⟨(5,8,9), 7,4,7, true⟩

def zeroInputs : List Endpoint := [⟨areaIndex (5,8,9),false,(345747/1000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(143121/1000000)⟩, ⟨areaIndex (4,5,7),true,(83499/500000)⟩, ⟨areaIndex (4,7,8),true,(69603/500000)⟩,
   ⟨areaIndex (4,7,9),false,(35197/200000)⟩]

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
  have hb26 := replay_sound hs hx hr hb25 steps25_checked
  have hb27 := replay_sound hs hx hr hb26 steps26_checked
  have hsub : zeroInputs.all (state26.contains) = true := by decide +kernel
  have hz : ∀ e ∈ zeroInputs, e.Holds (areaVars W) := fun e he =>
    hb27 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))
  have hc : zeroTest.upperAt facts (scalarBox zeroInputs) = some (-24259747/23049800000) := by decide +kernel
  have hh := zeroTest.upperAt_sound hs (scalarBox_sound hx hz) hc
  norm_num [BaryTest.target,zeroTest,Bracket.eval,sgArea,sarea_self₁₃,sarea_self₂₃] at hh


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmpmpmppStage0
