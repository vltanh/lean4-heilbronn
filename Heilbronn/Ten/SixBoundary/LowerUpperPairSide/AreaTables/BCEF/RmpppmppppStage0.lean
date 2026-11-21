module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage BC_EF/rmpppmpppp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpppmppppStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(668647/1000000)), ((21139/200000),(276337/500000)), ((217299/500000),(881577/1000000)), ((83193/200000),(907/1000)), ((21139/200000),(293619/500000)), ((29327/62500),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((124299/500000),(7533/10000)), ((119863/1000000),(631293/1000000)), ((25813/100000),(907/1000)), ((35959/100000),(441497/500000)), ((159939/200000),(1)), ((119863/1000000),(185629/250000))]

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
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (1,3,7) true,
   Bracket.fact (2,4,7) true, Bracket.fact (2,4,8) false, Bracket.fact (3,5,8) true,
   Bracket.fact (0,7,9) true, Bracket.fact (4,8,9) true, Bracket.fact (5,8,9) true,
   Bracket.fact (1,7,9) false, Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true,
   Bracket.fact (4,7,9) true, Bracket.fact (0,2,8) true, Bracket.fact (0,2,7) true,
   Bracket.fact (5,7,9) true, Bracket.fact (3,5,7) true, Bracket.fact (0,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(111012246071/125000000000)⟩, ⟨areaIndex (2,3,5),false,(479791193/500000000)⟩, ⟨areaIndex (1,5,9),false,(48639261431/50000000000)⟩,
   ⟨areaIndex (1,4,9),false,(178861/200000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,3,4),false,(178861/200000)⟩,
   ⟨areaIndex (1,2,8),false,(171274787677/250000000000)⟩, ⟨areaIndex (0,5,9),false,(880137/1000000)⟩, ⟨areaIndex (0,2,9),false,(347/500)⟩,
   ⟨areaIndex (0,2,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,2,4),false,(846296644443/1000000000000)⟩, ⟨areaIndex (0,2,3),false,(878773522681/1000000000000)⟩,
   ⟨areaIndex (0,1,9),false,(354736237853/500000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,9),true,(279/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(279/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(347/500)⟩,
   ⟨areaIndex (2,5,8),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (1,8,9),true,(279/1000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,5,9),true,(347/500)⟩, ⟨areaIndex (1,4,5),true,(21139/200000)⟩,
   ⟨areaIndex (1,3,9),true,(93/1000)⟩, ⟨areaIndex (1,3,8),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,3,4),true,(347/500)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,8),true,(279/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩,
   ⟨areaIndex (0,8,9),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,9),true,(279/1000)⟩, ⟨areaIndex (0,4,9),true,(279/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,2,8),true,(279/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,9),true,(279/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(21139/200000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (111012246071/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (479791193/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (48639261431/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,2,8) true false
      [((1),[2, 11]), ((-1),[1, 11])] (171274787677/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cap_seed hs (0,2,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.acs_ceiling
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,2,5) true false
      [((1),[2, 5]), ((-1),[0, 2])] (775908536049/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (846296644443/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (878773522681/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (354736237853/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (21139/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def terms0 : SignedPoly := [((-10137/20000),[]), ((-1),[(2,5,9)]), ((1),[(2,7,8)]), ((1),[(7,8,9)])]

def clause0 : Clause := [(terms0.index facts).getD []]

theorem clause0_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause0).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms0 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 9 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms0,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation1 : Relation := .fan (2,5,9) 8

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨1,2,3,4,9⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨2,0,1,5,9⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨5,1,2,8,9⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨5,2,3,4,9⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨7,1,4,8,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨8,0,2,5,9⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .six 0 8 2 3 5 9

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .six 0 9 2 4 5 7

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 1 3 2 5 8 9

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 1 4 0 3 7 9

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 3 4 1 5 8 9

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 4 7 0 1 5 9

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 5 8 1 3 4 9

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 5 9 1 2 3 8

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 5 9 1 2 4 8

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 8 9 1 3 4 5

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .affine (0,1,3,7)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (0,2,4,7)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (0,3,4,8)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (0,3,5,8)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (1,2,4,7)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (1,3,4,8)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (2,3,4,8)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (2,4,5,7)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (2,4,8,9)

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (4,7,8,9)

def clause27 : Clause := [(relation27.index facts false).getD []]

def terms28 : SignedPoly := [((1),[]), ((-1),[(0,1,3)]), ((-1),[(0,3,4)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms29 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms30 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms31 : SignedPoly := [((1),[(1,2,8),(1,3,8)]), ((-1023/1000),[(1,2,8)]), ((1023/1000),[(1,2,3)])]

def clause31 : Clause := [(terms31.index facts).getD []]

theorem clause31_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause31).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms31 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 2) (c := 9) (d := 3) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms31,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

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

def relation35 : Relation := .fan (0,1,3) 7

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .fan (0,2,3) 7

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .fan (0,2,4) 7

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .fan (0,3,4) 8

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .fan (0,3,5) 8

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .fan (1,3,8) 7

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .fan (2,3,4) 8

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .fan (2,4,5) 7

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .fan (3,4,7) 8

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .fan (3,5,7) 8

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .plucker ⟨1,3,4,7,8⟩

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .plucker ⟨2,1,3,4,9⟩

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .plucker ⟨3,0,2,8,9⟩

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .plucker ⟨3,1,2,4,9⟩

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .plucker ⟨4,0,2,3,8⟩

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .plucker ⟨4,1,3,7,8⟩

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .plucker ⟨5,2,3,8,9⟩

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .plucker ⟨7,1,2,3,8⟩

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .plucker ⟨7,1,3,4,8⟩

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .plucker ⟨9,2,3,4,5⟩

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .six 1 3 4 5 8 9

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .six 1 7 2 3 5 8

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .six 1 7 2 3 5 9

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .six 2 4 1 3 5 8

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .six 2 4 3 5 7 8

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .six 2 4 3 5 8 9

def clause62 : Clause := [(relation62.index facts false).getD []]

def relation63 : Relation := .six 3 8 2 4 5 7

def clause63 : Clause := [(relation63.index facts false).getD []]

def relation64 : Relation := .six 4 7 0 1 3 5

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .six 4 7 1 2 3 9

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .affine (0,1,7,9)

def clause66 : Clause := [(relation66.index facts false).getD []]

def relation67 : Relation := .affine (0,5,8,9)

def clause67 : Clause := [(relation67.index facts true).getD []]

def relation68 : Relation := .affine (1,2,7,8)

def clause68 : Clause := [(relation68.index facts false).getD []]

def relation69 : Relation := .affine (1,7,8,9)

def clause69 : Clause := [(relation69.index facts false).getD []]

def relation70 : Relation := .affine (2,5,7,8)

def clause70 : Clause := [(relation70.index facts true).getD []]

def relation71 : Relation := .affine (5,7,8,9)

def clause71 : Clause := [(relation71.index facts false).getD []]

def terms72 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((-1),[(1,7,8)]), ((-1),[(5,7,8)])]

def clause72 : Clause := [(terms72.index facts).getD []]

theorem clause72_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause72).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms72 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms72,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation73 : Relation := .fan (0,1,9) 7

def clause73 : Clause := [(relation73.index facts true).getD []]

def relation74 : Relation := .fan (0,5,9) 8

def clause74 : Clause := [(relation74.index facts false).getD []]

def relation75 : Relation := .fan (2,4,9) 8

def clause75 : Clause := [(relation75.index facts false).getD []]

def relation76 : Relation := .fan (4,7,9) 8

def clause76 : Clause := [(relation76.index facts true).getD []]

def relation77 : Relation := .plucker ⟨2,4,5,7,9⟩

def clause77 : Clause := [(relation77.index facts false).getD []]

def relation78 : Relation := .six 2 4 0 3 8 9

def clause78 : Clause := [(relation78.index facts true).getD []]

def relation79 : Relation := .six 2 7 0 1 5 9

def clause79 : Clause := [(relation79.index facts true).getD []]

def relation80 : Relation := .six 8 9 2 3 4 5

def clause80 : Clause := [(relation80.index facts false).getD []]

def relation81 : Relation := .affine (1,3,5,8)

def clause81 : Clause := [(relation81.index facts true).getD []]

def terms82 : SignedPoly := [((1),[(1,2,4),(2,4,5)]), ((-1023/1000),[(1,2,4)]), ((1023/1000),[(1,2,5)])]

def clause82 : Clause := [(terms82.index facts).getD []]

theorem clause82_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause82).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms82 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 2) (b := 1) (c := 0) (d := 5) (e := 4) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms82,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation83 : Relation := .affine (1,2,8,9)

def clause83 : Clause := [(relation83.index facts false).getD []]

def relation84 : Relation := .affine (2,3,5,8)

def clause84 : Clause := [(relation84.index facts true).getD []]

def relation85 : Relation := .fan (2,3,5) 8

def clause85 : Clause := [(relation85.index facts true).getD []]

def relation86 : Relation := .plucker ⟨4,2,3,5,9⟩

def clause86 : Clause := [(relation86.index facts true).getD []]

def relation87 : Relation := .six 1 5 0 3 7 9

def clause87 : Clause := [(relation87.index facts true).getD []]

def relation88 : Relation := .six 2 4 0 5 8 9

def clause88 : Clause := [(relation88.index facts true).getD []]

def relation89 : Relation := .six 1 7 2 3 4 9

def clause89 : Clause := [(relation89.index facts false).getD []]

def relation90 : Relation := .six 7 8 0 1 5 9

def clause90 : Clause := [(relation90.index facts true).getD []]

def relation91 : Relation := .affine (1,2,5,8)

def clause91 : Clause := [(relation91.index facts true).getD []]

def relation92 : Relation := .affine (1,5,8,9)

def clause92 : Clause := [(relation92.index facts true).getD []]

def relation93 : Relation := .plucker ⟨1,0,3,5,9⟩

def clause93 : Clause := [(relation93.index facts true).getD []]

def relation94 : Relation := .plucker ⟨1,0,5,7,9⟩

def clause94 : Clause := [(relation94.index facts false).getD []]

def relation95 : Relation := .plucker ⟨8,1,3,4,7⟩

def clause95 : Clause := [(relation95.index facts false).getD []]

def relation96 : Relation := .six 4 8 0 3 5 7

def clause96 : Clause := [(relation96.index facts true).getD []]

def relation97 : Relation := .affine (1,3,4,7)

def clause97 : Clause := [(relation97.index facts true).getD []]

def relation98 : Relation := .fan (1,3,4) 8

def clause98 : Clause := [(relation98.index facts true).getD []]

def relation99 : Relation := .six 4 8 0 1 5 9

def clause99 : Clause := [(relation99.index facts false).getD []]

def relation100 : Relation := .affine (2,5,8,9)

def clause100 : Clause := [(relation100.index facts true).getD []]

def relation101 : Relation := .plucker ⟨7,0,1,3,8⟩

def clause101 : Clause := [(relation101.index facts true).getD []]

def relation102 : Relation := .plucker ⟨8,1,2,3,5⟩

def clause102 : Clause := [(relation102.index facts false).getD []]

def relation103 : Relation := .six 1 7 2 3 8 9

def clause103 : Clause := [(relation103.index facts false).getD []]

def relation104 : Relation := .affine (3,5,7,8)

def clause104 : Clause := [(relation104.index facts true).getD []]

def relation105 : Relation := .fan (1,2,8) 7

def clause105 : Clause := [(relation105.index facts true).getD []]

def relation106 : Relation := .fan (2,5,8) 7

def clause106 : Clause := [(relation106.index facts false).getD []]

def relation107 : Relation := .plucker ⟨8,1,3,5,9⟩

def clause107 : Clause := [(relation107.index facts true).getD []]

def relation108 : Relation := .six 2 4 1 3 7 8

def clause108 : Clause := [(relation108.index facts true).getD []]

def relation109 : Relation := .six 4 7 1 3 5 8

def clause109 : Clause := [(relation109.index facts false).getD []]

def relation110 : Relation := .six 4 7 3 5 8 9

def clause110 : Clause := [(relation110.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90, clause91, clause92, clause93, clause94, clause95, clause96, clause97, clause98, clause99, clause100, clause101, clause102, clause103, clause104, clause105, clause106, clause107, clause108, clause109, clause110]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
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
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   clause28_holds S hbox hs,
   clause29_holds S hbox hs,
   clause30_holds S hbox hs,
   clause31_holds S hs,
   clause32_holds S hs,
   clause33_holds S hs,
   clause34_holds S hs,
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 false (by decide) (by decide +kernel),
   clause72_holds S hs,
   UpperPairSidePair.equation_clause hs relation73 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 true (by decide) (by decide +kernel),
   clause82_holds S hs,
   UpperPairSidePair.equation_clause hs relation83 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation86 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation87 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation88 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation89 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation90 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation91 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation92 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation93 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation94 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation95 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation96 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation97 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation98 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation99 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation100 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation101 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation102 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation103 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation104 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation105 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation106 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation107 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation108 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation109 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation110 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[0, 25],⟨areaIndex (7,8,9),false,(36031/125000)⟩⟩, .regular ⟨.polynomial 1,[1, 28, 15],⟨areaIndex (2,8,9),false,(258049/500000)⟩⟩,
   .regular ⟨.polynomial 2,[49, 41, 46, 45, 5],⟨areaIndex (1,2,3),true,(101183/1000000)⟩⟩, .regular ⟨.polynomial 3,[67, 29, 62, 47, 11],⟨areaIndex (1,2,5),true,(52731/500000)⟩⟩,
   .regular ⟨.polynomial 4,[0, 18, 41, 31, 4],⟨areaIndex (1,5,8),true,(229067/1000000)⟩⟩, .regular ⟨.polynomial 5,[36, 27, 31, 29, 6],⟨areaIndex (4,5,9),true,(943/10000)⟩⟩,
   .regular ⟨.polynomial 6,[42, 23, 41, 24, 5],⟨areaIndex (1,4,7),true,(120021/1000000)⟩⟩, .regular ⟨.polynomial 7,[64, 21, 55, 34, 5],⟨areaIndex (0,5,8),true,(2011/20000)⟩⟩,
   .regular ⟨.polynomial 8,[30, 65, 34, 64, 40, 0, 9],⟨areaIndex (0,8,9),true,(20809/200000)⟩⟩, .regular ⟨.polynomial 9,[40, 58, 37, 61, 39, 60, 17],⟨areaIndex (4,5,7),true,(56081/500000)⟩⟩,
   .regular ⟨.polynomial 10,[37, 49, 24, 7, 36, 50, 14],⟨areaIndex (2,8,9),true,(28907/125000)⟩⟩, .regular ⟨.polynomial 11,[32, 74, 60, 54, 66, 4, 14],⟨areaIndex (0,3,7),true,(47821/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(47821/500000)⟩, ⟨areaIndex (2,8,9),true,(28907/125000)⟩, ⟨areaIndex (4,5,7),true,(56081/500000)⟩,
   ⟨areaIndex (0,8,9),true,(20809/200000)⟩, ⟨areaIndex (0,5,8),true,(2011/20000)⟩, ⟨areaIndex (1,4,7),true,(120021/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(943/10000)⟩, ⟨areaIndex (1,5,8),true,(229067/1000000)⟩, ⟨areaIndex (1,2,5),true,(52731/500000)⟩,
   ⟨areaIndex (1,2,3),true,(101183/1000000)⟩, ⟨areaIndex (2,8,9),false,(258049/500000)⟩, ⟨areaIndex (7,8,9),false,(36031/125000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[7, 35, 26, 55, 46, 36, 14],⟨areaIndex (3,4,8),true,(114919/1000000)⟩⟩, .regular ⟨.polynomial 13,[75, 30, 64, 6, 73, 3, 15],⟨areaIndex (0,4,7),true,(5829/62500)⟩⟩,
   .regular ⟨.polynomial 14,[57, 28, 37, 9, 53, 33, 17],⟨areaIndex (3,5,8),true,(52831/500000)⟩⟩, .regular ⟨.polynomial 15,[12, 29, 55, 41, 60, 37, 17],⟨areaIndex (2,3,8),true,(235389/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[63, 30, 45, 53, 61, 10, 16],⟨areaIndex (1,4,8),true,(26303/200000)⟩⟩, .regular ⟨.polynomial 17,[60, 31, 41, 51, 55, 37, 21],⟨areaIndex (4,8,9),true,(50657/500000)⟩⟩,
   .regular ⟨.polynomial 18,[79, 6, 59],⟨areaIndex (0,1,3),true,(140821/500000)⟩⟩, .regular ⟨.polynomial 19,[77, 5, 49],⟨areaIndex (0,2,4),true,(8727/31250)⟩⟩,
   .regular ⟨.polynomial 20,[76, 73, 7],⟨areaIndex (0,3,4),true,(300919/1000000)⟩⟩, .regular ⟨.polynomial 21,[77, 13, 6],⟨areaIndex (0,3,5),true,(74803/250000)⟩⟩,
   .regular ⟨.polynomial 22,[68, 15, 52],⟨areaIndex (1,2,4),true,(306021/1000000)⟩⟩, .regular ⟨.polynomial 23,[28, 6, 10],⟨areaIndex (1,3,8),false,(647871/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,3,8),false,(647871/1000000)⟩, ⟨areaIndex (1,2,4),true,(306021/1000000)⟩, ⟨areaIndex (0,3,5),true,(74803/250000)⟩,
   ⟨areaIndex (0,3,4),true,(300919/1000000)⟩, ⟨areaIndex (0,2,4),true,(8727/31250)⟩, ⟨areaIndex (0,1,3),true,(140821/500000)⟩,
   ⟨areaIndex (4,8,9),true,(50657/500000)⟩, ⟨areaIndex (1,4,8),true,(26303/200000)⟩, ⟨areaIndex (2,3,8),true,(235389/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(52831/500000)⟩, ⟨areaIndex (0,4,7),true,(5829/62500)⟩, ⟨areaIndex (3,4,8),true,(114919/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[8, 53, 11],⟨areaIndex (2,3,4),true,(110827/250000)⟩⟩, .regular ⟨.polynomial 25,[55, 53, 15],⟨areaIndex (2,4,5),true,(149081/500000)⟩⟩,
   .regular ⟨.polynomial 26,[55, 15, 8],⟨areaIndex (2,4,9),true,(42557/100000)⟩⟩, .regular ⟨.polynomial 27,[45, 9, 40],⟨areaIndex (4,7,9),true,(143657/500000)⟩⟩,
   .regular ⟨.polynomial 28,[9],⟨areaIndex (0,3,4),false,(359179/500000)⟩⟩, .regular ⟨.polynomial 29,[3],⟨areaIndex (2,4,9),false,(350919/500000)⟩⟩,
   .regular ⟨.polynomial 30,[56],⟨areaIndex (4,5,9),false,(153/500)⟩⟩, .support 31 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [76, 7] ⟨areaIndex (1,2,3),true,(102307/1000000)⟩,
   .regular ⟨.polynomial 32,[56],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 32,[66],⟨areaIndex (3,4,5),false,(153/500)⟩⟩,
   .regular ⟨.polynomial 33,[9],⟨areaIndex (2,4,5),false,(139173/250000)⟩⟩, .regular ⟨.polynomial 33,[9],⟨areaIndex (2,3,4),false,(350919/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(350919/500000)⟩, ⟨areaIndex (2,4,5),false,(139173/250000)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,3),true,(102307/1000000)⟩, ⟨areaIndex (4,5,9),false,(153/500)⟩,
   ⟨areaIndex (2,4,9),false,(350919/500000)⟩, ⟨areaIndex (0,3,4),false,(359179/500000)⟩, ⟨areaIndex (4,7,9),true,(143657/500000)⟩,
   ⟨areaIndex (2,4,9),true,(42557/100000)⟩, ⟨areaIndex (2,4,5),true,(149081/500000)⟩, ⟨areaIndex (2,3,4),true,(110827/250000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[48, 71, 85, 97, 92, 76, 56],⟨areaIndex (3,7,8),true,(117381/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[8, 24, 90, 93, 86, 58, 9],⟨areaIndex (7,8,9),true,(29539/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,3,4, false⟩,[45, 52, 29, 30, 17, 62, 61],⟨areaIndex (3,4,8),true,(114969/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[45, 64, 75, 85, 77, 13, 58],⟨areaIndex (4,5,7),true,(122573/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[45, 1, 23, 80, 102, 18, 94],⟨areaIndex (0,5,8),true,(4933/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,1,3, true⟩,[46, 2, 24, 81, 46],⟨areaIndex (1,3,8),false,(647821/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[46, 27, 37, 82, 86, 74, 68],⟨areaIndex (2,8,9),true,(262343/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,4, true⟩,[1, 6, 79, 84, 106, 22, 96],⟨areaIndex (0,4,7),true,(31287/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[2, 7, 80, 85, 106, 22, 3],⟨areaIndex (0,5,7),true,(31739/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,3,4, false⟩,[47, 59, 79, 40, 88, 69, 68],⟨areaIndex (3,4,8),true,(18807/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,4, true⟩,[10, 0, 75, 30, 26, 25],⟨areaIndex (0,4,8),true,(99741/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[11, 1, 76, 31, 11],⟨areaIndex (2,3,8),false,(229191/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(229191/500000)⟩, ⟨areaIndex (0,4,8),true,(99741/1000000)⟩, ⟨areaIndex (3,4,8),true,(18807/125000)⟩,
   ⟨areaIndex (0,5,7),true,(31739/250000)⟩, ⟨areaIndex (0,4,7),true,(31287/250000)⟩, ⟨areaIndex (2,8,9),true,(262343/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(647821/1000000)⟩, ⟨areaIndex (0,5,8),true,(4933/40000)⟩, ⟨areaIndex (4,5,7),true,(122573/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(114969/1000000)⟩, ⟨areaIndex (7,8,9),true,(29539/250000)⟩, ⟨areaIndex (3,7,8),true,(117381/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[13, 8, 76, 78, 23, 81],⟨areaIndex (2,3,7),true,(47499/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,9, false⟩,[14, 9, 77, 79, 22, 75],⟨areaIndex (2,7,9),true,(187033/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[15, 10, 78, 80, 14, 16],⟨areaIndex (3,4,7),false,(518463/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,8, true⟩,[16, 11, 79, 81, 3, 5, 36],⟨areaIndex (3,7,8),false,(262443/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,4,9, false⟩,[17, 12, 80, 82, 22, 21],⟨areaIndex (4,7,9),false,(518463/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[53, 68, 3, 81, 117, 115, 113],⟨areaIndex (0,1,7),true,(112477/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,0,2, true⟩,[54, 68, 11, 81, 63, 62],⟨areaIndex (0,2,8),false,(26757/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,1,3, true⟩,[55, 69, 12, 82, 23, 59, 94],⟨areaIndex (1,3,8),false,(267743/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,1,9, true⟩,[56, 70, 13, 83, 100, 58],⟨areaIndex (1,8,9),false,(277787/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[6, 75, 20, 11, 35, 111, 12],⟨areaIndex (0,5,8),true,(139843/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,4, true⟩,[7, 76, 21, 12, 101, 51],⟨areaIndex (1,4,8),true,(39829/250000)⟩⟩, .regular ⟨.polynomial 34,[84, 22],⟨areaIndex (2,3,5),true,(717231/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(717231/1000000)⟩, ⟨areaIndex (1,4,8),true,(39829/250000)⟩, ⟨areaIndex (0,5,8),true,(139843/1000000)⟩,
   ⟨areaIndex (1,8,9),false,(277787/500000)⟩, ⟨areaIndex (1,3,8),false,(267743/500000)⟩, ⟨areaIndex (0,2,8),false,(26757/40000)⟩,
   ⟨areaIndex (0,1,7),true,(112477/1000000)⟩, ⟨areaIndex (4,7,9),false,(518463/1000000)⟩, ⟨areaIndex (3,7,8),false,(262443/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(518463/1000000)⟩, ⟨areaIndex (2,7,9),true,(187033/1000000)⟩, ⟨areaIndex (2,3,7),true,(47499/250000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 0,[85, 22],⟨areaIndex (2,5,9),true,(359003/500000)⟩⟩, .regular ⟨.polynomial 35,[7, 49, 102],⟨areaIndex (0,1,3),true,(301119/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[120, 50, 13],⟨areaIndex (0,2,3),true,(189319/500000)⟩⟩, .regular ⟨.polynomial 37,[121, 19, 93],⟨areaIndex (0,2,4),true,(77787/250000)⟩⟩,
   .regular ⟨.polynomial 38,[120, 17, 18],⟨areaIndex (0,3,4),true,(343197/1000000)⟩⟩, .regular ⟨.polynomial 39,[121, 7, 50],⟨areaIndex (0,3,5),true,(67701/200000)⟩⟩,
   .regular ⟨.polynomial 40,[107, 102, 29],⟨areaIndex (1,3,8),true,(303381/1000000)⟩⟩, .regular ⟨.polynomial 41,[51, 96, 21],⟨areaIndex (2,3,4),true,(95769/200000)⟩⟩,
   .regular ⟨.polynomial 42,[98, 96, 28],⟨areaIndex (2,4,5),true,(308573/1000000)⟩⟩, .regular ⟨.polynomial 43,[23, 32, 87],⟨areaIndex (3,4,7),true,(360837/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[55, 33, 86],⟨areaIndex (3,5,7),true,(316043/1000000)⟩⟩, .regular ⟨.polynomial 45,[114, 107, 112, 12, 15],⟨areaIndex (1,4,7),true,(74099/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(74099/500000)⟩, ⟨areaIndex (3,5,7),true,(316043/1000000)⟩, ⟨areaIndex (3,4,7),true,(360837/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(308573/1000000)⟩, ⟨areaIndex (2,3,4),true,(95769/200000)⟩, ⟨areaIndex (1,3,8),true,(303381/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(67701/200000)⟩, ⟨areaIndex (0,3,4),true,(343197/1000000)⟩, ⟨areaIndex (0,2,4),true,(77787/250000)⟩,
   ⟨areaIndex (0,2,3),true,(189319/500000)⟩, ⟨areaIndex (0,1,3),true,(301119/1000000)⟩, ⟨areaIndex (2,5,9),true,(359003/500000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 46,[49, 104, 116, 4, 42],⟨areaIndex (1,2,3),true,(104001/1000000)⟩⟩, .regular ⟨.polynomial 47,[5, 101, 13, 103, 38],⟨areaIndex (2,3,7),true,(99907/500000)⟩⟩,
   .regular ⟨.polynomial 48,[11, 94, 130, 106, 26],⟨areaIndex (0,3,9),true,(95689/1000000)⟩⟩, .regular ⟨.polynomial 49,[2, 98, 118, 107, 39],⟨areaIndex (1,3,9),true,(52871/500000)⟩⟩,
   .regular ⟨.polynomial 50,[16, 99, 108, 100, 40],⟨areaIndex (3,5,9),true,(107363/1000000)⟩⟩, .regular ⟨.polynomial 51,[13, 31, 12, 106, 41],⟨areaIndex (0,4,8),true,(56089/500000)⟩⟩,
   .regular ⟨.polynomial 52,[121, 96, 6, 32, 27],⟨areaIndex (1,4,8),true,(167493/1000000)⟩⟩, .regular ⟨.polynomial 5,[10, 2, 18, 103, 46],⟨areaIndex (4,5,9),true,(110147/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[20, 94, 107, 3, 80],⟨areaIndex (3,5,8),true,(21767/200000)⟩⟩, .regular ⟨.polynomial 54,[122, 106, 117, 7, 29],⟨areaIndex (1,2,7),true,(51881/500000)⟩⟩,
   .regular ⟨.polynomial 55,[123, 100, 118, 12, 30],⟨areaIndex (1,4,7),true,(80411/500000)⟩⟩, .regular ⟨.polynomial 56,[115, 3, 22, 106, 53],⟨areaIndex (3,5,9),true,(109737/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(109737/1000000)⟩, ⟨areaIndex (1,4,7),true,(80411/500000)⟩, ⟨areaIndex (1,2,7),true,(51881/500000)⟩,
   ⟨areaIndex (3,5,8),true,(21767/200000)⟩, ⟨areaIndex (4,5,9),true,(110147/1000000)⟩, ⟨areaIndex (1,4,8),true,(167493/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(56089/500000)⟩, ⟨areaIndex (3,5,9),true,(107363/1000000)⟩, ⟨areaIndex (1,3,9),true,(52871/500000)⟩,
   ⟨areaIndex (0,3,9),true,(95689/1000000)⟩, ⟨areaIndex (2,3,7),true,(99907/500000)⟩, ⟨areaIndex (1,2,3),true,(104001/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 8,[0, 141, 23, 140, 116, 26, 51],⟨areaIndex (0,8,9),true,(30429/250000)⟩⟩, .regular ⟨.polynomial 57,[104, 9, 99, 128, 5, 18, 89],⟨areaIndex (4,8,9),true,(54431/500000)⟩⟩,
   .regular ⟨.polynomial 11,[107, 149, 135, 129, 11, 3, 89],⟨areaIndex (0,3,7),true,(100369/1000000)⟩⟩, .regular ⟨.polynomial 58,[27, 123, 6, 5, 114, 128, 39],⟨areaIndex (1,5,7),true,(226759/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[4, 6, 27, 129, 120, 0, 55],⟨areaIndex (1,7,9),true,(54713/500000)⟩⟩, .regular ⟨.polynomial 60,[131, 118, 8, 66, 22, 20, 53],⟨areaIndex (1,5,8),true,(136401/500000)⟩⟩,
   .regular ⟨.polynomial 61,[19, 119, 53, 21, 9, 120, 54],⟨areaIndex (5,7,8),true,(26977/250000)⟩⟩, .regular ⟨.polynomial 62,[105, 23, 111, 22, 7, 120, 61],⟨areaIndex (3,5,8),true,(118881/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[23, 55, 120, 46, 122, 0, 44],⟨areaIndex (4,5,7),true,(133663/1000000)⟩⟩, .regular ⟨.polynomial 64,[31, 0, 27, 10, 155, 23, 97],⟨areaIndex (0,4,7),true,(64759/500000)⟩⟩,
   .regular ⟨.polynomial 65,[126, 11, 18, 124, 138, 24, 41],⟨areaIndex (1,2,3),true,(5627/50000)⟩⟩, .regular ⟨.polynomial 15,[0, 109, 28, 34, 140, 11, 97],⟨areaIndex (2,3,8),true,(53231/200000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(53231/200000)⟩, ⟨areaIndex (1,2,3),true,(5627/50000)⟩, ⟨areaIndex (0,4,7),true,(64759/500000)⟩,
   ⟨areaIndex (4,5,7),true,(133663/1000000)⟩, ⟨areaIndex (3,5,8),true,(118881/1000000)⟩, ⟨areaIndex (5,7,8),true,(26977/250000)⟩,
   ⟨areaIndex (1,5,8),true,(136401/500000)⟩, ⟨areaIndex (1,7,9),true,(54713/500000)⟩, ⟨areaIndex (1,5,7),true,(226759/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(100369/1000000)⟩, ⟨areaIndex (4,8,9),true,(54431/500000)⟩, ⟨areaIndex (0,8,9),true,(30429/250000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 18,[42, 9, 137],⟨areaIndex (0,1,3),true,(152923/500000)⟩⟩, .regular ⟨.polynomial 66,[43, 146, 8],⟨areaIndex (0,1,9),true,(314903/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[156, 4, 128],⟨areaIndex (0,2,4),true,(157759/500000)⟩⟩, .regular ⟨.polynomial 20,[155, 21, 53],⟨areaIndex (0,3,4),true,(177817/500000)⟩⟩,
   .regular ⟨.polynomial 21,[156, 42, 8],⟨areaIndex (0,3,5),true,(87931/250000)⟩⟩, .regular ⟨.polynomial 67,[43, 16, 115],⟨areaIndex (0,5,9),true,(354559/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[20, 19, 132],⟨areaIndex (1,2,4),true,(22349/62500)⟩⟩, .regular ⟨.polynomial 68,[21, 139, 128],⟨areaIndex (1,2,8),true,(144881/500000)⟩⟩,
   .regular ⟨.polynomial 69,[140, 15, 66],⟨areaIndex (1,8,9),true,(160291/500000)⟩⟩, .regular ⟨.polynomial 24,[9, 134, 59],⟨areaIndex (2,3,4),true,(509611/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[136, 134, 13],⟨areaIndex (2,4,5),true,(319663/1000000)⟩⟩, .regular ⟨.polynomial 26,[136, 64, 21],⟨areaIndex (2,4,9),true,(92841/200000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(92841/200000)⟩, ⟨areaIndex (2,4,5),true,(319663/1000000)⟩, ⟨areaIndex (2,3,4),true,(509611/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(160291/500000)⟩, ⟨areaIndex (1,2,8),true,(144881/500000)⟩, ⟨areaIndex (1,2,4),true,(22349/62500)⟩,
   ⟨areaIndex (0,5,9),true,(354559/1000000)⟩, ⟨areaIndex (0,3,5),true,(87931/250000)⟩, ⟨areaIndex (0,3,4),true,(177817/500000)⟩,
   ⟨areaIndex (0,2,4),true,(157759/500000)⟩, ⟨areaIndex (0,1,9),true,(314903/1000000)⟩, ⟨areaIndex (0,1,3),true,(152923/500000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 70,[136, 133, 17],⟨areaIndex (2,5,8),true,(73477/250000)⟩⟩, .regular ⟨.polynomial 27,[127, 23, 71],⟨areaIndex (4,7,9),true,(160009/500000)⟩⟩,
   .regular ⟨.polynomial 71,[19, 124, 72],⟨areaIndex (5,7,9),true,(39883/125000)⟩⟩, .regular ⟨.polynomial 28,[14],⟨areaIndex (0,3,4),false,(347077/500000)⟩⟩,
   .regular ⟨.polynomial 29,[5],⟨areaIndex (2,4,9),false,(680337/1000000)⟩⟩, .support 31 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [9, 57] ⟨areaIndex (1,2,3),true,(138087/1000000)⟩,
   .regular ⟨.polynomial 32,[54],⟨areaIndex (3,4,5),false,(282769/1000000)⟩⟩, .regular ⟨.polynomial 33,[9],⟨areaIndex (2,4,5),false,(490389/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[9],⟨areaIndex (2,3,4),false,(680337/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[129, 28, 166, 63, 173, 50, 137],⟨areaIndex (3,7,8),true,(120577/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[63, 143, 168, 176, 43, 150, 138],⟨areaIndex (3,7,9),true,(93373/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[7, 73, 41, 175, 168, 0, 9],⟨areaIndex (7,8,9),true,(4939/40000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(4939/40000)⟩, ⟨areaIndex (3,7,9),true,(93373/1000000)⟩, ⟨areaIndex (3,7,8),true,(120577/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(680337/1000000)⟩, ⟨areaIndex (2,4,5),false,(490389/1000000)⟩, ⟨areaIndex (3,4,5),false,(282769/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(138087/1000000)⟩, ⟨areaIndex (2,4,9),false,(680337/1000000)⟩, ⟨areaIndex (0,3,4),false,(347077/500000)⟩,
   ⟨areaIndex (5,7,9),true,(39883/125000)⟩, ⟨areaIndex (4,7,9),true,(160009/500000)⟩, ⟨areaIndex (2,5,8),true,(73477/250000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[124, 28, 30, 53, 164, 152, 59],⟨areaIndex (2,8,9),true,(284497/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,4, true⟩,[65, 3, 157, 162, 184, 21, 43],⟨areaIndex (0,4,7),true,(37557/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,5, true⟩,[125, 36, 17, 43, 184, 176, 20],⟨areaIndex (0,5,8),true,(70993/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,0,5, true⟩,[66, 3, 34, 159, 185, 0, 21],⟨areaIndex (0,5,7),true,(146431/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,4, true⟩,[7, 78, 153, 28, 25, 24],⟨areaIndex (0,4,8),true,(11839/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[8, 79, 154, 29, 8],⟨areaIndex (2,3,8),false,(436881/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[10, 33, 154, 156, 20, 66],⟨areaIndex (2,3,7),true,(29083/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,9, false⟩,[11, 34, 155, 157, 19, 66],⟨areaIndex (2,7,9),true,(1121/5000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[12, 35, 156, 158, 11, 13],⟨areaIndex (3,4,7),false,(237959/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,8, true⟩,[13, 36, 157, 159, 3, 83, 37],⟨areaIndex (3,7,8),false,(110049/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[14, 37, 158, 160, 162, 153, 46],⟨areaIndex (3,7,9),true,(48087/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[131, 20, 3, 159, 195, 193, 33],⟨areaIndex (0,1,7),true,(116237/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(116237/1000000)⟩, ⟨areaIndex (3,7,9),true,(48087/500000)⟩, ⟨areaIndex (3,7,8),false,(110049/500000)⟩,
   ⟨areaIndex (3,4,7),false,(237959/500000)⟩, ⟨areaIndex (2,7,9),true,(1121/5000)⟩, ⟨areaIndex (2,3,7),true,(29083/125000)⟩,
   ⟨areaIndex (2,3,8),false,(436881/1000000)⟩, ⟨areaIndex (0,4,8),true,(11839/100000)⟩, ⟨areaIndex (0,5,7),true,(146431/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(70993/500000)⟩, ⟨areaIndex (0,4,7),true,(37557/250000)⟩, ⟨areaIndex (2,8,9),true,(284497/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,5), 8,1,3, true⟩,[132, 146, 11, 23, 18, 136, 56],⟨areaIndex (1,3,8),false,(25467/50000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[4, 151, 15, 87, 32, 187, 9],⟨areaIndex (0,5,8),true,(160449/1000000)⟩⟩,
   .regular ⟨.polynomial 72,[170, 43],⟨areaIndex (1,3,5),true,(353879/500000)⟩⟩, .regular ⟨.polynomial 34,[160, 17],⟨areaIndex (2,3,5),true,(720427/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[161, 16],⟨areaIndex (2,5,9),true,(28933/40000)⟩⟩, .regular ⟨.polynomial 73,[5, 186, 48],⟨areaIndex (0,1,9),true,(318663/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[196, 51, 11],⟨areaIndex (0,2,3),true,(426033/1000000)⟩⟩, .regular ⟨.polynomial 37,[197, 17, 169],⟨areaIndex (0,2,4),true,(84057/250000)⟩⟩,
   .regular ⟨.polynomial 38,[196, 15, 94],⟨areaIndex (0,3,4),true,(180923/500000)⟩⟩, .regular ⟨.polynomial 74,[7, 56, 155],⟨areaIndex (0,5,9),true,(75033/200000)⟩⟩,
   .regular ⟨.polynomial 40,[183, 178, 24],⟨areaIndex (1,3,8),true,(306577/1000000)⟩⟩, .regular ⟨.polynomial 75,[172, 22, 57],⟨areaIndex (2,4,9),true,(486359/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(486359/1000000)⟩, ⟨areaIndex (1,3,8),true,(306577/1000000)⟩, ⟨areaIndex (0,5,9),true,(75033/200000)⟩,
   ⟨areaIndex (0,3,4),true,(180923/500000)⟩, ⟨areaIndex (0,2,4),true,(84057/250000)⟩, ⟨areaIndex (0,2,3),true,(426033/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(318663/1000000)⟩, ⟨areaIndex (2,5,9),true,(28933/40000)⟩, ⟨areaIndex (2,3,5),true,(720427/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(353879/500000)⟩, ⟨areaIndex (0,5,8),true,(160449/1000000)⟩, ⟨areaIndex (1,3,8),false,(25467/50000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 43,[98, 26, 162],⟨areaIndex (3,4,7),true,(364033/1000000)⟩⟩, .regular ⟨.polynomial 44,[53, 27, 54],⟨areaIndex (3,5,7),true,(173683/500000)⟩⟩,
   .regular ⟨.polynomial 76,[164, 60, 26],⟨areaIndex (4,7,9),true,(325337/1000000)⟩⟩, .regular ⟨.polynomial 47,[41, 175, 11, 177, 31],⟨areaIndex (2,3,7),true,(233271/1000000)⟩⟩,
   .regular ⟨.polynomial 77,[178, 11, 4, 176, 32],⟨areaIndex (2,7,9),true,(22941/100000)⟩⟩, .regular ⟨.polynomial 48,[10, 169, 205, 181, 23],⟨areaIndex (0,3,9),true,(110487/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[36, 173, 193, 182, 33],⟨areaIndex (1,3,9),true,(113743/1000000)⟩⟩, .regular ⟨.polynomial 50,[15, 174, 183, 175, 34],⟨areaIndex (3,5,9),true,(13899/125000)⟩⟩,
   .regular ⟨.polynomial 51,[12, 106, 11, 181, 35],⟨areaIndex (0,4,8),true,(123819/1000000)⟩⟩, .regular ⟨.polynomial 5,[46, 1, 16, 177, 120],⟨areaIndex (4,5,9),true,(22671/200000)⟩⟩,
   .regular ⟨.polynomial 54,[195, 179, 190, 6, 24],⟨areaIndex (1,2,7),true,(68931/500000)⟩⟩, .regular ⟨.polynomial 55,[196, 173, 191, 10, 25],⟨areaIndex (1,4,7),true,(96557/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(96557/500000)⟩, ⟨areaIndex (1,2,7),true,(68931/500000)⟩, ⟨areaIndex (4,5,9),true,(22671/200000)⟩,
   ⟨areaIndex (0,4,8),true,(123819/1000000)⟩, ⟨areaIndex (3,5,9),true,(13899/125000)⟩, ⟨areaIndex (1,3,9),true,(113743/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(110487/1000000)⟩, ⟨areaIndex (2,7,9),true,(22941/100000)⟩, ⟨areaIndex (2,3,7),true,(233271/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(325337/1000000)⟩, ⟨areaIndex (3,5,7),true,(173683/500000)⟩, ⟨areaIndex (3,4,7),true,(364033/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 56,[188, 2, 19, 179, 43],⟨areaIndex (3,5,9),true,(114371/1000000)⟩⟩, .regular ⟨.polynomial 11,[26, 220, 206, 200, 7, 1, 160],⟨areaIndex (0,3,7),true,(53697/500000)⟩⟩,
   .regular ⟨.polynomial 58,[22, 194, 66, 3, 49, 199, 32],⟨areaIndex (1,5,7),true,(126719/500000)⟩⟩, .regular ⟨.polynomial 59,[2, 4, 22, 200, 191, 0, 126],⟨areaIndex (1,7,9),true,(117537/1000000)⟩⟩,
   .regular ⟨.polynomial 78,[216, 16, 180, 20, 10, 189, 43],⟨areaIndex (0,8,9),true,(31887/250000)⟩⟩, .regular ⟨.polynomial 60,[26, 190, 69, 58, 18, 54, 44],⟨areaIndex (1,5,8),true,(3791/12500)⟩⟩,
   .regular ⟨.polynomial 61,[16, 191, 44, 55, 70, 192, 45],⟨areaIndex (5,7,8),true,(30097/250000)⟩⟩, .regular ⟨.polynomial 62,[177, 57, 183, 56, 6, 192, 50],⟨areaIndex (3,5,8),true,(128993/1000000)⟩⟩,
   .regular ⟨.polynomial 79,[226, 15, 22, 9, 26, 192, 166],⟨areaIndex (0,2,7),true,(26391/250000)⟩⟩, .regular ⟨.polynomial 63,[58, 47, 193, 119, 195, 1, 39],⟨areaIndex (4,5,7),true,(2308/15625)⟩⟩,
   .regular ⟨.polynomial 13,[228, 19, 24, 10, 28, 0, 168],⟨areaIndex (0,4,7),true,(76983/500000)⟩⟩, .regular ⟨.polynomial 15,[53, 181, 24, 30, 63, 10, 169],⟨areaIndex (2,3,8),true,(275227/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(275227/1000000)⟩, ⟨areaIndex (0,4,7),true,(76983/500000)⟩, ⟨areaIndex (4,5,7),true,(2308/15625)⟩,
   ⟨areaIndex (0,2,7),true,(26391/250000)⟩, ⟨areaIndex (3,5,8),true,(128993/1000000)⟩, ⟨areaIndex (5,7,8),true,(30097/250000)⟩,
   ⟨areaIndex (1,5,8),true,(3791/12500)⟩, ⟨areaIndex (0,8,9),true,(31887/250000)⟩, ⟨areaIndex (1,7,9),true,(117537/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(126719/500000)⟩, ⟨areaIndex (0,3,7),true,(53697/500000)⟩, ⟨areaIndex (3,5,9),true,(114371/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 80,[62, 182, 192, 47, 61, 188, 135],⟨areaIndex (4,8,9),true,(114201/1000000)⟩⟩, .regular ⟨.polynomial 18,[37, 11, 210],⟨areaIndex (0,1,3),true,(316631/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[38, 219, 10],⟨areaIndex (0,1,9),true,(163387/500000)⟩⟩, .regular ⟨.polynomial 19,[6, 4, 201],⟨areaIndex (0,2,4),true,(35253/100000)⟩⟩,
   .regular ⟨.polynomial 20,[228, 19, 126],⟨areaIndex (0,3,4),true,(14691/40000)⟩⟩, .regular ⟨.polynomial 21,[229, 39, 9],⟨areaIndex (0,3,5),true,(191221/500000)⟩⟩,
   .regular ⟨.polynomial 22,[19, 18, 204],⟨areaIndex (1,2,4),true,(52997/125000)⟩⟩, .regular ⟨.polynomial 68,[20, 211, 200],⟨areaIndex (1,2,8),true,(161931/500000)⟩⟩,
   .regular ⟨.polynomial 81,[33, 14, 12],⟨areaIndex (1,3,5),true,(14777/20000)⟩⟩, .regular ⟨.polynomial 69,[213, 17, 57],⟨areaIndex (1,8,9),true,(83503/250000)⟩⟩,
   .regular ⟨.polynomial 24,[10, 207, 132],⟨areaIndex (2,3,4),true,(518683/1000000)⟩⟩, .regular ⟨.polynomial 25,[209, 207, 13],⟨areaIndex (2,4,5),true,(20857/62500)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(20857/62500)⟩, ⟨areaIndex (2,3,4),true,(518683/1000000)⟩, ⟨areaIndex (1,8,9),true,(83503/250000)⟩,
   ⟨areaIndex (1,3,5),true,(14777/20000)⟩, ⟨areaIndex (1,2,8),true,(161931/500000)⟩, ⟨areaIndex (1,2,4),true,(52997/125000)⟩,
   ⟨areaIndex (0,3,5),true,(191221/500000)⟩, ⟨areaIndex (0,3,4),true,(14691/40000)⟩, ⟨areaIndex (0,2,4),true,(35253/100000)⟩,
   ⟨areaIndex (0,1,9),true,(163387/500000)⟩, ⟨areaIndex (0,1,3),true,(316631/1000000)⟩, ⟨areaIndex (4,8,9),true,(114201/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 26,[209, 59, 11],⟨areaIndex (2,4,9),true,(245849/500000)⟩⟩, .regular ⟨.polynomial 70,[209, 206, 18],⟨areaIndex (2,5,8),true,(76597/250000)⟩⟩,
   .regular ⟨.polynomial 27,[200, 13, 62],⟨areaIndex (4,7,9),true,(82669/250000)⟩⟩, .regular ⟨.polynomial 71,[20, 197, 63],⟨areaIndex (5,7,9),true,(336863/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[14],⟨areaIndex (0,3,4),false,(683369/1000000)⟩⟩, .regular ⟨.polynomial 29,[5],⟨areaIndex (2,4,9),false,(41643/62500)⟩⟩,
   .regular ⟨.polynomial 30,[32],⟨areaIndex (2,5,9),false,(177329/200000)⟩⟩, .support 82 ⟨areaIndex (1,2,4), areaIndex (2,4,5), areaIndex (1,2,5), (1023/1000)⟩ [12, 71] ⟨areaIndex (1,2,5),true,(220737/1000000)⟩,
   .support 31 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [12, 55] ⟨areaIndex (1,2,3),true,(81307/500000)⟩, .regular ⟨.polynomial 32,[53],⟨areaIndex (3,4,5),false,(279573/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[11],⟨areaIndex (2,4,5),false,(481317/1000000)⟩⟩, .regular ⟨.polynomial 33,[11],⟨areaIndex (2,3,4),false,(41643/62500)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(41643/62500)⟩, ⟨areaIndex (2,4,5),false,(481317/1000000)⟩, ⟨areaIndex (3,4,5),false,(279573/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(81307/500000)⟩, ⟨areaIndex (1,2,5),true,(220737/1000000)⟩, ⟨areaIndex (2,5,9),false,(177329/200000)⟩,
   ⟨areaIndex (2,4,9),false,(41643/62500)⟩, ⟨areaIndex (0,3,4),false,(683369/1000000)⟩, ⟨areaIndex (5,7,9),true,(336863/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(82669/250000)⟩, ⟨areaIndex (2,5,8),true,(76597/250000)⟩, ⟨areaIndex (2,4,9),true,(245849/500000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[204, 32, 241, 60, 248, 49, 212],⟨areaIndex (3,7,8),true,(30249/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[8, 147, 40, 249, 242, 62, 10],⟨areaIndex (7,8,9),true,(787/6250)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[198, 30, 32, 51, 238, 226, 57],⟨areaIndex (2,8,9),true,(288161/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,4, true⟩,[62, 2, 231, 236, 258, 22, 42],⟨areaIndex (0,4,7),true,(31353/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[63, 3, 232, 237, 258, 22, 62],⟨areaIndex (0,5,7),true,(39541/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,2,5, false⟩,[199, 211, 19, 35, 9, 10],⟨areaIndex (2,5,8),false,(476343/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,4, true⟩,[6, 152, 227, 30, 26, 25],⟨areaIndex (0,4,8),true,(130869/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[7, 153, 228, 31, 7],⟨areaIndex (2,3,8),false,(26427/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[9, 34, 228, 230, 21, 64],⟨areaIndex (2,3,7),true,(11971/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,9, false⟩,[10, 35, 229, 231, 20, 64],⟨areaIndex (2,7,9),true,(117383/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[11, 36, 230, 232, 10, 12],⟨areaIndex (3,4,7),false,(462827/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,8, true⟩,[12, 37, 231, 233, 3, 157, 39],⟨areaIndex (3,7,8),false,(102719/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (3,7,8),false,(102719/500000)⟩, ⟨areaIndex (3,4,7),false,(462827/1000000)⟩, ⟨areaIndex (2,7,9),true,(117383/500000)⟩,
   ⟨areaIndex (2,3,7),true,(11971/50000)⟩, ⟨areaIndex (2,3,8),false,(26427/62500)⟩, ⟨areaIndex (0,4,8),true,(130869/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(476343/1000000)⟩, ⟨areaIndex (0,5,7),true,(39541/250000)⟩, ⟨areaIndex (0,4,7),true,(31353/200000)⟩,
   ⟨areaIndex (2,8,9),true,(288161/1000000)⟩, ⟨areaIndex (7,8,9),true,(787/6250)⟩, ⟨areaIndex (3,7,8),true,(30249/250000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[6, 41, 229, 232, 236, 47, 224],⟨areaIndex (3,7,9),true,(24293/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[18, 21, 3, 233, 269, 267, 34],⟨areaIndex (0,1,7),true,(1469/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,1,3, true⟩,[19, 220, 11, 24, 17, 210, 55],⟨areaIndex (1,3,8),false,(487789/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,1,9, true⟩,[20, 221, 12, 25, 251, 209],⟨areaIndex (1,8,9),false,(524841/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[5, 226, 15, 162, 34, 262, 11],⟨areaIndex (0,5,8),true,(172343/1000000)⟩⟩, .regular ⟨.polynomial 34,[234, 16],⟨areaIndex (2,3,5),true,(360423/500000)⟩⟩,
   .regular ⟨.polynomial 0,[235, 16],⟨areaIndex (2,5,9),true,(72577/100000)⟩⟩, .regular ⟨.polynomial 73,[5, 260, 51],⟨areaIndex (0,1,9),true,(328057/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[47, 54, 11],⟨areaIndex (0,2,3),true,(226189/500000)⟩⟩, .regular ⟨.polynomial 37,[48, 17, 243],⟨areaIndex (0,2,4),true,(355329/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[270, 15, 168],⟨areaIndex (0,3,4),true,(14973/40000)⟩⟩, .regular ⟨.polynomial 74,[6, 54, 229],⟨areaIndex (0,5,9),true,(392891/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(392891/1000000)⟩, ⟨areaIndex (0,3,4),true,(14973/40000)⟩, ⟨areaIndex (0,2,4),true,(355329/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(226189/500000)⟩, ⟨areaIndex (0,1,9),true,(328057/1000000)⟩, ⟨areaIndex (2,5,9),true,(72577/100000)⟩,
   ⟨areaIndex (2,3,5),true,(360423/500000)⟩, ⟨areaIndex (0,5,8),true,(172343/1000000)⟩, ⟨areaIndex (1,8,9),false,(524841/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(487789/1000000)⟩, ⟨areaIndex (0,1,7),true,(1469/12500)⟩, ⟨areaIndex (3,7,9),true,(24293/250000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 40,[257, 252, 23],⟨areaIndex (1,3,8),true,(76749/250000)⟩⟩, .regular ⟨.polynomial 75,[246, 22, 48],⟨areaIndex (2,4,9),true,(247681/500000)⟩⟩,
   .regular ⟨.polynomial 43,[172, 25, 236],⟨areaIndex (3,4,7),true,(91113/250000)⟩⟩, .regular ⟨.polynomial 44,[55, 26, 56],⟨areaIndex (3,5,7),true,(370377/1000000)⟩⟩,
   .regular ⟨.polynomial 76,[238, 51, 26],⟨areaIndex (4,7,9),true,(333121/1000000)⟩⟩, .regular ⟨.polynomial 47,[42, 249, 11, 251, 30],⟨areaIndex (2,3,7),true,(239501/1000000)⟩⟩,
   .regular ⟨.polynomial 77,[252, 11, 4, 250, 31],⟨areaIndex (2,7,9),true,(117973/500000)⟩⟩, .regular ⟨.polynomial 48,[10, 243, 279, 255, 23],⟨areaIndex (0,3,9),true,(119953/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[35, 247, 267, 256, 32],⟨areaIndex (1,3,9),true,(23913/200000)⟩⟩, .regular ⟨.polynomial 51,[11, 179, 10, 254, 33],⟨areaIndex (0,4,8),true,(26497/200000)⟩⟩,
   .regular ⟨.polynomial 5,[46, 69, 15, 250, 193],⟨areaIndex (4,5,9),true,(116497/1000000)⟩⟩, .regular ⟨.polynomial 54,[268, 252, 263, 5, 23],⟨areaIndex (1,2,7),true,(3763/25000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(3763/25000)⟩, ⟨areaIndex (4,5,9),true,(116497/1000000)⟩, ⟨areaIndex (0,4,8),true,(26497/200000)⟩,
   ⟨areaIndex (1,3,9),true,(23913/200000)⟩, ⟨areaIndex (0,3,9),true,(119953/1000000)⟩, ⟨areaIndex (2,7,9),true,(117973/500000)⟩,
   ⟨areaIndex (2,3,7),true,(239501/1000000)⟩, ⟨areaIndex (4,7,9),true,(333121/1000000)⟩, ⟨areaIndex (3,5,7),true,(370377/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(91113/250000)⟩, ⟨areaIndex (2,4,9),true,(247681/500000)⟩, ⟨areaIndex (1,3,8),true,(76749/250000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 55,[269, 246, 264, 9, 24],⟨areaIndex (1,4,7),true,(51771/250000)⟩⟩, .regular ⟨.polynomial 56,[261, 2, 18, 252, 43],⟨areaIndex (3,5,9),true,(117563/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[25, 293, 279, 273, 6, 1, 233],⟨areaIndex (0,3,7),true,(11143/100000)⟩⟩, .regular ⟨.polynomial 58,[21, 267, 67, 3, 49, 272, 31],⟨areaIndex (1,5,7),true,(135927/500000)⟩⟩,
   .regular ⟨.polynomial 59,[2, 4, 21, 273, 264, 0, 199],⟨areaIndex (1,7,9),true,(60901/500000)⟩⟩, .regular ⟨.polynomial 78,[289, 15, 253, 19, 9, 262, 41],⟨areaIndex (0,8,9),true,(135481/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[57, 263, 70, 59, 17, 54, 42],⟨areaIndex (1,5,8),true,(338969/1000000)⟩⟩, .regular ⟨.polynomial 61,[15, 264, 42, 55, 71, 265, 43],⟨areaIndex (5,7,8),true,(65151/500000)⟩⟩,
   .regular ⟨.polynomial 62,[250, 57, 256, 56, 6, 265, 50],⟨areaIndex (3,5,8),true,(67693/500000)⟩⟩, .regular ⟨.polynomial 79,[299, 14, 21, 9, 25, 265, 239],⟨areaIndex (0,2,7),true,(14339/125000)⟩⟩,
   .regular ⟨.polynomial 63,[58, 45, 266, 192, 268, 1, 38],⟨areaIndex (4,5,7),true,(158363/1000000)⟩⟩, .regular ⟨.polynomial 13,[301, 18, 23, 10, 27, 0, 241],⟨areaIndex (0,4,7),true,(16889/100000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(16889/100000)⟩, ⟨areaIndex (4,5,7),true,(158363/1000000)⟩, ⟨areaIndex (0,2,7),true,(14339/125000)⟩,
   ⟨areaIndex (3,5,8),true,(67693/500000)⟩, ⟨areaIndex (5,7,8),true,(65151/500000)⟩, ⟨areaIndex (1,5,8),true,(338969/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(135481/1000000)⟩, ⟨areaIndex (1,7,9),true,(60901/500000)⟩, ⟨areaIndex (1,5,7),true,(135927/500000)⟩,
   ⟨areaIndex (0,3,7),true,(11143/100000)⟩, ⟨areaIndex (3,5,9),true,(117563/1000000)⟩, ⟨areaIndex (1,4,7),true,(51771/250000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 15,[51, 254, 23, 29, 64, 10, 242],⟨areaIndex (2,3,8),true,(283727/1000000)⟩⟩, .regular ⟨.polynomial 80,[62, 255, 265, 46, 61, 261, 208],⟨areaIndex (4,8,9),true,(116947/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[36, 11, 283],⟨areaIndex (0,1,3),true,(6439/20000)⟩⟩, .regular ⟨.polynomial 66,[37, 292, 10],⟨areaIndex (0,1,9),true,(166161/500000)⟩⟩,
   .regular ⟨.polynomial 19,[6, 4, 274],⟨areaIndex (0,2,4),true,(188301/500000)⟩⟩, .regular ⟨.polynomial 20,[301, 19, 199],⟨areaIndex (0,3,4),true,(375941/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[302, 37, 9],⟨areaIndex (0,3,5),true,(400729/1000000)⟩⟩, .regular ⟨.polynomial 22,[19, 18, 277],⟨areaIndex (1,2,4),true,(112651/250000)⟩⟩,
   .regular ⟨.polynomial 68,[20, 284, 273],⟨areaIndex (1,2,8),true,(8413/25000)⟩⟩, .regular ⟨.polynomial 83,[0, 41, 54],⟨areaIndex (1,2,9),true,(312/3125)⟩⟩,
   .regular ⟨.polynomial 81,[33, 15, 13],⟨areaIndex (1,3,5),true,(781351/1000000)⟩⟩, .regular ⟨.polynomial 69,[287, 18, 57],⟨areaIndex (1,8,9),true,(170361/500000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(170361/500000)⟩, ⟨areaIndex (1,3,5),true,(781351/1000000)⟩, ⟨areaIndex (1,2,9),true,(312/3125)⟩,
   ⟨areaIndex (1,2,8),true,(8413/25000)⟩, ⟨areaIndex (1,2,4),true,(112651/250000)⟩, ⟨areaIndex (0,3,5),true,(400729/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(375941/1000000)⟩, ⟨areaIndex (0,2,4),true,(188301/500000)⟩, ⟨areaIndex (0,1,9),true,(166161/500000)⟩,
   ⟨areaIndex (0,1,3),true,(6439/20000)⟩, ⟨areaIndex (4,8,9),true,(116947/1000000)⟩, ⟨areaIndex (2,3,8),true,(283727/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 24,[11, 281, 206],⟨areaIndex (2,3,4),true,(527183/1000000)⟩⟩, .regular ⟨.polynomial 84,[12, 71, 16],⟨areaIndex (2,3,5),true,(725501/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[284, 282, 15],⟨areaIndex (2,4,5),true,(344363/1000000)⟩⟩, .regular ⟨.polynomial 26,[284, 60, 13],⟨areaIndex (2,4,9),true,(124527/250000)⟩⟩,
   .regular ⟨.polynomial 70,[284, 281, 20],⟨areaIndex (2,5,8),true,(158151/500000)⟩⟩, .regular ⟨.polynomial 27,[275, 15, 63],⟨areaIndex (4,7,9),true,(335867/1000000)⟩⟩,
   .regular ⟨.polynomial 71,[22, 272, 64],⟨areaIndex (5,7,9),true,(174611/500000)⟩⟩, .regular ⟨.polynomial 28,[16],⟨areaIndex (0,3,4),false,(13561/20000)⟩⟩,
   .regular ⟨.polynomial 29,[5],⟨areaIndex (2,4,9),false,(655637/1000000)⟩⟩, .regular ⟨.polynomial 30,[34],⟨areaIndex (2,5,9),false,(883503/1000000)⟩⟩,
   .support 82 ⟨areaIndex (1,2,4), areaIndex (2,4,5), areaIndex (1,2,5), (1023/1000)⟩ [14, 71] ⟨areaIndex (1,2,5),true,(59649/250000)⟩, .support 31 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [14, 56] ⟨areaIndex (1,2,3),true,(176059/1000000)⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(176059/1000000)⟩, ⟨areaIndex (1,2,5),true,(59649/250000)⟩, ⟨areaIndex (2,5,9),false,(883503/1000000)⟩,
   ⟨areaIndex (2,4,9),false,(655637/1000000)⟩, ⟨areaIndex (0,3,4),false,(13561/20000)⟩, ⟨areaIndex (5,7,9),true,(174611/500000)⟩,
   ⟨areaIndex (4,7,9),true,(335867/1000000)⟩, ⟨areaIndex (2,5,8),true,(158151/500000)⟩, ⟨areaIndex (2,4,9),true,(124527/250000)⟩,
   ⟨areaIndex (2,4,5),true,(344363/1000000)⟩, ⟨areaIndex (2,3,5),true,(725501/1000000)⟩, ⟨areaIndex (2,3,4),true,(527183/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 32,[10],⟨areaIndex (3,4,5),false,(274499/1000000)⟩⟩, .regular ⟨.polynomial 33,[12],⟨areaIndex (2,4,5),false,(472817/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[11],⟨areaIndex (2,3,4),false,(655637/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[279, 34, 316, 61, 323, 50, 287],⟨areaIndex (3,7,8),true,(121051/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[8, 222, 42, 324, 317, 63, 10],⟨areaIndex (7,8,9),true,(63563/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[273, 32, 34, 52, 19, 301, 58],⟨areaIndex (2,8,9),true,(290121/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[63, 2, 306, 311, 332, 23, 61],⟨areaIndex (0,5,7),true,(166797/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,2,5, false⟩,[273, 285, 19, 36, 8, 9],⟨areaIndex (2,5,8),false,(233389/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,4, true⟩,[5, 226, 301, 31, 27, 26],⟨areaIndex (0,4,8),true,(34937/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[6, 227, 302, 32, 6],⟨areaIndex (2,3,8),false,(412181/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[8, 35, 302, 304, 21, 20],⟨areaIndex (2,3,7),true,(123197/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,9, false⟩,[9, 36, 303, 305, 19, 64],⟨areaIndex (2,7,9),true,(30091/125000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(30091/125000)⟩, ⟨areaIndex (2,3,7),true,(123197/500000)⟩, ⟨areaIndex (2,3,8),false,(412181/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(34937/250000)⟩, ⟨areaIndex (2,5,8),false,(233389/500000)⟩, ⟨areaIndex (0,5,7),true,(166797/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(290121/1000000)⟩, ⟨areaIndex (7,8,9),true,(63563/500000)⟩, ⟨areaIndex (3,7,8),true,(121051/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(655637/1000000)⟩, ⟨areaIndex (2,4,5),false,(472817/1000000)⟩, ⟨areaIndex (3,4,5),false,(274499/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[10, 37, 304, 306, 9, 11],⟨areaIndex (3,4,7),false,(451711/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,8, true⟩,[11, 38, 305, 307, 3, 231, 40],⟨areaIndex (3,7,8),false,(48453/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[6, 42, 303, 306, 310, 48, 298],⟨areaIndex (3,7,9),true,(97893/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[17, 20, 3, 307, 343, 341, 35],⟨areaIndex (0,1,7),true,(118191/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,1,3, true⟩,[18, 294, 10, 23, 16, 284, 55],⟨areaIndex (1,3,8),false,(94023/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,1,9, true⟩,[19, 295, 11, 24, 31, 283],⟨areaIndex (1,8,9),false,(127903/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[5, 300, 14, 236, 35, 336, 11],⟨areaIndex (0,5,8),true,(22617/125000)⟩⟩, .regular ⟨.polynomial 0,[308, 14],⟨areaIndex (2,5,9),true,(11359/15625)⟩⟩,
   .regular ⟨.polynomial 73,[4, 333, 51],⟨areaIndex (0,1,9),true,(332993/1000000)⟩⟩, .regular ⟨.polynomial 36,[47, 54, 10],⟨areaIndex (0,2,3),true,(59067/125000)⟩⟩,
   .regular ⟨.polynomial 38,[342, 13, 240],⟨areaIndex (0,3,4),true,(95801/250000)⟩⟩, .regular ⟨.polynomial 74,[4, 53, 301],⟨areaIndex (0,5,9),true,(409417/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(409417/1000000)⟩, ⟨areaIndex (0,3,4),true,(95801/250000)⟩, ⟨areaIndex (0,2,3),true,(59067/125000)⟩,
   ⟨areaIndex (0,1,9),true,(332993/1000000)⟩, ⟨areaIndex (2,5,9),true,(11359/15625)⟩, ⟨areaIndex (0,5,8),true,(22617/125000)⟩,
   ⟨areaIndex (1,8,9),false,(127903/250000)⟩, ⟨areaIndex (1,3,8),false,(94023/200000)⟩, ⟨areaIndex (0,1,7),true,(118191/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(97893/1000000)⟩, ⟨areaIndex (3,7,8),false,(48453/250000)⟩, ⟨areaIndex (3,4,7),false,(451711/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 40,[329, 324, 20],⟨areaIndex (1,3,8),true,(307051/1000000)⟩⟩, .regular ⟨.polynomial 85,[48, 32, 52],⟨areaIndex (2,3,5),true,(147083/200000)⟩⟩,
   .regular ⟨.polynomial 75,[319, 20, 48],⟨areaIndex (2,4,9),true,(125017/250000)⟩⟩, .regular ⟨.polynomial 43,[245, 23, 309],⟨areaIndex (3,4,7),true,(364507/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[55, 24, 56],⟨areaIndex (3,5,7),true,(386739/1000000)⟩⟩, .regular ⟨.polynomial 76,[311, 51, 24],⟨areaIndex (4,7,9),true,(337073/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[41, 322, 4, 324, 28],⟨areaIndex (2,3,7),true,(31043/125000)⟩⟩, .regular ⟨.polynomial 77,[325, 11, 4, 323, 29],⟨areaIndex (2,7,9),true,(241351/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[10, 316, 352, 328, 22],⟨areaIndex (0,3,9),true,(127601/1000000)⟩⟩, .regular ⟨.polynomial 51,[52, 251, 10, 326, 30],⟨areaIndex (0,4,8),true,(140779/1000000)⟩⟩,
   .regular ⟨.polynomial 86,[43, 321, 7, 322, 31],⟨areaIndex (4,5,9),true,(119779/1000000)⟩⟩, .regular ⟨.polynomial 54,[340, 324, 335, 4, 21],⟨areaIndex (1,2,7),true,(10237/62500)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(10237/62500)⟩, ⟨areaIndex (4,5,9),true,(119779/1000000)⟩, ⟨areaIndex (0,4,8),true,(140779/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(127601/1000000)⟩, ⟨areaIndex (2,7,9),true,(241351/1000000)⟩, ⟨areaIndex (2,3,7),true,(31043/125000)⟩,
   ⟨areaIndex (4,7,9),true,(337073/1000000)⟩, ⟨areaIndex (3,5,7),true,(386739/1000000)⟩, ⟨areaIndex (3,4,7),true,(364507/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(125017/250000)⟩, ⟨areaIndex (2,3,5),true,(147083/200000)⟩, ⟨areaIndex (1,3,8),true,(307051/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 55,[341, 318, 336, 8, 22],⟨areaIndex (1,4,7),true,(219533/1000000)⟩⟩, .regular ⟨.polynomial 56,[333, 2, 17, 324, 40],⟨areaIndex (3,5,9),true,(120109/1000000)⟩⟩,
   .regular ⟨.polynomial 87,[23, 364, 351, 51, 5, 70, 304],⟨areaIndex (0,3,7),true,(29929/250000)⟩⟩, .regular ⟨.polynomial 58,[13, 339, 66, 3, 46, 344, 29],⟨areaIndex (1,5,7),true,(291097/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[2, 4, 20, 345, 336, 0, 271],⟨areaIndex (1,7,9),true,(126079/1000000)⟩⟩, .regular ⟨.polynomial 78,[361, 14, 325, 60, 8, 334, 38],⟨areaIndex (0,8,9),true,(35613/250000)⟩⟩,
   .regular ⟨.polynomial 88,[320, 61, 0, 51, 18, 335, 45],⟨areaIndex (0,5,8),true,(93157/500000)⟩⟩, .regular ⟨.polynomial 60,[56, 336, 70, 59, 18, 52, 40],⟨areaIndex (1,5,8),true,(365153/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[15, 337, 40, 53, 71, 338, 41],⟨areaIndex (5,7,8),true,(137641/1000000)⟩⟩, .regular ⟨.polynomial 62,[323, 56, 329, 54, 7, 338, 48],⟨areaIndex (3,5,8),true,(140663/1000000)⟩⟩,
   .regular ⟨.polynomial 79,[372, 14, 22, 10, 25, 338, 312],⟨areaIndex (0,2,7),true,(123843/1000000)⟩⟩, .regular ⟨.polynomial 63,[56, 43, 339, 265, 341, 1, 37],⟨areaIndex (4,5,7),true,(83409/500000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(83409/500000)⟩, ⟨areaIndex (0,2,7),true,(123843/1000000)⟩, ⟨areaIndex (3,5,8),true,(140663/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(137641/1000000)⟩, ⟨areaIndex (1,5,8),true,(365153/1000000)⟩, ⟨areaIndex (0,5,8),true,(93157/500000)⟩,
   ⟨areaIndex (0,8,9),true,(35613/250000)⟩, ⟨areaIndex (1,7,9),true,(126079/1000000)⟩, ⟨areaIndex (1,5,7),true,(291097/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(29929/250000)⟩, ⟨areaIndex (3,5,9),true,(120109/1000000)⟩, ⟨areaIndex (1,4,7),true,(219533/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 13,[374, 18, 24, 11, 27, 0, 314],⟨areaIndex (0,4,7),true,(181723/1000000)⟩⟩, .regular ⟨.polynomial 15,[49, 327, 24, 29, 64, 11, 315],⟨areaIndex (2,3,8),true,(71961/250000)⟩⟩,
   .regular ⟨.polynomial 80,[61, 328, 338, 44, 59, 334, 281],⟨areaIndex (4,8,9),true,(14889/125000)⟩⟩, .regular ⟨.polynomial 18,[35, 12, 356],⟨areaIndex (0,1,3),true,(330907/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[36, 365, 11],⟨areaIndex (0,1,9),true,(33727/100000)⟩⟩, .regular ⟨.polynomial 19,[6, 4, 347],⟨areaIndex (0,2,4),true,(199283/500000)⟩⟩,
   .regular ⟨.polynomial 20,[374, 20, 272],⟨areaIndex (0,3,4),true,(76847/200000)⟩⟩, .regular ⟨.polynomial 21,[375, 12, 9],⟨areaIndex (0,3,5),true,(419977/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[20, 19, 350],⟨areaIndex (1,2,4),true,(19053/40000)⟩⟩, .regular ⟨.polynomial 68,[21, 357, 346],⟨areaIndex (1,2,8),true,(10931/31250)⟩⟩,
   .regular ⟨.polynomial 83,[0, 40, 52],⟨areaIndex (1,2,9),true,(128301/1000000)⟩⟩, .regular ⟨.polynomial 81,[34, 15, 13],⟨areaIndex (1,3,5),true,(812867/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (1,3,5),true,(812867/1000000)⟩, ⟨areaIndex (1,2,9),true,(128301/1000000)⟩, ⟨areaIndex (1,2,8),true,(10931/31250)⟩,
   ⟨areaIndex (1,2,4),true,(19053/40000)⟩, ⟨areaIndex (0,3,5),true,(419977/1000000)⟩, ⟨areaIndex (0,3,4),true,(76847/200000)⟩,
   ⟨areaIndex (0,2,4),true,(199283/500000)⟩, ⟨areaIndex (0,1,9),true,(33727/100000)⟩, ⟨areaIndex (0,1,3),true,(330907/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(14889/125000)⟩, ⟨areaIndex (2,3,8),true,(71961/250000)⟩, ⟨areaIndex (0,4,7),true,(181723/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 69,[360, 19, 55],⟨areaIndex (1,8,9),true,(69241/200000)⟩⟩, .regular ⟨.polynomial 24,[11, 354, 279],⟨areaIndex (2,3,4),true,(5313/10000)⟩⟩,
   .regular ⟨.polynomial 84,[12, 69, 16],⟨areaIndex (2,3,5),true,(744809/1000000)⟩⟩, .regular ⟨.polynomial 25,[357, 355, 15],⟨areaIndex (2,4,5),true,(176409/500000)⟩⟩,
   .regular ⟨.polynomial 26,[357, 58, 13],⟨areaIndex (2,4,9),true,(502233/1000000)⟩⟩, .regular ⟨.polynomial 70,[357, 354, 20],⟨areaIndex (2,5,8),true,(323641/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[348, 15, 61],⟨areaIndex (4,7,9),true,(169619/500000)⟩⟩, .regular ⟨.polynomial 71,[22, 345, 62],⟨areaIndex (5,7,9),true,(357767/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[16],⟨areaIndex (0,3,4),false,(669093/1000000)⟩⟩, .regular ⟨.polynomial 29,[5],⟨areaIndex (2,4,9),false,(323591/500000)⟩⟩,
   .regular ⟨.polynomial 30,[35],⟨areaIndex (2,5,9),false,(880221/1000000)⟩⟩, .support 82 ⟨areaIndex (1,2,4), areaIndex (2,4,5), areaIndex (1,2,5), (1023/1000)⟩ [14, 69] ⟨areaIndex (1,2,5),true,(256173/1000000)⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(256173/1000000)⟩, ⟨areaIndex (2,5,9),false,(880221/1000000)⟩, ⟨areaIndex (2,4,9),false,(323591/500000)⟩,
   ⟨areaIndex (0,3,4),false,(669093/1000000)⟩, ⟨areaIndex (5,7,9),true,(357767/1000000)⟩, ⟨areaIndex (4,7,9),true,(169619/500000)⟩,
   ⟨areaIndex (2,5,8),true,(323641/1000000)⟩, ⟨areaIndex (2,4,9),true,(502233/1000000)⟩, ⟨areaIndex (2,4,5),true,(176409/500000)⟩,
   ⟨areaIndex (2,3,5),true,(744809/1000000)⟩, ⟨areaIndex (2,3,4),true,(5313/10000)⟩, ⟨areaIndex (1,8,9),true,(69241/200000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.support 31 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [14, 55] ⟨areaIndex (1,2,3),true,(94523/500000)⟩, .regular ⟨.polynomial 32,[10],⟨areaIndex (3,4,5),false,(255191/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[12],⟨areaIndex (2,4,5),false,(4687/10000)⟩⟩, .regular ⟨.polynomial 33,[11],⟨areaIndex (2,3,4),false,(323591/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[352, 35, 389, 60, 396, 51, 360],⟨areaIndex (3,7,8),true,(60529/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[8, 295, 43, 397, 390, 62, 10],⟨areaIndex (7,8,9),true,(25651/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[346, 32, 34, 53, 19, 374, 58],⟨areaIndex (2,8,9),true,(29461/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[62, 2, 379, 384, 405, 23, 36],⟨areaIndex (0,5,7),true,(176143/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 8,2,5, false⟩,[346, 358, 19, 36, 8, 9],⟨areaIndex (2,5,8),false,(229159/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,2, true⟩,[5, 299, 374, 31, 356, 355],⟨areaIndex (0,2,8),false,(660033/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,4, true⟩,[6, 300, 375, 32, 28, 27],⟨areaIndex (0,4,8),true,(4621/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[7, 301, 376, 33, 7],⟨areaIndex (2,3,8),false,(201863/500000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(201863/500000)⟩, ⟨areaIndex (0,4,8),true,(4621/31250)⟩, ⟨areaIndex (0,2,8),false,(660033/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(229159/500000)⟩, ⟨areaIndex (0,5,7),true,(176143/1000000)⟩, ⟨areaIndex (2,8,9),true,(29461/100000)⟩,
   ⟨areaIndex (7,8,9),true,(25651/200000)⟩, ⟨areaIndex (3,7,8),true,(60529/500000)⟩, ⟨areaIndex (2,3,4),false,(323591/500000)⟩,
   ⟨areaIndex (2,4,5),false,(4687/10000)⟩, ⟨areaIndex (3,4,5),false,(255191/1000000)⟩, ⟨areaIndex (1,2,3),true,(94523/500000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[9, 36, 376, 378, 22, 21],⟨areaIndex (2,3,7),true,(253207/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,9, false⟩,[10, 37, 377, 379, 20, 65],⟨areaIndex (2,7,9),true,(243901/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[11, 38, 378, 380, 10, 12],⟨areaIndex (3,4,7),false,(440989/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,8, true⟩,[12, 39, 379, 381, 3, 305, 41],⟨areaIndex (3,7,8),false,(185747/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[7, 43, 377, 380, 384, 50, 372],⟨areaIndex (3,7,9),true,(197/2000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[18, 21, 3, 381, 417, 415, 36],⟨areaIndex (0,1,7),true,(14851/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,1,9, true⟩,[19, 368, 11, 24, 31, 356],⟨areaIndex (1,8,9),false,(19951/40000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[4, 373, 14, 309, 35, 409, 11],⟨areaIndex (0,5,8),true,(95161/500000)⟩⟩,
   .regular ⟨.polynomial 0,[381, 14],⟨areaIndex (2,5,9),true,(145621/200000)⟩⟩, .regular ⟨.polynomial 73,[3, 406, 52],⟨areaIndex (0,1,9),true,(337887/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[47, 55, 9],⟨areaIndex (0,2,3),true,(248383/500000)⟩⟩, .regular ⟨.polynomial 38,[415, 12, 313],⟨areaIndex (0,3,4),true,(12229/31250)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(12229/31250)⟩, ⟨areaIndex (0,2,3),true,(248383/500000)⟩, ⟨areaIndex (0,1,9),true,(337887/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(145621/200000)⟩, ⟨areaIndex (0,5,8),true,(95161/500000)⟩, ⟨areaIndex (1,8,9),false,(19951/40000)⟩,
   ⟨areaIndex (0,1,7),true,(14851/125000)⟩, ⟨areaIndex (3,7,9),true,(197/2000)⟩, ⟨areaIndex (3,7,8),false,(185747/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(440989/1000000)⟩, ⟨areaIndex (2,7,9),true,(243901/1000000)⟩, ⟨areaIndex (2,3,7),true,(253207/1000000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 74,[4, 54, 374],⟨areaIndex (0,5,9),true,(212887/500000)⟩⟩, .regular ⟨.polynomial 40,[402, 397, 20],⟨areaIndex (1,3,8),true,(153529/500000)⟩⟩,
   .regular ⟨.polynomial 85,[48, 32, 52],⟨areaIndex (2,3,5),true,(188037/250000)⟩⟩, .regular ⟨.polynomial 75,[392, 20, 48],⟨areaIndex (2,4,9),true,(253361/500000)⟩⟩,
   .regular ⟨.polynomial 43,[318, 23, 382],⟨areaIndex (3,4,7),true,(182257/500000)⟩⟩, .regular ⟨.polynomial 44,[55, 24, 56],⟨areaIndex (3,5,7),true,(199681/500000)⟩⟩,
   .regular ⟨.polynomial 76,[384, 51, 24],⟨areaIndex (4,7,9),true,(340367/1000000)⟩⟩, .regular ⟨.polynomial 47,[41, 395, 4, 397, 28],⟨areaIndex (2,3,7),true,(254663/1000000)⟩⟩,
   .regular ⟨.polynomial 77,[398, 11, 4, 396, 29],⟨areaIndex (2,7,9),true,(49003/200000)⟩⟩, .regular ⟨.polynomial 48,[10, 389, 425, 401, 21],⟨areaIndex (0,3,9),true,(27171/200000)⟩⟩,
   .regular ⟨.polynomial 49,[33, 393, 413, 402, 30],⟨areaIndex (1,3,9),true,(126893/1000000)⟩⟩, .regular ⟨.polynomial 51,[53, 325, 11, 400, 31],⟨areaIndex (0,4,8),true,(148891/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(148891/1000000)⟩, ⟨areaIndex (1,3,9),true,(126893/1000000)⟩, ⟨areaIndex (0,3,9),true,(27171/200000)⟩,
   ⟨areaIndex (2,7,9),true,(49003/200000)⟩, ⟨areaIndex (2,3,7),true,(254663/1000000)⟩, ⟨areaIndex (4,7,9),true,(340367/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(199681/500000)⟩, ⟨areaIndex (3,4,7),true,(182257/500000)⟩, ⟨areaIndex (2,4,9),true,(253361/500000)⟩,
   ⟨areaIndex (2,3,5),true,(188037/250000)⟩, ⟨areaIndex (1,3,8),true,(153529/500000)⟩, ⟨areaIndex (0,5,9),true,(212887/500000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 86,[44, 395, 8, 396, 32],⟨areaIndex (4,5,9),true,(24703/200000)⟩⟩, .regular ⟨.polynomial 54,[414, 398, 409, 5, 21],⟨areaIndex (1,2,7),true,(43517/250000)⟩⟩,
   .regular ⟨.polynomial 55,[415, 392, 410, 9, 22],⟨areaIndex (1,4,7),true,(57267/250000)⟩⟩, .regular ⟨.polynomial 56,[407, 2, 18, 398, 41],⟨areaIndex (3,5,9),true,(122377/1000000)⟩⟩,
   .regular ⟨.polynomial 87,[23, 438, 425, 52, 6, 72, 378],⟨areaIndex (0,3,7),true,(127781/1000000)⟩⟩, .regular ⟨.polynomial 89,[400, 3, 13, 418, 409, 2, 37],⟨areaIndex (1,7,9),true,(65373/500000)⟩⟩,
   .regular ⟨.polynomial 58,[15, 414, 68, 4, 48, 419, 30],⟨areaIndex (1,5,7),true,(308459/1000000)⟩⟩, .regular ⟨.polynomial 78,[435, 15, 399, 61, 9, 408, 39],⟨areaIndex (0,8,9),true,(37403/250000)⟩⟩,
   .regular ⟨.polynomial 88,[394, 62, 0, 52, 19, 409, 46],⟨areaIndex (0,5,8),true,(10001/50000)⟩⟩, .regular ⟨.polynomial 60,[57, 410, 71, 60, 19, 53, 41],⟨areaIndex (1,5,8),true,(96933/250000)⟩⟩,
   .regular ⟨.polynomial 61,[16, 411, 41, 54, 72, 412, 42],⟨areaIndex (5,7,8),true,(143597/1000000)⟩⟩, .regular ⟨.polynomial 62,[397, 57, 403, 55, 7, 412, 49],⟨areaIndex (3,5,8),true,(144633/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(144633/1000000)⟩, ⟨areaIndex (5,7,8),true,(143597/1000000)⟩, ⟨areaIndex (1,5,8),true,(96933/250000)⟩,
   ⟨areaIndex (0,5,8),true,(10001/50000)⟩, ⟨areaIndex (0,8,9),true,(37403/250000)⟩, ⟨areaIndex (1,5,7),true,(308459/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(65373/500000)⟩, ⟨areaIndex (0,3,7),true,(127781/1000000)⟩, ⟨areaIndex (3,5,9),true,(122377/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(57267/250000)⟩, ⟨areaIndex (1,2,7),true,(43517/250000)⟩, ⟨areaIndex (4,5,9),true,(24703/200000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 79,[446, 15, 23, 10, 26, 412, 386],⟨areaIndex (0,2,7),true,(131913/1000000)⟩⟩, .regular ⟨.polynomial 63,[57, 44, 413, 339, 415, 1, 37],⟨areaIndex (4,5,7),true,(21721/125000)⟩⟩,
   .regular ⟨.polynomial 13,[448, 19, 25, 11, 28, 0, 388],⟨areaIndex (0,4,7),true,(38631/200000)⟩⟩, .regular ⟨.polynomial 15,[50, 401, 25, 30, 65, 11, 389],⟨areaIndex (2,3,8),true,(145951/500000)⟩⟩,
   .regular ⟨.polynomial 90,[450, 46, 27, 424, 30, 5, 390],⟨areaIndex (0,7,8),true,(102843/1000000)⟩⟩, .regular ⟨.polynomial 80,[63, 403, 413, 46, 61, 409, 356],⟨areaIndex (4,8,9),true,(120861/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[36, 13, 431],⟨areaIndex (0,1,3),true,(339589/1000000)⟩⟩, .regular ⟨.polynomial 66,[37, 440, 13],⟨areaIndex (0,1,9),true,(171277/500000)⟩⟩,
   .regular ⟨.polynomial 19,[7, 5, 422],⟨areaIndex (0,2,4),true,(104517/250000)⟩⟩, .regular ⟨.polynomial 20,[449, 21, 347],⟨areaIndex (0,3,4),true,(392347/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[450, 13, 10],⟨areaIndex (0,3,5),true,(437653/1000000)⟩⟩, .regular ⟨.polynomial 67,[14, 15, 409],⟨areaIndex (0,5,9),true,(55329/125000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(55329/125000)⟩, ⟨areaIndex (0,3,5),true,(437653/1000000)⟩, ⟨areaIndex (0,3,4),true,(392347/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(104517/250000)⟩, ⟨areaIndex (0,1,9),true,(171277/500000)⟩, ⟨areaIndex (0,1,3),true,(339589/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(120861/1000000)⟩, ⟨areaIndex (0,7,8),true,(102843/1000000)⟩, ⟨areaIndex (2,3,8),true,(145951/500000)⟩,
   ⟨areaIndex (0,4,7),true,(38631/200000)⟩, ⟨areaIndex (4,5,7),true,(21721/125000)⟩, ⟨areaIndex (0,2,7),true,(131913/1000000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 22,[22, 21, 426],⟨areaIndex (1,2,4),true,(62017/125000)⟩⟩, .regular ⟨.polynomial 91,[75, 15, 52],⟨areaIndex (1,2,5),true,(139603/500000)⟩⟩,
   .regular ⟨.polynomial 68,[24, 434, 423],⟨areaIndex (1,2,8),true,(90017/250000)⟩⟩, .regular ⟨.polynomial 83,[0, 44, 56],⟨areaIndex (1,2,9),true,(155903/1000000)⟩⟩,
   .regular ⟨.polynomial 81,[38, 18, 16],⟨areaIndex (1,3,5),true,(839423/1000000)⟩⟩, .regular ⟨.polynomial 92,[19, 403, 415],⟨areaIndex (1,8,9),false,(246027/500000)⟩⟩,
   .regular ⟨.polynomial 69,[438, 24, 60],⟨areaIndex (1,8,9),true,(352001/1000000)⟩⟩, .regular ⟨.polynomial 24,[15, 432, 357],⟨areaIndex (2,3,4),true,(267679/500000)⟩⟩,
   .regular ⟨.polynomial 84,[16, 74, 20],⟨areaIndex (2,3,5),true,(47511/62500)⟩⟩, .regular ⟨.polynomial 25,[435, 433, 19],⟨areaIndex (2,4,5),true,(44971/125000)⟩⟩,
   .regular ⟨.polynomial 70,[434, 431, 23],⟨areaIndex (2,5,8),true,(329597/1000000)⟩⟩, .regular ⟨.polynomial 27,[425, 17, 65],⟨areaIndex (4,7,9),true,(85529/250000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(85529/250000)⟩, ⟨areaIndex (2,5,8),true,(329597/1000000)⟩, ⟨areaIndex (2,4,5),true,(44971/125000)⟩,
   ⟨areaIndex (2,3,5),true,(47511/62500)⟩, ⟨areaIndex (2,3,4),true,(267679/500000)⟩, ⟨areaIndex (1,8,9),true,(352001/1000000)⟩,
   ⟨areaIndex (1,8,9),false,(246027/500000)⟩, ⟨areaIndex (1,3,5),true,(839423/1000000)⟩, ⟨areaIndex (1,2,9),true,(155903/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(90017/250000)⟩, ⟨areaIndex (1,2,5),true,(139603/500000)⟩, ⟨areaIndex (1,2,4),true,(62017/125000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 71,[25, 422, 66],⟨areaIndex (5,7,9),true,(91213/250000)⟩⟩, .regular ⟨.polynomial 28,[15],⟨areaIndex (0,1,3),false,(607653/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[19],⟨areaIndex (0,3,4),false,(660411/1000000)⟩⟩, .regular ⟨.polynomial 29,[5],⟨areaIndex (2,4,9),false,(80029/125000)⟩⟩,
   .regular ⟨.polynomial 30,[39],⟨areaIndex (2,5,9),false,(175297/200000)⟩⟩, .regular ⟨.polynomial 30,[56],⟨areaIndex (4,5,9),false,(54379/200000)⟩⟩,
   .regular ⟨.polynomial 32,[9],⟨areaIndex (3,4,5),false,(14989/62500)⟩⟩, .regular ⟨.polynomial 33,[11],⟨areaIndex (2,4,5),false,(232321/500000)⟩⟩,
   .regular ⟨.polynomial 33,[10],⟨areaIndex (2,3,4),false,(80029/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[429, 39, 466, 63, 473, 55, 437],⟨areaIndex (3,7,8),true,(121059/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[72, 443, 29, 33, 48, 450, 438],⟨areaIndex (3,7,9),true,(49519/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[8, 373, 47, 475, 468, 0, 11],⟨areaIndex (7,8,9),true,(64721/500000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(64721/500000)⟩, ⟨areaIndex (3,7,9),true,(49519/500000)⟩, ⟨areaIndex (3,7,8),true,(121059/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(80029/125000)⟩, ⟨areaIndex (2,4,5),false,(232321/500000)⟩, ⟨areaIndex (3,4,5),false,(14989/62500)⟩,
   ⟨areaIndex (4,5,9),false,(54379/200000)⟩, ⟨areaIndex (2,5,9),false,(175297/200000)⟩, ⟨areaIndex (2,4,9),false,(80029/125000)⟩,
   ⟨areaIndex (0,3,4),false,(660411/1000000)⟩, ⟨areaIndex (0,1,3),false,(607653/1000000)⟩, ⟨areaIndex (5,7,9),true,(91213/250000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[424, 36, 38, 58, 20, 452, 63],⟨areaIndex (2,8,9),true,(149569/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,0,1, false⟩,[423, 12, 43, 42, 483, 29],⟨areaIndex (0,1,7),true,(121119/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 8,2,5, false⟩,[424, 436, 19, 40, 24, 9],⟨areaIndex (2,5,8),false,(112211/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,0,5, true⟩,[21, 3, 45, 459, 485, 42, 27],⟨areaIndex (0,5,7),true,(93759/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,2, true⟩,[7, 378, 453, 36, 435, 434],⟨areaIndex (0,2,8),false,(657453/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[8, 379, 454, 37, 8],⟨areaIndex (2,3,8),false,(49597/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,4,5, false⟩,[9, 380, 455, 38, 20, 450],⟨areaIndex (4,5,8),true,(19611/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[11, 41, 455, 457, 23, 22],⟨areaIndex (2,3,7),true,(129653/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[12, 42, 456, 458, 11, 13],⟨areaIndex (3,4,7),false,(53993/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[13, 43, 457, 459, 396, 453],⟨areaIndex (3,5,7),false,(525307/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,8, true⟩,[14, 44, 458, 460, 4, 384, 46],⟨areaIndex (3,7,8),false,(178881/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,9, false⟩,[15, 45, 459, 461, 19, 17],⟨areaIndex (4,7,9),false,(438363/1000000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (4,7,9),false,(438363/1000000)⟩, ⟨areaIndex (3,7,8),false,(178881/1000000)⟩, ⟨areaIndex (3,5,7),false,(525307/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(53993/125000)⟩, ⟨areaIndex (2,3,7),true,(129653/500000)⟩, ⟨areaIndex (4,5,8),true,(19611/200000)⟩,
   ⟨areaIndex (2,3,8),false,(49597/125000)⟩, ⟨areaIndex (0,2,8),false,(657453/1000000)⟩, ⟨areaIndex (0,5,7),true,(93759/500000)⟩,
   ⟨areaIndex (2,5,8),false,(112211/250000)⟩, ⟨areaIndex (0,1,7),true,(121119/1000000)⟩, ⟨areaIndex (2,8,9),true,(149569/500000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[9, 49, 457, 460, 464, 56, 452],⟨areaIndex (3,7,9),true,(49543/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,1,9, true⟩,[20, 447, 12, 26, 33, 435],⟨areaIndex (1,8,9),false,(97443/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[5, 452, 16, 388, 39, 488, 10],⟨areaIndex (0,5,8),true,(3127/15625)⟩⟩, .regular ⟨.polynomial 0,[460, 15],⟨areaIndex (2,5,9),true,(182323/250000)⟩⟩,
   .regular ⟨.polynomial 73,[14, 485, 58],⟨areaIndex (0,1,9),true,(68973/200000)⟩⟩, .regular ⟨.polynomial 36,[52, 60, 9],⟨areaIndex (0,2,3),true,(519/1000)⟩⟩,
   .regular ⟨.polynomial 39,[494, 3, 54],⟨areaIndex (0,3,5),true,(437761/1000000)⟩⟩, .regular ⟨.polynomial 74,[4, 59, 453],⟨areaIndex (0,5,9),true,(22137/50000)⟩⟩,
   .regular ⟨.polynomial 40,[481, 476, 22],⟨areaIndex (1,3,8),true,(307059/1000000)⟩⟩, .regular ⟨.polynomial 85,[53, 34, 57],⟨areaIndex (2,3,5),true,(191533/250000)⟩⟩,
   .regular ⟨.polynomial 75,[471, 21, 52],⟨areaIndex (2,4,9),true,(512999/1000000)⟩⟩, .regular ⟨.polynomial 43,[397, 25, 461],⟨areaIndex (3,4,7),true,(72903/200000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(72903/200000)⟩, ⟨areaIndex (2,4,9),true,(512999/1000000)⟩, ⟨areaIndex (2,3,5),true,(191533/250000)⟩,
   ⟨areaIndex (1,3,8),true,(307059/1000000)⟩, ⟨areaIndex (0,5,9),true,(22137/50000)⟩, ⟨areaIndex (0,3,5),true,(437761/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(519/1000)⟩, ⟨areaIndex (0,1,9),true,(68973/200000)⟩, ⟨areaIndex (2,5,9),true,(182323/250000)⟩,
   ⟨areaIndex (0,5,8),true,(3127/15625)⟩, ⟨areaIndex (1,8,9),false,(97443/200000)⟩, ⟨areaIndex (3,7,9),true,(49543/500000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 44,[60, 26, 61],⟨areaIndex (3,5,7),true,(409289/1000000)⟩⟩, .regular ⟨.polynomial 93,[35, 447, 507, 74, 44],⟨areaIndex (0,1,9),false,(138027/200000)⟩⟩,
   .regular ⟨.polynomial 94,[508, 68, 9, 67, 448],⟨areaIndex (0,1,7),true,(30463/250000)⟩⟩, .regular ⟨.polynomial 46,[50, 479, 47, 43, 35],⟨areaIndex (1,2,3),true,(202433/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[44, 476, 6, 478, 32],⟨areaIndex (2,3,7),true,(130249/500000)⟩⟩, .regular ⟨.polynomial 77,[479, 13, 6, 477, 33],⟨areaIndex (2,7,9),true,(248649/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[12, 470, 506, 482, 24],⟨areaIndex (0,3,9),true,(71723/500000)⟩⟩, .regular ⟨.polynomial 49,[3, 474, 494, 483, 34],⟨areaIndex (1,3,9),true,(26043/200000)⟩⟩,
   .regular ⟨.polynomial 50,[10, 475, 484, 476, 35],⟨areaIndex (3,5,9),true,(124797/1000000)⟩⟩, .regular ⟨.polynomial 54,[494, 478, 489, 4, 22],⟨areaIndex (1,2,7),true,(183783/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[495, 472, 490, 10, 23],⟨areaIndex (1,4,7),true,(237861/1000000)⟩⟩, .regular ⟨.polynomial 95,[14, 473, 491, 409, 24],⟨areaIndex (1,4,8),true,(237861/1000000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(237861/1000000)⟩, ⟨areaIndex (1,4,7),true,(237861/1000000)⟩, ⟨areaIndex (1,2,7),true,(183783/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(124797/1000000)⟩, ⟨areaIndex (1,3,9),true,(26043/200000)⟩, ⟨areaIndex (0,3,9),true,(71723/500000)⟩,
   ⟨areaIndex (2,7,9),true,(248649/1000000)⟩, ⟨areaIndex (2,3,7),true,(130249/500000)⟩, ⟨areaIndex (1,2,3),true,(202433/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(30463/250000)⟩, ⟨areaIndex (0,1,9),false,(138027/200000)⟩, ⟨areaIndex (3,5,7),true,(409289/1000000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 87,[23, 518, 505, 55, 5, 77, 458],⟨areaIndex (0,3,7),true,(16901/125000)⟩⟩, .regular ⟨.polynomial 89,[480, 3, 14, 498, 489, 2, 40],⟨areaIndex (1,7,9),true,(67883/500000)⟩⟩,
   .regular ⟨.polynomial 58,[16, 494, 74, 4, 51, 499, 32],⟨areaIndex (1,5,7),true,(323819/1000000)⟩⟩, .regular ⟨.polynomial 78,[515, 16, 479, 66, 8, 488, 42],⟨areaIndex (0,8,9),true,(156083/1000000)⟩⟩,
   .regular ⟨.polynomial 88,[474, 67, 0, 54, 20, 489, 48],⟨areaIndex (0,5,8),true,(212749/1000000)⟩⟩, .regular ⟨.polynomial 60,[60, 490, 77, 64, 20, 55, 44],⟨areaIndex (1,5,8),true,(406561/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[17, 491, 44, 56, 78, 492, 45],⟨areaIndex (5,7,8),true,(148489/1000000)⟩⟩, .regular ⟨.polynomial 62,[477, 59, 483, 57, 10, 492, 51],⟨areaIndex (3,5,8),true,(148153/1000000)⟩⟩,
   .regular ⟨.polynomial 79,[526, 14, 24, 10, 27, 492, 466],⟨areaIndex (0,2,7),true,(28077/200000)⟩⟩, .regular ⟨.polynomial 63,[59, 47, 493, 419, 495, 1, 39],⟨areaIndex (4,5,7),true,(89879/500000)⟩⟩,
   .regular ⟨.polynomial 65,[498, 11, 14, 496, 66, 22, 34],⟨areaIndex (1,2,3),true,(207727/1000000)⟩⟩, .regular ⟨.polynomial 96,[28, 485, 43, 421, 10, 40, 37],⟨areaIndex (0,4,8),true,(156447/1000000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(156447/1000000)⟩, ⟨areaIndex (1,2,3),true,(207727/1000000)⟩, ⟨areaIndex (4,5,7),true,(89879/500000)⟩,
   ⟨areaIndex (0,2,7),true,(28077/200000)⟩, ⟨areaIndex (3,5,8),true,(148153/1000000)⟩, ⟨areaIndex (5,7,8),true,(148489/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(406561/1000000)⟩, ⟨areaIndex (0,5,8),true,(212749/1000000)⟩, ⟨areaIndex (0,8,9),true,(156083/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(323819/1000000)⟩, ⟨areaIndex (1,7,9),true,(67883/500000)⟩, ⟨areaIndex (0,3,7),true,(16901/125000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 15,[1, 482, 27, 32, 69, 15, 470],⟨areaIndex (2,3,8),true,(74063/250000)⟩⟩, .regular ⟨.polynomial 90,[531, 49, 29, 505, 32, 6, 471],⟨areaIndex (0,7,8),true,(53671/500000)⟩⟩,
   .regular ⟨.polynomial 80,[66, 484, 494, 49, 64, 490, 437],⟨areaIndex (4,8,9),true,(61227/500000)⟩⟩, .regular ⟨.polynomial 18,[24, 14, 512],⟨areaIndex (0,1,3),true,(17503/50000)⟩⟩,
   .regular ⟨.polynomial 66,[25, 521, 14],⟨areaIndex (0,1,9),true,(175309/500000)⟩⟩, .regular ⟨.polynomial 20,[529, 5, 427],⟨areaIndex (0,3,4),true,(399903/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[13, 14, 488],⟨areaIndex (0,5,9),true,(57729/125000)⟩⟩, .regular ⟨.polynomial 22,[21, 20, 505],⟨areaIndex (1,2,4),true,(128661/250000)⟩⟩,
   .regular ⟨.polynomial 68,[22, 512, 501],⟨areaIndex (1,2,8),true,(369783/1000000)⟩⟩, .regular ⟨.polynomial 83,[0, 43, 56],⟨areaIndex (1,2,9),true,(90853/500000)⟩⟩,
   .regular ⟨.polynomial 97,[519, 23, 34],⟨areaIndex (1,3,4),true,(43461/62500)⟩⟩, .regular ⟨.polynomial 81,[38, 17, 15],⟨areaIndex (1,3,5),true,(861773/1000000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (1,3,5),true,(861773/1000000)⟩, ⟨areaIndex (1,3,4),true,(43461/62500)⟩, ⟨areaIndex (1,2,9),true,(90853/500000)⟩,
   ⟨areaIndex (1,2,8),true,(369783/1000000)⟩, ⟨areaIndex (1,2,4),true,(128661/250000)⟩, ⟨areaIndex (0,5,9),true,(57729/125000)⟩,
   ⟨areaIndex (0,3,4),true,(399903/1000000)⟩, ⟨areaIndex (0,1,9),true,(175309/500000)⟩, ⟨areaIndex (0,1,3),true,(17503/50000)⟩,
   ⟨areaIndex (4,8,9),true,(61227/500000)⟩, ⟨areaIndex (0,7,8),true,(53671/500000)⟩, ⟨areaIndex (2,3,8),true,(74063/250000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 92,[18, 482, 494],⟨areaIndex (1,8,9),false,(18929/40000)⟩⟩, .regular ⟨.polynomial 69,[517, 23, 61],⟨areaIndex (1,8,9),true,(5597/15625)⟩⟩,
   .regular ⟨.polynomial 24,[13, 511, 436],⟨areaIndex (2,3,4),true,(134927/250000)⟩⟩, .regular ⟨.polynomial 84,[14, 76, 19],⟨areaIndex (2,3,5),true,(387001/500000)⟩⟩,
   .regular ⟨.polynomial 25,[514, 512, 18],⟨areaIndex (2,4,5),true,(182879/500000)⟩⟩, .regular ⟨.polynomial 70,[513, 510, 22],⟨areaIndex (2,5,8),true,(334489/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[504, 15, 66],⟨areaIndex (4,7,9),true,(5389/15625)⟩⟩, .regular ⟨.polynomial 71,[24, 501, 67],⟨areaIndex (5,7,9),true,(370931/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[14],⟨areaIndex (0,1,3),false,(600097/1000000)⟩⟩, .regular ⟨.polynomial 28,[17],⟨areaIndex (0,3,4),false,(32497/50000)⟩⟩,
   .regular ⟨.polynomial 29,[5],⟨areaIndex (2,4,9),false,(317121/500000)⟩⟩, .regular ⟨.polynomial 30,[55],⟨areaIndex (4,5,9),false,(67677/250000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(67677/250000)⟩, ⟨areaIndex (2,4,9),false,(317121/500000)⟩, ⟨areaIndex (0,3,4),false,(32497/50000)⟩,
   ⟨areaIndex (0,1,3),false,(600097/1000000)⟩, ⟨areaIndex (5,7,9),true,(370931/1000000)⟩, ⟨areaIndex (4,7,9),true,(5389/15625)⟩,
   ⟨areaIndex (2,5,8),true,(334489/1000000)⟩, ⟨areaIndex (2,4,5),true,(182879/500000)⟩, ⟨areaIndex (2,3,5),true,(387001/500000)⟩,
   ⟨areaIndex (2,3,4),true,(134927/250000)⟩, ⟨areaIndex (1,8,9),true,(5597/15625)⟩, ⟨areaIndex (1,8,9),false,(18929/40000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 33,[9],⟨areaIndex (2,4,5),false,(115073/250000)⟩⟩, .regular ⟨.polynomial 33,[8],⟨areaIndex (2,3,4),false,(317121/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[48, 36, 543, 47, 550, 53, 514],⟨areaIndex (3,7,8),true,(24369/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[70, 520, 25, 30, 44, 527, 515],⟨areaIndex (3,7,9),true,(20027/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[6, 450, 28, 552, 545, 0, 9],⟨areaIndex (7,8,9),true,(130761/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[501, 33, 35, 56, 19, 529, 61],⟨areaIndex (2,8,9),true,(303591/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,0,1, false⟩,[500, 10, 40, 39, 560, 25],⟨areaIndex (0,1,7),true,(32423/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,3,4, false⟩,[501, 513, 17, 37, 20, 523, 522],⟨areaIndex (3,4,8),true,(37647/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,2, true⟩,[6, 0, 529, 31, 511, 510],⟨areaIndex (0,2,8),false,(654957/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[7, 1, 530, 32, 7],⟨areaIndex (2,3,8),false,(195327/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,4,5, false⟩,[8, 2, 531, 33, 17, 526],⟨areaIndex (4,5,8),true,(50239/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[10, 37, 531, 533, 20, 19],⟨areaIndex (2,3,7),true,(265429/1000000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(265429/1000000)⟩, ⟨areaIndex (4,5,8),true,(50239/500000)⟩, ⟨areaIndex (2,3,8),false,(195327/500000)⟩,
   ⟨areaIndex (0,2,8),false,(654957/1000000)⟩, ⟨areaIndex (3,4,8),true,(37647/250000)⟩, ⟨areaIndex (0,1,7),true,(32423/250000)⟩,
   ⟨areaIndex (2,8,9),true,(303591/1000000)⟩, ⟨areaIndex (7,8,9),true,(130761/1000000)⟩, ⟨areaIndex (3,7,9),true,(20027/200000)⟩,
   ⟨areaIndex (3,7,8),true,(24369/200000)⟩, ⟨areaIndex (2,3,4),false,(317121/500000)⟩, ⟨areaIndex (2,4,5),false,(115073/250000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,3,8, true⟩,[11, 38, 532, 534, 2, 4, 40],⟨areaIndex (3,7,8),false,(34487/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,9, false⟩,[12, 39, 533, 535, 14, 13],⟨areaIndex (4,7,9),false,(216323/500000)⟩⟩,
   .regular ⟨.polynomial 73,[7, 555, 48],⟨areaIndex (0,1,9),true,(179229/500000)⟩⟩, .regular ⟨.polynomial 36,[42, 50, 3],⟨areaIndex (0,2,3),true,(270511/500000)⟩⟩,
   .regular ⟨.polynomial 98,[67, 52, 8],⟨areaIndex (1,3,4),true,(173877/250000)⟩⟩, .regular ⟨.polynomial 40,[550, 545, 14],⟨areaIndex (1,3,8),true,(61569/200000)⟩⟩,
   .regular ⟨.polynomial 41,[41, 539, 10],⟨areaIndex (2,3,4),true,(1687/3125)⟩⟩, .regular ⟨.polynomial 85,[42, 25, 47],⟨areaIndex (2,3,5),true,(389447/500000)⟩⟩,
   .regular ⟨.polynomial 75,[541, 14, 41],⟨areaIndex (2,4,9),true,(103809/200000)⟩⟩, .regular ⟨.polynomial 1,[27, 15, 527],⟨areaIndex (2,5,9),true,(18277/25000)⟩⟩,
   .regular ⟨.polynomial 43,[14, 19, 532],⟨areaIndex (3,4,7),true,(365433/1000000)⟩⟩, .regular ⟨.polynomial 44,[51, 20, 52],⟨areaIndex (3,5,7),true,(418487/1000000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(418487/1000000)⟩, ⟨areaIndex (3,4,7),true,(365433/1000000)⟩, ⟨areaIndex (2,5,9),true,(18277/25000)⟩,
   ⟨areaIndex (2,4,9),true,(103809/200000)⟩, ⟨areaIndex (2,3,5),true,(389447/500000)⟩, ⟨areaIndex (2,3,4),true,(1687/3125)⟩,
   ⟨areaIndex (1,3,8),true,(61569/200000)⟩, ⟨areaIndex (1,3,4),true,(173877/250000)⟩, ⟨areaIndex (0,2,3),true,(270511/500000)⟩,
   ⟨areaIndex (0,1,9),true,(179229/500000)⟩, ⟨areaIndex (4,7,9),false,(216323/500000)⟩, ⟨areaIndex (3,7,8),false,(34487/200000)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.polynomial 93,[27, 518, 578, 64, 36],⟨areaIndex (0,1,9),false,(663349/1000000)⟩⟩, .regular ⟨.polynomial 94,[579, 59, 10, 58, 519],⟨areaIndex (0,1,7),true,(66151/500000)⟩⟩,
   .regular ⟨.polynomial 46,[42, 550, 40, 7, 27],⟨areaIndex (1,2,3),true,(230123/1000000)⟩⟩, .regular ⟨.polynomial 47,[8, 547, 7, 549, 26],⟨areaIndex (2,3,7),true,(66611/250000)⟩⟩,
   .regular ⟨.polynomial 77,[550, 6, 7, 548, 27],⟨areaIndex (2,7,9),true,(126291/500000)⟩⟩, .regular ⟨.polynomial 48,[13, 541, 577, 553, 19],⟨areaIndex (0,3,9),true,(18867/125000)⟩⟩,
   .regular ⟨.polynomial 49,[3, 545, 13, 554, 28],⟨areaIndex (1,3,9),true,(67863/500000)⟩⟩, .regular ⟨.polynomial 50,[11, 546, 555, 547, 29],⟨areaIndex (3,5,9),true,(127847/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[565, 549, 560, 4, 19],⟨areaIndex (1,2,7),true,(9693/50000)⟩⟩, .regular ⟨.polynomial 55,[566, 543, 561, 10, 20],⟨areaIndex (1,4,7),true,(15453/62500)⟩⟩,
   .regular ⟨.polynomial 95,[16, 544, 562, 26, 21],⟨areaIndex (1,4,8),true,(15453/62500)⟩⟩, .regular ⟨.polynomial 87,[31, 589, 576, 47, 5, 68, 529],⟨areaIndex (0,3,7),true,(142203/1000000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(142203/1000000)⟩, ⟨areaIndex (1,4,8),true,(15453/62500)⟩, ⟨areaIndex (1,4,7),true,(15453/62500)⟩,
   ⟨areaIndex (1,2,7),true,(9693/50000)⟩, ⟨areaIndex (3,5,9),true,(127847/1000000)⟩, ⟨areaIndex (1,3,9),true,(67863/500000)⟩,
   ⟨areaIndex (0,3,9),true,(18867/125000)⟩, ⟨areaIndex (2,7,9),true,(126291/500000)⟩, ⟨areaIndex (2,3,7),true,(66611/250000)⟩,
   ⟨areaIndex (1,2,3),true,(230123/1000000)⟩, ⟨areaIndex (0,1,7),true,(66151/500000)⟩, ⟨areaIndex (0,1,9),false,(663349/1000000)⟩] ++ state42

theorem steps43_checked : replay facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.polynomial 89,[551, 3, 15, 569, 560, 2, 34],⟨areaIndex (1,7,9),true,(35197/250000)⟩⟩, .regular ⟨.polynomial 60,[49, 558, 65, 53, 19, 44, 35],⟨areaIndex (1,5,8),true,(106027/250000)⟩⟩,
   .regular ⟨.polynomial 61,[14, 559, 35, 45, 66, 560, 36],⟨areaIndex (5,7,8),true,(153353/1000000)⟩⟩, .regular ⟨.polynomial 62,[545, 20, 551, 46, 7, 560, 40],⟨areaIndex (3,5,8),true,(30307/200000)⟩⟩,
   .regular ⟨.polynomial 79,[594, 11, 57, 7, 25, 560, 534],⟨areaIndex (0,2,7),true,(150451/1000000)⟩⟩, .regular ⟨.polynomial 63,[48, 38, 561, 33, 563, 1, 31],⟨areaIndex (4,5,7),true,(46501/250000)⟩⟩,
   .regular ⟨.polynomial 65,[566, 8, 11, 564, 56, 19, 28],⟨areaIndex (1,2,3),true,(1179/5000)⟩⟩, .regular ⟨.polynomial 99,[597, 64, 60, 8, 28, 32, 537],⟨areaIndex (0,4,8),true,(166113/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[1, 550, 26, 22, 59, 12, 538],⟨areaIndex (2,3,8),true,(9453/31250)⟩⟩, .regular ⟨.polynomial 90,[599, 40, 62, 573, 30, 6, 539],⟨areaIndex (0,7,8),true,(113161/1000000)⟩⟩,
   .regular ⟨.polynomial 80,[27, 552, 562, 40, 53, 558, 505],⟨areaIndex (4,8,9),true,(24797/200000)⟩⟩, .regular ⟨.polynomial 18,[21, 11, 580],⟨areaIndex (0,1,3),true,(73501/200000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(73501/200000)⟩, ⟨areaIndex (4,8,9),true,(24797/200000)⟩, ⟨areaIndex (0,7,8),true,(113161/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(9453/31250)⟩, ⟨areaIndex (0,4,8),true,(166113/1000000)⟩, ⟨areaIndex (1,2,3),true,(1179/5000)⟩,
   ⟨areaIndex (4,5,7),true,(46501/250000)⟩, ⟨areaIndex (0,2,7),true,(150451/1000000)⟩, ⟨areaIndex (3,5,8),true,(30307/200000)⟩,
   ⟨areaIndex (5,7,8),true,(153353/1000000)⟩, ⟨areaIndex (1,5,8),true,(106027/250000)⟩, ⟨areaIndex (1,7,9),true,(35197/250000)⟩] ++ state43

theorem steps44_checked : replay facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.polynomial 20,[596, 4, 40],⟨areaIndex (0,3,4),true,(409701/1000000)⟩⟩, .regular ⟨.polynomial 22,[16, 15, 571],⟨areaIndex (1,2,4),true,(133527/250000)⟩⟩,
   .regular ⟨.polynomial 68,[17, 578, 567],⟨areaIndex (1,2,8),true,(18993/50000)⟩⟩, .regular ⟨.polynomial 83,[0, 62, 45],⟨areaIndex (1,2,9),true,(105113/500000)⟩⟩,
   .regular ⟨.polynomial 97,[585, 18, 29],⟨areaIndex (1,3,4),true,(705681/1000000)⟩⟩, .regular ⟨.polynomial 81,[35, 15, 13],⟨areaIndex (1,3,5),true,(27609/31250)⟩⟩,
   .regular ⟨.polynomial 69,[582, 17, 49],⟨areaIndex (1,8,9),true,(364549/1000000)⟩⟩, .regular ⟨.polynomial 24,[10, 576, 47],⟨areaIndex (2,3,4),true,(136521/250000)⟩⟩,
   .regular ⟨.polynomial 25,[578, 576, 14],⟨areaIndex (2,4,5),true,(93001/250000)⟩⟩, .regular ⟨.polynomial 70,[577, 574, 18],⟨areaIndex (2,5,8),true,(339353/1000000)⟩⟩,
   .regular ⟨.polynomial 100,[0, 52, 564],⟨areaIndex (2,5,9),true,(91993/125000)⟩⟩, .regular ⟨.polynomial 27,[569, 12, 54],⟨areaIndex (4,7,9),true,(173873/500000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(173873/500000)⟩, ⟨areaIndex (2,5,9),true,(91993/125000)⟩, ⟨areaIndex (2,5,8),true,(339353/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(93001/250000)⟩, ⟨areaIndex (2,3,4),true,(136521/250000)⟩, ⟨areaIndex (1,8,9),true,(364549/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(27609/31250)⟩, ⟨areaIndex (1,3,4),true,(705681/1000000)⟩, ⟨areaIndex (1,2,9),true,(105113/500000)⟩,
   ⟨areaIndex (1,2,8),true,(18993/50000)⟩, ⟨areaIndex (1,2,4),true,(133527/250000)⟩, ⟨areaIndex (0,3,4),true,(409701/1000000)⟩] ++ state44

theorem steps45_checked : replay facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step :=
  [.regular ⟨.polynomial 28,[11],⟨areaIndex (0,1,3),false,(590299/1000000)⟩⟩, .regular ⟨.polynomial 28,[13],⟨areaIndex (0,3,4),false,(126499/200000)⟩⟩,
   .regular ⟨.polynomial 29,[5],⟨areaIndex (2,4,9),false,(156999/250000)⟩⟩, .regular ⟨.polynomial 33,[7],⟨areaIndex (2,4,5),false,(113479/250000)⟩⟩,
   .regular ⟨.polynomial 33,[7],⟨areaIndex (2,3,4),false,(156999/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[40, 28, 606, 39, 613, 47, 577],⟨areaIndex (3,7,8),true,(1539/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[57, 583, 20, 25, 36, 590, 578],⟨areaIndex (3,7,9),true,(50613/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[5, 59, 23, 615, 608, 0, 7],⟨areaIndex (7,8,9),true,(132617/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[564, 28, 30, 50, 16, 592, 9],⟨areaIndex (2,8,9),true,(19427/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,1,5, false⟩,[563, 575, 14, 31, 563],⟨areaIndex (1,5,8),false,(515237/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 8,3,4, false⟩,[564, 576, 15, 32, 17, 586, 585],⟨areaIndex (3,4,8),true,(151573/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[6, 0, 592, 26, 6],⟨areaIndex (2,3,8),false,(383423/1000000)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(383423/1000000)⟩, ⟨areaIndex (3,4,8),true,(151573/1000000)⟩, ⟨areaIndex (1,5,8),false,(515237/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(19427/62500)⟩, ⟨areaIndex (7,8,9),true,(132617/1000000)⟩, ⟨areaIndex (3,7,9),true,(50613/500000)⟩,
   ⟨areaIndex (3,7,8),true,(1539/12500)⟩, ⟨areaIndex (2,3,4),false,(156999/250000)⟩, ⟨areaIndex (2,4,5),false,(113479/250000)⟩,
   ⟨areaIndex (2,4,9),false,(156999/250000)⟩, ⟨areaIndex (0,3,4),false,(126499/200000)⟩, ⟨areaIndex (0,1,3),false,(590299/1000000)⟩] ++ state45

theorem steps46_checked : replay facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,3,8, true⟩,[8, 30, 592, 594, 0, 1, 32],⟨areaIndex (3,7,8),false,(164207/1000000)⟩⟩, .regular ⟨.polynomial 40,[606, 601, 7],⟨areaIndex (1,3,8),true,(966/3125)⟩⟩,
   .regular ⟨.polynomial 41,[29, 595, 3],⟨areaIndex (2,3,4),true,(547069/1000000)⟩⟩, .regular ⟨.polynomial 85,[30, 17, 35],⟨areaIndex (2,3,5),true,(99173/125000)⟩⟩,
   .regular ⟨.polynomial 43,[5, 10, 586],⟨areaIndex (3,4,7),true,(367693/1000000)⟩⟩, .regular ⟨.polynomial 44,[37, 11, 38],⟨areaIndex (3,5,7),true,(53501/125000)⟩⟩,
   .regular ⟨.polynomial 93,[17, 572, 632, 47, 24],⟨areaIndex (0,1,9),false,(158919/250000)⟩⟩, .regular ⟨.polynomial 47,[4, 599, 3, 601, 15],⟨areaIndex (2,3,7),true,(274637/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[4, 595, 604, 596, 15],⟨areaIndex (3,5,9),true,(2051/15625)⟩⟩, .regular ⟨.polynomial 101,[45, 609, 35, 614, 8],⟨areaIndex (0,1,7),true,(144627/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[615, 599, 610, 2, 9],⟨areaIndex (1,2,7),true,(104107/500000)⟩⟩, .regular ⟨.polynomial 55,[616, 593, 611, 6, 10],⟨areaIndex (1,4,7),true,(260917/1000000)⟩⟩]

def state47 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(260917/1000000)⟩, ⟨areaIndex (1,2,7),true,(104107/500000)⟩, ⟨areaIndex (0,1,7),true,(144627/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(2051/15625)⟩, ⟨areaIndex (2,3,7),true,(274637/1000000)⟩, ⟨areaIndex (0,1,9),false,(158919/250000)⟩,
   ⟨areaIndex (3,5,7),true,(53501/125000)⟩, ⟨areaIndex (3,4,7),true,(367693/1000000)⟩, ⟨areaIndex (2,3,5),true,(99173/125000)⟩,
   ⟨areaIndex (2,3,4),true,(547069/1000000)⟩, ⟨areaIndex (1,3,8),true,(966/3125)⟩, ⟨areaIndex (3,7,8),false,(164207/1000000)⟩] ++ state46

theorem steps47_checked : replay facts clauses state46 steps47 = some state47 := by decide +kernel

def steps48 : List Step :=
  [.regular ⟨.polynomial 102,[33, 44, 10, 26, 14],⟨areaIndex (2,3,8),true,(78829/250000)⟩⟩, .regular ⟨.polynomial 103,[597, 2, 16, 618, 609, 613, 13],⟨areaIndex (1,7,9),true,(37113/250000)⟩⟩,
   .regular ⟨.polynomial 60,[32, 607, 46, 36, 12, 29, 21],⟨areaIndex (1,5,8),true,(110707/250000)⟩⟩, .regular ⟨.polynomial 61,[9, 608, 21, 30, 47, 609, 22],⟨areaIndex (5,7,8),true,(39689/250000)⟩⟩,
   .regular ⟨.polynomial 62,[594, 13, 600, 31, 7, 609, 25],⟨areaIndex (3,5,8),true,(19443/125000)⟩⟩, .regular ⟨.polynomial 63,[32, 23, 609, 18, 611, 0, 17],⟨areaIndex (4,5,7),true,(38789/200000)⟩⟩,
   .regular ⟨.polynomial 22,[7, 6, 612],⟨areaIndex (1,2,4),true,(562131/1000000)⟩⟩, .regular ⟨.polynomial 97,[624, 7, 14],⟨areaIndex (1,3,4),true,(72161/100000)⟩⟩,
   .regular ⟨.polynomial 81,[18, 5, 3],⟨areaIndex (1,3,5),true,(226873/250000)⟩⟩, .regular ⟨.polynomial 92,[6, 587, 599],⟨areaIndex (1,8,9),false,(218479/500000)⟩⟩,
   .regular ⟨.polynomial 69,[622, 8, 26],⟨areaIndex (1,8,9),true,(374069/1000000)⟩⟩, .regular ⟨.polynomial 24,[10, 616, 24],⟨areaIndex (2,3,4),true,(559889/1000000)⟩⟩]

def state48 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(559889/1000000)⟩, ⟨areaIndex (1,8,9),true,(374069/1000000)⟩, ⟨areaIndex (1,8,9),false,(218479/500000)⟩,
   ⟨areaIndex (1,3,5),true,(226873/250000)⟩, ⟨areaIndex (1,3,4),true,(72161/100000)⟩, ⟨areaIndex (1,2,4),true,(562131/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(38789/200000)⟩, ⟨areaIndex (3,5,8),true,(19443/125000)⟩, ⟨areaIndex (5,7,8),true,(39689/250000)⟩,
   ⟨areaIndex (1,5,8),true,(110707/250000)⟩, ⟨areaIndex (1,7,9),true,(37113/250000)⟩, ⟨areaIndex (2,3,8),true,(78829/250000)⟩] ++ state47

theorem steps48_checked : replay facts clauses state47 steps48 = some state48 := by decide +kernel

def steps49 : List Step :=
  [.regular ⟨.polynomial 84,[11, 38, 7],⟨areaIndex (2,3,5),true,(810213/1000000)⟩⟩, .regular ⟨.polynomial 25,[619, 617, 7],⟨areaIndex (2,4,5),true,(75989/200000)⟩⟩,
   .regular ⟨.polynomial 70,[618, 615, 10],⟨areaIndex (2,5,8),true,(86189/250000)⟩⟩, .regular ⟨.polynomial 100,[0, 30, 605],⟨areaIndex (2,5,9),true,(187147/250000)⟩⟩,
   .regular ⟨.polynomial 104,[11, 34, 12],⟨areaIndex (3,5,7),true,(21871/50000)⟩⟩, .regular ⟨.polynomial 29,[3],⟨areaIndex (2,4,9),false,(124011/200000)⟩⟩,
   .regular ⟨.polynomial 30,[2],⟨areaIndex (4,5,9),false,(62853/250000)⟩⟩, .regular ⟨.polynomial 32,[6],⟨areaIndex (3,4,5),false,(189787/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[8],⟨areaIndex (2,4,5),false,(440111/1000000)⟩⟩, .regular ⟨.polynomial 33,[7],⟨areaIndex (2,3,4),false,(124011/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[27, 20, 647, 24, 654, 32, 618],⟨areaIndex (3,7,8),true,(62309/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,1,5, false⟩,[601, 613, 12, 20, 601],⟨areaIndex (1,5,8),false,(505717/1000000)⟩⟩]

def state49 : List Endpoint :=
  [⟨areaIndex (1,5,8),false,(505717/1000000)⟩, ⟨areaIndex (3,7,8),true,(62309/500000)⟩, ⟨areaIndex (2,3,4),false,(124011/200000)⟩,
   ⟨areaIndex (2,4,5),false,(440111/1000000)⟩, ⟨areaIndex (3,4,5),false,(189787/1000000)⟩, ⟨areaIndex (4,5,9),false,(62853/250000)⟩,
   ⟨areaIndex (2,4,9),false,(124011/200000)⟩, ⟨areaIndex (3,5,7),true,(21871/50000)⟩, ⟨areaIndex (2,5,9),true,(187147/250000)⟩,
   ⟨areaIndex (2,5,8),true,(86189/250000)⟩, ⟨areaIndex (2,4,5),true,(75989/200000)⟩, ⟨areaIndex (2,3,5),true,(810213/1000000)⟩] ++ state48

theorem steps49_checked : replay facts clauses state48 steps49 = some state49 := by decide +kernel

def steps50 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,5), 8,3,4, false⟩,[602, 614, 13, 21, 16, 624, 623],⟨areaIndex (3,4,8),true,(19137/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[3, 0, 630, 24, 3],⟨areaIndex (2,3,8),false,(373959/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[5, 20, 630, 632, 14, 13],⟨areaIndex (2,3,7),true,(72379/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[6, 21, 631, 633, 5, 7],⟨areaIndex (3,4,7),false,(398111/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,8, true⟩,[7, 22, 632, 634, 2, 3, 23],⟨areaIndex (3,7,8),false,(75349/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,9, false⟩,[8, 23, 633, 635, 11, 10],⟨areaIndex (4,7,9),false,(411133/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,5, true⟩,[2, 624, 7, 5, 17, 16, 634],⟨areaIndex (2,5,8),true,(350363/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,7, true⟩,[3, 625, 8, 6, 4, 637],⟨areaIndex (2,7,8),true,(96743/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,5,7, false⟩,[4, 626, 9, 7, 15, 26],⟨areaIndex (5,7,8),true,(40723/250000)⟩⟩, .regular ⟨.polynomial 105,[34, 645, 1],⟨areaIndex (1,2,8),true,(397957/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[651, 646, 11],⟨areaIndex (1,3,8),true,(155309/500000)⟩⟩, .regular ⟨.polynomial 85,[34, 4, 30],⟨areaIndex (2,3,5),true,(821223/1000000)⟩⟩]

def state50 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(821223/1000000)⟩, ⟨areaIndex (1,3,8),true,(155309/500000)⟩, ⟨areaIndex (1,2,8),true,(397957/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(40723/250000)⟩, ⟨areaIndex (2,7,8),true,(96743/1000000)⟩, ⟨areaIndex (2,5,8),true,(350363/1000000)⟩,
   ⟨areaIndex (4,7,9),false,(411133/1000000)⟩, ⟨areaIndex (3,7,8),false,(75349/500000)⟩, ⟨areaIndex (3,4,7),false,(398111/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(72379/250000)⟩, ⟨areaIndex (2,3,8),false,(373959/1000000)⟩, ⟨areaIndex (3,4,8),true,(19137/125000)⟩] ++ state49

theorem steps50_checked : replay facts clauses state49 steps50 = some state50 := by decide +kernel

def steps51 : List Step :=
  [.regular ⟨.polynomial 106,[640, 4, 3],⟨areaIndex (2,5,8),true,(70527/200000)⟩⟩, .regular ⟨.polynomial 43,[12, 14, 631],⟨areaIndex (3,4,7),true,(185357/500000)⟩⟩,
   .regular ⟨.polynomial 50,[2, 637, 646, 638, 16],⟨areaIndex (3,5,9),true,(137121/1000000)⟩⟩, .regular ⟨.polynomial 55,[656, 633, 651, 1, 10],⟨areaIndex (1,4,7),true,(286171/1000000)⟩⟩,
   .regular ⟨.polynomial 102,[6, 35, 5, 3, 14],⟨areaIndex (1,5,8),true,(458431/1000000)⟩⟩, .regular ⟨.polynomial 107,[6, 631, 0, 637, 31],⟨areaIndex (3,5,8),true,(1023/6250)⟩⟩,
   .regular ⟨.polynomial 60,[18, 20, 33, 647, 7, 28, 0],⟨areaIndex (1,2,4),false,(679117/1000000)⟩⟩, .regular ⟨.polynomial 60,[34, 648, 1, 36, 8, 29, 19],⟨areaIndex (2,3,4),true,(582191/1000000)⟩⟩,
   .regular ⟨.polynomial 108,[661, 649, 656, 0, 9, 650, 1],⟨areaIndex (3,7,8),true,(134999/1000000)⟩⟩, .regular ⟨.polynomial 62,[635, 1, 641, 31, 6, 650, 27],⟨areaIndex (3,5,8),true,(164873/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[32, 1, 650, 21, 652, 0, 20],⟨areaIndex (4,5,7),true,(43247/200000)⟩⟩, .regular ⟨.polynomial 109,[23, 19, 1, 7, 12, 0, 641],⟨areaIndex (1,3,5),false,(935303/1000000)⟩⟩]

def state51 : List Endpoint :=
  [⟨areaIndex (1,3,5),false,(935303/1000000)⟩, ⟨areaIndex (4,5,7),true,(43247/200000)⟩, ⟨areaIndex (3,5,8),true,(164873/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(134999/1000000)⟩, ⟨areaIndex (2,3,4),true,(582191/1000000)⟩, ⟨areaIndex (1,2,4),false,(679117/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(1023/6250)⟩, ⟨areaIndex (1,5,8),true,(458431/1000000)⟩, ⟨areaIndex (1,4,7),true,(286171/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(137121/1000000)⟩, ⟨areaIndex (3,4,7),true,(185357/500000)⟩, ⟨areaIndex (2,5,8),true,(70527/200000)⟩] ++ state50

theorem steps51_checked : replay facts clauses state50 steps51 = some state51 := by decide +kernel

def steps52 : List Step :=
  [.regular ⟨.polynomial 109,[39, 642, 2, 8, 13, 1, 20],⟨areaIndex (1,5,8),true,(24961/50000)⟩⟩, .regular ⟨.polynomial 109,[40, 643, 3, 9, 14, 2, 25],⟨areaIndex (3,4,7),true,(98249/250000)⟩⟩,
   .regular ⟨.polynomial 110,[640, 0, 646, 3, 11, 644, 20],⟨areaIndex (3,5,8),true,(168827/1000000)⟩⟩, .regular ⟨.polynomial 81,[16, 2, 0],⟨areaIndex (1,3,5),true,(195733/200000)⟩⟩]

def state52 : List Endpoint :=
  [⟨areaIndex (1,3,5),true,(195733/200000)⟩, ⟨areaIndex (3,5,8),true,(168827/1000000)⟩, ⟨areaIndex (3,4,7),true,(98249/250000)⟩,
   ⟨areaIndex (1,5,8),true,(24961/50000)⟩] ++ state51

theorem steps52_checked : replay facts clauses state51 steps52 = some state52 := by decide +kernel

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
  have hb51 := replay_sound hs hx hr hb50 steps50_checked
  have hb52 := replay_sound hs hx hr hb51 steps51_checked
  have hb53 := replay_sound hs hx hr hb52 steps52_checked
  exact false_of_endpoints (l := 0) (u := 4)
    (index := areaIndex (1,3,5)) (low := (195733/200000))
    (high := (935303/1000000)) hb53
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpppmppppStage0
