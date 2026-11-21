module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage SE_HA/rmpmmmppmp-2 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmmmppmpStage2

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(657251/1000000)), ((21139/200000),(201211/500000)), ((556561/1000000),(881577/1000000)), ((606061/1000000),(907/1000)), ((64461/250000),(135781/200000)), ((606061/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((551071/1000000),(881851/1000000)), ((143771/500000),(683183/1000000)), ((21133/200000),(271127/500000)), ((141199/500000),(21053/25000)), ((358849/500000),(1)), ((119863/1000000),(248707/500000))]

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
   Bracket.fact (2,4,8) true, Bracket.fact (1,4,8) true, Bracket.fact (4,7,9) false,
   Bracket.fact (5,8,9) true, Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false,
   Bracket.fact (1,3,8) true, Bracket.fact (4,8,9) true, Bracket.fact (5,7,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(406695543/500000000)⟩, ⟨areaIndex (3,4,9),false,(152608133343/250000000000)⟩, ⟨areaIndex (2,7,9),false,(305680789197/1000000000000)⟩,
   ⟨areaIndex (2,5,9),false,(360140116627/500000000000)⟩, ⟨areaIndex (2,3,9),false,(349047244143/1000000000000)⟩, ⟨areaIndex (2,3,5),false,(948239827/1000000000)⟩,
   ⟨areaIndex (2,3,4),false,(714375319/1000000000)⟩, ⟨areaIndex (1,4,9),false,(876067964413/1000000000000)⟩, ⟨areaIndex (1,4,5),false,(135781/200000)⟩,
   ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,2,5),false,(387941/500000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩,
   ⟨areaIndex (0,2,4),false,(53580257879/62500000000)⟩, ⟨areaIndex (0,1,5),false,(177093245907/500000000000)⟩, ⟨areaIndex (0,1,4),false,(584140728233/1000000000000)⟩,
   ⟨areaIndex (0,1,3),false,(378877746039/500000000000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩,
   ⟨areaIndex (4,5,9),true,(16198598073/125000000000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(93/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(279/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩,
   ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (1,5,9),true,(279/1000)⟩,
   ⟨areaIndex (1,5,8),true,(93/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(279/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(606061/1000000)⟩, ⟨areaIndex (1,3,4),true,(346807919/1000000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(279/1000)⟩, ⟨areaIndex (0,2,4),true,(360228953033/1000000000000)⟩,
   ⟨areaIndex (0,2,3),true,(195230922539/500000000000)⟩, ⟨areaIndex (0,1,8),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (406695543/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,9) true false
      [((1),[4, 13]), ((-1),[3, 4]), ((-1),[13]), ((-1),[12]), ((1),[]), ((1),[3, 12])] (152608133343/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,7,9) false false
      [((-1),[8, 13]), ((1),[2, 13]), ((1),[9, 12]), ((-1),[2, 9])] (305680789197/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (360140116627/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,9) false false
      [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3])] (349047244143/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (948239827/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (714375319/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (876067964413/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (135781/200000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (53580257879/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (584140728233/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (378877746039/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (4,5,9) true true
      [((1),[4, 13]), ((1),[5, 12]), ((-1),[4, 5]), ((-1),[12])] (16198598073/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (346807919/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (360228953033/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (195230922539/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,1,4) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (1,2,3) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨4,0,1,3,8⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨5,2,3,8,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨9,2,3,4,5⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .six 0 3 2 5 8 9

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .six 2 3 4 5 7 9

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 4 7 2 3 5 9

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 4 8 1 2 3 5

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 5 9 1 2 3 7

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 7 9 0 2 3 4

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 7 9 1 2 3 5

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 7 9 2 3 4 5

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .affine (1,2,3,7)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (2,3,4,7)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (2,4,5,8)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (2,5,8,9)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (3,5,7,9)

def clause20 : Clause := [(relation20.index facts false).getD []]

def terms21 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,4,9)]), ((-1),[(4,5,9)])]

def clause21 : Clause := [(terms21.index facts).getD []]

theorem clause21_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause21).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms21 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms21,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms22 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms23 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms24 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms25 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms25 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms26 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(3,7,8)]), ((1),[(5,7,8)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 3 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation27 : Relation := .fan (0,3,4) 8

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .fan (2,5,9) 8

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .fan (3,8,9) 7

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .plucker ⟨2,1,3,5,7⟩

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .plucker ⟨5,1,2,3,8⟩

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .plucker ⟨8,2,3,5,9⟩

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .affine (1,4,5,8)

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .plucker ⟨2,3,5,8,9⟩

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .fan (0,3,5) 8

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .six 2 5 0 1 4 8

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .affine (0,1,4,8)

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .fan (2,3,8) 7

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .affine (1,3,7,9)

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .six 2 5 1 3 4 9

def clause41 : Clause := [(relation41.index facts true).getD []]

def terms42 : SignedPoly := [((1),[]), ((-1),[(0,1,4)]), ((-1),[(1,3,4)])]

def clause42 : Clause := [(terms42.index facts).getD []]

theorem clause42_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause42).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms42 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms42,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation43 : Relation := .fan (2,3,5) 7

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .plucker ⟨1,0,2,3,4⟩

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .plucker ⟨2,1,3,4,5⟩

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .plucker ⟨5,2,3,4,9⟩

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .six 0 8 1 2 3 5

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .six 0 8 1 3 4 9

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .six 2 5 1 3 4 8

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .affine (2,3,5,8)

def clause50 : Clause := [(relation50.index facts true).getD []]

def terms51 : SignedPoly := [((1),[]), ((-1),[(0,1,3)]), ((-1),[(0,3,4)])]

def clause51 : Clause := [(terms51.index facts).getD []]

theorem clause51_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause51).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms51 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms51,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   clause21_holds S hbox hs,
   clause22_holds S hbox hs,
   clause23_holds S hs,
   clause24_holds S hs,
   clause25_holds S hs,
   clause26_holds S hs,
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   clause42_holds S hbox hs,
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   clause51_holds S hbox hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[17, 45, 37],⟨areaIndex (0,1,8),false,(398141/1000000)⟩⟩, .regular ⟨.polynomial 1,[13, 40, 34],⟨areaIndex (1,2,7),false,(127/250)⟩⟩,
   .regular ⟨.polynomial 2,[57, 42, 55, 45, 20],⟨areaIndex (1,2,5),true,(6789/62500)⟩⟩, .regular ⟨.polynomial 3,[43, 36, 42, 37, 15],⟨areaIndex (3,5,7),true,(34843/200000)⟩⟩,
   .regular ⟨.polynomial 4,[38, 29, 36, 31, 10],⟨areaIndex (3,5,9),true,(283149/1000000)⟩⟩, .regular ⟨.polynomial 5,[54, 42, 50, 46, 22],⟨areaIndex (3,4,8),true,(99633/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[40, 25, 36, 1, 9],⟨areaIndex (3,5,8),true,(25233/200000)⟩⟩, .regular ⟨.polynomial 7,[39, 28, 36, 32, 7],⟨areaIndex (2,4,9),true,(27629/250000)⟩⟩,
   .regular ⟨.polynomial 8,[38, 54, 27, 59, 37, 55, 22],⟨areaIndex (2,8,9),true,(100219/1000000)⟩⟩, .regular ⟨.polynomial 9,[32, 41, 29, 43, 30, 42, 15],⟨areaIndex (5,7,9),true,(29831/250000)⟩⟩,
   .regular ⟨.polynomial 10,[44, 30, 39, 36, 42, 33, 10],⟨areaIndex (2,4,7),true,(60941/500000)⟩⟩, .regular ⟨.polynomial 11,[54, 33, 45, 48, 8, 5, 20],⟨areaIndex (2,4,8),true,(102317/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(102317/1000000)⟩, ⟨areaIndex (2,4,7),true,(60941/500000)⟩, ⟨areaIndex (5,7,9),true,(29831/250000)⟩,
   ⟨areaIndex (2,8,9),true,(100219/1000000)⟩, ⟨areaIndex (2,4,9),true,(27629/250000)⟩, ⟨areaIndex (3,5,8),true,(25233/200000)⟩,
   ⟨areaIndex (3,4,8),true,(99633/1000000)⟩, ⟨areaIndex (3,5,9),true,(283149/1000000)⟩, ⟨areaIndex (3,5,7),true,(34843/200000)⟩,
   ⟨areaIndex (1,2,5),true,(6789/62500)⟩, ⟨areaIndex (1,2,7),false,(127/250)⟩, ⟨areaIndex (0,1,8),false,(398141/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[55, 2, 45, 47, 51, 41, 12],⟨areaIndex (1,2,7),true,(13091/125000)⟩⟩, .regular ⟨.polynomial 13,[64, 33, 62, 41, 63, 37, 19],⟨areaIndex (0,7,9),true,(4189/31250)⟩⟩,
   .regular ⟨.polynomial 14,[57, 4, 54, 42, 11, 38, 19],⟨areaIndex (1,7,9),true,(52601/500000)⟩⟩, .regular ⟨.polynomial 15,[42, 43, 46, 39, 49, 35, 21],⟨areaIndex (5,7,9),true,(5551/40000)⟩⟩,
   .regular ⟨.polynomial 16,[3, 55, 49],⟨areaIndex (1,2,3),true,(36341/125000)⟩⟩, .regular ⟨.polynomial 17,[50, 6, 43],⟨areaIndex (2,3,4),true,(153941/500000)⟩⟩,
   .regular ⟨.polynomial 18,[6, 48, 40],⟨areaIndex (2,4,5),true,(288317/1000000)⟩⟩, .regular ⟨.polynomial 19,[49, 10, 38],⟨areaIndex (2,5,9),true,(286219/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[16, 44, 4],⟨areaIndex (3,5,9),true,(40599/100000)⟩⟩, .regular ⟨.polynomial 21,[46],⟨areaIndex (4,5,9),false,(601137/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[49],⟨areaIndex (3,5,9),false,(787137/1000000)⟩⟩, .regular ⟨.polynomial 23,[6],⟨areaIndex (1,2,5),true,(36341/125000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(36341/125000)⟩, ⟨areaIndex (3,5,9),false,(787137/1000000)⟩, ⟨areaIndex (4,5,9),false,(601137/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(40599/100000)⟩, ⟨areaIndex (2,5,9),true,(286219/1000000)⟩, ⟨areaIndex (2,4,5),true,(288317/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(153941/500000)⟩, ⟨areaIndex (1,2,3),true,(36341/125000)⟩, ⟨areaIndex (5,7,9),true,(5551/40000)⟩,
   ⟨areaIndex (1,7,9),true,(52601/500000)⟩, ⟨areaIndex (0,7,9),true,(4189/31250)⟩, ⟨areaIndex (1,2,7),true,(13091/125000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[51],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 25,[7],⟨areaIndex (2,4,5),false,(346059/500000)⟩⟩,
   .regular ⟨.polynomial 25,[7],⟨areaIndex (2,3,4),false,(711683/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,1,5, false⟩,[44, 64, 72, 79, 80, 35],⟨areaIndex (1,5,8),false,(17917/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,7,9, true⟩,[45, 65, 73, 80, 14, 13, 48],⟨areaIndex (7,8,9),true,(101477/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[42, 53, 15, 77, 84, 12, 71],⟨areaIndex (1,2,7),true,(7917/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[42, 63, 69, 0, 68, 11, 57],⟨areaIndex (4,5,7),true,(72049/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[39, 53, 67, 68, 14, 13, 65],⟨areaIndex (2,3,8),true,(2177/6250)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,9, false⟩,[40, 54, 68, 69, 74, 24, 12],⟨areaIndex (2,8,9),true,(121867/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[41, 55, 69, 70, 72, 59, 29],⟨areaIndex (3,7,8),true,(833/8000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,3,5, true⟩,[9, 27, 64, 2, 9],⟨areaIndex (3,5,8),false,(5821/12500)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[9, 57, 65, 23, 90, 89, 88],⟨areaIndex (0,1,8),true,(14749/125000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(14749/125000)⟩, ⟨areaIndex (3,5,8),false,(5821/12500)⟩, ⟨areaIndex (3,7,8),true,(833/8000)⟩,
   ⟨areaIndex (2,8,9),true,(121867/1000000)⟩, ⟨areaIndex (2,3,8),true,(2177/6250)⟩, ⟨areaIndex (4,5,7),true,(72049/500000)⟩,
   ⟨areaIndex (1,2,7),true,(7917/62500)⟩, ⟨areaIndex (7,8,9),true,(101477/1000000)⟩, ⟨areaIndex (1,5,8),false,(17917/40000)⟩,
   ⟨areaIndex (2,3,4),false,(711683/1000000)⟩, ⟨areaIndex (2,4,5),false,(346059/500000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,5), 8,2,3, true⟩,[39, 55, 3, 66, 11, 68],⟨areaIndex (2,3,8),false,(82597/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[40, 56, 4, 67, 19, 64, 62],⟨areaIndex (3,4,8),true,(3619/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[41, 57, 5, 68, 72, 17],⟨areaIndex (3,5,8),true,(71013/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[40, 59, 63, 65, 73, 20, 19],⟨areaIndex (2,5,7),true,(43583/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[41, 60, 64, 66, 1, 62, 59],⟨areaIndex (5,7,8),true,(100469/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[18, 25, 65, 37, 24, 17, 83],⟨areaIndex (1,2,7),true,(151221/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[8, 1],⟨areaIndex (2,3,5),true,(177861/250000)⟩⟩, .regular ⟨.polynomial 0,[7, 88, 80],⟨areaIndex (0,1,4),true,(37999/125000)⟩⟩,
   .regular ⟨.polynomial 27,[91, 89, 6],⟨areaIndex (0,3,4),true,(8269/25000)⟩⟩, .regular ⟨.polynomial 1,[3, 84, 78],⟨areaIndex (1,2,3),true,(337221/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[76, 13, 65],⟨areaIndex (2,5,9),true,(307867/1000000)⟩⟩, .regular ⟨.polynomial 29,[13, 71, 18],⟨areaIndex (3,8,9),true,(149301/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(149301/500000)⟩, ⟨areaIndex (2,5,9),true,(307867/1000000)⟩, ⟨areaIndex (1,2,3),true,(337221/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(8269/25000)⟩, ⟨areaIndex (0,1,4),true,(37999/125000)⟩, ⟨areaIndex (2,3,5),true,(177861/250000)⟩,
   ⟨areaIndex (1,2,7),true,(151221/1000000)⟩, ⟨areaIndex (5,7,8),true,(100469/1000000)⟩, ⟨areaIndex (2,5,7),true,(43583/125000)⟩,
   ⟨areaIndex (3,5,8),true,(71013/500000)⟩, ⟨areaIndex (3,4,8),true,(3619/25000)⟩, ⟨areaIndex (2,3,8),false,(82597/125000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 30,[2, 8, 24, 81, 23],⟨areaIndex (1,2,7),true,(79721/500000)⟩⟩, .regular ⟨.polynomial 3,[89, 82, 88, 6, 61],⟨areaIndex (3,5,7),true,(176553/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[26, 11, 90, 80, 25],⟨areaIndex (1,5,8),true,(107667/1000000)⟩⟩, .regular ⟨.polynomial 6,[8, 70, 81, 30, 54],⟨areaIndex (3,5,8),true,(144279/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[20, 71, 82, 4, 17],⟨areaIndex (2,8,9),true,(25839/200000)⟩⟩, .regular ⟨.polynomial 10,[10, 73, 6, 79, 85, 22, 30],⟨areaIndex (2,4,7),true,(8591/62500)⟩⟩,
   .regular ⟨.polynomial 11,[8, 76, 11, 91, 30, 16, 63],⟨areaIndex (2,4,8),true,(140997/1000000)⟩⟩, .regular ⟨.polynomial 13,[106, 75, 10, 83, 105, 79, 28],⟨areaIndex (0,7,9),true,(141319/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[10, 40, 96, 84, 32, 80, 31],⟨areaIndex (1,7,9),true,(143549/1000000)⟩⟩, .regular ⟨.polynomial 15,[84, 85, 38, 81, 14, 77, 30],⟨areaIndex (5,7,9),true,(142797/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[9, 97, 91],⟨areaIndex (1,2,3),true,(172721/500000)⟩⟩, .regular ⟨.polynomial 33,[96, 8, 81],⟨areaIndex (1,4,5),true,(293667/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(293667/1000000)⟩, ⟨areaIndex (1,2,3),true,(172721/500000)⟩, ⟨areaIndex (5,7,9),true,(142797/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(143549/1000000)⟩, ⟨areaIndex (0,7,9),true,(141319/1000000)⟩, ⟨areaIndex (2,4,8),true,(140997/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(8591/62500)⟩, ⟨areaIndex (2,8,9),true,(25839/200000)⟩, ⟨areaIndex (3,5,8),true,(144279/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(107667/1000000)⟩, ⟨areaIndex (3,5,7),true,(176553/1000000)⟩, ⟨areaIndex (1,2,7),true,(79721/500000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 17,[93, 6, 86],⟨areaIndex (2,3,4),true,(5054/15625)⟩⟩, .regular ⟨.polynomial 18,[6, 91, 83],⟨areaIndex (2,4,5),true,(326997/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[92, 9, 81],⟨areaIndex (2,5,9),true,(63039/200000)⟩⟩, .regular ⟨.polynomial 20,[13, 87, 5],⟨areaIndex (3,5,9),true,(8247/20000)⟩⟩,
   .regular ⟨.polynomial 23,[5],⟨areaIndex (1,2,5),true,(172721/500000)⟩⟩, .regular ⟨.polynomial 25,[4],⟨areaIndex (2,4,5),false,(10571/15625)⟩⟩,
   .regular ⟨.polynomial 25,[4],⟨areaIndex (2,3,4),false,(673003/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,7,9, true⟩,[84, 104, 112, 31, 11, 10, 87],⟨areaIndex (7,8,9),true,(5437/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[80, 101, 107, 19, 8, 6, 95],⟨areaIndex (4,5,7),true,(151247/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[77, 91, 18, 106, 10, 8, 26],⟨areaIndex (2,3,8),true,(11863/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[78, 92, 19, 107, 109, 96, 20],⟨areaIndex (3,7,8),true,(20889/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,9, false⟩,[46, 19, 101, 1, 103, 8],⟨areaIndex (2,8,9),true,(141457/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(141457/1000000)⟩, ⟨areaIndex (3,7,8),true,(20889/200000)⟩, ⟨areaIndex (2,3,8),true,(11863/31250)⟩,
   ⟨areaIndex (4,5,7),true,(151247/1000000)⟩, ⟨areaIndex (7,8,9),true,(5437/50000)⟩, ⟨areaIndex (2,3,4),false,(673003/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(10571/15625)⟩, ⟨areaIndex (1,2,5),true,(172721/500000)⟩, ⟨areaIndex (3,5,9),true,(8247/20000)⟩,
   ⟨areaIndex (2,5,9),true,(63039/200000)⟩, ⟨areaIndex (2,4,5),true,(326997/1000000)⟩, ⟨areaIndex (2,3,4),true,(5054/15625)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,3,5, true⟩,[47, 20, 102, 2, 47],⟨areaIndex (3,5,8),false,(27149/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[7, 95, 103, 18, 128, 29, 126],⟨areaIndex (0,1,8),true,(122003/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[77, 93, 2, 104, 13, 101, 99],⟨areaIndex (3,4,8),true,(146771/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[78, 94, 3, 105, 32, 11],⟨areaIndex (3,5,8),true,(1451/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[77, 96, 100, 102, 33, 14, 13],⟨areaIndex (2,5,7),true,(377361/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[78, 97, 101, 103, 1, 99, 96],⟨areaIndex (5,7,8),true,(100937/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[55, 20, 102, 28, 19, 13, 120],⟨areaIndex (1,2,7),true,(84311/500000)⟩⟩, .regular ⟨.polynomial 26,[8, 1],⟨areaIndex (2,3,5),true,(89029/125000)⟩⟩,
   .regular ⟨.polynomial 0,[6, 125, 117],⟨areaIndex (0,1,4),true,(308003/1000000)⟩⟩, .regular ⟨.polynomial 1,[2, 120, 114],⟨areaIndex (1,2,3),true,(177311/500000)⟩⟩,
   .regular ⟨.polynomial 28,[112, 10, 101],⟨areaIndex (2,5,9),true,(327457/1000000)⟩⟩, .regular ⟨.polynomial 29,[12, 107, 15],⟨areaIndex (3,8,9),true,(61237/200000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(61237/200000)⟩, ⟨areaIndex (2,5,9),true,(327457/1000000)⟩, ⟨areaIndex (1,2,3),true,(177311/500000)⟩,
   ⟨areaIndex (0,1,4),true,(308003/1000000)⟩, ⟨areaIndex (2,3,5),true,(89029/125000)⟩, ⟨areaIndex (1,2,7),true,(84311/500000)⟩,
   ⟨areaIndex (5,7,8),true,(100937/1000000)⟩, ⟨areaIndex (2,5,7),true,(377361/1000000)⟩, ⟨areaIndex (3,5,8),true,(1451/10000)⟩,
   ⟨areaIndex (3,4,8),true,(146771/1000000)⟩, ⟨areaIndex (0,1,8),true,(122003/1000000)⟩, ⟨areaIndex (3,5,8),false,(27149/62500)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 30,[2, 7, 19, 117, 59],⟨areaIndex (1,2,7),true,(91481/500000)⟩⟩, .regular ⟨.polynomial 3,[125, 118, 124, 5, 97],⟨areaIndex (3,5,7),true,(88329/500000)⟩⟩,
   .regular ⟨.polynomial 31,[21, 10, 126, 116, 61],⟨areaIndex (1,5,8),true,(58703/500000)⟩⟩, .regular ⟨.polynomial 6,[7, 106, 117, 23, 90],⟨areaIndex (3,5,8),true,(145201/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[18, 107, 118, 4, 15],⟨areaIndex (2,8,9),true,(146827/1000000)⟩⟩, .regular ⟨.polynomial 10,[9, 109, 6, 115, 121, 20, 66],⟨areaIndex (2,4,7),true,(35177/250000)⟩⟩,
   .regular ⟨.polynomial 11,[8, 112, 10, 127, 25, 15, 99],⟨areaIndex (2,4,8),true,(75703/500000)⟩⟩, .regular ⟨.polynomial 15,[118, 119, 29, 115, 11, 111, 24],⟨areaIndex (5,7,9),true,(78229/500000)⟩⟩,
   .regular ⟨.polynomial 16,[7, 131, 125],⟨areaIndex (1,2,3),true,(184481/500000)⟩⟩, .regular ⟨.polynomial 33,[130, 6, 115],⟨areaIndex (1,4,5),true,(151703/500000)⟩⟩,
   .regular ⟨.polynomial 17,[127, 4, 120],⟨areaIndex (2,3,4),true,(81677/250000)⟩⟩, .regular ⟨.polynomial 18,[4, 125, 117],⟨areaIndex (2,4,5),true,(168703/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(168703/500000)⟩, ⟨areaIndex (2,3,4),true,(81677/250000)⟩, ⟨areaIndex (1,4,5),true,(151703/500000)⟩,
   ⟨areaIndex (1,2,3),true,(184481/500000)⟩, ⟨areaIndex (5,7,9),true,(78229/500000)⟩, ⟨areaIndex (2,4,8),true,(75703/500000)⟩,
   ⟨areaIndex (2,4,7),true,(35177/250000)⟩, ⟨areaIndex (2,8,9),true,(146827/1000000)⟩, ⟨areaIndex (3,5,8),true,(145201/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(58703/500000)⟩, ⟨areaIndex (3,5,7),true,(88329/500000)⟩, ⟨areaIndex (1,2,7),true,(91481/500000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 19,[126, 7, 115],⟨areaIndex (2,5,9),true,(332827/1000000)⟩⟩, .regular ⟨.polynomial 20,[11, 121, 5],⟨areaIndex (3,5,9),true,(106529/250000)⟩⟩,
   .regular ⟨.polynomial 23,[5],⟨areaIndex (1,2,5),true,(184481/500000)⟩⟩, .regular ⟨.polynomial 25,[4],⟨areaIndex (2,4,5),false,(168323/250000)⟩⟩,
   .regular ⟨.polynomial 25,[4],⟨areaIndex (2,3,4),false,(331297/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[113, 134, 140, 16, 7, 5, 128],⟨areaIndex (4,5,7),true,(153947/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[110, 124, 15, 139, 9, 7, 22],⟨areaIndex (2,3,8),true,(385307/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[111, 125, 16, 140, 142, 129, 17],⟨areaIndex (3,7,8),true,(104459/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[79, 18, 27, 137, 11, 5],⟨areaIndex (1,2,7),true,(191339/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,9, false⟩,[80, 17, 135, 2, 137, 8],⟨areaIndex (2,8,9),true,(6037/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[6, 128, 136, 15, 161, 25, 159],⟨areaIndex (0,1,8),true,(122697/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[110, 126, 1, 137, 12, 134, 132],⟨areaIndex (3,4,8),true,(147191/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(147191/1000000)⟩, ⟨areaIndex (0,1,8),true,(122697/1000000)⟩, ⟨areaIndex (2,8,9),true,(6037/40000)⟩,
   ⟨areaIndex (1,2,7),true,(191339/1000000)⟩, ⟨areaIndex (3,7,8),true,(104459/1000000)⟩, ⟨areaIndex (2,3,8),true,(385307/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(153947/1000000)⟩, ⟨areaIndex (2,3,4),false,(331297/500000)⟩, ⟨areaIndex (2,4,5),false,(168323/250000)⟩,
   ⟨areaIndex (1,2,5),true,(184481/500000)⟩, ⟨areaIndex (3,5,9),true,(106529/250000)⟩, ⟨areaIndex (2,5,9),true,(332827/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[111, 127, 2, 138, 28, 10],⟨areaIndex (3,5,8),true,(146979/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[110, 129, 133, 135, 29, 13, 12],⟨areaIndex (2,5,7),true,(391327/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[111, 130, 134, 136, 1, 132, 129],⟨areaIndex (5,7,8),true,(101223/1000000)⟩⟩, .regular ⟨.polynomial 26,[7, 0],⟨areaIndex (2,3,5),true,(178133/250000)⟩⟩,
   .regular ⟨.polynomial 0,[5, 157, 149],⟨areaIndex (0,1,4),true,(308697/1000000)⟩⟩, .regular ⟨.polynomial 1,[8, 152, 146],⟨areaIndex (1,2,3),true,(377339/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[144, 8, 133],⟨areaIndex (2,5,9),true,(13477/40000)⟩⟩, .regular ⟨.polynomial 30,[1, 5, 16, 148, 90],⟨areaIndex (1,2,7),true,(40127/200000)⟩⟩,
   .regular ⟨.polynomial 34,[13, 1, 148, 146, 91],⟨areaIndex (2,8,9),true,(76333/500000)⟩⟩, .regular ⟨.polynomial 3,[157, 150, 156, 5, 129],⟨areaIndex (3,5,7),true,(176699/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[19, 9, 158, 148, 93],⟨areaIndex (1,5,8),true,(121933/1000000)⟩⟩, .regular ⟨.polynomial 6,[7, 138, 149, 21, 122],⟨areaIndex (3,5,8),true,(73509/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(73509/500000)⟩, ⟨areaIndex (1,5,8),true,(121933/1000000)⟩, ⟨areaIndex (3,5,7),true,(176699/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(76333/500000)⟩, ⟨areaIndex (1,2,7),true,(40127/200000)⟩, ⟨areaIndex (2,5,9),true,(13477/40000)⟩,
   ⟨areaIndex (1,2,3),true,(377339/1000000)⟩, ⟨areaIndex (0,1,4),true,(308697/1000000)⟩, ⟨areaIndex (2,3,5),true,(178133/250000)⟩,
   ⟨areaIndex (5,7,8),true,(101223/1000000)⟩, ⟨areaIndex (2,5,7),true,(391327/1000000)⟩, ⟨areaIndex (3,5,8),true,(146979/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 10,[8, 140, 5, 146, 152, 18, 97],⟨areaIndex (2,4,7),true,(142181/1000000)⟩⟩, .regular ⟨.polynomial 11,[7, 143, 9, 158, 22, 13, 130],⟨areaIndex (2,4,8),true,(157211/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[149, 150, 26, 146, 10, 142, 21],⟨areaIndex (5,7,9),true,(160419/1000000)⟩⟩, .regular ⟨.polynomial 16,[7, 162, 156],⟨areaIndex (1,2,3),true,(77327/200000)⟩⟩,
   .regular ⟨.polynomial 33,[161, 5, 146],⟨areaIndex (1,4,5),true,(307933/1000000)⟩⟩, .regular ⟨.polynomial 17,[158, 4, 151],⟨areaIndex (2,3,4),true,(328181/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[4, 156, 148],⟨areaIndex (2,4,5),true,(343211/1000000)⟩⟩, .regular ⟨.polynomial 19,[157, 10, 146],⟨areaIndex (2,5,9),true,(169333/500000)⟩⟩,
   .regular ⟨.polynomial 20,[10, 152, 5],⟨areaIndex (3,5,9),true,(215059/500000)⟩⟩, .regular ⟨.polynomial 23,[5],⟨areaIndex (1,2,5),true,(77327/200000)⟩⟩,
   .regular ⟨.polynomial 25,[4],⟨areaIndex (2,4,5),false,(671819/1000000)⟩⟩, .regular ⟨.polynomial 25,[4],⟨areaIndex (2,3,4),false,(656789/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(656789/1000000)⟩, ⟨areaIndex (2,4,5),false,(671819/1000000)⟩, ⟨areaIndex (1,2,5),true,(77327/200000)⟩,
   ⟨areaIndex (3,5,9),true,(215059/500000)⟩, ⟨areaIndex (2,5,9),true,(169333/500000)⟩, ⟨areaIndex (2,4,5),true,(343211/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(328181/1000000)⟩, ⟨areaIndex (1,4,5),true,(307933/1000000)⟩, ⟨areaIndex (1,2,3),true,(77327/200000)⟩,
   ⟨areaIndex (5,7,9),true,(160419/1000000)⟩, ⟨areaIndex (2,4,8),true,(157211/1000000)⟩, ⟨areaIndex (2,4,7),true,(142181/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[144, 165, 171, 16, 7, 5, 159],⟨areaIndex (4,5,7),true,(155331/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[141, 155, 14, 170, 9, 7, 21],⟨areaIndex (2,3,8),true,(194419/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[142, 156, 15, 171, 173, 160, 16],⟨areaIndex (3,7,8),true,(20893/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[110, 17, 25, 168, 11, 5],⟨areaIndex (1,2,7),true,(103229/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,9, false⟩,[111, 16, 166, 2, 168, 8],⟨areaIndex (2,8,9),true,(38681/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[6, 159, 167, 15, 192, 24, 190],⟨areaIndex (0,1,8),true,(61429/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[141, 157, 1, 168, 12, 165, 163],⟨areaIndex (3,4,8),true,(147381/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[142, 158, 2, 169, 27, 10],⟨areaIndex (3,5,8),true,(73767/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[141, 160, 164, 166, 28, 13, 12],⟨areaIndex (2,5,7),true,(396317/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[142, 161, 165, 167, 1, 163, 160],⟨areaIndex (5,7,8),true,(25327/250000)⟩⟩,
   .regular ⟨.polynomial 26,[7, 0],⟨areaIndex (2,3,5),true,(712623/1000000)⟩⟩, .regular ⟨.polynomial 0,[5, 188, 180],⟨areaIndex (0,1,4),true,(154429/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(154429/500000)⟩, ⟨areaIndex (2,3,5),true,(712623/1000000)⟩, ⟨areaIndex (5,7,8),true,(25327/250000)⟩,
   ⟨areaIndex (2,5,7),true,(396317/1000000)⟩, ⟨areaIndex (3,5,8),true,(73767/500000)⟩, ⟨areaIndex (3,4,8),true,(147381/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(61429/500000)⟩, ⟨areaIndex (2,8,9),true,(38681/250000)⟩, ⟨areaIndex (1,2,7),true,(103229/500000)⟩,
   ⟨areaIndex (3,7,8),true,(20893/200000)⟩, ⟨areaIndex (2,3,8),true,(194419/500000)⟩, ⟨areaIndex (4,5,7),true,(155331/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 35,[191, 188, 4],⟨areaIndex (0,3,5),true,(166767/500000)⟩⟩, .regular ⟨.polynomial 1,[9, 184, 178],⟨areaIndex (1,2,3),true,(196229/500000)⟩⟩,
   .regular ⟨.polynomial 28,[176, 9, 165],⟨areaIndex (2,5,9),true,(85181/250000)⟩⟩, .regular ⟨.polynomial 30,[1, 6, 17, 180, 122],⟨areaIndex (1,2,7),true,(211129/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[14, 1, 180, 178, 123],⟨areaIndex (2,8,9),true,(77803/500000)⟩⟩, .regular ⟨.polynomial 3,[189, 182, 188, 6, 161],⟨areaIndex (3,5,7),true,(176711/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[203, 7, 5, 20, 159],⟨areaIndex (0,2,5),true,(197167/1000000)⟩⟩, .regular ⟨.polynomial 31,[21, 11, 191, 181, 126],⟨areaIndex (1,5,8),true,(125033/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[9, 171, 182, 23, 155],⟨areaIndex (3,5,8),true,(73773/500000)⟩⟩, .regular ⟨.polynomial 37,[9, 183, 190, 2, 198, 23, 22],⟨areaIndex (0,1,8),true,(123571/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[11, 174, 7, 180, 186, 21, 131],⟨areaIndex (2,4,7),true,(35701/250000)⟩⟩, .regular ⟨.polynomial 11,[9, 177, 12, 192, 25, 16, 164],⟨areaIndex (2,4,8),true,(161341/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(161341/1000000)⟩, ⟨areaIndex (2,4,7),true,(35701/250000)⟩, ⟨areaIndex (0,1,8),true,(123571/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(73773/500000)⟩, ⟨areaIndex (1,5,8),true,(125033/1000000)⟩, ⟨areaIndex (0,2,5),true,(197167/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(176711/1000000)⟩, ⟨areaIndex (2,8,9),true,(77803/500000)⟩, ⟨areaIndex (1,2,7),true,(211129/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(85181/250000)⟩, ⟨areaIndex (1,2,3),true,(196229/500000)⟩, ⟨areaIndex (0,3,5),true,(166767/500000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 15,[183, 184, 29, 180, 13, 176, 24],⟨areaIndex (5,7,9),true,(10167/62500)⟩⟩, .regular ⟨.polynomial 38,[3, 202, 194],⟨areaIndex (0,1,4),true,(309571/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[10, 197, 191],⟨areaIndex (1,2,3),true,(397129/1000000)⟩⟩, .regular ⟨.polynomial 33,[196, 7, 181],⟨areaIndex (1,4,5),true,(311033/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[193, 5, 186],⟨areaIndex (2,3,4),true,(82201/250000)⟩⟩, .regular ⟨.polynomial 18,[5, 191, 183],⟨areaIndex (2,4,5),true,(347341/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[192, 13, 181],⟨areaIndex (2,5,9),true,(170803/500000)⟩⟩, .regular ⟨.polynomial 20,[13, 187, 6],⟨areaIndex (3,5,9),true,(432383/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[5],⟨areaIndex (1,2,5),true,(397129/1000000)⟩⟩, .regular ⟨.polynomial 25,[4],⟨areaIndex (2,4,5),false,(167799/250000)⟩⟩,
   .regular ⟨.polynomial 25,[4],⟨areaIndex (2,3,4),false,(652659/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[179, 200, 206, 19, 7, 5, 194],⟨areaIndex (4,5,7),true,(1563/10000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(1563/10000)⟩, ⟨areaIndex (2,3,4),false,(652659/1000000)⟩, ⟨areaIndex (2,4,5),false,(167799/250000)⟩,
   ⟨areaIndex (1,2,5),true,(397129/1000000)⟩, ⟨areaIndex (3,5,9),true,(432383/1000000)⟩, ⟨areaIndex (2,5,9),true,(170803/500000)⟩,
   ⟨areaIndex (2,4,5),true,(347341/1000000)⟩, ⟨areaIndex (2,3,4),true,(82201/250000)⟩, ⟨areaIndex (1,4,5),true,(311033/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(397129/1000000)⟩, ⟨areaIndex (0,1,4),true,(309571/1000000)⟩, ⟨areaIndex (5,7,9),true,(10167/62500)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[176, 190, 16, 205, 9, 7, 25],⟨areaIndex (2,3,8),true,(390741/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[177, 191, 17, 206, 208, 195, 19],⟨areaIndex (3,7,8),true,(104467/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[145, 20, 29, 203, 11, 5],⟨areaIndex (1,2,7),true,(107123/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,9, false⟩,[146, 18, 201, 2, 203, 8],⟨areaIndex (2,8,9),true,(156701/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[175, 191, 0, 202, 11, 199, 197],⟨areaIndex (3,4,8),true,(147461/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[176, 192, 1, 203, 30, 9],⟨areaIndex (3,5,8),true,(147839/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[175, 194, 198, 200, 31, 12, 11],⟨areaIndex (2,5,7),true,(99751/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[176, 195, 199, 201, 1, 197, 194],⟨areaIndex (5,7,8),true,(50677/500000)⟩⟩,
   .regular ⟨.polynomial 26,[6, 0],⟨areaIndex (2,3,5),true,(712671/1000000)⟩⟩, .regular ⟨.polynomial 35,[224, 221, 3],⟨areaIndex (0,3,5),true,(333839/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[7, 217, 211],⟨areaIndex (1,2,3),true,(200123/500000)⟩⟩, .regular ⟨.polynomial 28,[209, 7, 198],⟨areaIndex (2,5,9),true,(342701/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(342701/1000000)⟩, ⟨areaIndex (1,2,3),true,(200123/500000)⟩, ⟨areaIndex (0,3,5),true,(333839/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(712671/1000000)⟩, ⟨areaIndex (5,7,8),true,(50677/500000)⟩, ⟨areaIndex (2,5,7),true,(99751/250000)⟩,
   ⟨areaIndex (3,5,8),true,(147839/1000000)⟩, ⟨areaIndex (3,4,8),true,(147461/1000000)⟩, ⟨areaIndex (2,8,9),true,(156701/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(107123/500000)⟩, ⟨areaIndex (3,7,8),true,(104467/1000000)⟩, ⟨areaIndex (2,3,8),true,(390741/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 30,[1, 5, 15, 213, 155],⟨areaIndex (1,2,7),true,(108397/500000)⟩⟩, .regular ⟨.polynomial 34,[12, 1, 213, 211, 156],⟨areaIndex (2,8,9),true,(157173/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[222, 215, 221, 5, 194],⟨areaIndex (3,5,7),true,(176717/1000000)⟩⟩, .regular ⟨.polynomial 36,[236, 6, 5, 18, 192],⟨areaIndex (0,2,5),true,(200829/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[19, 10, 224, 214, 159],⟨areaIndex (1,5,8),true,(63437/500000)⟩⟩, .regular ⟨.polynomial 6,[8, 204, 215, 21, 188],⟨areaIndex (3,5,8),true,(29569/200000)⟩⟩,
   .regular ⟨.polynomial 37,[28, 216, 223, 2, 231, 21, 20],⟨areaIndex (0,1,8),true,(25149/200000)⟩⟩, .regular ⟨.polynomial 10,[10, 207, 7, 213, 219, 19, 164],⟨areaIndex (2,4,7),true,(71579/500000)⟩⟩,
   .regular ⟨.polynomial 11,[9, 210, 11, 225, 23, 15, 197],⟨areaIndex (2,4,8),true,(163671/1000000)⟩⟩, .regular ⟨.polynomial 15,[216, 217, 27, 213, 12, 209, 22],⟨areaIndex (5,7,9),true,(164297/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[3, 235, 227],⟨areaIndex (0,1,4),true,(62349/200000)⟩⟩, .regular ⟨.polynomial 16,[10, 230, 224],⟨areaIndex (1,2,3),true,(201397/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(201397/500000)⟩, ⟨areaIndex (0,1,4),true,(62349/200000)⟩, ⟨areaIndex (5,7,9),true,(164297/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(163671/1000000)⟩, ⟨areaIndex (2,4,7),true,(71579/500000)⟩, ⟨areaIndex (0,1,8),true,(25149/200000)⟩,
   ⟨areaIndex (3,5,8),true,(29569/200000)⟩, ⟨areaIndex (1,5,8),true,(63437/500000)⟩, ⟨areaIndex (0,2,5),true,(200829/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(176717/1000000)⟩, ⟨areaIndex (2,8,9),true,(157173/1000000)⟩, ⟨areaIndex (1,2,7),true,(108397/500000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 33,[229, 7, 214],⟨areaIndex (1,4,5),true,(156437/500000)⟩⟩, .regular ⟨.polynomial 17,[226, 5, 219],⟨areaIndex (2,3,4),true,(164579/500000)⟩⟩,
   .regular ⟨.polynomial 18,[5, 224, 216],⟨areaIndex (2,4,5),true,(349671/1000000)⟩⟩, .regular ⟨.polynomial 19,[225, 13, 214],⟨areaIndex (2,5,9),true,(343173/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[13, 220, 6],⟨areaIndex (3,5,9),true,(217007/500000)⟩⟩, .regular ⟨.polynomial 23,[5],⟨areaIndex (1,2,5),true,(201397/500000)⟩⟩,
   .regular ⟨.polynomial 25,[4],⟨areaIndex (2,4,5),false,(335421/500000)⟩⟩, .regular ⟨.polynomial 25,[4],⟨areaIndex (2,3,4),false,(650329/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[212, 233, 239, 19, 7, 5, 227],⟨areaIndex (4,5,7),true,(156859/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[209, 223, 16, 238, 9, 7, 24],⟨areaIndex (2,3,8),true,(19589/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[177, 19, 27, 235, 10, 4],⟨areaIndex (1,2,7),true,(3414/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,9, false⟩,[178, 17, 233, 1, 235, 7],⟨areaIndex (2,8,9),true,(157769/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(157769/1000000)⟩, ⟨areaIndex (1,2,7),true,(3414/15625)⟩, ⟨areaIndex (2,3,8),true,(19589/50000)⟩,
   ⟨areaIndex (4,5,7),true,(156859/1000000)⟩, ⟨areaIndex (2,3,4),false,(650329/1000000)⟩, ⟨areaIndex (2,4,5),false,(335421/500000)⟩,
   ⟨areaIndex (1,2,5),true,(201397/500000)⟩, ⟨areaIndex (3,5,9),true,(217007/500000)⟩, ⟨areaIndex (2,5,9),true,(343173/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(349671/1000000)⟩, ⟨areaIndex (2,3,4),true,(164579/500000)⟩, ⟨areaIndex (1,4,5),true,(156437/500000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[207, 223, 0, 234, 10, 231, 229],⟨areaIndex (3,4,8),true,(147507/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[208, 224, 1, 235, 28, 8],⟨areaIndex (3,5,8),true,(29611/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[207, 226, 230, 232, 29, 11, 10],⟨areaIndex (2,5,7),true,(50057/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[208, 227, 231, 233, 5, 18, 3],⟨areaIndex (2,7,8),true,(194319/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[209, 228, 232, 234, 2, 230, 227],⟨areaIndex (5,7,8),true,(101387/1000000)⟩⟩, .regular ⟨.polynomial 26,[39, 0],⟨areaIndex (2,3,5),true,(11136/15625)⟩⟩,
   .regular ⟨.polynomial 35,[257, 254, 4],⟨areaIndex (0,3,5),true,(66811/200000)⟩⟩, .regular ⟨.polynomial 1,[8, 250, 244],⟨areaIndex (1,2,3),true,(25281/62500)⟩⟩,
   .regular ⟨.polynomial 39,[245, 4, 42],⟨areaIndex (2,3,8),true,(195893/500000)⟩⟩, .regular ⟨.polynomial 28,[243, 9, 232],⟨areaIndex (2,5,9),true,(343769/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[2, 7, 16, 247, 189],⟨areaIndex (1,2,7),true,(54973/250000)⟩⟩, .regular ⟨.polynomial 34,[2, 1, 247, 245, 190],⟨areaIndex (2,8,9),true,(158029/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(158029/1000000)⟩, ⟨areaIndex (1,2,7),true,(54973/250000)⟩, ⟨areaIndex (2,5,9),true,(343769/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(195893/500000)⟩, ⟨areaIndex (1,2,3),true,(25281/62500)⟩, ⟨areaIndex (0,3,5),true,(66811/200000)⟩,
   ⟨areaIndex (2,3,5),true,(11136/15625)⟩, ⟨areaIndex (5,7,8),true,(101387/1000000)⟩, ⟨areaIndex (2,7,8),true,(194319/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(50057/125000)⟩, ⟨areaIndex (3,5,8),true,(29611/200000)⟩, ⟨areaIndex (3,4,8),true,(147507/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 3,[256, 249, 255, 6, 228],⟨areaIndex (3,5,7),true,(88361/500000)⟩⟩, .regular ⟨.polynomial 36,[270, 7, 6, 19, 226],⟨areaIndex (0,2,5),true,(20283/100000)⟩⟩,
   .regular ⟨.polynomial 31,[20, 12, 258, 248, 193],⟨areaIndex (1,5,8),true,(127893/1000000)⟩⟩, .regular ⟨.polynomial 6,[9, 238, 249, 22, 222],⟨areaIndex (3,5,8),true,(7403/50000)⟩⟩,
   .regular ⟨.polynomial 37,[29, 250, 257, 2, 265, 22, 21],⟨areaIndex (0,1,8),true,(15897/125000)⟩⟩, .regular ⟨.polynomial 10,[11, 241, 7, 247, 253, 20, 198],⟨areaIndex (2,4,7),true,(71677/500000)⟩⟩,
   .regular ⟨.polynomial 11,[10, 244, 12, 259, 24, 17, 231],⟨areaIndex (2,4,8),true,(32987/200000)⟩⟩, .regular ⟨.polynomial 15,[250, 251, 28, 247, 13, 243, 23],⟨areaIndex (5,7,9),true,(165223/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[3, 269, 261],⟨areaIndex (0,1,4),true,(39147/125000)⟩⟩, .regular ⟨.polynomial 16,[10, 264, 258],⟨areaIndex (1,2,3),true,(101473/250000)⟩⟩,
   .regular ⟨.polynomial 33,[263, 7, 248],⟨areaIndex (1,4,5),true,(313893/1000000)⟩⟩, .regular ⟨.polynomial 17,[260, 5, 253],⟨areaIndex (2,3,4),true,(164677/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(164677/500000)⟩, ⟨areaIndex (1,4,5),true,(313893/1000000)⟩, ⟨areaIndex (1,2,3),true,(101473/250000)⟩,
   ⟨areaIndex (0,1,4),true,(39147/125000)⟩, ⟨areaIndex (5,7,9),true,(165223/1000000)⟩, ⟨areaIndex (2,4,8),true,(32987/200000)⟩,
   ⟨areaIndex (2,4,7),true,(71677/500000)⟩, ⟨areaIndex (0,1,8),true,(15897/125000)⟩, ⟨areaIndex (3,5,8),true,(7403/50000)⟩,
   ⟨areaIndex (1,5,8),true,(127893/1000000)⟩, ⟨areaIndex (0,2,5),true,(20283/100000)⟩, ⟨areaIndex (3,5,7),true,(88361/500000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 18,[5, 258, 250],⟨areaIndex (2,4,5),true,(70187/200000)⟩⟩, .regular ⟨.polynomial 19,[259, 13, 248],⟨areaIndex (2,5,9),true,(344029/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[13, 254, 6],⟨areaIndex (3,5,9),true,(86989/200000)⟩⟩, .regular ⟨.polynomial 23,[5],⟨areaIndex (1,2,5),true,(101473/250000)⟩⟩,
   .regular ⟨.polynomial 25,[4],⟨areaIndex (2,4,5),false,(335323/500000)⟩⟩, .regular ⟨.polynomial 25,[4],⟨areaIndex (2,3,4),false,(129813/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[246, 267, 273, 19, 7, 5, 261],⟨areaIndex (4,5,7),true,(31433/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[243, 257, 16, 272, 9, 7, 25],⟨areaIndex (2,3,8),true,(392351/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[244, 258, 17, 273, 275, 262, 19],⟨areaIndex (3,7,8),true,(26117/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[212, 20, 30, 270, 11, 5],⟨areaIndex (1,2,7),true,(110413/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,9, false⟩,[213, 18, 268, 2, 270, 8],⟨areaIndex (2,8,9),true,(39589/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[242, 258, 0, 269, 11, 266, 264],⟨areaIndex (3,4,8),true,(36883/250000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(36883/250000)⟩, ⟨areaIndex (2,8,9),true,(39589/250000)⟩, ⟨areaIndex (1,2,7),true,(110413/500000)⟩,
   ⟨areaIndex (3,7,8),true,(26117/250000)⟩, ⟨areaIndex (2,3,8),true,(392351/1000000)⟩, ⟨areaIndex (4,5,7),true,(31433/200000)⟩,
   ⟨areaIndex (2,3,4),false,(129813/200000)⟩, ⟨areaIndex (2,4,5),false,(335323/500000)⟩, ⟨areaIndex (1,2,5),true,(101473/250000)⟩,
   ⟨areaIndex (3,5,9),true,(86989/200000)⟩, ⟨areaIndex (2,5,9),true,(344029/1000000)⟩, ⟨areaIndex (2,4,5),true,(70187/200000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[243, 259, 1, 270, 30, 9],⟨areaIndex (3,5,8),true,(7409/50000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[242, 261, 265, 267, 31, 12, 11],⟨areaIndex (2,5,7),true,(401249/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[243, 262, 266, 268, 6, 19, 3],⟨areaIndex (2,7,8),true,(195007/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[244, 263, 267, 269, 2, 265, 262],⟨areaIndex (5,7,8),true,(50703/500000)⟩⟩,
   .regular ⟨.polynomial 26,[7, 0],⟨areaIndex (2,3,5),true,(178181/250000)⟩⟩, .regular ⟨.polynomial 35,[292, 289, 4],⟨areaIndex (0,3,5),true,(16709/50000)⟩⟩,
   .regular ⟨.polynomial 1,[8, 285, 279],⟨areaIndex (1,2,3),true,(203413/500000)⟩⟩, .regular ⟨.polynomial 39,[280, 4, 10],⟨areaIndex (2,3,8),true,(15699/40000)⟩⟩,
   .regular ⟨.polynomial 28,[278, 9, 267],⟨areaIndex (2,5,9),true,(86089/250000)⟩⟩, .regular ⟨.polynomial 30,[2, 7, 17, 282, 224],⟨areaIndex (1,2,7),true,(110797/500000)⟩⟩,
   .regular ⟨.polynomial 34,[2, 1, 282, 280, 225],⟨areaIndex (2,8,9),true,(9909/62500)⟩⟩, .regular ⟨.polynomial 3,[291, 284, 290, 6, 263],⟨areaIndex (3,5,7),true,(44181/250000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(44181/250000)⟩, ⟨areaIndex (2,8,9),true,(9909/62500)⟩, ⟨areaIndex (1,2,7),true,(110797/500000)⟩,
   ⟨areaIndex (2,5,9),true,(86089/250000)⟩, ⟨areaIndex (2,3,8),true,(15699/40000)⟩, ⟨areaIndex (1,2,3),true,(203413/500000)⟩,
   ⟨areaIndex (0,3,5),true,(16709/50000)⟩, ⟨areaIndex (2,3,5),true,(178181/250000)⟩, ⟨areaIndex (5,7,8),true,(50703/500000)⟩,
   ⟨areaIndex (2,7,8),true,(195007/1000000)⟩, ⟨areaIndex (2,5,7),true,(401249/1000000)⟩, ⟨areaIndex (3,5,8),true,(7409/50000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 36,[305, 7, 6, 20, 261],⟨areaIndex (0,2,5),true,(25491/125000)⟩⟩, .regular ⟨.polynomial 31,[21, 12, 293, 283, 228],⟨areaIndex (1,5,8),true,(25691/200000)⟩⟩,
   .regular ⟨.polynomial 6,[9, 273, 284, 23, 257],⟨areaIndex (3,5,8),true,(74091/500000)⟩⟩, .regular ⟨.polynomial 37,[30, 285, 292, 2, 300, 23, 22],⟨areaIndex (0,1,8),true,(127993/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[11, 276, 7, 282, 288, 21, 233],⟨areaIndex (2,4,7),true,(71731/500000)⟩⟩, .regular ⟨.polynomial 11,[10, 279, 12, 294, 25, 17, 266],⟨areaIndex (2,4,8),true,(41407/250000)⟩⟩,
   .regular ⟨.polynomial 14,[11, 34, 298, 286, 26, 282, 233],⟨areaIndex (1,7,9),true,(17787/100000)⟩⟩, .regular ⟨.polynomial 15,[286, 287, 30, 283, 14, 279, 25],⟨areaIndex (5,7,9),true,(165729/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[4, 305, 297],⟨areaIndex (0,1,4),true,(313993/1000000)⟩⟩, .regular ⟨.polynomial 16,[11, 300, 294],⟨areaIndex (1,2,3),true,(203797/500000)⟩⟩,
   .regular ⟨.polynomial 40,[301, 3, 286],⟨areaIndex (1,3,9),true,(36387/100000)⟩⟩, .regular ⟨.polynomial 33,[300, 9, 285],⟨areaIndex (1,4,5),true,(62891/200000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(62891/200000)⟩, ⟨areaIndex (1,3,9),true,(36387/100000)⟩, ⟨areaIndex (1,2,3),true,(203797/500000)⟩,
   ⟨areaIndex (0,1,4),true,(313993/1000000)⟩, ⟨areaIndex (5,7,9),true,(165729/1000000)⟩, ⟨areaIndex (1,7,9),true,(17787/100000)⟩,
   ⟨areaIndex (2,4,8),true,(41407/250000)⟩, ⟨areaIndex (2,4,7),true,(71731/500000)⟩, ⟨areaIndex (0,1,8),true,(127993/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(74091/500000)⟩, ⟨areaIndex (1,5,8),true,(25691/200000)⟩, ⟨areaIndex (0,2,5),true,(25491/125000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 17,[297, 7, 290],⟨areaIndex (2,3,4),true,(164731/500000)⟩⟩, .regular ⟨.polynomial 18,[7, 295, 287],⟨areaIndex (2,4,5),true,(87907/250000)⟩⟩,
   .regular ⟨.polynomial 19,[296, 15, 285],⟨areaIndex (2,5,9),true,(10767/31250)⟩⟩, .regular ⟨.polynomial 20,[15, 291, 7],⟨areaIndex (3,5,9),true,(435453/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[6],⟨areaIndex (1,2,5),true,(203797/500000)⟩⟩, .regular ⟨.polynomial 25,[4],⟨areaIndex (2,4,5),false,(335269/500000)⟩⟩,
   .regular ⟨.polynomial 25,[4],⟨areaIndex (2,3,4),false,(162093/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[283, 304, 310, 21, 7, 5, 298],⟨areaIndex (4,5,7),true,(157333/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[280, 294, 18, 309, 10, 7, 27],⟨areaIndex (2,3,8),true,(196333/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[248, 21, 31, 306, 11, 4],⟨areaIndex (1,2,7),true,(222109/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,9, false⟩,[249, 19, 304, 1, 306, 7],⟨areaIndex (2,8,9),true,(79349/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[278, 294, 0, 305, 10, 302, 300],⟨areaIndex (3,4,8),true,(73773/500000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(73773/500000)⟩, ⟨areaIndex (2,8,9),true,(79349/500000)⟩, ⟨areaIndex (1,2,7),true,(222109/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(196333/500000)⟩, ⟨areaIndex (4,5,7),true,(157333/1000000)⟩, ⟨areaIndex (2,3,4),false,(162093/250000)⟩,
   ⟨areaIndex (2,4,5),false,(335269/500000)⟩, ⟨areaIndex (1,2,5),true,(203797/500000)⟩, ⟨areaIndex (3,5,9),true,(435453/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(10767/31250)⟩, ⟨areaIndex (2,4,5),true,(87907/250000)⟩, ⟨areaIndex (2,3,4),true,(164731/500000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[279, 295, 1, 306, 31, 8],⟨areaIndex (3,5,8),true,(18531/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[278, 297, 301, 303, 32, 11, 10],⟨areaIndex (2,5,7),true,(80343/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[279, 298, 302, 304, 5, 20, 3],⟨areaIndex (2,7,8),true,(195399/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[280, 299, 303, 305, 2, 301, 298],⟨areaIndex (5,7,8),true,(101417/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[43, 0],⟨areaIndex (2,3,5),true,(142547/200000)⟩⟩, .regular ⟨.polynomial 35,[328, 325, 4],⟨areaIndex (0,3,5),true,(41781/125000)⟩⟩,
   .regular ⟨.polynomial 1,[8, 321, 315],⟨areaIndex (1,2,3),true,(408109/1000000)⟩⟩, .regular ⟨.polynomial 39,[316, 4, 46],⟨areaIndex (2,3,8),true,(392867/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[314, 9, 303],⟨areaIndex (2,5,9),true,(172349/500000)⟩⟩, .regular ⟨.polynomial 30,[2, 7, 16, 318, 260],⟨areaIndex (1,2,7),true,(111273/500000)⟩⟩,
   .regular ⟨.polynomial 34,[2, 1, 318, 316, 261],⟨areaIndex (2,8,9),true,(158841/1000000)⟩⟩, .regular ⟨.polynomial 3,[327, 320, 326, 6, 299],⟨areaIndex (3,5,7),true,(88363/500000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(88363/500000)⟩, ⟨areaIndex (2,8,9),true,(158841/1000000)⟩, ⟨areaIndex (1,2,7),true,(111273/500000)⟩,
   ⟨areaIndex (2,5,9),true,(172349/500000)⟩, ⟨areaIndex (2,3,8),true,(392867/1000000)⟩, ⟨areaIndex (1,2,3),true,(408109/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(41781/125000)⟩, ⟨areaIndex (2,3,5),true,(142547/200000)⟩, ⟨areaIndex (5,7,8),true,(101417/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(195399/1000000)⟩, ⟨areaIndex (2,5,7),true,(80343/200000)⟩, ⟨areaIndex (3,5,8),true,(18531/125000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 36,[341, 7, 6, 19, 297],⟨areaIndex (0,2,5),true,(51133/250000)⟩⟩, .regular ⟨.polynomial 31,[20, 12, 329, 319, 264],⟨areaIndex (1,5,8),true,(128763/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[9, 309, 320, 22, 293],⟨areaIndex (3,5,8),true,(148249/1000000)⟩⟩, .regular ⟨.polynomial 37,[30, 321, 328, 2, 336, 22, 21],⟨areaIndex (0,1,8),true,(128447/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[333, 7, 317, 23, 29, 26, 267],⟨areaIndex (1,4,9),true,(199123/500000)⟩⟩, .regular ⟨.polynomial 10,[12, 313, 8, 319, 325, 21, 270],⟨areaIndex (2,4,7),true,(35881/250000)⟩⟩,
   .regular ⟨.polynomial 11,[11, 316, 13, 331, 25, 18, 303],⟨areaIndex (2,4,8),true,(166009/1000000)⟩⟩, .regular ⟨.polynomial 14,[12, 35, 335, 323, 26, 319, 270],⟨areaIndex (1,7,9),true,(89253/500000)⟩⟩,
   .regular ⟨.polynomial 15,[323, 324, 30, 320, 15, 316, 25],⟨areaIndex (5,7,9),true,(166007/1000000)⟩⟩, .regular ⟨.polynomial 38,[5, 342, 334],⟨areaIndex (0,1,4),true,(314447/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[12, 337, 331],⟨areaIndex (1,2,3),true,(204273/500000)⟩⟩, .regular ⟨.polynomial 40,[338, 3, 323],⟨areaIndex (1,3,9),true,(182253/500000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(182253/500000)⟩, ⟨areaIndex (1,2,3),true,(204273/500000)⟩, ⟨areaIndex (0,1,4),true,(314447/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(166007/1000000)⟩, ⟨areaIndex (1,7,9),true,(89253/500000)⟩, ⟨areaIndex (2,4,8),true,(166009/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(35881/250000)⟩, ⟨areaIndex (1,4,9),true,(199123/500000)⟩, ⟨areaIndex (0,1,8),true,(128447/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(148249/1000000)⟩, ⟨areaIndex (1,5,8),true,(128763/1000000)⟩, ⟨areaIndex (0,2,5),true,(51133/250000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 33,[337, 10, 322],⟨areaIndex (1,4,5),true,(314763/1000000)⟩⟩, .regular ⟨.polynomial 17,[334, 7, 327],⟨areaIndex (2,3,4),true,(82381/250000)⟩⟩,
   .regular ⟨.polynomial 18,[7, 332, 324],⟨areaIndex (2,4,5),true,(352009/1000000)⟩⟩, .regular ⟨.polynomial 19,[333, 16, 322],⟨areaIndex (2,5,9),true,(344841/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[16, 328, 7],⟨areaIndex (3,5,9),true,(435733/1000000)⟩⟩, .regular ⟨.polynomial 42,[7],⟨areaIndex (1,3,4),false,(685553/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[7],⟨areaIndex (1,2,5),true,(204273/500000)⟩⟩, .regular ⟨.polynomial 25,[5],⟨areaIndex (2,4,5),false,(167619/250000)⟩⟩,
   .regular ⟨.polynomial 25,[5],⟨areaIndex (2,3,4),false,(647991/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[321, 342, 348, 23, 2, 284],⟨areaIndex (2,5,7),false,(609167/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[322, 343, 349, 24, 9, 7, 337],⟨areaIndex (4,5,7),true,(78713/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[319, 333, 21, 348, 350, 337, 23],⟨areaIndex (3,7,8),true,(104469/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(104469/1000000)⟩, ⟨areaIndex (4,5,7),true,(78713/500000)⟩, ⟨areaIndex (2,5,7),false,(609167/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(647991/1000000)⟩, ⟨areaIndex (2,4,5),false,(167619/250000)⟩, ⟨areaIndex (1,2,5),true,(204273/500000)⟩,
   ⟨areaIndex (1,3,4),false,(685553/1000000)⟩, ⟨areaIndex (3,5,9),true,(435733/1000000)⟩, ⟨areaIndex (2,5,9),true,(344841/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(352009/1000000)⟩, ⟨areaIndex (2,3,4),true,(82381/250000)⟩, ⟨areaIndex (1,4,5),true,(314763/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[287, 24, 34, 345, 13, 5],⟨areaIndex (1,2,7),true,(222837/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,9, false⟩,[288, 22, 343, 29, 345, 9],⟨areaIndex (2,8,9),true,(158903/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,1,2, true⟩,[4, 34, 35, 344, 324, 312],⟨areaIndex (1,2,8),false,(605813/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[318, 334, 1, 345, 13, 342, 340],⟨areaIndex (3,4,8),true,(73777/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[319, 335, 2, 346, 35, 11],⟨areaIndex (3,5,8),true,(74143/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[318, 337, 341, 343, 36, 14, 13],⟨areaIndex (2,5,7),true,(200991/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[319, 338, 342, 344, 34, 23, 4],⟨areaIndex (2,7,8),true,(19563/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[320, 339, 343, 345, 2, 341, 338],⟨areaIndex (5,7,8),true,(50711/500000)⟩⟩,
   .regular ⟨.polynomial 26,[8, 0],⟨areaIndex (2,3,5),true,(712741/1000000)⟩⟩, .regular ⟨.polynomial 27,[368, 366, 5],⟨areaIndex (0,3,4),true,(166777/500000)⟩⟩,
   .regular ⟨.polynomial 35,[369, 366, 5],⟨areaIndex (0,3,5),true,(167143/500000)⟩⟩, .regular ⟨.polynomial 1,[10, 362, 356],⟨areaIndex (1,2,3),true,(408837/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(408837/1000000)⟩, ⟨areaIndex (0,3,5),true,(167143/500000)⟩, ⟨areaIndex (0,3,4),true,(166777/500000)⟩,
   ⟨areaIndex (2,3,5),true,(712741/1000000)⟩, ⟨areaIndex (5,7,8),true,(50711/500000)⟩, ⟨areaIndex (2,7,8),true,(19563/100000)⟩,
   ⟨areaIndex (2,5,7),true,(200991/500000)⟩, ⟨areaIndex (3,5,8),true,(74143/500000)⟩, ⟨areaIndex (3,4,8),true,(73777/500000)⟩,
   ⟨areaIndex (1,2,8),false,(605813/1000000)⟩, ⟨areaIndex (2,8,9),true,(158903/1000000)⟩, ⟨areaIndex (1,2,7),true,(222837/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 43,[299, 357, 6],⟨areaIndex (3,5,7),false,(206009/500000)⟩⟩, .regular ⟨.polynomial 39,[358, 6, 13],⟨areaIndex (2,3,8),true,(393099/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[356, 12, 345],⟨areaIndex (2,5,9),true,(344903/1000000)⟩⟩, .regular ⟨.polynomial 44,[382, 368, 29, 3, 338],⟨areaIndex (0,1,3),true,(207261/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[4, 25, 21, 26, 303],⟨areaIndex (1,2,4),true,(3071/10000)⟩⟩, .regular ⟨.polynomial 30,[5, 11, 22, 362, 304],⟨areaIndex (1,2,7),true,(111543/500000)⟩⟩,
   .regular ⟨.polynomial 34,[4, 3, 362, 360, 305],⟨areaIndex (2,8,9),true,(79509/500000)⟩⟩, .regular ⟨.polynomial 3,[371, 364, 370, 10, 343],⟨areaIndex (3,5,7),true,(176727/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[385, 11, 9, 25, 341],⟨areaIndex (0,2,5),true,(204869/1000000)⟩⟩, .regular ⟨.polynomial 31,[26, 16, 373, 363, 308],⟨areaIndex (1,5,8),true,(16117/125000)⟩⟩,
   .regular ⟨.polynomial 46,[31, 29, 7, 361, 309],⟨areaIndex (4,5,9),true,(204473/1000000)⟩⟩, .regular ⟨.polynomial 47,[11, 379, 14, 43, 28, 382, 344],⟨areaIndex (0,2,8),true,(169229/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(169229/1000000)⟩, ⟨areaIndex (4,5,9),true,(204473/1000000)⟩, ⟨areaIndex (1,5,8),true,(16117/125000)⟩,
   ⟨areaIndex (0,2,5),true,(204869/1000000)⟩, ⟨areaIndex (3,5,7),true,(176727/1000000)⟩, ⟨areaIndex (2,8,9),true,(79509/500000)⟩,
   ⟨areaIndex (1,2,7),true,(111543/500000)⟩, ⟨areaIndex (1,2,4),true,(3071/10000)⟩, ⟨areaIndex (0,1,3),true,(207261/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(344903/1000000)⟩, ⟨areaIndex (2,3,8),true,(393099/1000000)⟩, ⟨areaIndex (3,5,7),false,(206009/500000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 48,[361, 44, 43, 383, 36, 381, 30],⟨areaIndex (0,8,9),true,(77873/500000)⟩⟩, .regular ⟨.polynomial 37,[39, 367, 374, 4, 382, 30, 29],⟨areaIndex (0,1,8),true,(128701/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[379, 368, 22, 31, 375, 17, 30],⟨areaIndex (1,3,8),true,(236877/1000000)⟩⟩, .regular ⟨.polynomial 41,[380, 12, 364, 32, 39, 36, 314],⟨areaIndex (1,4,9),true,(399017/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[19, 360, 13, 366, 372, 29, 317],⟨areaIndex (2,4,7),true,(3589/25000)⟩⟩, .regular ⟨.polynomial 11,[17, 363, 20, 378, 34, 25, 350],⟨areaIndex (2,4,8),true,(166223/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[18, 45, 382, 370, 35, 366, 317],⟨areaIndex (1,7,9),true,(89431/500000)⟩⟩, .regular ⟨.polynomial 15,[370, 371, 40, 367, 22, 363, 34],⟨areaIndex (5,7,9),true,(2077/12500)⟩⟩,
   .regular ⟨.polynomial 38,[6, 389, 381],⟨areaIndex (0,1,4),true,(314701/1000000)⟩⟩, .regular ⟨.polynomial 16,[15, 384, 378],⟨areaIndex (1,2,3),true,(204543/500000)⟩⟩,
   .regular ⟨.polynomial 40,[385, 3, 370],⟨areaIndex (1,3,9),true,(182431/500000)⟩⟩, .regular ⟨.polynomial 33,[384, 13, 369],⟨areaIndex (1,4,5),true,(39367/125000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(39367/125000)⟩, ⟨areaIndex (1,3,9),true,(182431/500000)⟩, ⟨areaIndex (1,2,3),true,(204543/500000)⟩,
   ⟨areaIndex (0,1,4),true,(314701/1000000)⟩, ⟨areaIndex (5,7,9),true,(2077/12500)⟩, ⟨areaIndex (1,7,9),true,(89431/500000)⟩,
   ⟨areaIndex (2,4,8),true,(166223/1000000)⟩, ⟨areaIndex (2,4,7),true,(3589/25000)⟩, ⟨areaIndex (1,4,9),true,(399017/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(236877/1000000)⟩, ⟨areaIndex (0,1,8),true,(128701/1000000)⟩, ⟨areaIndex (0,8,9),true,(77873/500000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 17,[381, 7, 374],⟨areaIndex (2,3,4),true,(8239/25000)⟩⟩, .regular ⟨.polynomial 50,[324, 23, 379],⟨areaIndex (3,5,8),false,(420901/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[8, 380, 372],⟨areaIndex (2,4,5),true,(352223/1000000)⟩⟩, .regular ⟨.polynomial 19,[381, 20, 370],⟨areaIndex (2,5,9),true,(172509/500000)⟩⟩,
   .regular ⟨.polynomial 20,[20, 376, 8],⟨areaIndex (3,5,9),true,(435887/1000000)⟩⟩, .regular ⟨.polynomial 51,[31],⟨areaIndex (0,1,3),false,(333223/500000)⟩⟩,
   .regular ⟨.polynomial 42,[9],⟨areaIndex (1,3,4),false,(685299/1000000)⟩⟩, .regular ⟨.polynomial 23,[9],⟨areaIndex (1,2,5),true,(204543/500000)⟩⟩,
   .regular ⟨.polynomial 24,[35],⟨areaIndex (3,4,5),false,(287259/1000000)⟩⟩, .regular ⟨.polynomial 25,[8],⟨areaIndex (2,4,5),false,(16761/25000)⟩⟩,
   .regular ⟨.polynomial 25,[7],⟨areaIndex (2,3,4),false,(647777/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,1,3, true⟩,[374, 17, 404, 23, 5, 13, 4],⟨areaIndex (1,3,8),false,(562923/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (1,3,8),false,(562923/1000000)⟩, ⟨areaIndex (2,3,4),false,(647777/1000000)⟩, ⟨areaIndex (2,4,5),false,(16761/25000)⟩,
   ⟨areaIndex (3,4,5),false,(287259/1000000)⟩, ⟨areaIndex (1,2,5),true,(204543/500000)⟩, ⟨areaIndex (1,3,4),false,(685299/1000000)⟩,
   ⟨areaIndex (0,1,3),false,(333223/500000)⟩, ⟨areaIndex (3,5,9),true,(435887/1000000)⟩, ⟨areaIndex (2,5,9),true,(172509/500000)⟩,
   ⟨areaIndex (2,4,5),true,(352223/1000000)⟩, ⟨areaIndex (3,5,8),false,(420901/1000000)⟩, ⟨areaIndex (2,3,4),true,(8239/25000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[372, 393, 399, 30, 4, 335],⟨areaIndex (2,5,7),false,(304547/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[373, 394, 400, 31, 13, 10, 388],⟨areaIndex (4,5,7),true,(78739/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[337, 30, 44, 395, 16, 6],⟨areaIndex (1,2,7),true,(55813/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,4,5, true⟩,[338, 31, 45, 396, 5, 6],⟨areaIndex (4,5,7),false,(431871/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[339, 47, 394, 38, 8, 404],⟨areaIndex (1,5,8),true,(2016/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,9, false⟩,[340, 48, 395, 39, 397, 13],⟨areaIndex (2,8,9),true,(39767/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, true⟩,[341, 49, 396, 40, 7, 9],⟨areaIndex (3,4,8),false,(425107/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,5,7, false⟩,[342, 50, 397, 41, 6, 35],⟨areaIndex (5,7,8),false,(52907/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,8, false⟩,[331, 56, 49, 401, 53, 8],⟨areaIndex (1,7,8),false,(507851/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,7, false⟩,[8, 49, 50, 399, 402, 44],⟨areaIndex (3,7,8),false,(265017/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[373, 389, 4, 400, 21, 397, 395],⟨areaIndex (3,4,8),true,(147559/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[374, 390, 5, 401, 50, 18],⟨areaIndex (3,5,8),true,(74153/500000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(74153/500000)⟩, ⟨areaIndex (3,4,8),true,(147559/1000000)⟩, ⟨areaIndex (3,7,8),false,(265017/1000000)⟩,
   ⟨areaIndex (1,7,8),false,(507851/1000000)⟩, ⟨areaIndex (5,7,8),false,(52907/200000)⟩, ⟨areaIndex (3,4,8),false,(425107/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(39767/250000)⟩, ⟨areaIndex (1,5,8),true,(2016/15625)⟩, ⟨areaIndex (4,5,7),false,(431871/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(55813/250000)⟩, ⟨areaIndex (4,5,7),true,(78739/500000)⟩, ⟨areaIndex (2,5,7),false,(304547/500000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[373, 392, 396, 398, 46, 30, 6],⟨areaIndex (2,7,8),true,(48953/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[374, 393, 397, 399, 1, 395, 392],⟨areaIndex (5,7,8),true,(4057/40000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(4057/40000)⟩, ⟨areaIndex (2,7,8),true,(48953/250000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(207261/1000000)⟩, ⟨areaIndex (0,1,3),false,(333223/500000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),false,(177093245907/500000000000)⟩, ⟨areaIndex (0,1,8),true,(128701/1000000)⟩, ⟨areaIndex (0,1,8),false,(398141/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(166777/500000)⟩, ⟨areaIndex (0,3,5),true,(167143/500000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,8,9),true,(77873/500000)⟩, ⟨areaIndex (1,2,3),true,(204543/500000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩,
   ⟨areaIndex (1,2,4),true,(3071/10000)⟩, ⟨areaIndex (1,2,5),true,(204543/500000)⟩, ⟨areaIndex (1,2,5),false,(387941/500000)⟩,
   ⟨areaIndex (1,2,7),true,(55813/250000)⟩, ⟨areaIndex (1,2,7),false,(127/250)⟩, ⟨areaIndex (1,3,4),true,(346807919/1000000000)⟩,
   ⟨areaIndex (1,3,4),false,(685299/1000000)⟩, ⟨areaIndex (1,3,5),true,(606061/1000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,8),true,(236877/1000000)⟩, ⟨areaIndex (1,3,8),false,(562923/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(182431/500000)⟩, ⟨areaIndex (1,4,5),true,(39367/125000)⟩, ⟨areaIndex (1,4,5),false,(135781/200000)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,9),true,(399017/1000000)⟩, ⟨areaIndex (1,4,9),false,(876067964413/1000000000000)⟩,
   ⟨areaIndex (1,5,8),true,(2016/15625)⟩, ⟨areaIndex (1,5,8),false,(17917/40000)⟩, ⟨areaIndex (1,7,8),false,(507851/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(89431/500000)⟩, ⟨areaIndex (2,3,4),false,(647777/1000000)⟩, ⟨areaIndex (2,3,5),true,(712741/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,9),false,(349047244143/1000000000000)⟩, ⟨areaIndex (2,4,5),true,(352223/1000000)⟩, ⟨areaIndex (2,4,7),true,(3589/25000)⟩,
   ⟨areaIndex (2,5,7),false,(304547/500000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(172509/500000)⟩,
   ⟨areaIndex (2,5,9),false,(360140116627/500000000000)⟩, ⟨areaIndex (2,7,8),true,(48953/250000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,9),false,(305680789197/1000000000000)⟩, ⟨areaIndex (2,8,9),true,(39767/250000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),false,(287259/1000000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(147559/1000000)⟩,
   ⟨areaIndex (3,4,8),false,(425107/1000000)⟩, ⟨areaIndex (3,4,9),true,(279/1000)⟩, ⟨areaIndex (3,4,9),false,(152608133343/250000000000)⟩,
   ⟨areaIndex (3,5,8),false,(420901/1000000)⟩, ⟨areaIndex (3,5,9),false,(787137/1000000)⟩, ⟨areaIndex (3,7,8),true,(104469/1000000)⟩,
   ⟨areaIndex (3,7,8),false,(265017/1000000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(78739/500000)⟩,
   ⟨areaIndex (4,5,7),false,(431871/1000000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(204473/1000000)⟩,
   ⟨areaIndex (4,5,9),false,(601137/1000000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(4057/40000)⟩,
   ⟨areaIndex (5,7,8),false,(52907/200000)⟩, ⟨areaIndex (5,7,9),true,(2077/12500)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩]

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
  have hsub : exported.all (state31.contains) = true := by decide +kernel
  intro e he
  exact hb32 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmmmppmpStage2
