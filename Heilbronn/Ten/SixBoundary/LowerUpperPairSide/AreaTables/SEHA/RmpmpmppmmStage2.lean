module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage SE_HA/rmpmpmppmm-2 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmpmppmmStage2

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(166423/250000)), ((21139/200000),(494029/1000000)), ((493243/1000000),(881577/1000000)), ((147567/200000),(907/1000)), ((127033/500000),(135963/200000)), ((147567/200000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((470853/1000000),(881851/1000000)), ((359199/1000000),(78549/100000)), ((21133/200000),(139359/250000)), ((191819/500000),(420933/500000)), ((71/100),(1)), ((119863/1000000),(23997/100000))]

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
   Bracket.fact (2,4,8) true, Bracket.fact (1,4,8) true, Bracket.fact (4,7,9) false,
   Bracket.fact (5,8,9) false, Bracket.fact (0,4,7) false, Bracket.fact (1,3,8) true,
   Bracket.fact (1,4,7) false, Bracket.fact (4,8,9) true, Bracket.fact (5,7,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (5,7,9),false,(623847593587/1000000000000)⟩, ⟨areaIndex (3,5,9),false,(814107/1000000)⟩, ⟨areaIndex (2,5,9),false,(62512052271/100000000000)⟩,
   ⟨areaIndex (2,3,9),false,(398887184709/1000000000000)⟩, ⟨areaIndex (2,3,5),false,(954128401/1000000000)⟩, ⟨areaIndex (1,4,5),false,(135963/200000)⟩,
   ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,2,5),false,(387941/500000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,2,3),false,(219605895679/250000000000)⟩,
   ⟨areaIndex (0,1,5),false,(434813201973/1000000000000)⟩, ⟨areaIndex (0,1,4),false,(77213156739/125000000000)⟩, ⟨areaIndex (0,1,3),false,(196226287483/250000000000)⟩,
   ⟨areaIndex (0,1,2),false,(64562305043/125000000000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(279/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,7),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(279/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(347/500)⟩, ⟨areaIndex (3,5,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(279/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(93/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(147567/200000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (1,5,9),true,(54641690203/250000000000)⟩, ⟨areaIndex (1,5,8),true,(93/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (1,3,8),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(147567/200000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(279/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩,
   ⟨areaIndex (0,3,4),true,(279/1000)⟩, ⟨areaIndex (0,2,3),true,(106168340799/250000000000)⟩, ⟨areaIndex (0,1,9),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(279/1000)⟩, ⟨areaIndex (0,1,3),true,(279/1000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (5,7,9) false false
      [((-1),[8, 13]), ((1),[5, 8]), ((1),[9, 12]), ((-1),[5, 12])] (623847593587/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (62512052271/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,9) false false
      [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3])] (398887184709/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (954128401/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (135963/200000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (787137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (219605895679/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,5) true false
      [((1),[1, 5]), ((-1),[0, 1])] (434813201973/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (77213156739/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (196226287483/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,2) true false
      [((-1),[0, 1]), ((1),[0, 2])] (64562305043/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (147567/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,5,9) false true
      [((-1),[1, 13]), ((-1),[5, 12]), ((1),[1, 5])] (54641690203/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (147567/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (106168340799/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (1,3,5) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (2,3,5) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨3,0,1,5,7⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨3,1,2,5,9⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨5,0,1,3,9⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨5,1,3,7,8⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨5,1,3,8,9⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨5,2,3,8,9⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨5,3,7,8,9⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .plucker ⟨9,1,2,3,5⟩

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 2 3 0 5 7 9

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 4 7 2 3 5 9

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 4 8 1 3 5 9

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 5 9 0 1 3 7

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 7 9 1 2 3 5

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (0,1,3,7)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (0,3,5,8)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (1,5,7,8)

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .affine (2,5,7,8)

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .affine (3,5,8,9)

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .affine (4,5,8,9)

def clause24 : Clause := [(relation24.index facts false).getD []]

def terms25 : SignedPoly := [((1),[]), ((-1),[(0,1,3)]), ((-1),[(0,3,4)])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms25 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms26 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,4,9)]), ((-1),[(4,5,9)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms27 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms27,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms28 : SignedPoly := [((1),[(1,3,8),(3,8,9)]), ((-1023/1000),[(1,3,8)]), ((-1023/1000),[(1,8,9)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 8) (b := 1) (c := 2) (d := 9) (e := 3) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms29 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms30 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation31 : Relation := .fan (0,1,3) 7

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .fan (0,1,4) 8

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .fan (0,3,4) 8

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .fan (0,3,5) 8

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .fan (1,3,8) 7

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .fan (3,5,9) 8

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .fan (5,7,9) 8

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .plucker ⟨3,5,7,8,9⟩

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .six 4 8 1 2 3 5

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .affine (1,4,5,8)

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .affine (2,3,4,7)

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .affine (2,3,5,9)

def clause42 : Clause := [(relation42.index facts true).getD []]

def terms43 : SignedPoly := [((1),[]), ((-1),[(0,1,4)]), ((-1),[(1,3,4)])]

def clause43 : Clause := [(terms43.index facts).getD []]

theorem clause43_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause43).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms43 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms43,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms44 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause44 : Clause := [(terms44.index facts).getD []]

theorem clause44_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause44).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms44 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms44,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation45 : Relation := .fan (2,3,8) 7

def clause45 : Clause := [(relation45.index facts true).getD []]

def terms46 : SignedPoly := [((-1),[(0,1,7),(0,7,9)]), ((-1023/1000),[(0,1,7)]), ((1023/1000),[(0,1,9)])]

def clause46 : Clause := [(terms46.index facts).getD []]

theorem clause46_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause46).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms46 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 0) (b := 1) (c := 2) (d := 9) (e := 7) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms46,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation47 : Relation := .fan (2,5,7) 8

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .fan (3,8,9) 7

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .six 7 9 0 2 3 5

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .affine (0,3,7,9)

def clause50 : Clause := [(relation50.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   clause25_holds S hbox hs,
   clause26_holds S hbox hs,
   clause27_holds S hbox hs,
   clause28_holds S hs,
   clause29_holds S hs,
   clause30_holds S hs,
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   clause43_holds S hbox hs,
   clause44_holds S hs,
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   clause46_holds S hs,
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[7, 43, 26],⟨areaIndex (1,5,7),false,(804171/1000000)⟩⟩, .regular ⟨.polynomial 1,[5, 37, 27],⟨areaIndex (2,5,7),false,(768129/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[62, 46, 59, 48, 16],⟨areaIndex (1,2,5),true,(49221/500000)⟩⟩, .regular ⟨.polynomial 3,[0, 38, 48, 40, 5],⟨areaIndex (1,2,3),true,(62207/500000)⟩⟩,
   .regular ⟨.polynomial 3,[1, 39, 49, 41, 13],⟨areaIndex (2,5,9),true,(22413/200000)⟩⟩, .regular ⟨.polynomial 4,[58, 48, 57, 49, 19],⟨areaIndex (3,5,7),true,(753/6250)⟩⟩,
   .regular ⟨.polynomial 5,[2, 31, 50, 41, 10],⟨areaIndex (1,3,9),true,(40603/250000)⟩⟩, .regular ⟨.polynomial 6,[64, 44, 60, 4, 14],⟨areaIndex (0,2,5),true,(97037/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[65, 33, 61, 47, 15],⟨areaIndex (0,5,9),true,(7923/62500)⟩⟩, .regular ⟨.polynomial 8,[53, 27, 49, 3, 8],⟨areaIndex (3,5,8),true,(99261/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[54, 26, 49, 0, 11],⟨areaIndex (1,5,8),true,(13867/125000)⟩⟩, .regular ⟨.polynomial 10,[48, 29, 44, 5, 9],⟨areaIndex (3,5,8),true,(103919/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(103919/1000000)⟩, ⟨areaIndex (1,5,8),true,(13867/125000)⟩, ⟨areaIndex (3,5,8),true,(99261/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(7923/62500)⟩, ⟨areaIndex (0,2,5),true,(97037/1000000)⟩, ⟨areaIndex (1,3,9),true,(40603/250000)⟩,
   ⟨areaIndex (3,5,7),true,(753/6250)⟩, ⟨areaIndex (2,5,9),true,(22413/200000)⟩, ⟨areaIndex (1,2,3),true,(62207/500000)⟩,
   ⟨areaIndex (1,2,5),true,(49221/500000)⟩, ⟨areaIndex (2,5,7),false,(768129/1000000)⟩, ⟨areaIndex (1,5,7),false,(804171/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[49, 28, 7, 0, 13],⟨areaIndex (2,5,8),true,(98591/1000000)⟩⟩, .regular ⟨.polynomial 12,[7, 29, 38, 31, 13],⟨areaIndex (3,5,8),true,(60709/500000)⟩⟩,
   .regular ⟨.polynomial 13,[59, 39, 53, 49, 20],⟨areaIndex (2,5,9),true,(60281/500000)⟩⟩, .regular ⟨.polynomial 14,[64, 50, 32, 70, 6, 51, 19],⟨areaIndex (0,7,9),true,(16373/100000)⟩⟩,
   .regular ⟨.polynomial 15,[53, 35, 1, 45, 51, 37, 17],⟨areaIndex (2,4,7),true,(108683/1000000)⟩⟩, .regular ⟨.polynomial 16,[42, 58, 56, 45, 10, 37, 24],⟨areaIndex (4,8,9),true,(20193/200000)⟩⟩,
   .regular ⟨.polynomial 17,[77, 35, 61, 9, 70, 57, 19],⟨areaIndex (0,1,7),true,(16883/125000)⟩⟩, .regular ⟨.polynomial 18,[15, 36, 63, 50, 16, 42, 23],⟨areaIndex (1,7,9),true,(117893/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[1, 72, 63],⟨areaIndex (0,1,3),true,(40133/125000)⟩⟩, .regular ⟨.polynomial 20,[72, 69, 7],⟨areaIndex (0,3,5),true,(153709/500000)⟩⟩,
   .regular ⟨.polynomial 21,[11, 60, 40],⟨areaIndex (1,5,7),true,(37117/125000)⟩⟩, .regular ⟨.polynomial 22,[10, 55, 41],⟨areaIndex (2,5,7),true,(284591/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(284591/1000000)⟩, ⟨areaIndex (1,5,7),true,(37117/125000)⟩, ⟨areaIndex (0,3,5),true,(153709/500000)⟩,
   ⟨areaIndex (0,1,3),true,(40133/125000)⟩, ⟨areaIndex (1,7,9),true,(117893/1000000)⟩, ⟨areaIndex (0,1,7),true,(16883/125000)⟩,
   ⟨areaIndex (4,8,9),true,(20193/200000)⟩, ⟨areaIndex (2,4,7),true,(108683/1000000)⟩, ⟨areaIndex (0,7,9),true,(16373/100000)⟩,
   ⟨areaIndex (2,5,9),true,(60281/500000)⟩, ⟨areaIndex (3,5,8),true,(60709/500000)⟩, ⟨areaIndex (2,5,8),true,(98591/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[10, 25, 40],⟨areaIndex (3,8,9),false,(599689/1000000)⟩⟩, .regular ⟨.polynomial 24,[45, 7, 41],⟨areaIndex (4,5,9),true,(57393/200000)⟩⟩,
   .regular ⟨.polynomial 25,[80],⟨areaIndex (0,1,3),false,(721/1000)⟩⟩, .regular ⟨.polynomial 26,[1],⟨areaIndex (3,4,9),false,(148293/250000)⟩⟩,
   .regular ⟨.polynomial 26,[55],⟨areaIndex (4,5,9),false,(601137/1000000)⟩⟩, .regular ⟨.polynomial 27,[59],⟨areaIndex (3,5,9),false,(787137/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[55],⟨areaIndex (3,4,5),false,(186137/1000000)⟩⟩, .support 28 ⟨areaIndex (1,3,8), areaIndex (3,8,9), areaIndex (1,8,9), (1023/1000)⟩ [73, 6] ⟨areaIndex (1,8,9),true,(14431/125000)⟩,
   .regular ⟨.polynomial 29,[28],⟨areaIndex (1,2,5),true,(62207/500000)⟩⟩, .regular ⟨.polynomial 30,[63],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,5, false⟩,[7, 77, 86, 15, 26, 1, 0],⟨areaIndex (2,5,7),false,(644453/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[8, 78, 87, 16, 13, 79],⟨areaIndex (3,5,7),true,(16853/125000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(16853/125000)⟩, ⟨areaIndex (2,5,7),false,(644453/1000000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (1,2,5),true,(62207/500000)⟩, ⟨areaIndex (1,8,9),true,(14431/125000)⟩, ⟨areaIndex (3,4,5),false,(186137/1000000)⟩,
   ⟨areaIndex (3,5,9),false,(787137/1000000)⟩, ⟨areaIndex (4,5,9),false,(601137/1000000)⟩, ⟨areaIndex (3,4,9),false,(148293/250000)⟩,
   ⟨areaIndex (0,1,3),false,(721/1000)⟩, ⟨areaIndex (4,5,9),true,(57393/200000)⟩, ⟨areaIndex (3,8,9),false,(599689/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 7,5,9, true⟩,[9, 79, 88, 17, 27, 75, 6],⟨areaIndex (5,7,9),false,(134883/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[47, 60, 21, 89, 97, 33, 82],⟨areaIndex (1,2,7),true,(49767/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[45, 2, 15, 81, 83, 73, 23],⟨areaIndex (2,7,9),true,(23897/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[44, 59, 28, 80, 1, 22, 15],⟨areaIndex (2,7,8),true,(126343/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,7,9, true⟩,[45, 60, 29, 81, 20, 59, 57],⟨areaIndex (7,8,9),true,(2437/20000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[6, 59, 1, 28, 78, 5],⟨areaIndex (3,5,8),true,(127101/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,1,8, true⟩,[14, 61, 65, 71, 84, 83, 10],⟨areaIndex (1,7,8),true,(125681/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,0,1, false⟩,[13, 60, 66, 7, 22, 100, 99],⟨areaIndex (0,1,7),true,(173837/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[14, 61, 67, 8, 40, 11, 89],⟨areaIndex (1,2,7),true,(53923/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,3,9, false⟩,[15, 61, 67, 3, 15],⟨areaIndex (3,8,9),false,(141759/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,4,5, false⟩,[0, 5, 69, 70, 76, 66, 20],⟨areaIndex (4,5,7),true,(31203/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,1, false⟩,[18, 63, 29, 67, 105, 104, 103],⟨areaIndex (0,1,8),true,(4871/40000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(4871/40000)⟩, ⟨areaIndex (4,5,7),true,(31203/250000)⟩, ⟨areaIndex (3,8,9),false,(141759/250000)⟩,
   ⟨areaIndex (1,2,7),true,(53923/500000)⟩, ⟨areaIndex (0,1,7),true,(173837/1000000)⟩, ⟨areaIndex (1,7,8),true,(125681/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(127101/1000000)⟩, ⟨areaIndex (7,8,9),true,(2437/20000)⟩, ⟨areaIndex (2,7,8),true,(126343/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(23897/250000)⟩, ⟨areaIndex (1,2,7),true,(49767/500000)⟩, ⟨areaIndex (5,7,9),false,(134883/250000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(5,9,7), 8,3,4, false⟩,[11, 7, 64, 66, 78, 77, 75],⟨areaIndex (3,4,8),true,(125061/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,3,5, false⟩,[12, 8, 65, 67, 13, 74],⟨areaIndex (3,5,8),true,(28573/200000)⟩⟩,
   .regular ⟨.polynomial 31,[6, 102, 93],⟨areaIndex (0,1,3),true,(359837/1000000)⟩⟩, .regular ⟨.polynomial 32,[3, 101, 92],⟨areaIndex (0,1,4),true,(12311/40000)⟩⟩,
   .regular ⟨.polynomial 33,[103, 102, 3],⟨areaIndex (0,3,4),true,(311061/1000000)⟩⟩, .regular ⟨.polynomial 34,[104, 101, 3],⟨areaIndex (0,3,5),true,(65773/200000)⟩⟩,
   .regular ⟨.polynomial 35,[97, 11, 78],⟨areaIndex (1,3,8),true,(311681/1000000)⟩⟩, .regular ⟨.polynomial 36,[25, 5, 71],⟨areaIndex (3,8,9),false,(68909/125000)⟩⟩,
   .regular ⟨.polynomial 37,[74, 72, 15],⟨areaIndex (5,7,9),true,(6157/20000)⟩⟩, .regular ⟨.polynomial 3,[24, 92, 102, 94, 59],⟨areaIndex (1,2,3),true,(128277/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[0, 83, 102, 93, 24],⟨areaIndex (1,3,9),true,(86903/500000)⟩⟩, .regular ⟨.polynomial 38,[9, 82, 84, 83, 3],⟨areaIndex (3,5,7),true,(141179/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(141179/1000000)⟩, ⟨areaIndex (1,3,9),true,(86903/500000)⟩, ⟨areaIndex (1,2,3),true,(128277/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(6157/20000)⟩, ⟨areaIndex (3,8,9),false,(68909/125000)⟩, ⟨areaIndex (1,3,8),true,(311681/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(65773/200000)⟩, ⟨areaIndex (0,3,4),true,(311061/1000000)⟩, ⟨areaIndex (0,1,4),true,(12311/40000)⟩,
   ⟨areaIndex (0,1,3),true,(359837/1000000)⟩, ⟨areaIndex (3,5,8),true,(28573/200000)⟩, ⟨areaIndex (3,4,8),true,(125061/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 7,[117, 85, 6, 99, 67],⟨areaIndex (0,5,9),true,(5511/40000)⟩⟩, .regular ⟨.polynomial 9,[105, 77, 100, 11, 31],⟨areaIndex (1,5,8),true,(31711/250000)⟩⟩,
   .regular ⟨.polynomial 11,[99, 78, 47, 12, 32],⟨areaIndex (2,5,8),true,(1704/15625)⟩⟩, .regular ⟨.polynomial 12,[3, 79, 88, 81, 26],⟨areaIndex (3,5,8),true,(143961/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[101, 83, 49, 93, 99, 17, 34],⟨areaIndex (2,4,7),true,(23233/200000)⟩⟩, .regular ⟨.polynomial 39,[7, 85, 102, 106, 32, 16, 72],⟨areaIndex (2,4,8),true,(97061/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[91, 107, 105, 17, 7, 86, 73],⟨areaIndex (4,8,9),true,(13639/125000)⟩⟩, .regular ⟨.polynomial 17,[16, 10, 110, 6, 119, 106, 37],⟨areaIndex (0,1,7),true,(91417/500000)⟩⟩,
   .regular ⟨.polynomial 18,[10, 11, 112, 29, 35, 91, 34],⟨areaIndex (1,7,9),true,(26811/200000)⟩⟩, .regular ⟨.polynomial 19,[1, 121, 112],⟨areaIndex (0,1,3),true,(184417/500000)⟩⟩,
   .regular ⟨.polynomial 20,[121, 118, 6],⟨areaIndex (0,3,5),true,(329961/1000000)⟩⟩, .regular ⟨.polynomial 40,[112, 9, 91],⟨areaIndex (1,4,5),true,(78211/250000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(78211/250000)⟩, ⟨areaIndex (0,3,5),true,(329961/1000000)⟩, ⟨areaIndex (0,1,3),true,(184417/500000)⟩,
   ⟨areaIndex (1,7,9),true,(26811/200000)⟩, ⟨areaIndex (0,1,7),true,(91417/500000)⟩, ⟨areaIndex (4,8,9),true,(13639/125000)⟩,
   ⟨areaIndex (2,4,8),true,(97061/1000000)⟩, ⟨areaIndex (2,4,7),true,(23233/200000)⟩, ⟨areaIndex (3,5,8),true,(143961/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(1704/15625)⟩, ⟨areaIndex (1,5,8),true,(31711/250000)⟩, ⟨areaIndex (0,5,9),true,(5511/40000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 41,[108, 7, 101],⟨areaIndex (2,3,4),true,(60433/200000)⟩⟩, .regular ⟨.polynomial 42,[39, 76, 98],⟨areaIndex (2,5,9),false,(38243/62500)⟩⟩,
   .regular ⟨.polynomial 22,[11, 34, 92],⟨areaIndex (2,5,7),true,(328399/1000000)⟩⟩, .regular ⟨.polynomial 23,[11, 45, 91],⟨areaIndex (3,8,9),false,(17193/31250)⟩⟩,
   .regular ⟨.polynomial 24,[96, 9, 92],⟨areaIndex (4,5,9),true,(36889/125000)⟩⟩, .regular ⟨.polynomial 25,[24],⟨areaIndex (0,1,3),false,(688939/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[26],⟨areaIndex (1,3,4),false,(27689/40000)⟩⟩, .regular ⟨.polynomial 26,[2],⟨areaIndex (3,4,9),false,(23401/40000)⟩⟩,
   .support 28 ⟨areaIndex (1,3,8), areaIndex (3,8,9), areaIndex (1,8,9), (1023/1000)⟩ [25, 4] ⟨areaIndex (1,8,9),true,(18007/125000)⟩, .regular ⟨.polynomial 29,[23],⟨areaIndex (1,2,5),true,(128277/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[9],⟨areaIndex (2,4,5),false,(139567/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[5, 126, 135, 15, 12, 127],⟨areaIndex (3,5,7),true,(144141/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(144141/1000000)⟩, ⟨areaIndex (2,4,5),false,(139567/200000)⟩, ⟨areaIndex (1,2,5),true,(128277/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(18007/125000)⟩, ⟨areaIndex (3,4,9),false,(23401/40000)⟩, ⟨areaIndex (1,3,4),false,(27689/40000)⟩,
   ⟨areaIndex (0,1,3),false,(688939/1000000)⟩, ⟨areaIndex (4,5,9),true,(36889/125000)⟩, ⟨areaIndex (3,8,9),false,(17193/31250)⟩,
   ⟨areaIndex (2,5,7),true,(328399/1000000)⟩, ⟨areaIndex (2,5,9),false,(38243/62500)⟩, ⟨areaIndex (2,3,4),true,(60433/200000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 7,5,9, true⟩,[6, 127, 136, 16, 23, 123, 54],⟨areaIndex (5,7,9),false,(526523/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,1,3, true⟩,[98, 126, 135, 37, 7, 6],⟨areaIndex (1,3,8),false,(587511/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,4,5, false⟩,[0, 110, 43, 129, 14, 116, 106],⟨areaIndex (4,5,7),true,(639/5000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[92, 107, 25, 128, 42, 22, 12],⟨areaIndex (2,7,8),true,(13957/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,7,9, true⟩,[93, 108, 26, 129, 19, 107, 31],⟨areaIndex (7,8,9),true,(16001/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[6, 109, 26, 23, 149, 37, 146],⟨areaIndex (0,1,8),true,(31641/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,1,8, true⟩,[10, 109, 113, 119, 35, 131, 9],⟨areaIndex (1,7,8),true,(135879/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,0,1, false⟩,[61, 34, 114, 7, 21, 148, 147],⟨areaIndex (0,1,7),true,(100439/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[62, 35, 115, 8, 34, 10, 137],⟨areaIndex (1,2,7),true,(27741/250000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,3,4, false⟩,[8, 4, 109, 111, 123, 122, 120],⟨areaIndex (3,4,8),true,(125853/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,7), 8,3,5, false⟩,[9, 5, 110, 112, 10, 119],⟨areaIndex (3,5,8),true,(148041/1000000)⟩⟩, .regular ⟨.polynomial 31,[3, 147, 138],⟨areaIndex (0,1,3),true,(193439/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(193439/500000)⟩, ⟨areaIndex (3,5,8),true,(148041/1000000)⟩, ⟨areaIndex (3,4,8),true,(125853/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(27741/250000)⟩, ⟨areaIndex (0,1,7),true,(100439/500000)⟩, ⟨areaIndex (1,7,8),true,(135879/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(31641/250000)⟩, ⟨areaIndex (7,8,9),true,(16001/125000)⟩, ⟨areaIndex (2,7,8),true,(13957/100000)⟩,
   ⟨areaIndex (4,5,7),true,(639/5000)⟩, ⟨areaIndex (1,3,8),false,(587511/1000000)⟩, ⟨areaIndex (5,7,9),false,(526523/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 32,[6, 146, 137],⟨areaIndex (0,1,4),true,(78141/250000)⟩⟩, .regular ⟨.polynomial 33,[148, 147, 3],⟨areaIndex (0,3,4),true,(311853/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[149, 146, 3],⟨areaIndex (0,3,5),true,(334041/1000000)⟩⟩, .regular ⟨.polynomial 35,[142, 8, 123],⟨areaIndex (1,3,8),true,(321879/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[136, 12, 124],⟨areaIndex (2,3,8),true,(32557/100000)⟩⟩, .regular ⟨.polynomial 37,[119, 117, 12],⟨areaIndex (5,7,9),true,(39251/125000)⟩⟩,
   .regular ⟨.polynomial 3,[20, 137, 147, 139, 28],⟨areaIndex (1,2,3),true,(131639/1000000)⟩⟩, .regular ⟨.polynomial 4,[4, 146, 155, 147, 25],⟨areaIndex (3,5,7),true,(36173/250000)⟩⟩,
   .regular ⟨.polynomial 5,[1, 129, 148, 139, 70],⟨areaIndex (1,3,9),true,(176379/1000000)⟩⟩, .regular ⟨.polynomial 7,[162, 130, 6, 144, 112],⟨areaIndex (0,5,9),true,(138917/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[150, 122, 145, 11, 76],⟨areaIndex (1,5,8),true,(128281/1000000)⟩⟩, .regular ⟨.polynomial 11,[144, 123, 92, 12, 77],⟨areaIndex (2,5,8),true,(109849/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(109849/1000000)⟩, ⟨areaIndex (1,5,8),true,(128281/1000000)⟩, ⟨areaIndex (0,5,9),true,(138917/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(176379/1000000)⟩, ⟨areaIndex (3,5,7),true,(36173/250000)⟩, ⟨areaIndex (1,2,3),true,(131639/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(39251/125000)⟩, ⟨areaIndex (2,3,8),true,(32557/100000)⟩, ⟨areaIndex (1,3,8),true,(321879/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(334041/1000000)⟩, ⟨areaIndex (0,3,4),true,(311853/1000000)⟩, ⟨areaIndex (0,1,4),true,(78141/250000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 12,[4, 124, 133, 126, 23],⟨areaIndex (3,5,8),true,(74069/500000)⟩⟩, .regular ⟨.polynomial 15,[146, 128, 94, 138, 144, 22, 79],⟨areaIndex (2,4,7),true,(58259/500000)⟩⟩,
   .regular ⟨.polynomial 16,[135, 151, 149, 16, 5, 130, 117],⟨areaIndex (4,8,9),true,(109529/1000000)⟩⟩, .regular ⟨.polynomial 18,[8, 9, 155, 72, 29, 134, 77],⟨areaIndex (1,7,9),true,(68243/500000)⟩⟩,
   .regular ⟨.polynomial 20,[163, 160, 3],⟨areaIndex (0,3,5),true,(167069/500000)⟩⟩, .regular ⟨.polynomial 40,[154, 6, 133],⟨areaIndex (1,4,5),true,(314281/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[6, 26, 132],⟨areaIndex (2,5,7),true,(342419/1000000)⟩⟩, .regular ⟨.polynomial 23,[6, 85, 131],⟨areaIndex (3,8,9),false,(545999/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[136, 5, 132],⟨areaIndex (4,5,9),true,(295529/1000000)⟩⟩, .regular ⟨.polynomial 25,[19],⟨areaIndex (0,1,3),false,(688147/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[22],⟨areaIndex (0,3,4),false,(306561/500000)⟩⟩, .regular ⟨.polynomial 43,[22],⟨areaIndex (1,3,4),false,(171859/250000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,3,4),false,(171859/250000)⟩, ⟨areaIndex (0,3,4),false,(306561/500000)⟩, ⟨areaIndex (0,1,3),false,(688147/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(295529/1000000)⟩, ⟨areaIndex (3,8,9),false,(545999/1000000)⟩, ⟨areaIndex (2,5,7),true,(342419/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(314281/1000000)⟩, ⟨areaIndex (0,3,5),true,(167069/500000)⟩, ⟨areaIndex (1,7,9),true,(68243/500000)⟩,
   ⟨areaIndex (4,8,9),true,(109529/1000000)⟩, ⟨areaIndex (2,4,7),true,(58259/500000)⟩, ⟨areaIndex (3,5,8),true,(74069/500000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 26,[3],⟨areaIndex (3,4,9),false,(18269/31250)⟩⟩, .support 28 ⟨areaIndex (1,3,8), areaIndex (3,8,9), areaIndex (1,8,9), (1023/1000)⟩ [21, 5] ⟨areaIndex (1,8,9),true,(37521/250000)⟩,
   .regular ⟨.polynomial 29,[19],⟨areaIndex (1,2,5),true,(131639/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,9, true⟩,[5, 166, 175, 31, 179, 133],⟨areaIndex (0,7,9),false,(561813/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[6, 167, 176, 32, 11, 168],⟨areaIndex (3,5,7),true,(18109/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,5,9, true⟩,[7, 168, 177, 33, 19, 164, 95],⟨areaIndex (5,7,9),false,(526069/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,3, true⟩,[7, 32, 176, 177, 8, 6],⟨areaIndex (1,3,8),false,(29183/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,4,5, false⟩,[0, 151, 36, 170, 13, 157, 147],⟨areaIndex (4,5,7),true,(64129/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[133, 148, 21, 169, 35, 18, 13],⟨areaIndex (2,7,8),true,(5747/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,7,9, true⟩,[134, 149, 22, 170, 17, 148, 27],⟨areaIndex (7,8,9),true,(129183/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[96, 21, 22, 29, 190, 34, 187],⟨areaIndex (0,1,8),true,(8037/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,1,8, true⟩,[10, 150, 154, 160, 31, 172, 9],⟨areaIndex (1,7,8),true,(138491/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(138491/1000000)⟩, ⟨areaIndex (0,1,8),true,(8037/62500)⟩, ⟨areaIndex (7,8,9),true,(129183/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(5747/40000)⟩, ⟨areaIndex (4,5,7),true,(64129/500000)⟩, ⟨areaIndex (1,3,8),false,(29183/50000)⟩,
   ⟨areaIndex (5,7,9),false,(526069/1000000)⟩, ⟨areaIndex (3,5,7),true,(18109/125000)⟩, ⟨areaIndex (0,7,9),false,(561813/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(131639/1000000)⟩, ⟨areaIndex (1,8,9),true,(37521/250000)⟩, ⟨areaIndex (3,4,9),false,(18269/31250)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 7,0,1, false⟩,[102, 30, 155, 7, 36, 189, 188],⟨areaIndex (0,1,7),true,(42047/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[103, 31, 156, 8, 30, 10, 178],⟨areaIndex (1,2,7),true,(112979/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,7), 8,3,4, false⟩,[8, 4, 150, 152, 164, 163, 161],⟨areaIndex (3,4,8),true,(125881/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,3,5, false⟩,[9, 5, 151, 153, 10, 160],⟨areaIndex (3,5,8),true,(74149/500000)⟩⟩,
   .regular ⟨.polynomial 31,[3, 188, 179],⟨areaIndex (0,1,3),true,(79247/200000)⟩⟩, .regular ⟨.polynomial 32,[6, 187, 178],⟨areaIndex (0,1,4),true,(9831/31250)⟩⟩,
   .regular ⟨.polynomial 33,[189, 188, 3],⟨areaIndex (0,3,4),true,(311881/1000000)⟩⟩, .regular ⟨.polynomial 34,[190, 187, 3],⟨areaIndex (0,3,5),true,(167149/500000)⟩⟩,
   .regular ⟨.polynomial 35,[183, 8, 164],⟨areaIndex (1,3,8),true,(324491/1000000)⟩⟩, .regular ⟨.polynomial 45,[177, 12, 165],⟨areaIndex (2,3,8),true,(13187/40000)⟩⟩,
   .regular ⟨.polynomial 37,[160, 158, 12],⟨areaIndex (5,7,9),true,(315183/1000000)⟩⟩, .regular ⟨.polynomial 3,[20, 178, 188, 180, 69],⟨areaIndex (1,2,3),true,(2643/20000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(2643/20000)⟩, ⟨areaIndex (5,7,9),true,(315183/1000000)⟩, ⟨areaIndex (2,3,8),true,(13187/40000)⟩,
   ⟨areaIndex (1,3,8),true,(324491/1000000)⟩, ⟨areaIndex (0,3,5),true,(167149/500000)⟩, ⟨areaIndex (0,3,4),true,(311881/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(9831/31250)⟩, ⟨areaIndex (0,1,3),true,(79247/200000)⟩, ⟨areaIndex (3,5,8),true,(74149/500000)⟩,
   ⟨areaIndex (3,4,8),true,(125881/1000000)⟩, ⟨areaIndex (1,2,7),true,(112979/1000000)⟩, ⟨areaIndex (0,1,7),true,(42047/200000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 4,[4, 187, 196, 188, 26],⟨areaIndex (3,5,7),true,(144893/1000000)⟩⟩, .regular ⟨.polynomial 5,[1, 170, 189, 180, 111],⟨areaIndex (1,3,9),true,(17677/100000)⟩⟩,
   .regular ⟨.polynomial 7,[203, 171, 6, 185, 153],⟨areaIndex (0,5,9),true,(69487/500000)⟩⟩, .regular ⟨.polynomial 9,[191, 163, 186, 11, 117],⟨areaIndex (1,5,8),true,(128353/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[185, 164, 133, 12, 118],⟨areaIndex (2,5,8),true,(109889/1000000)⟩⟩, .regular ⟨.polynomial 12,[4, 165, 174, 167, 23],⟨areaIndex (3,5,8),true,(148301/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[187, 169, 135, 179, 185, 22, 120],⟨areaIndex (2,4,7),true,(29143/250000)⟩⟩, .regular ⟨.polynomial 16,[176, 192, 190, 16, 5, 171, 158],⟨areaIndex (4,8,9),true,(27393/250000)⟩⟩,
   .regular ⟨.polynomial 18,[8, 9, 196, 113, 29, 175, 118],⟨areaIndex (1,7,9),true,(137179/1000000)⟩⟩, .regular ⟨.polynomial 20,[204, 201, 3],⟨areaIndex (0,3,5),true,(334301/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[195, 6, 174],⟨areaIndex (1,4,5),true,(314353/1000000)⟩⟩, .regular ⟨.polynomial 22,[6, 26, 173],⟨areaIndex (2,5,7),true,(86641/250000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(86641/250000)⟩, ⟨areaIndex (1,4,5),true,(314353/1000000)⟩, ⟨areaIndex (0,3,5),true,(334301/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(137179/1000000)⟩, ⟨areaIndex (4,8,9),true,(27393/250000)⟩, ⟨areaIndex (2,4,7),true,(29143/250000)⟩,
   ⟨areaIndex (3,5,8),true,(148301/1000000)⟩, ⟨areaIndex (2,5,8),true,(109889/1000000)⟩, ⟨areaIndex (1,5,8),true,(128353/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(69487/500000)⟩, ⟨areaIndex (1,3,9),true,(17677/100000)⟩, ⟨areaIndex (3,5,7),true,(144893/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 23,[6, 126, 172],⟨areaIndex (3,8,9),false,(136459/250000)⟩⟩, .regular ⟨.polynomial 24,[177, 5, 173],⟨areaIndex (4,5,9),true,(73893/250000)⟩⟩,
   .regular ⟨.polynomial 25,[19],⟨areaIndex (0,1,3),false,(688119/1000000)⟩⟩, .regular ⟨.polynomial 25,[22],⟨areaIndex (0,3,4),false,(120753/200000)⟩⟩,
   .regular ⟨.polynomial 43,[22],⟨areaIndex (1,3,4),false,(21419/31250)⟩⟩, .regular ⟨.polynomial 26,[3],⟨areaIndex (3,4,9),false,(116913/200000)⟩⟩,
   .support 46 ⟨areaIndex (0,1,7), areaIndex (0,7,9), areaIndex (0,1,9), (1023/1000)⟩ [29, 38] ⟨areaIndex (0,1,9),true,(94777/1000000)⟩, .support 28 ⟨areaIndex (1,3,8), areaIndex (3,8,9), areaIndex (1,8,9), (1023/1000)⟩ [22, 6] ⟨areaIndex (1,8,9),true,(75677/500000)⟩,
   .regular ⟨.polynomial 29,[20],⟨areaIndex (1,2,5),true,(2643/20000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,9, true⟩,[6, 208, 217, 32, 2, 175],⟨areaIndex (0,7,9),false,(140391/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[7, 209, 218, 33, 12, 210],⟨areaIndex (3,5,7),true,(1449/10000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,5,9, true⟩,[8, 210, 219, 34, 20, 206, 137],⟨areaIndex (5,7,9),false,(526051/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (5,7,9),false,(526051/1000000)⟩, ⟨areaIndex (3,5,7),true,(1449/10000)⟩, ⟨areaIndex (0,7,9),false,(140391/250000)⟩,
   ⟨areaIndex (1,2,5),true,(2643/20000)⟩, ⟨areaIndex (1,8,9),true,(75677/500000)⟩, ⟨areaIndex (0,1,9),true,(94777/1000000)⟩,
   ⟨areaIndex (3,4,9),false,(116913/200000)⟩, ⟨areaIndex (1,3,4),false,(21419/31250)⟩, ⟨areaIndex (0,3,4),false,(120753/200000)⟩,
   ⟨areaIndex (0,1,3),false,(688119/1000000)⟩, ⟨areaIndex (4,5,9),true,(73893/250000)⟩, ⟨areaIndex (3,8,9),false,(136459/250000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,1,3, true⟩,[8, 33, 218, 219, 9, 7],⟨areaIndex (1,3,8),false,(581709/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,4,5, false⟩,[0, 193, 37, 212, 14, 199, 189],⟨areaIndex (4,5,7),true,(32097/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[175, 190, 22, 211, 36, 19, 14],⟨areaIndex (2,7,8),true,(36403/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,7,9, true⟩,[176, 191, 23, 212, 18, 190, 28],⟨areaIndex (7,8,9),true,(64719/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[138, 22, 23, 30, 232, 35, 229],⟨areaIndex (0,1,8),true,(64869/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,1,8, true⟩,[11, 192, 196, 202, 32, 214, 9],⟨areaIndex (1,7,8),true,(17389/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,0,1, false⟩,[144, 31, 197, 7, 37, 231, 11],⟨areaIndex (0,1,7),true,(214747/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[145, 32, 198, 8, 31, 10, 220],⟨areaIndex (1,2,7),true,(113301/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,7), 8,3,4, false⟩,[8, 4, 192, 194, 206, 205, 203],⟨areaIndex (3,4,8),true,(62941/500000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,3,5, false⟩,[9, 5, 193, 195, 10, 202],⟨areaIndex (3,5,8),true,(37077/250000)⟩⟩,
   .regular ⟨.polynomial 31,[3, 230, 221],⟨areaIndex (0,1,3),true,(400747/1000000)⟩⟩, .regular ⟨.polynomial 32,[6, 229, 220],⟨areaIndex (0,1,4),true,(157869/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(157869/500000)⟩, ⟨areaIndex (0,1,3),true,(400747/1000000)⟩, ⟨areaIndex (3,5,8),true,(37077/250000)⟩,
   ⟨areaIndex (3,4,8),true,(62941/500000)⟩, ⟨areaIndex (1,2,7),true,(113301/1000000)⟩, ⟨areaIndex (0,1,7),true,(214747/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(17389/125000)⟩, ⟨areaIndex (0,1,8),true,(64869/500000)⟩, ⟨areaIndex (7,8,9),true,(64719/500000)⟩,
   ⟨areaIndex (2,7,8),true,(36403/250000)⟩, ⟨areaIndex (4,5,7),true,(32097/250000)⟩, ⟨areaIndex (1,3,8),false,(581709/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 33,[231, 230, 3],⟨areaIndex (0,3,4),true,(155941/500000)⟩⟩, .regular ⟨.polynomial 34,[232, 229, 3],⟨areaIndex (0,3,5),true,(83577/250000)⟩⟩,
   .regular ⟨.polynomial 35,[225, 8, 206],⟨areaIndex (1,3,8),true,(40639/125000)⟩⟩, .regular ⟨.polynomial 45,[219, 12, 207],⟨areaIndex (2,3,8),true,(82903/250000)⟩⟩,
   .regular ⟨.polynomial 36,[154, 6, 200],⟨areaIndex (3,8,9),false,(545829/1000000)⟩⟩, .regular ⟨.polynomial 37,[203, 201, 13],⟨areaIndex (5,7,9),true,(157719/500000)⟩⟩,
   .regular ⟨.polynomial 3,[21, 221, 231, 223, 112],⟨areaIndex (1,2,3),true,(132227/1000000)⟩⟩, .regular ⟨.polynomial 4,[5, 230, 239, 231, 28],⟨areaIndex (3,5,7),true,(144901/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[1, 213, 232, 223, 154],⟨areaIndex (1,3,9),true,(176829/1000000)⟩⟩, .regular ⟨.polynomial 7,[246, 214, 7, 228, 196],⟨areaIndex (0,5,9),true,(4343/31250)⟩⟩,
   .regular ⟨.polynomial 9,[234, 206, 229, 12, 160],⟨areaIndex (1,5,8),true,(32089/250000)⟩⟩, .regular ⟨.polynomial 11,[228, 207, 176, 13, 161],⟨areaIndex (2,5,8),true,(10989/100000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(10989/100000)⟩, ⟨areaIndex (1,5,8),true,(32089/250000)⟩, ⟨areaIndex (0,5,9),true,(4343/31250)⟩,
   ⟨areaIndex (1,3,9),true,(176829/1000000)⟩, ⟨areaIndex (3,5,7),true,(144901/1000000)⟩, ⟨areaIndex (1,2,3),true,(132227/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(157719/500000)⟩, ⟨areaIndex (3,8,9),false,(545829/1000000)⟩, ⟨areaIndex (2,3,8),true,(82903/250000)⟩,
   ⟨areaIndex (1,3,8),true,(40639/125000)⟩, ⟨areaIndex (0,3,5),true,(83577/250000)⟩, ⟨areaIndex (0,3,4),true,(155941/500000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 15,[229, 211, 177, 221, 227, 22, 162],⟨areaIndex (2,4,7),true,(29147/250000)⟩⟩, .regular ⟨.polynomial 16,[218, 234, 232, 16, 4, 213, 200],⟨areaIndex (4,8,9),true,(109577/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[7, 8, 238, 155, 29, 217, 160],⟨areaIndex (1,7,9),true,(8581/62500)⟩⟩, .regular ⟨.polynomial 40,[236, 4, 215],⟨areaIndex (1,4,5),true,(78589/250000)⟩⟩,
   .regular ⟨.polynomial 22,[4, 25, 214],⟨areaIndex (2,5,7),true,(174251/500000)⟩⟩, .regular ⟨.polynomial 24,[217, 3, 213],⟨areaIndex (4,5,9),true,(295577/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[17],⟨areaIndex (0,1,3),false,(344059/500000)⟩⟩, .regular ⟨.polynomial 25,[20],⟨areaIndex (0,3,4),false,(599253/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[20],⟨areaIndex (1,3,4),false,(342131/500000)⟩⟩, .regular ⟨.polynomial 26,[3],⟨areaIndex (3,4,9),false,(7307/12500)⟩⟩,
   .support 46 ⟨areaIndex (0,1,7), areaIndex (0,7,9), areaIndex (0,1,9), (1023/1000)⟩ [27, 36] ⟨areaIndex (0,1,9),true,(3027/31250)⟩, .support 28 ⟨areaIndex (1,3,8), areaIndex (3,8,9), areaIndex (1,8,9), (1023/1000)⟩ [20, 18] ⟨areaIndex (1,8,9),true,(75823/500000)⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(75823/500000)⟩, ⟨areaIndex (0,1,9),true,(3027/31250)⟩, ⟨areaIndex (3,4,9),false,(7307/12500)⟩,
   ⟨areaIndex (1,3,4),false,(342131/500000)⟩, ⟨areaIndex (0,3,4),false,(599253/1000000)⟩, ⟨areaIndex (0,1,3),false,(344059/500000)⟩,
   ⟨areaIndex (4,5,9),true,(295577/1000000)⟩, ⟨areaIndex (2,5,7),true,(174251/500000)⟩, ⟨areaIndex (1,4,5),true,(78589/250000)⟩,
   ⟨areaIndex (1,7,9),true,(8581/62500)⟩, ⟨areaIndex (4,8,9),true,(109577/1000000)⟩, ⟨areaIndex (2,4,7),true,(29147/250000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 29,[17],⟨areaIndex (1,2,5),true,(132227/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,1, true⟩,[6, 248, 257, 30, 6],⟨areaIndex (0,1,7),false,(251059/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,0,9, true⟩,[7, 249, 258, 31, 3, 216],⟨areaIndex (0,7,9),false,(561281/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,1,5, false⟩,[8, 250, 259, 32, 264, 214],⟨areaIndex (1,5,7),false,(177489/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,5,9, true⟩,[9, 251, 260, 33, 18, 247, 178],⟨areaIndex (5,7,9),false,(10521/20000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,3, true⟩,[9, 32, 259, 260, 10, 8],⟨areaIndex (1,3,8),false,(580729/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,4,5, false⟩,[0, 234, 36, 253, 14, 240, 230],⟨areaIndex (4,5,7),true,(2007/15625)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[216, 231, 20, 252, 35, 18, 14],⟨areaIndex (2,7,8),true,(146097/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,7,9, true⟩,[217, 232, 21, 253, 17, 231, 26],⟨areaIndex (7,8,9),true,(129489/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[179, 35, 21, 29, 273, 34, 270],⟨areaIndex (0,1,8),true,(26057/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,1,8, true⟩,[12, 233, 237, 243, 31, 255, 10],⟨areaIndex (1,7,8),true,(139257/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,0,1, false⟩,[185, 29, 238, 27, 36, 272, 12],⟨areaIndex (0,1,7),true,(108519/500000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(108519/500000)⟩, ⟨areaIndex (1,7,8),true,(139257/1000000)⟩, ⟨areaIndex (0,1,8),true,(26057/200000)⟩,
   ⟨areaIndex (7,8,9),true,(129489/1000000)⟩, ⟨areaIndex (2,7,8),true,(146097/1000000)⟩, ⟨areaIndex (4,5,7),true,(2007/15625)⟩,
   ⟨areaIndex (1,3,8),false,(580729/1000000)⟩, ⟨areaIndex (5,7,9),false,(10521/20000)⟩, ⟨areaIndex (1,5,7),false,(177489/250000)⟩,
   ⟨areaIndex (0,7,9),false,(561281/1000000)⟩, ⟨areaIndex (0,1,7),false,(251059/500000)⟩, ⟨areaIndex (1,2,5),true,(132227/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[186, 30, 239, 28, 29, 11, 261],⟨areaIndex (1,2,7),true,(56677/500000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,7,9, false⟩,[8, 4, 233, 235, 8],⟨areaIndex (7,8,9),false,(6801/20000)⟩⟩,
   .regular ⟨.polynomial 31,[2, 270, 261],⟨areaIndex (0,1,3),true,(201519/500000)⟩⟩, .regular ⟨.polynomial 32,[5, 269, 260],⟨areaIndex (0,1,4),true,(63257/200000)⟩⟩,
   .regular ⟨.polynomial 35,[263, 5, 244],⟨areaIndex (1,3,8),true,(325257/1000000)⟩⟩, .regular ⟨.polynomial 47,[29, 9, 239],⟨areaIndex (2,5,7),true,(348987/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[246, 245, 9],⟨areaIndex (3,8,9),true,(315489/1000000)⟩⟩, .regular ⟨.polynomial 37,[241, 239, 10],⟨areaIndex (5,7,9),true,(315489/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[19, 259, 269, 261, 150],⟨areaIndex (1,2,3),true,(132239/1000000)⟩⟩, .regular ⟨.polynomial 5,[0, 250, 269, 260, 191],⟨areaIndex (1,3,9),true,(88419/500000)⟩⟩,
   .regular ⟨.polynomial 6,[283, 263, 44, 21, 233],⟨areaIndex (0,2,5),true,(113943/1000000)⟩⟩, .regular ⟨.polynomial 15,[264, 246, 212, 256, 262, 16, 197],⟨areaIndex (2,4,7),true,(23319/200000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(23319/200000)⟩, ⟨areaIndex (0,2,5),true,(113943/1000000)⟩, ⟨areaIndex (1,3,9),true,(88419/500000)⟩,
   ⟨areaIndex (1,2,3),true,(132239/1000000)⟩, ⟨areaIndex (5,7,9),true,(315489/1000000)⟩, ⟨areaIndex (3,8,9),true,(315489/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(348987/1000000)⟩, ⟨areaIndex (1,3,8),true,(325257/1000000)⟩, ⟨areaIndex (0,1,4),true,(63257/200000)⟩,
   ⟨areaIndex (0,1,3),true,(201519/500000)⟩, ⟨areaIndex (7,8,9),false,(6801/20000)⟩, ⟨areaIndex (1,2,7),true,(56677/500000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 16,[253, 269, 267, 51, 2, 248, 235],⟨areaIndex (4,8,9),true,(54789/500000)⟩⟩, .regular ⟨.polynomial 18,[4, 5, 273, 190, 24, 252, 195],⟨areaIndex (1,7,9),true,(27463/200000)⟩⟩,
   .regular ⟨.polynomial 24,[250, 1, 246],⟨areaIndex (4,5,9),true,(147789/500000)⟩⟩, .regular ⟨.polynomial 25,[12],⟨areaIndex (0,3,4),false,(298481/500000)⟩⟩,
   .regular ⟨.polynomial 43,[12],⟨areaIndex (1,3,4),false,(136743/200000)⟩⟩, .regular ⟨.polynomial 26,[2],⟨areaIndex (3,4,9),false,(584559/1000000)⟩⟩,
   .support 46 ⟨areaIndex (0,1,7), areaIndex (0,7,9), areaIndex (0,1,9), (1023/1000)⟩ [18, 27] ⟨areaIndex (0,1,9),true,(97957/1000000)⟩, .support 28 ⟨areaIndex (1,3,8), areaIndex (3,8,9), areaIndex (1,8,9), (1023/1000)⟩ [14, 50] ⟨areaIndex (1,8,9),true,(151713/1000000)⟩,
   .regular ⟨.polynomial 29,[11],⟨areaIndex (1,2,5),true,(132239/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,9, true⟩,[38, 280, 289, 21, 2, 247],⟨areaIndex (0,7,9),false,(561133/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,5, false⟩,[39, 281, 290, 22, 11, 1, 204],⟨areaIndex (2,5,7),false,(157141/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,3, true⟩,[7, 62, 289, 290, 40, 6],⟨areaIndex (1,3,8),false,(580231/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,3,8),false,(580231/1000000)⟩, ⟨areaIndex (2,5,7),false,(157141/250000)⟩, ⟨areaIndex (0,7,9),false,(561133/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(132239/1000000)⟩, ⟨areaIndex (1,8,9),true,(151713/1000000)⟩, ⟨areaIndex (0,1,9),true,(97957/1000000)⟩,
   ⟨areaIndex (3,4,9),false,(584559/1000000)⟩, ⟨areaIndex (1,3,4),false,(136743/200000)⟩, ⟨areaIndex (0,3,4),false,(298481/500000)⟩,
   ⟨areaIndex (4,5,9),true,(147789/500000)⟩, ⟨areaIndex (1,7,9),true,(27463/200000)⟩, ⟨areaIndex (4,8,9),true,(54789/500000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,8), 7,4,5, false⟩,[0, 264, 25, 283, 44, 270, 260],⟨areaIndex (4,5,7),true,(128479/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[246, 261, 50, 282, 24, 13, 19],⟨areaIndex (2,7,8),true,(731/5000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,7,9, true⟩,[247, 262, 51, 283, 12, 261, 18],⟨areaIndex (7,8,9),true,(129499/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,1,8, true⟩,[9, 262, 266, 272, 22, 284, 7],⟨areaIndex (1,7,8),true,(139291/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,0,1, false⟩,[214, 20, 267, 56, 25, 301, 9],⟨areaIndex (0,1,7),true,(218177/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[215, 21, 268, 57, 20, 8, 290],⟨areaIndex (1,2,7),true,(113363/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,0,1, false⟩,[216, 262, 23, 68, 27, 303, 11],⟨areaIndex (0,1,8),true,(32641/250000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,2,7, true⟩,[38, 4, 263, 265, 8, 208],⟨areaIndex (2,7,8),false,(389419/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[3, 300, 291],⟨areaIndex (0,1,3),true,(404177/1000000)⟩⟩, .regular ⟨.polynomial 32,[2, 299, 290],⟨areaIndex (0,1,4),true,(79141/250000)⟩⟩,
   .regular ⟨.polynomial 35,[293, 6, 274],⟨areaIndex (1,3,8),true,(325291/1000000)⟩⟩, .regular ⟨.polynomial 47,[59, 9, 269],⟨areaIndex (2,5,7),true,(34909/100000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(34909/100000)⟩, ⟨areaIndex (1,3,8),true,(325291/1000000)⟩, ⟨areaIndex (0,1,4),true,(79141/250000)⟩,
   ⟨areaIndex (0,1,3),true,(404177/1000000)⟩, ⟨areaIndex (2,7,8),false,(389419/1000000)⟩, ⟨areaIndex (0,1,8),true,(32641/250000)⟩,
   ⟨areaIndex (1,2,7),true,(113363/1000000)⟩, ⟨areaIndex (0,1,7),true,(218177/1000000)⟩, ⟨areaIndex (1,7,8),true,(139291/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(129499/1000000)⟩, ⟨areaIndex (2,7,8),true,(731/5000)⟩, ⟨areaIndex (4,5,7),true,(128479/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 48,[276, 275, 9],⟨areaIndex (3,8,9),true,(315499/1000000)⟩⟩, .regular ⟨.polynomial 37,[271, 269, 10],⟨areaIndex (5,7,9),true,(315499/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[17, 289, 299, 291, 180],⟨areaIndex (1,2,3),true,(132241/1000000)⟩⟩, .regular ⟨.polynomial 5,[0, 280, 299, 290, 221],⟨areaIndex (1,3,9),true,(4421/25000)⟩⟩,
   .regular ⟨.polynomial 6,[313, 293, 74, 19, 263],⟨areaIndex (0,2,5),true,(113947/1000000)⟩⟩, .regular ⟨.polynomial 15,[294, 276, 242, 286, 292, 16, 227],⟨areaIndex (2,4,7),true,(116599/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[3, 278, 295, 299, 21, 81, 265],⟨areaIndex (2,4,8),true,(24633/250000)⟩⟩, .regular ⟨.polynomial 18,[4, 5, 303, 220, 22, 282, 225],⟨areaIndex (1,7,9),true,(68659/500000)⟩⟩,
   .regular ⟨.polynomial 25,[11],⟨areaIndex (0,3,4),false,(595823/1000000)⟩⟩, .regular ⟨.polynomial 43,[11],⟨areaIndex (1,3,4),false,(170859/250000)⟩⟩,
   .support 46 ⟨areaIndex (0,1,7), areaIndex (0,7,9), areaIndex (0,1,9), (1023/1000)⟩ [17, 24] ⟨areaIndex (0,1,9),true,(98503/1000000)⟩, .support 28 ⟨areaIndex (1,3,8), areaIndex (3,8,9), areaIndex (1,8,9), (1023/1000)⟩ [12, 78] ⟨areaIndex (1,8,9),true,(151729/1000000)⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(151729/1000000)⟩, ⟨areaIndex (0,1,9),true,(98503/1000000)⟩, ⟨areaIndex (1,3,4),false,(170859/250000)⟩,
   ⟨areaIndex (0,3,4),false,(595823/1000000)⟩, ⟨areaIndex (1,7,9),true,(68659/500000)⟩, ⟨areaIndex (2,4,8),true,(24633/250000)⟩,
   ⟨areaIndex (2,4,7),true,(116599/1000000)⟩, ⟨areaIndex (0,2,5),true,(113947/1000000)⟩, ⟨areaIndex (1,3,9),true,(4421/25000)⟩,
   ⟨areaIndex (1,2,3),true,(132241/1000000)⟩, ⟨areaIndex (5,7,9),true,(315499/1000000)⟩, ⟨areaIndex (3,8,9),true,(315499/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 29,[9],⟨areaIndex (1,2,5),true,(132241/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,9, true⟩,[66, 308, 317, 20, 2, 275],⟨areaIndex (0,7,9),false,(28053/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,3, true⟩,[5, 89, 316, 317, 67, 4],⟨areaIndex (1,3,8),false,(289991/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,4,5, false⟩,[0, 291, 23, 310, 71, 297, 287],⟨areaIndex (4,5,7),true,(64247/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[273, 288, 77, 309, 22, 10, 16],⟨areaIndex (2,7,8),true,(146221/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,7,9, true⟩,[274, 289, 78, 310, 9, 288, 15],⟨areaIndex (7,8,9),true,(129501/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,1,8, true⟩,[36, 289, 293, 299, 19, 311, 6],⟨areaIndex (1,7,8),true,(139299/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,0,1, false⟩,[241, 17, 294, 83, 22, 328, 8],⟨areaIndex (0,1,7),true,(109369/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[242, 18, 295, 84, 17, 7, 317],⟨areaIndex (1,2,7),true,(28341/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,0,1, false⟩,[243, 289, 20, 95, 24, 330, 10],⟨areaIndex (0,1,8),true,(65401/500000)⟩⟩,
   .regular ⟨.polynomial 31,[2, 326, 317],⟨areaIndex (0,1,3),true,(202369/500000)⟩⟩, .regular ⟨.polynomial 32,[1, 325, 316],⟨areaIndex (0,1,4),true,(158401/500000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(158401/500000)⟩, ⟨areaIndex (0,1,3),true,(202369/500000)⟩, ⟨areaIndex (0,1,8),true,(65401/500000)⟩,
   ⟨areaIndex (1,2,7),true,(28341/250000)⟩, ⟨areaIndex (0,1,7),true,(109369/500000)⟩, ⟨areaIndex (1,7,8),true,(139299/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(129501/1000000)⟩, ⟨areaIndex (2,7,8),true,(146221/1000000)⟩, ⟨areaIndex (4,5,7),true,(64247/500000)⟩,
   ⟨areaIndex (1,3,8),false,(289991/500000)⟩, ⟨areaIndex (0,7,9),false,(28053/50000)⟩, ⟨areaIndex (1,2,5),true,(132241/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 35,[319, 5, 300],⟨areaIndex (1,3,8),true,(325299/1000000)⟩⟩, .regular ⟨.polynomial 47,[85, 8, 295],⟨areaIndex (2,5,7),true,(349111/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[302, 301, 8],⟨areaIndex (3,8,9),true,(315501/1000000)⟩⟩, .regular ⟨.polynomial 37,[297, 295, 9],⟨areaIndex (5,7,9),true,(315501/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[317, 299, 265, 309, 315, 12, 250],⟨areaIndex (2,4,7),true,(583/5000)⟩⟩, .regular ⟨.polynomial 49,[336, 1, 99, 242, 24, 304, 247],⟨areaIndex (0,7,9),true,(194639/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[334, 0, 305],⟨areaIndex (0,3,9),true,(380639/1000000)⟩⟩, .regular ⟨.polynomial 23,[253, 4, 299],⟨areaIndex (3,5,8),false,(94659/250000)⟩⟩,
   .regular ⟨.polynomial 25,[9],⟨areaIndex (0,3,4),false,(297631/500000)⟩⟩, .regular ⟨.polynomial 43,[9],⟨areaIndex (1,3,4),false,(341599/500000)⟩⟩,
   .support 46 ⟨areaIndex (0,1,7), areaIndex (0,7,9), areaIndex (0,1,9), (1023/1000)⟩ [14, 20] ⟨areaIndex (0,1,9),true,(24693/250000)⟩, .support 28 ⟨areaIndex (1,3,8), areaIndex (3,8,9), areaIndex (1,8,9), (1023/1000)⟩ [10, 102] ⟨areaIndex (1,8,9),true,(151733/1000000)⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(151733/1000000)⟩, ⟨areaIndex (0,1,9),true,(24693/250000)⟩, ⟨areaIndex (1,3,4),false,(341599/500000)⟩,
   ⟨areaIndex (0,3,4),false,(297631/500000)⟩, ⟨areaIndex (3,5,8),false,(94659/250000)⟩, ⟨areaIndex (0,3,9),true,(380639/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(194639/1000000)⟩, ⟨areaIndex (2,4,7),true,(583/5000)⟩, ⟨areaIndex (5,7,9),true,(315501/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(315501/1000000)⟩, ⟨areaIndex (2,5,7),true,(349111/1000000)⟩, ⟨areaIndex (1,3,8),true,(325299/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 7,0,9, true⟩,[89, 331, 340, 16, 1, 298],⟨areaIndex (0,7,9),false,(561023/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,3, true⟩,[4, 112, 339, 340, 90, 3],⟨areaIndex (1,3,8),false,(579843/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,4,5, false⟩,[0, 314, 19, 333, 94, 320, 310],⟨areaIndex (4,5,7),true,(64251/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[296, 311, 100, 332, 18, 10, 13],⟨areaIndex (2,7,8),true,(5849/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,0,1, true⟩,[84, 310, 21, 101, 304, 86],⟨areaIndex (0,1,8),false,(211569/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,1,8, true⟩,[59, 312, 316, 322, 16, 334, 5],⟨areaIndex (1,7,8),true,(139301/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,0,1, false⟩,[264, 14, 317, 106, 19, 351, 7],⟨areaIndex (0,1,7),true,(219013/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,0,1, false⟩,[265, 311, 16, 117, 20, 352, 8],⟨areaIndex (0,1,8),true,(130919/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[1, 348, 339],⟨areaIndex (0,1,3),true,(405013/1000000)⟩⟩, .regular ⟨.polynomial 32,[1, 347, 338],⟨areaIndex (0,1,4),true,(316919/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[341, 4, 322],⟨areaIndex (1,3,8),true,(325301/1000000)⟩⟩, .regular ⟨.polynomial 47,[107, 7, 317],⟨areaIndex (2,5,7),true,(69823/200000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(69823/200000)⟩, ⟨areaIndex (1,3,8),true,(325301/1000000)⟩, ⟨areaIndex (0,1,4),true,(316919/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(405013/1000000)⟩, ⟨areaIndex (0,1,8),true,(130919/1000000)⟩, ⟨areaIndex (0,1,7),true,(219013/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(139301/1000000)⟩, ⟨areaIndex (0,1,8),false,(211569/500000)⟩, ⟨areaIndex (2,7,8),true,(5849/40000)⟩,
   ⟨areaIndex (4,5,7),true,(64251/500000)⟩, ⟨areaIndex (1,3,8),false,(579843/1000000)⟩, ⟨areaIndex (0,7,9),false,(561023/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 15,[337, 319, 285, 329, 335, 9, 270],⟨areaIndex (2,4,7),true,(116601/1000000)⟩⟩, .regular ⟨.polynomial 25,[4],⟨areaIndex (0,3,4),false,(594987/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[4],⟨areaIndex (1,3,4),false,(683081/1000000)⟩⟩, .support 46 ⟨areaIndex (0,1,7), areaIndex (0,7,9), areaIndex (0,1,9), (1023/1000)⟩ [8, 14] ⟨areaIndex (0,1,9),true,(12363/125000)⟩,
   .support 28 ⟨areaIndex (1,3,8), areaIndex (3,8,9), areaIndex (1,8,9), (1023/1000)⟩ [5, 119] ⟨areaIndex (1,8,9),true,(75867/500000)⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,9, true⟩,[106, 348, 357, 10, 1, 315],⟨areaIndex (0,7,9),false,(112201/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,3, true⟩,[4, 129, 356, 357, 107, 3],⟨areaIndex (1,3,8),false,(289887/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,4,5, false⟩,[0, 331, 13, 350, 111, 337, 327],⟨areaIndex (4,5,7),true,(128507/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[313, 328, 117, 349, 35, 7, 8],⟨areaIndex (2,7,8),true,(73113/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,2,5, false⟩,[70, 327, 0, 117, 70],⟨areaIndex (2,5,8),false,(194669/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,1,8, true⟩,[76, 329, 333, 339, 11, 351, 5],⟨areaIndex (1,7,8),true,(69651/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,0,1, false⟩,[281, 31, 334, 123, 14, 368, 7],⟨areaIndex (0,1,7),true,(54787/250000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(54787/250000)⟩, ⟨areaIndex (1,7,8),true,(69651/500000)⟩, ⟨areaIndex (2,5,8),false,(194669/500000)⟩,
   ⟨areaIndex (2,7,8),true,(73113/500000)⟩, ⟨areaIndex (4,5,7),true,(128507/1000000)⟩, ⟨areaIndex (1,3,8),false,(289887/500000)⟩,
   ⟨areaIndex (0,7,9),false,(112201/200000)⟩, ⟨areaIndex (1,8,9),true,(75867/500000)⟩, ⟨areaIndex (0,1,9),true,(12363/125000)⟩,
   ⟨areaIndex (1,3,4),false,(683081/1000000)⟩, ⟨areaIndex (0,3,4),false,(594987/1000000)⟩, ⟨areaIndex (2,4,7),true,(116601/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 8,0,1, false⟩,[282, 328, 33, 134, 15, 369, 8],⟨areaIndex (0,1,8),true,(4093/31250)⟩⟩, .regular ⟨.polynomial 31,[1, 365, 356],⟨areaIndex (0,1,3),true,(101287/250000)⟩⟩,
   .regular ⟨.polynomial 32,[1, 364, 355],⟨areaIndex (0,1,4),true,(19811/62500)⟩⟩, .regular ⟨.polynomial 35,[358, 4, 339],⟨areaIndex (1,3,8),true,(162651/500000)⟩⟩,
   .regular ⟨.polynomial 45,[352, 7, 340],⟨areaIndex (2,3,8),true,(166113/500000)⟩⟩, .regular ⟨.polynomial 47,[125, 8, 335],⟨areaIndex (2,5,7),true,(87279/250000)⟩⟩,
   .regular ⟨.polynomial 15,[355, 337, 303, 347, 353, 10, 288],⟨areaIndex (2,4,7),true,(58301/500000)⟩⟩, .regular ⟨.polynomial 41,[355, 0, 348],⟨areaIndex (2,3,4),true,(151301/500000)⟩⟩,
   .regular ⟨.polynomial 25,[6],⟨areaIndex (0,3,4),false,(148713/250000)⟩⟩, .regular ⟨.polynomial 43,[6],⟨areaIndex (1,3,4),false,(42689/62500)⟩⟩,
   .support 46 ⟨areaIndex (0,1,7), areaIndex (0,7,9), areaIndex (0,1,9), (1023/1000)⟩ [10, 16] ⟨areaIndex (0,1,9),true,(12371/125000)⟩, .regular ⟨.polynomial 44,[3],⟨areaIndex (2,4,5),false,(348699/500000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(348699/500000)⟩, ⟨areaIndex (0,1,9),true,(12371/125000)⟩, ⟨areaIndex (1,3,4),false,(42689/62500)⟩,
   ⟨areaIndex (0,3,4),false,(148713/250000)⟩, ⟨areaIndex (2,3,4),true,(151301/500000)⟩, ⟨areaIndex (2,4,7),true,(58301/500000)⟩,
   ⟨areaIndex (2,5,7),true,(87279/250000)⟩, ⟨areaIndex (2,3,8),true,(166113/500000)⟩, ⟨areaIndex (1,3,8),true,(162651/500000)⟩,
   ⟨areaIndex (0,1,4),true,(19811/62500)⟩, ⟨areaIndex (0,1,3),true,(101287/250000)⟩, ⟨areaIndex (0,1,8),true,(4093/31250)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 7,0,4, false⟩,[125, 367, 376, 12, 337, 3],⟨areaIndex (0,4,7),false,(16467/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,7, true⟩,[338, 366, 375, 12, 13, 0],⟨areaIndex (0,7,8),false,(4191/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,3, true⟩,[5, 149, 376, 377, 127, 4],⟨areaIndex (1,3,8),false,(579741/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,0,1, false⟩,[297, 47, 350, 139, 13, 384, 4],⟨areaIndex (0,1,7),true,(109607/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,1,3, true⟩,[143, 58, 351, 352, 1, 72],⟨areaIndex (1,3,7),false,(156643/500000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,2,4, true⟩,[120, 59, 345, 347, 5, 10, 363],⟨areaIndex (2,4,8),false,(206879/500000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(206879/500000)⟩, ⟨areaIndex (1,3,7),false,(156643/500000)⟩, ⟨areaIndex (0,1,7),true,(109607/500000)⟩,
   ⟨areaIndex (1,3,8),false,(579741/1000000)⟩, ⟨areaIndex (0,7,8),false,(4191/12500)⟩, ⟨areaIndex (0,4,7),false,(16467/31250)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,2),false,(64562305043/125000000000)⟩, ⟨areaIndex (0,1,3),true,(101287/250000)⟩,
   ⟨areaIndex (0,1,3),false,(344059/500000)⟩, ⟨areaIndex (0,1,7),true,(109607/500000)⟩, ⟨areaIndex (0,1,7),false,(251059/500000)⟩,
   ⟨areaIndex (0,1,8),false,(211569/500000)⟩, ⟨areaIndex (0,1,9),true,(12371/125000)⟩, ⟨areaIndex (0,2,3),true,(106168340799/250000000000)⟩,
   ⟨areaIndex (0,2,3),false,(219605895679/250000000000)⟩, ⟨areaIndex (0,3,5),true,(83577/250000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(380639/1000000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(4343/31250)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,7,8),false,(4191/12500)⟩, ⟨areaIndex (1,2,3),true,(132241/1000000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩,
   ⟨areaIndex (1,2,5),true,(132241/1000000)⟩, ⟨areaIndex (1,2,5),false,(387941/500000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,3,4),false,(42689/62500)⟩, ⟨areaIndex (1,3,5),true,(147567/200000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,7),false,(156643/500000)⟩, ⟨areaIndex (1,3,8),true,(162651/500000)⟩,
   ⟨areaIndex (1,3,8),false,(579741/1000000)⟩, ⟨areaIndex (1,3,9),true,(4421/25000)⟩, ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩,
   ⟨areaIndex (1,4,5),true,(78589/250000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,5,8),true,(32089/250000)⟩,
   ⟨areaIndex (1,5,9),true,(54641690203/250000000000)⟩, ⟨areaIndex (1,7,8),true,(69651/500000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(166113/500000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(24633/250000)⟩, ⟨areaIndex (2,4,8),false,(206879/500000)⟩, ⟨areaIndex (2,5,7),true,(87279/250000)⟩,
   ⟨areaIndex (2,5,7),false,(157141/250000)⟩, ⟨areaIndex (2,5,8),true,(10989/100000)⟩, ⟨areaIndex (2,5,8),false,(194669/500000)⟩,
   ⟨areaIndex (2,7,8),true,(73113/500000)⟩, ⟨areaIndex (2,7,8),false,(389419/1000000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),false,(186137/1000000)⟩, ⟨areaIndex (3,4,8),true,(62941/500000)⟩, ⟨areaIndex (3,5,7),true,(144901/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(37077/250000)⟩, ⟨areaIndex (3,5,8),false,(94659/250000)⟩, ⟨areaIndex (3,5,9),true,(347/500)⟩,
   ⟨areaIndex (3,5,9),false,(787137/1000000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(315501/1000000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
   ⟨areaIndex (7,8,9),true,(129501/1000000)⟩, ⟨areaIndex (7,8,9),false,(6801/20000)⟩]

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
  have hsub : exported.all (state27.contains) = true := by decide +kernel
  intro e he
  exact hb28 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmpmppmmStage2
