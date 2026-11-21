module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage SE_HA/rmppmmpmp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmppmmpmpStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(76493/125000)), ((21139/200000),(201211/500000)), ((476753/1000000),(881577/1000000)), ((606061/1000000),(907/1000)), ((79249/250000),(879761/1000000)), ((606061/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((460609/1000000),(881851/1000000)), ((194229/1000000),(683183/1000000)), ((21133/200000),(12547/20000)), ((331283/1000000),(853191/1000000)), ((71/100),(1)), ((119863/1000000),(276179/500000))]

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
   Bracket.fact (0,4,8) true, Bracket.fact (1,3,7) false, Bracket.fact (2,4,7) false,
   Bracket.fact (4,7,9) true, Bracket.fact (5,7,9) false, Bracket.fact (5,8,9) true,
   Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false, Bracket.fact (1,3,8) true,
   Bracket.fact (1,4,8) true, Bracket.fact (2,4,8) true, Bracket.fact (4,8,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(814107/1000000)⟩, ⟨areaIndex (2,5,9),false,(393292666787/500000000000)⟩, ⟨areaIndex (2,4,9),false,(305745028503/500000000000)⟩,
   ⟨areaIndex (2,3,5),false,(955661971/1000000000)⟩, ⟨areaIndex (1,4,9),false,(868977828237/1000000000000)⟩, ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩,
   ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,5,9),false,(880137/1000000)⟩,
   ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,5),false,(774310207257/1000000000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩,
   ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,2,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,2,3),false,(54503661457/62500000000)⟩,
   ⟨areaIndex (0,1,3),false,(22833782051/31250000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(279/1000)⟩,
   ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(25107430433/250000000000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(279/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩,
   ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(279/1000)⟩, ⟨areaIndex (2,4,9),true,(279/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,5,9),true,(279/1000)⟩,
   ⟨areaIndex (1,5,8),true,(93/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(279/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(606061/1000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(279/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(8029827399/62500000000)⟩,
   ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(47373832799/125000000000)⟩,
   ⟨areaIndex (0,2,3),true,(175829677547/500000000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(131022171763/1000000000000)⟩,
   ⟨areaIndex (0,1,3),true,(17125169761/100000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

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
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (393292666787/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (305745028503/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (868977828237/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (774310207257/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,5) true false
      [((1),[2, 5]), ((-1),[0, 2])] (775908536049/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (54503661457/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (22833782051/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (4,5,7) true true
      [((1),[4, 9]), ((1),[5, 8]), ((-1),[4, 5]), ((-1),[8])] (25107430433/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (8029827399/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (47373832799/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (175829677547/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (131022171763/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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

def relation0 : Relation := .fan (4,5,9) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨2,0,3,5,7⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨3,1,2,4,5⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨4,0,2,8,9⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨5,2,3,8,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .six 0 4 2 5 8 9

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .six 1 3 4 5 7 9

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .six 5 9 1 2 3 7

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 7 9 1 2 3 5

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .affine (1,2,3,7)

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .affine (2,4,5,8)

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .affine (2,5,8,9)

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (3,5,7,9)

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .affine (4,5,7,9)

def clause15 : Clause := [(relation15.index facts false).getD []]

def terms16 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause16 : Clause := [(terms16.index facts).getD []]

theorem clause16_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause16).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms16 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms16,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms17 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause17 : Clause := [(terms17.index facts).getD []]

theorem clause17_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause17).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms17 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms17,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms18 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

def clause18 : Clause := [(terms18.index facts).getD []]

theorem clause18_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause18).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms18 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms18,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms19 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause19 : Clause := [(terms19.index facts).getD []]

theorem clause19_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause19).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms19 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms19,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms20 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause20 : Clause := [(terms20.index facts).getD []]

theorem clause20_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause20).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms20 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms20,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms21 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause21 : Clause := [(terms21.index facts).getD []]

theorem clause21_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause21).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms21 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms21,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms22 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms23 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(3,7,8)]), ((1),[(5,7,8)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 3 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation24 : Relation := .fan (0,4,9) 7

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .fan (1,2,3) 7

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .fan (2,5,7) 8

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .fan (2,5,9) 8

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .fan (4,8,9) 7

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .plucker ⟨4,0,2,3,5⟩

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .plucker ⟨5,1,2,3,8⟩

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .plucker ⟨5,2,4,8,9⟩

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .six 1 7 2 3 4 5

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .six 2 5 0 3 4 8

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .six 2 5 0 4 8 9

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .six 3 5 0 1 4 8

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .six 7 9 0 2 4 5

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .affine (0,4,5,8)

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .affine (0,5,8,9)

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .affine (1,4,5,8)

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .affine (1,4,7,9)

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .fan (0,3,5) 8

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .fan (0,5,9) 8

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .fan (1,5,7) 8

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .fan (2,4,5) 8

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .plucker ⟨2,1,3,5,7⟩

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .plucker ⟨3,0,2,4,5⟩

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .plucker ⟨5,0,2,8,9⟩

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .six 0 8 1 2 3 5

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .six 2 5 1 4 8 9

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .six 7 9 0 2 4 8

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .affine (1,5,7,8)

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .fan (0,4,5) 8

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .fan (1,5,9) 8

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .six 5 9 0 1 4 8

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .affine (1,3,7,9)

def clause55 : Clause := [(relation55.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   clause16_holds S hbox hs,
   clause17_holds S hbox hs,
   clause18_holds S hbox hs,
   clause19_holds S hs,
   clause20_holds S hs,
   clause21_holds S hs,
   clause22_holds S hs,
   clause23_holds S hs,
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[23, 21, 18],⟨areaIndex (4,5,9),true,(286429/1000000)⟩⟩, .regular ⟨.polynomial 1,[62, 44, 59, 46, 16],⟨areaIndex (1,2,5),true,(112649/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[59, 33, 57, 37, 5],⟨areaIndex (0,2,7),true,(22343/200000)⟩⟩, .regular ⟨.polynomial 3,[48, 30, 46, 40, 6],⟨areaIndex (1,3,4),true,(102043/500000)⟩⟩,
   .regular ⟨.polynomial 4,[47, 39, 46, 40, 11],⟨areaIndex (3,5,7),true,(34843/200000)⟩⟩, .regular ⟨.polynomial 5,[61, 25, 55, 37, 14],⟨areaIndex (2,4,8),true,(149619/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[42, 23, 36, 31, 7],⟨areaIndex (3,5,8),true,(719/6250)⟩⟩, .regular ⟨.polynomial 7,[37, 56, 24, 63, 36, 57, 17],⟨areaIndex (2,8,9),true,(112539/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[26, 4, 29, 51, 7, 50, 13],⟨areaIndex (4,5,7),true,(18109/125000)⟩⟩, .regular ⟨.polynomial 9,[54, 27, 44, 47, 51, 38, 9],⟨areaIndex (1,2,7),true,(19123/200000)⟩⟩,
   .regular ⟨.polynomial 10,[55, 28, 53, 38, 8, 34, 13],⟨areaIndex (1,7,9),true,(97091/1000000)⟩⟩, .regular ⟨.polynomial 11,[1, 53, 46],⟨areaIndex (1,2,3),true,(56323/200000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(56323/200000)⟩, ⟨areaIndex (1,7,9),true,(97091/1000000)⟩, ⟨areaIndex (1,2,7),true,(19123/200000)⟩,
   ⟨areaIndex (4,5,7),true,(18109/125000)⟩, ⟨areaIndex (2,8,9),true,(112539/1000000)⟩, ⟨areaIndex (3,5,8),true,(719/6250)⟩,
   ⟨areaIndex (2,4,8),true,(149619/1000000)⟩, ⟨areaIndex (3,5,7),true,(34843/200000)⟩, ⟨areaIndex (1,3,4),true,(102043/500000)⟩,
   ⟨areaIndex (0,2,7),true,(22343/200000)⟩, ⟨areaIndex (1,2,5),true,(112649/1000000)⟩, ⟨areaIndex (4,5,9),true,(286429/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[6, 42, 34],⟨areaIndex (2,4,5),true,(335619/1000000)⟩⟩, .regular ⟨.polynomial 13,[43, 5, 30],⟨areaIndex (2,5,9),true,(298539/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[9, 38, 32],⟨areaIndex (3,5,9),true,(72043/200000)⟩⟩, .regular ⟨.polynomial 15,[6, 36, 33],⟨areaIndex (4,5,9),true,(41359/125000)⟩⟩,
   .regular ⟨.polynomial 16,[48],⟨areaIndex (2,4,5),false,(721/1000)⟩⟩, .regular ⟨.polynomial 17,[1],⟨areaIndex (2,5,9),false,(83641/125000)⟩⟩,
   .regular ⟨.polynomial 17,[4],⟨areaIndex (4,5,9),false,(701461/1000000)⟩⟩, .regular ⟨.polynomial 18,[46],⟨areaIndex (3,5,9),false,(787137/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[8],⟨areaIndex (1,2,5),true,(56323/200000)⟩⟩, .regular ⟨.polynomial 20,[72],⟨areaIndex (0,2,5),true,(279/1000)⟩⟩,
   .regular ⟨.polynomial 21,[49],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 22,[10],⟨areaIndex (2,3,4),false,(664381/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(664381/1000000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (0,2,5),true,(279/1000)⟩,
   ⟨areaIndex (1,2,5),true,(56323/200000)⟩, ⟨areaIndex (3,5,9),false,(787137/1000000)⟩, ⟨areaIndex (4,5,9),false,(701461/1000000)⟩,
   ⟨areaIndex (2,5,9),false,(83641/125000)⟩, ⟨areaIndex (2,4,5),false,(721/1000)⟩, ⟨areaIndex (4,5,9),true,(41359/125000)⟩,
   ⟨areaIndex (3,5,9),true,(72043/200000)⟩, ⟨areaIndex (2,5,9),true,(298539/1000000)⟩, ⟨areaIndex (2,4,5),true,(335619/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 7,0,5, false⟩,[38, 59, 76, 21, 37, 36],⟨areaIndex (0,5,7),false,(775161/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[36, 49, 71, 77, 86, 13, 69],⟨areaIndex (1,2,7),true,(28821/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[36, 48, 74, 76, 86, 22, 69],⟨areaIndex (1,3,8),true,(113709/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[37, 49, 75, 77, 84, 64, 63],⟨areaIndex (2,3,8),true,(337571/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[38, 50, 76, 78, 25, 61, 59],⟨areaIndex (2,7,8),true,(117587/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[39, 51, 77, 79, 81, 55, 24],⟨areaIndex (3,7,8),true,(51377/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[5, 49, 77, 78, 83, 57, 56],⟨areaIndex (3,4,8),true,(12157/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[38, 66, 73, 5, 90, 87, 84],⟨areaIndex (0,4,7),true,(40597/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[39, 67, 74, 6, 73, 19, 59],⟨areaIndex (4,5,7),true,(150437/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[39, 26, 72, 6, 77, 67, 19],⟨areaIndex (2,8,9),true,(140207/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[39, 58, 23, 76, 74, 3, 54],⟨areaIndex (4,7,8),true,(1477/12500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[11, 61, 68, 70, 14, 78, 76],⟨areaIndex (1,5,7),true,(81287/250000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(81287/250000)⟩, ⟨areaIndex (4,7,8),true,(1477/12500)⟩, ⟨areaIndex (2,8,9),true,(140207/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(150437/1000000)⟩, ⟨areaIndex (0,4,7),true,(40597/250000)⟩, ⟨areaIndex (3,4,8),true,(12157/125000)⟩,
   ⟨areaIndex (3,7,8),true,(51377/500000)⟩, ⟨areaIndex (2,7,8),true,(117587/1000000)⟩, ⟨areaIndex (2,3,8),true,(337571/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(113709/500000)⟩, ⟨areaIndex (1,2,7),true,(28821/250000)⟩, ⟨areaIndex (0,5,7),false,(775161/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[13, 31, 67, 71, 97, 96, 94],⟨areaIndex (0,1,7),true,(11707/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[14, 30, 67, 9, 98, 97, 95],⟨areaIndex (0,1,8),true,(101023/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,2,5, false⟩,[40, 59, 66, 71, 21, 20],⟨areaIndex (2,5,7),false,(9429/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[0, 58, 10, 69, 76, 66, 65],⟨areaIndex (3,4,8),true,(1901/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[22, 57, 6, 70, 76, 25],⟨areaIndex (3,5,8),true,(73261/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[21, 59, 65, 36, 29, 20, 85],⟨areaIndex (1,2,7),true,(137569/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,0,2, false⟩,[23, 60, 63, 9, 98, 20, 96],⟨areaIndex (0,2,7),true,(19447/125000)⟩⟩, .regular ⟨.polynomial 23,[13, 62],⟨areaIndex (2,3,5),true,(175651/250000)⟩⟩,
   .regular ⟨.polynomial 24,[12, 90, 65],⟨areaIndex (0,4,9),true,(87097/250000)⟩⟩, .regular ⟨.polynomial 25,[3, 87, 80],⟨areaIndex (1,2,3),true,(323569/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[76, 17, 65],⟨areaIndex (2,5,7),true,(303587/1000000)⟩⟩, .regular ⟨.polynomial 27,[77, 13, 64],⟨areaIndex (2,5,9),true,(326207/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(326207/1000000)⟩, ⟨areaIndex (2,5,7),true,(303587/1000000)⟩, ⟨areaIndex (1,2,3),true,(323569/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(87097/250000)⟩, ⟨areaIndex (2,3,5),true,(175651/250000)⟩, ⟨areaIndex (0,2,7),true,(19447/125000)⟩,
   ⟨areaIndex (1,2,7),true,(137569/1000000)⟩, ⟨areaIndex (3,5,8),true,(73261/500000)⟩, ⟨areaIndex (3,4,8),true,(1901/15625)⟩,
   ⟨areaIndex (2,5,7),false,(9429/15625)⟩, ⟨areaIndex (0,1,8),true,(101023/1000000)⟩, ⟨areaIndex (0,1,7),true,(11707/100000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 0,[15, 69, 66],⟨areaIndex (4,5,9),true,(336437/1000000)⟩⟩, .regular ⟨.polynomial 28,[14, 70, 65],⟨areaIndex (4,8,9),true,(1901/6250)⟩⟩,
   .regular ⟨.polynomial 3,[4, 77, 93, 87, 27],⟨areaIndex (1,3,4),true,(109803/500000)⟩⟩, .regular ⟨.polynomial 4,[94, 86, 93, 7, 58],⟨areaIndex (3,5,7),true,(21921/125000)⟩⟩,
   .regular ⟨.polynomial 29,[108, 79, 103, 89, 35],⟨areaIndex (0,3,4),true,(156847/1000000)⟩⟩, .regular ⟨.polynomial 5,[109, 3, 103, 85, 62],⟨areaIndex (2,4,8),true,(160453/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[33, 13, 97, 84, 31],⟨areaIndex (1,5,8),true,(26909/250000)⟩⟩, .regular ⟨.polynomial 6,[11, 72, 85, 40, 37],⟨areaIndex (3,5,8),true,(147717/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[43, 73, 86, 7, 38],⟨areaIndex (4,5,8),true,(46703/500000)⟩⟩, .regular ⟨.polynomial 8,[75, 6, 78, 100, 8, 99, 62],⟨areaIndex (4,5,7),true,(153529/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[95, 22, 85, 16, 45, 100, 35],⟨areaIndex (1,4,7),true,(18567/125000)⟩⟩, .regular ⟨.polynomial 33,[6, 89, 19, 37, 109, 15, 42],⟨areaIndex (0,3,8),true,(157937/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(157937/1000000)⟩, ⟨areaIndex (1,4,7),true,(18567/125000)⟩, ⟨areaIndex (4,5,7),true,(153529/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(46703/500000)⟩, ⟨areaIndex (3,5,8),true,(147717/1000000)⟩, ⟨areaIndex (1,5,8),true,(26909/250000)⟩,
   ⟨areaIndex (2,4,8),true,(160453/1000000)⟩, ⟨areaIndex (0,3,4),true,(156847/1000000)⟩, ⟨areaIndex (3,5,7),true,(21921/125000)⟩,
   ⟨areaIndex (1,3,4),true,(109803/500000)⟩, ⟨areaIndex (4,8,9),true,(1901/6250)⟩, ⟨areaIndex (4,5,9),true,(336437/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 34,[110, 12, 10, 38, 15, 90, 43],⟨areaIndex (0,8,9),true,(25589/125000)⟩⟩, .regular ⟨.polynomial 35,[120, 5, 111, 104, 23, 88, 73],⟨areaIndex (1,4,8),true,(1511/15625)⟩⟩,
   .regular ⟨.polynomial 36,[118, 80, 113, 90, 40, 83, 45],⟨areaIndex (0,7,9),true,(6043/50000)⟩⟩, .regular ⟨.polynomial 10,[17, 81, 106, 91, 42, 87, 40],⟨areaIndex (1,7,9),true,(31049/250000)⟩⟩,
   .regular ⟨.polynomial 37,[114, 112, 7],⟨areaIndex (0,4,5),true,(139703/500000)⟩⟩, .regular ⟨.polynomial 38,[113, 4, 82],⟨areaIndex (0,5,9),true,(48839/125000)⟩⟩,
   .regular ⟨.polynomial 39,[4, 11, 9],⟨areaIndex (1,4,5),true,(148873/500000)⟩⟩, .regular ⟨.polynomial 40,[8, 3, 88],⟨areaIndex (1,4,9),true,(91433/250000)⟩⟩,
   .regular ⟨.polynomial 12,[14, 98, 11],⟨areaIndex (2,4,5),true,(346859/1000000)⟩⟩, .regular ⟨.polynomial 14,[17, 93, 87],⟨areaIndex (3,5,9),true,(45171/125000)⟩⟩,
   .regular ⟨.polynomial 15,[12, 91, 88],⟨areaIndex (4,5,9),true,(339529/1000000)⟩⟩, .regular ⟨.polynomial 17,[0],⟨areaIndex (2,5,9),false,(660471/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(660471/1000000)⟩, ⟨areaIndex (4,5,9),true,(339529/1000000)⟩, ⟨areaIndex (3,5,9),true,(45171/125000)⟩,
   ⟨areaIndex (2,4,5),true,(346859/1000000)⟩, ⟨areaIndex (1,4,9),true,(91433/250000)⟩, ⟨areaIndex (1,4,5),true,(148873/500000)⟩,
   ⟨areaIndex (0,5,9),true,(48839/125000)⟩, ⟨areaIndex (0,4,5),true,(139703/500000)⟩, ⟨areaIndex (1,7,9),true,(31049/250000)⟩,
   ⟨areaIndex (0,7,9),true,(6043/50000)⟩, ⟨areaIndex (1,4,8),true,(1511/15625)⟩, ⟨areaIndex (0,8,9),true,(25589/125000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 17,[24],⟨areaIndex (4,5,9),false,(673793/1000000)⟩⟩, .regular ⟨.polynomial 19,[27],⟨areaIndex (1,2,5),true,(323569/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[9],⟨areaIndex (0,2,5),true,(139703/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[85, 18, 123, 125, 135, 24, 118],⟨areaIndex (1,3,8),true,(114641/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[86, 19, 124, 126, 39, 17, 40],⟨areaIndex (1,7,8),true,(1823/12500)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[87, 20, 125, 127, 134, 114, 33],⟨areaIndex (2,3,8),true,(169321/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[88, 21, 126, 128, 35, 111, 31],⟨areaIndex (2,7,8),true,(125841/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[89, 22, 127, 129, 131, 105, 27],⟨areaIndex (3,7,8),true,(25723/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[87, 115, 122, 38, 139, 136, 27],⟨areaIndex (0,4,7),true,(16937/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[88, 116, 123, 39, 14, 12, 108],⟨areaIndex (4,5,7),true,(30891/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[88, 26, 27, 6, 126, 116, 34],⟨areaIndex (2,8,9),true,(147/1000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[88, 107, 19, 125, 21, 43, 33],⟨areaIndex (4,7,8),true,(25703/200000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(25703/200000)⟩, ⟨areaIndex (2,8,9),true,(147/1000)⟩, ⟨areaIndex (4,5,7),true,(30891/200000)⟩,
   ⟨areaIndex (0,4,7),true,(16937/100000)⟩, ⟨areaIndex (3,7,8),true,(25723/250000)⟩, ⟨areaIndex (2,7,8),true,(125841/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(169321/500000)⟩, ⟨areaIndex (1,7,8),true,(1823/12500)⟩, ⟨areaIndex (1,3,8),true,(114641/500000)⟩,
   ⟨areaIndex (0,2,5),true,(139703/500000)⟩, ⟨areaIndex (1,2,5),true,(323569/1000000)⟩, ⟨areaIndex (4,5,9),false,(673793/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,4), 7,2,5, false⟩,[88, 105, 20, 25, 10, 67, 12],⟨areaIndex (2,5,7),false,(299431/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[62, 33, 38, 120, 146, 145, 143],⟨areaIndex (0,1,7),true,(14899/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[63, 30, 116, 8, 12, 129],⟨areaIndex (1,5,8),true,(2871/25000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[2, 106, 8, 117, 124, 114, 113],⟨areaIndex (3,4,8),true,(30471/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,0,5, true⟩,[16, 105, 5, 118, 13, 22],⟨areaIndex (0,5,8),true,(47179/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,2,4, true⟩,[17, 106, 6, 119, 72, 121],⟨areaIndex (2,4,8),false,(478669/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[18, 107, 7, 120, 46, 20],⟨areaIndex (3,5,8),true,(18727/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,4,5, false⟩,[19, 108, 8, 121, 22, 20],⟨areaIndex (4,5,8),true,(96649/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[72, 110, 116, 40, 46, 18, 136],⟨areaIndex (1,2,7),true,(147483/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,0,2, false⟩,[20, 111, 114, 11, 149, 18, 147],⟨areaIndex (0,2,7),true,(79101/500000)⟩⟩,
   .regular ⟨.polynomial 23,[14, 113],⟨areaIndex (2,3,5),true,(351371/500000)⟩⟩, .regular ⟨.polynomial 41,[35, 6, 4],⟨areaIndex (0,3,5),true,(402111/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(402111/1000000)⟩, ⟨areaIndex (2,3,5),true,(351371/500000)⟩, ⟨areaIndex (0,2,7),true,(79101/500000)⟩,
   ⟨areaIndex (1,2,7),true,(147483/1000000)⟩, ⟨areaIndex (4,5,8),true,(96649/1000000)⟩, ⟨areaIndex (3,5,8),true,(18727/125000)⟩,
   ⟨areaIndex (2,4,8),false,(478669/1000000)⟩, ⟨areaIndex (0,5,8),true,(47179/500000)⟩, ⟨areaIndex (3,4,8),true,(30471/250000)⟩,
   ⟨areaIndex (1,5,8),true,(2871/25000)⟩, ⟨areaIndex (0,1,7),true,(14899/125000)⟩, ⟨areaIndex (2,5,7),false,(299431/500000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 24,[15, 33, 117],⟨areaIndex (0,4,9),true,(38323/100000)⟩⟩, .regular ⟨.polynomial 42,[8, 36, 114],⟨areaIndex (0,5,9),true,(39207/100000)⟩⟩,
   .regular ⟨.polynomial 25,[5, 140, 133],⟨areaIndex (1,2,3),true,(333483/1000000)⟩⟩, .regular ⟨.polynomial 43,[12, 22, 118],⟨areaIndex (1,5,7),true,(4421/12500)⟩⟩,
   .regular ⟨.polynomial 44,[46, 130, 8],⟨areaIndex (2,4,5),true,(175051/500000)⟩⟩, .regular ⟨.polynomial 26,[131, 22, 120],⟨areaIndex (2,5,7),true,(311841/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[132, 19, 119],⟨areaIndex (2,5,9),true,(333/1000)⟩⟩, .regular ⟨.polynomial 0,[21, 124, 121],⟨areaIndex (4,5,9),true,(68091/200000)⟩⟩,
   .regular ⟨.polynomial 28,[20, 125, 120],⟨areaIndex (4,8,9),true,(62903/200000)⟩⟩, .regular ⟨.polynomial 45,[6, 3, 31, 140, 82],⟨areaIndex (1,2,7),true,(73917/500000)⟩⟩,
   .regular ⟨.polynomial 46,[163, 133, 10, 143, 83],⟨areaIndex (0,3,4),true,(639/4000)⟩⟩, .regular ⟨.polynomial 3,[8, 134, 150, 144, 84],⟨areaIndex (1,3,4),true,(110311/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(110311/500000)⟩, ⟨areaIndex (0,3,4),true,(639/4000)⟩, ⟨areaIndex (1,2,7),true,(73917/500000)⟩,
   ⟨areaIndex (4,8,9),true,(62903/200000)⟩, ⟨areaIndex (4,5,9),true,(68091/200000)⟩, ⟨areaIndex (2,5,9),true,(333/1000)⟩,
   ⟨areaIndex (2,5,7),true,(311841/1000000)⟩, ⟨areaIndex (2,4,5),true,(175051/500000)⟩, ⟨areaIndex (1,5,7),true,(4421/12500)⟩,
   ⟨areaIndex (1,2,3),true,(333483/1000000)⟩, ⟨areaIndex (0,5,9),true,(39207/100000)⟩, ⟨areaIndex (0,4,9),true,(38323/100000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 4,[151, 143, 150, 13, 115],⟨areaIndex (3,5,7),true,(175387/1000000)⟩⟩, .regular ⟨.polynomial 5,[165, 4, 159, 141, 118],⟨areaIndex (2,4,8),true,(10307/62500)⟩⟩,
   .regular ⟨.polynomial 47,[35, 127, 12, 140, 38],⟨areaIndex (0,5,8),true,(94549/1000000)⟩⟩, .regular ⟨.polynomial 30,[37, 20, 154, 141, 88],⟨areaIndex (1,5,8),true,(115589/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[17, 129, 142, 42, 40],⟨areaIndex (3,5,8),true,(29967/200000)⟩⟩, .regular ⟨.polynomial 31,[12, 130, 143, 9, 41],⟨areaIndex (4,5,8),true,(24309/250000)⟩⟩,
   .regular ⟨.polynomial 48,[15, 3, 19, 76, 40, 54, 120],⟨areaIndex (0,2,8),true,(9697/62500)⟩⟩, .regular ⟨.polynomial 32,[152, 15, 142, 9, 14, 157, 92],⟨areaIndex (1,4,7),true,(3197/20000)⟩⟩,
   .regular ⟨.polynomial 33,[9, 146, 28, 41, 166, 21, 99],⟨areaIndex (0,3,8),true,(158483/1000000)⟩⟩, .regular ⟨.polynomial 34,[167, 14, 12, 42, 20, 147, 100],⟨areaIndex (0,8,9),true,(214267/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[56, 15, 13, 44, 50, 148, 101],⟨areaIndex (1,8,9),true,(46597/200000)⟩⟩, .regular ⟨.polynomial 35,[178, 6, 169, 162, 81, 146, 131],⟨areaIndex (1,4,8),true,(97019/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(97019/1000000)⟩, ⟨areaIndex (1,8,9),true,(46597/200000)⟩, ⟨areaIndex (0,8,9),true,(214267/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(158483/1000000)⟩, ⟨areaIndex (1,4,7),true,(3197/20000)⟩, ⟨areaIndex (0,2,8),true,(9697/62500)⟩,
   ⟨areaIndex (4,5,8),true,(24309/250000)⟩, ⟨areaIndex (3,5,8),true,(29967/200000)⟩, ⟨areaIndex (1,5,8),true,(115589/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(94549/1000000)⟩, ⟨areaIndex (2,4,8),true,(10307/62500)⟩, ⟨areaIndex (3,5,7),true,(175387/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 50,[176, 136, 170, 148, 5, 141, 30],⟨areaIndex (0,7,9),true,(60923/500000)⟩⟩, .regular ⟨.polynomial 10,[22, 139, 164, 149, 47, 145, 98],⟨areaIndex (1,7,9),true,(64757/500000)⟩⟩,
   .regular ⟨.polynomial 37,[172, 11, 8],⟨areaIndex (0,4,5),true,(56957/200000)⟩⟩, .regular ⟨.polynomial 38,[12, 5, 140],⟨areaIndex (0,5,9),true,(50227/125000)⟩⟩,
   .regular ⟨.polynomial 11,[18, 166, 159],⟨areaIndex (1,2,3),true,(166917/500000)⟩⟩, .regular ⟨.polynomial 39,[5, 13, 11],⟨areaIndex (1,4,5),true,(77461/250000)⟩⟩,
   .regular ⟨.polynomial 40,[10, 4, 147],⟨areaIndex (1,4,9),true,(95591/250000)⟩⟩, .regular ⟨.polynomial 51,[15, 50, 146],⟨areaIndex (1,5,7),true,(354429/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[18, 158, 14],⟨areaIndex (2,4,5),true,(88787/250000)⟩⟩, .regular ⟨.polynomial 14,[20, 153, 147],⟨areaIndex (3,5,9),true,(361387/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[26],⟨areaIndex (2,5,9),false,(131909/200000)⟩⟩, .regular ⟨.polynomial 17,[28],⟨areaIndex (4,5,9),false,(667/1000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(667/1000)⟩, ⟨areaIndex (2,5,9),false,(131909/200000)⟩, ⟨areaIndex (3,5,9),true,(361387/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(88787/250000)⟩, ⟨areaIndex (1,5,7),true,(354429/1000000)⟩, ⟨areaIndex (1,4,9),true,(95591/250000)⟩,
   ⟨areaIndex (1,4,5),true,(77461/250000)⟩, ⟨areaIndex (1,2,3),true,(166917/500000)⟩, ⟨areaIndex (0,5,9),true,(50227/125000)⟩,
   ⟨areaIndex (0,4,5),true,(56957/200000)⟩, ⟨areaIndex (1,7,9),true,(64757/500000)⟩, ⟨areaIndex (0,7,9),true,(60923/500000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 19,[7],⟨areaIndex (1,2,5),true,(166917/500000)⟩⟩, .regular ⟨.polynomial 20,[10],⟨areaIndex (0,2,5),true,(56957/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[144, 20, 23, 184, 194, 26, 177],⟨areaIndex (1,3,8),true,(229503/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[145, 21, 24, 185, 49, 19, 7],⟨areaIndex (1,7,8),true,(15241/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[146, 22, 25, 186, 193, 173, 41],⟨areaIndex (2,3,8),true,(169509/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[147, 23, 26, 187, 43, 170, 35],⟨areaIndex (2,7,8),true,(7967/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[148, 24, 27, 188, 190, 164, 29],⟨areaIndex (3,7,8),true,(20579/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[146, 174, 181, 33, 198, 195, 32],⟨areaIndex (0,4,7),true,(17037/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[147, 175, 182, 34, 14, 11, 167],⟨areaIndex (4,5,7),true,(157187/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[147, 28, 29, 6, 185, 175, 38],⟨areaIndex (2,8,9),true,(148627/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[147, 166, 20, 184, 22, 54, 37],⟨areaIndex (4,7,8),true,(130327/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,2,5, false⟩,[147, 164, 21, 27, 10, 126, 12],⟨areaIndex (2,5,7),false,(119361/200000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,5,7),false,(119361/200000)⟩, ⟨areaIndex (4,7,8),true,(130327/1000000)⟩, ⟨areaIndex (2,8,9),true,(148627/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(157187/1000000)⟩, ⟨areaIndex (0,4,7),true,(17037/100000)⟩, ⟨areaIndex (3,7,8),true,(20579/200000)⟩,
   ⟨areaIndex (2,7,8),true,(7967/62500)⟩, ⟨areaIndex (2,3,8),true,(169509/500000)⟩, ⟨areaIndex (1,7,8),true,(15241/100000)⟩,
   ⟨areaIndex (1,3,8),true,(229503/1000000)⟩, ⟨areaIndex (0,2,5),true,(56957/200000)⟩, ⟨areaIndex (1,2,5),true,(166917/500000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[121, 35, 42, 179, 205, 204, 202],⟨areaIndex (0,1,7),true,(3747/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[122, 32, 175, 8, 12, 188],⟨areaIndex (1,5,8),true,(117291/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[2, 165, 8, 176, 183, 173, 172],⟨areaIndex (3,4,8),true,(1906/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,0,5, true⟩,[16, 164, 5, 177, 13, 23],⟨areaIndex (0,5,8),true,(19363/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[17, 165, 6, 178, 53, 18],⟨areaIndex (3,5,8),true,(4689/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,4,5, false⟩,[18, 166, 7, 179, 20, 45],⟨areaIndex (4,5,8),true,(24521/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[130, 168, 174, 41, 25, 17, 194],⟨areaIndex (1,2,7),true,(37477/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,0,2, false⟩,[19, 169, 172, 10, 207, 17, 205],⟨areaIndex (0,2,7),true,(2494/15625)⟩⟩,
   .regular ⟨.polynomial 23,[13, 171],⟨areaIndex (2,3,5),true,(140549/200000)⟩⟩, .regular ⟨.polynomial 41,[36, 5, 4],⟨areaIndex (0,3,5),true,(202673/500000)⟩⟩,
   .regular ⟨.polynomial 52,[204, 6, 4],⟨areaIndex (0,4,5),true,(287899/1000000)⟩⟩, .regular ⟨.polynomial 24,[15, 34, 176],⟨areaIndex (0,4,9),true,(6019/15625)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(6019/15625)⟩, ⟨areaIndex (0,4,5),true,(287899/1000000)⟩, ⟨areaIndex (0,3,5),true,(202673/500000)⟩,
   ⟨areaIndex (2,3,5),true,(140549/200000)⟩, ⟨areaIndex (0,2,7),true,(2494/15625)⟩, ⟨areaIndex (1,2,7),true,(37477/250000)⟩,
   ⟨areaIndex (4,5,8),true,(24521/250000)⟩, ⟨areaIndex (3,5,8),true,(4689/31250)⟩, ⟨areaIndex (0,5,8),true,(19363/200000)⟩,
   ⟨areaIndex (3,4,8),true,(1906/15625)⟩, ⟨areaIndex (1,5,8),true,(117291/1000000)⟩, ⟨areaIndex (0,1,7),true,(3747/31250)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 42,[8, 38, 173],⟨areaIndex (0,5,9),true,(202041/500000)⟩⟩, .regular ⟨.polynomial 25,[6, 199, 192],⟨areaIndex (1,2,3),true,(83977/250000)⟩⟩,
   .regular ⟨.polynomial 43,[12, 22, 177],⟨areaIndex (1,5,7),true,(362701/1000000)⟩⟩, .regular ⟨.polynomial 53,[13, 40, 176],⟨areaIndex (1,5,9),true,(110819/250000)⟩⟩,
   .regular ⟨.polynomial 44,[50, 190, 10],⟨areaIndex (2,4,5),true,(88999/250000)⟩⟩, .regular ⟨.polynomial 26,[191, 23, 180],⟨areaIndex (2,5,7),true,(4898/15625)⟩⟩,
   .regular ⟨.polynomial 27,[192, 20, 179],⟨areaIndex (2,5,9),true,(334627/1000000)⟩⟩, .regular ⟨.polynomial 0,[22, 184, 181],⟨areaIndex (4,5,9),true,(343187/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[21, 185, 180],⟨areaIndex (4,8,9),true,(316327/1000000)⟩⟩, .regular ⟨.polynomial 45,[7, 3, 32, 200, 142],⟨areaIndex (1,2,7),true,(37581/250000)⟩⟩,
   .regular ⟨.polynomial 46,[223, 193, 12, 203, 143],⟨areaIndex (0,3,4),true,(32149/200000)⟩⟩, .regular ⟨.polynomial 3,[9, 194, 210, 204, 144],⟨areaIndex (1,3,4),true,(220871/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(220871/1000000)⟩, ⟨areaIndex (0,3,4),true,(32149/200000)⟩, ⟨areaIndex (1,2,7),true,(37581/250000)⟩,
   ⟨areaIndex (4,8,9),true,(316327/1000000)⟩, ⟨areaIndex (4,5,9),true,(343187/1000000)⟩, ⟨areaIndex (2,5,9),true,(334627/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(4898/15625)⟩, ⟨areaIndex (2,4,5),true,(88999/250000)⟩, ⟨areaIndex (1,5,9),true,(110819/250000)⟩,
   ⟨areaIndex (1,5,7),true,(362701/1000000)⟩, ⟨areaIndex (1,2,3),true,(83977/250000)⟩, ⟨areaIndex (0,5,9),true,(202041/500000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 5,[224, 3, 218, 200, 177],⟨areaIndex (2,4,8),true,(41423/250000)⟩⟩, .regular ⟨.polynomial 47,[35, 186, 12, 199, 38],⟨areaIndex (0,5,8),true,(48567/500000)⟩⟩,
   .regular ⟨.polynomial 30,[37, 21, 213, 200, 147],⟨areaIndex (1,5,8),true,(11737/100000)⟩⟩, .regular ⟨.polynomial 6,[18, 188, 201, 41, 40],⟨areaIndex (3,5,8),true,(150049/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[11, 189, 202, 8, 41],⟨areaIndex (4,5,8),true,(98589/1000000)⟩⟩, .regular ⟨.polynomial 32,[210, 14, 200, 7, 12, 215, 150],⟨areaIndex (1,4,7),true,(32697/200000)⟩⟩,
   .regular ⟨.polynomial 33,[7, 204, 27, 40, 224, 21, 157],⟨areaIndex (0,3,8),true,(159561/1000000)⟩⟩, .regular ⟨.polynomial 34,[225, 12, 10, 41, 19, 205, 158],⟨areaIndex (0,8,9),true,(43559/200000)⟩⟩,
   .regular ⟨.polynomial 49,[56, 13, 11, 43, 49, 206, 159],⟨areaIndex (1,8,9),true,(60203/250000)⟩⟩, .regular ⟨.polynomial 54,[236, 194, 227, 17, 139, 13, 185],⟨areaIndex (1,4,8),true,(50037/500000)⟩⟩,
   .regular ⟨.polynomial 36,[234, 196, 23, 206, 44, 199, 161],⟨areaIndex (0,7,9),true,(61377/500000)⟩⟩, .regular ⟨.polynomial 10,[21, 197, 222, 207, 46, 203, 156],⟨areaIndex (1,7,9),true,(26163/200000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(26163/200000)⟩, ⟨areaIndex (0,7,9),true,(61377/500000)⟩, ⟨areaIndex (1,4,8),true,(50037/500000)⟩,
   ⟨areaIndex (1,8,9),true,(60203/250000)⟩, ⟨areaIndex (0,8,9),true,(43559/200000)⟩, ⟨areaIndex (0,3,8),true,(159561/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(32697/200000)⟩, ⟨areaIndex (4,5,8),true,(98589/1000000)⟩, ⟨areaIndex (3,5,8),true,(150049/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(11737/100000)⟩, ⟨areaIndex (0,5,8),true,(48567/500000)⟩, ⟨areaIndex (2,4,8),true,(41423/250000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 37,[230, 10, 7],⟨areaIndex (0,4,5),true,(288723/1000000)⟩⟩, .regular ⟨.polynomial 38,[11, 5, 198],⟨areaIndex (0,5,9),true,(407929/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[16, 224, 217],⟨areaIndex (1,2,3),true,(84081/250000)⟩⟩, .regular ⟨.polynomial 39,[5, 12, 10],⟨areaIndex (1,4,5),true,(316033/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[10, 4, 205],⟨areaIndex (1,4,9),true,(3873/10000)⟩⟩, .regular ⟨.polynomial 51,[14, 49, 204],⟨areaIndex (1,5,7),true,(18139/50000)⟩⟩,
   .regular ⟨.polynomial 12,[17, 216, 13],⟨areaIndex (2,4,5),true,(357281/1000000)⟩⟩, .regular ⟨.polynomial 17,[23],⟨areaIndex (2,5,9),false,(656813/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[25],⟨areaIndex (4,5,9),false,(665373/1000000)⟩⟩, .regular ⟨.polynomial 19,[6],⟨areaIndex (1,2,5),true,(84081/250000)⟩⟩,
   .regular ⟨.polynomial 20,[9],⟨areaIndex (0,2,5),true,(288723/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[201, 18, 21, 241, 251, 23, 234],⟨areaIndex (1,3,8),true,(229699/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(229699/1000000)⟩, ⟨areaIndex (0,2,5),true,(288723/1000000)⟩, ⟨areaIndex (1,2,5),true,(84081/250000)⟩,
   ⟨areaIndex (4,5,9),false,(665373/1000000)⟩, ⟨areaIndex (2,5,9),false,(656813/1000000)⟩, ⟨areaIndex (2,4,5),true,(357281/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(18139/50000)⟩, ⟨areaIndex (1,4,9),true,(3873/10000)⟩, ⟨areaIndex (1,4,5),true,(316033/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(84081/250000)⟩, ⟨areaIndex (0,5,9),true,(407929/1000000)⟩, ⟨areaIndex (0,4,5),true,(288723/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[202, 19, 22, 242, 47, 18, 6],⟨areaIndex (1,7,8),true,(77271/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[203, 20, 23, 243, 250, 230, 40],⟨areaIndex (2,3,8),true,(169573/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[204, 21, 24, 244, 42, 227, 32],⟨areaIndex (2,7,8),true,(63981/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[202, 230, 237, 29, 254, 251, 28],⟨areaIndex (0,4,7),true,(170689/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[203, 231, 238, 30, 12, 9, 223],⟨areaIndex (4,5,7),true,(79151/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[203, 25, 26, 5, 241, 231, 34],⟨areaIndex (2,8,9),true,(37263/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[203, 222, 18, 240, 20, 51, 33],⟨areaIndex (4,7,8),true,(26543/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,2,5, false⟩,[203, 220, 19, 25, 9, 182, 11],⟨areaIndex (2,5,7),false,(595767/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[177, 91, 38, 235, 261, 260, 258],⟨areaIndex (0,1,7),true,(30011/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[178, 92, 39, 236, 18, 11],⟨areaIndex (1,2,7),true,(150723/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[179, 30, 232, 8, 12, 245],⟨areaIndex (1,5,8),true,(58891/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[3, 222, 8, 233, 240, 230, 229],⟨areaIndex (3,4,8),true,(61017/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(61017/500000)⟩, ⟨areaIndex (1,5,8),true,(58891/500000)⟩, ⟨areaIndex (1,2,7),true,(150723/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(30011/250000)⟩, ⟨areaIndex (2,5,7),false,(595767/1000000)⟩, ⟨areaIndex (4,7,8),true,(26543/200000)⟩,
   ⟨areaIndex (2,8,9),true,(37263/250000)⟩, ⟨areaIndex (4,5,7),true,(79151/500000)⟩, ⟨areaIndex (0,4,7),true,(170689/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(63981/500000)⟩, ⟨areaIndex (2,3,8),true,(169573/500000)⟩, ⟨areaIndex (1,7,8),true,(77271/500000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,5), 8,0,5, true⟩,[16, 221, 6, 234, 13, 22],⟨areaIndex (0,5,8),true,(1233/12500)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[17, 222, 7, 235, 52, 75],⟨areaIndex (3,5,8),true,(150673/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,4,5, false⟩,[18, 223, 8, 236, 19, 42],⟨areaIndex (4,5,8),true,(99181/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,0,2, false⟩,[18, 225, 228, 10, 263, 16, 261],⟨areaIndex (0,2,7),true,(160329/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[33, 3, 2],⟨areaIndex (0,3,5),true,(204437/500000)⟩⟩, .regular ⟨.polynomial 52,[259, 4, 2],⟨areaIndex (0,4,5),true,(290821/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[14, 31, 231],⟨areaIndex (0,4,9),true,(386443/1000000)⟩⟩, .regular ⟨.polynomial 42,[6, 35, 228],⟨areaIndex (0,5,9),true,(81887/200000)⟩⟩,
   .regular ⟨.polynomial 25,[10, 254, 247],⟨areaIndex (1,2,3),true,(336723/1000000)⟩⟩, .regular ⟨.polynomial 43,[10, 20, 232],⟨areaIndex (1,5,7),true,(91331/250000)⟩⟩,
   .regular ⟨.polynomial 53,[11, 37, 231],⟨areaIndex (1,5,9),true,(225797/500000)⟩⟩, .regular ⟨.polynomial 44,[46, 245, 8],⟨areaIndex (2,4,5),true,(357873/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(357873/1000000)⟩, ⟨areaIndex (1,5,9),true,(225797/500000)⟩, ⟨areaIndex (1,5,7),true,(91331/250000)⟩,
   ⟨areaIndex (1,2,3),true,(336723/1000000)⟩, ⟨areaIndex (0,5,9),true,(81887/200000)⟩, ⟨areaIndex (0,4,9),true,(386443/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(290821/1000000)⟩, ⟨areaIndex (0,3,5),true,(204437/500000)⟩, ⟨areaIndex (0,2,7),true,(160329/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(99181/1000000)⟩, ⟨areaIndex (3,5,8),true,(150673/1000000)⟩, ⟨areaIndex (0,5,8),true,(1233/12500)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 26,[246, 21, 235],⟨areaIndex (2,5,7),true,(156981/500000)⟩⟩, .regular ⟨.polynomial 27,[247, 19, 234],⟨areaIndex (2,5,9),true,(83763/250000)⟩⟩,
   .regular ⟨.polynomial 0,[21, 239, 236],⟨areaIndex (4,5,9),true,(172151/500000)⟩⟩, .regular ⟨.polynomial 28,[20, 240, 235],⟨areaIndex (4,8,9),true,(63743/200000)⟩⟩,
   .regular ⟨.polynomial 45,[7, 3, 30, 255, 197],⟨areaIndex (1,2,7),true,(151043/1000000)⟩⟩, .regular ⟨.polynomial 46,[278, 248, 12, 258, 198],⟨areaIndex (0,3,4),true,(16183/100000)⟩⟩,
   .regular ⟨.polynomial 3,[9, 249, 265, 259, 199],⟨areaIndex (1,3,4),true,(44191/200000)⟩⟩, .regular ⟨.polynomial 5,[279, 3, 273, 255, 232],⟨areaIndex (2,4,8),true,(521/3125)⟩⟩,
   .regular ⟨.polynomial 47,[33, 241, 12, 254, 36],⟨areaIndex (0,5,8),true,(49427/500000)⟩⟩, .regular ⟨.polynomial 30,[35, 19, 268, 255, 202],⟨areaIndex (1,5,8),true,(118013/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[10, 243, 256, 7, 38],⟨areaIndex (4,5,8),true,(49711/500000)⟩⟩, .regular ⟨.polynomial 32,[264, 13, 254, 6, 11, 269, 204],⟨areaIndex (1,4,7),true,(82279/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(82279/500000)⟩, ⟨areaIndex (4,5,8),true,(49711/500000)⟩, ⟨areaIndex (1,5,8),true,(118013/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(49427/500000)⟩, ⟨areaIndex (2,4,8),true,(521/3125)⟩, ⟨areaIndex (1,3,4),true,(44191/200000)⟩,
   ⟨areaIndex (0,3,4),true,(16183/100000)⟩, ⟨areaIndex (1,2,7),true,(151043/1000000)⟩, ⟨areaIndex (4,8,9),true,(63743/200000)⟩,
   ⟨areaIndex (4,5,9),true,(172151/500000)⟩, ⟨areaIndex (2,5,9),true,(83763/250000)⟩, ⟨areaIndex (2,5,7),true,(156981/500000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 33,[6, 258, 24, 37, 278, 75, 211],⟨areaIndex (0,3,8),true,(160387/1000000)⟩⟩, .regular ⟨.polynomial 34,[279, 11, 9, 38, 18, 259, 212],⟨areaIndex (0,8,9),true,(55173/250000)⟩⟩,
   .regular ⟨.polynomial 49,[52, 12, 10, 40, 45, 260, 213],⟨areaIndex (1,8,9),true,(61283/250000)⟩⟩, .regular ⟨.polynomial 54,[290, 248, 281, 16, 193, 12, 239],⟨areaIndex (1,4,8),true,(101081/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[288, 250, 22, 260, 41, 253, 215],⟨areaIndex (0,7,9),true,(123639/1000000)⟩⟩, .regular ⟨.polynomial 10,[20, 251, 276, 261, 43, 257, 210],⟨areaIndex (1,7,9),true,(65577/500000)⟩⟩,
   .regular ⟨.polynomial 37,[284, 9, 7],⟨areaIndex (0,4,5),true,(72819/250000)⟩⟩, .regular ⟨.polynomial 38,[10, 5, 252],⟨areaIndex (0,5,9),true,(206273/500000)⟩⟩,
   .regular ⟨.polynomial 11,[15, 278, 271],⟨areaIndex (1,2,3),true,(337043/1000000)⟩⟩, .regular ⟨.polynomial 39,[5, 11, 10],⟨areaIndex (1,4,5),true,(79629/250000)⟩⟩,
   .regular ⟨.polynomial 40,[10, 4, 259],⟨areaIndex (1,4,9),true,(48589/125000)⟩⟩, .regular ⟨.polynomial 51,[13, 46, 258],⟨areaIndex (1,5,7),true,(73111/200000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(73111/200000)⟩, ⟨areaIndex (1,4,9),true,(48589/125000)⟩, ⟨areaIndex (1,4,5),true,(79629/250000)⟩,
   ⟨areaIndex (1,2,3),true,(337043/1000000)⟩, ⟨areaIndex (0,5,9),true,(206273/500000)⟩, ⟨areaIndex (0,4,5),true,(72819/250000)⟩,
   ⟨areaIndex (1,7,9),true,(65577/500000)⟩, ⟨areaIndex (0,7,9),true,(123639/1000000)⟩, ⟨areaIndex (1,4,8),true,(101081/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(61283/250000)⟩, ⟨areaIndex (0,8,9),true,(55173/250000)⟩, ⟨areaIndex (0,3,8),true,(160387/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 12,[16, 270, 13],⟨areaIndex (2,4,5),true,(179571/500000)⟩⟩, .regular ⟨.polynomial 17,[22],⟨areaIndex (2,5,9),false,(327849/500000)⟩⟩,
   .regular ⟨.polynomial 17,[24],⟨areaIndex (4,5,9),false,(166237/250000)⟩⟩, .regular ⟨.polynomial 19,[6],⟨areaIndex (1,2,5),true,(337043/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[9],⟨areaIndex (0,2,5),true,(72819/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[255, 18, 20, 295, 305, 22, 288],⟨areaIndex (1,3,8),true,(11491/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[256, 19, 21, 296, 45, 18, 6],⟨areaIndex (1,7,8),true,(77607/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[257, 20, 22, 297, 304, 284, 94],⟨areaIndex (2,3,8),true,(42403/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[258, 21, 23, 298, 40, 281, 31],⟨areaIndex (2,7,8),true,(16023/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[256, 284, 291, 28, 308, 305, 27],⟨areaIndex (0,4,7),true,(42739/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[257, 285, 292, 29, 12, 9, 277],⟨areaIndex (4,5,7),true,(31777/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[257, 45, 25, 5, 295, 285, 33],⟨areaIndex (2,8,9),true,(7459/50000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(7459/50000)⟩, ⟨areaIndex (4,5,7),true,(31777/200000)⟩, ⟨areaIndex (0,4,7),true,(42739/250000)⟩,
   ⟨areaIndex (2,7,8),true,(16023/125000)⟩, ⟨areaIndex (2,3,8),true,(42403/125000)⟩, ⟨areaIndex (1,7,8),true,(77607/500000)⟩,
   ⟨areaIndex (1,3,8),true,(11491/50000)⟩, ⟨areaIndex (0,2,5),true,(72819/250000)⟩, ⟨areaIndex (1,2,5),true,(337043/1000000)⟩,
   ⟨areaIndex (4,5,9),false,(166237/250000)⟩, ⟨areaIndex (2,5,9),false,(327849/500000)⟩, ⟨areaIndex (2,4,5),true,(179571/500000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[257, 276, 18, 294, 20, 48, 32],⟨areaIndex (4,7,8),true,(133737/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,2,5, false⟩,[257, 274, 19, 25, 9, 236, 11],⟨areaIndex (2,5,7),false,(2977/5000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[231, 145, 37, 289, 315, 314, 312],⟨areaIndex (0,1,7),true,(120087/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[232, 146, 38, 290, 18, 11],⟨areaIndex (1,2,7),true,(151227/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[233, 50, 286, 8, 12, 299],⟨areaIndex (1,5,8),true,(118133/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[3, 276, 8, 287, 294, 284, 283],⟨areaIndex (3,4,8),true,(30513/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,0,5, true⟩,[16, 275, 6, 288, 13, 22],⟨areaIndex (0,5,8),true,(3993/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[17, 276, 7, 289, 106, 129],⟨areaIndex (3,5,8),true,(150929/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,4,5, false⟩,[18, 277, 8, 290, 19, 41],⟨areaIndex (4,5,8),true,(99771/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,0,2, false⟩,[18, 279, 282, 10, 317, 16, 315],⟨areaIndex (0,2,7),true,(160729/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[33, 3, 2],⟨areaIndex (0,3,5),true,(411141/1000000)⟩⟩, .regular ⟨.polynomial 52,[313, 4, 2],⟨areaIndex (0,4,5),true,(73149/250000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(73149/250000)⟩, ⟨areaIndex (0,3,5),true,(411141/1000000)⟩, ⟨areaIndex (0,2,7),true,(160729/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(99771/1000000)⟩, ⟨areaIndex (3,5,8),true,(150929/1000000)⟩, ⟨areaIndex (0,5,8),true,(3993/40000)⟩,
   ⟨areaIndex (3,4,8),true,(30513/250000)⟩, ⟨areaIndex (1,5,8),true,(118133/1000000)⟩, ⟨areaIndex (1,2,7),true,(151227/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(120087/1000000)⟩, ⟨areaIndex (2,5,7),false,(2977/5000)⟩, ⟨areaIndex (4,7,8),true,(133737/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 24,[14, 31, 285],⟨areaIndex (0,4,9),true,(77519/200000)⟩⟩, .regular ⟨.polynomial 42,[6, 35, 282],⟨areaIndex (0,5,9),true,(413517/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[10, 308, 301],⟨areaIndex (1,2,3),true,(337227/1000000)⟩⟩, .regular ⟨.polynomial 43,[10, 20, 286],⟨areaIndex (1,5,7),true,(366347/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[11, 37, 285],⟨areaIndex (1,5,9),true,(91253/200000)⟩⟩, .regular ⟨.polynomial 44,[45, 299, 8],⟨areaIndex (2,4,5),true,(359491/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[300, 21, 289],⟨areaIndex (2,5,7),true,(39273/125000)⟩⟩, .regular ⟨.polynomial 27,[301, 19, 288],⟨areaIndex (2,5,9),true,(16759/50000)⟩⟩,
   .regular ⟨.polynomial 0,[21, 293, 290],⟨areaIndex (4,5,9),true,(68977/200000)⟩⟩, .regular ⟨.polynomial 28,[20, 294, 289],⟨areaIndex (4,8,9),true,(319737/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[7, 3, 30, 309, 251],⟨areaIndex (1,2,7),true,(75687/500000)⟩⟩, .regular ⟨.polynomial 46,[332, 302, 12, 312, 252],⟨areaIndex (0,3,4),true,(162527/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(162527/1000000)⟩, ⟨areaIndex (1,2,7),true,(75687/500000)⟩, ⟨areaIndex (4,8,9),true,(319737/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(68977/200000)⟩, ⟨areaIndex (2,5,9),true,(16759/50000)⟩, ⟨areaIndex (2,5,7),true,(39273/125000)⟩,
   ⟨areaIndex (2,4,5),true,(359491/1000000)⟩, ⟨areaIndex (1,5,9),true,(91253/200000)⟩, ⟨areaIndex (1,5,7),true,(366347/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(337227/1000000)⟩, ⟨areaIndex (0,5,9),true,(413517/1000000)⟩, ⟨areaIndex (0,4,9),true,(77519/200000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 3,[9, 303, 319, 313, 253],⟨areaIndex (1,3,4),true,(110503/500000)⟩⟩, .regular ⟨.polynomial 5,[333, 3, 327, 309, 286],⟨areaIndex (2,4,8),true,(4179/25000)⟩⟩,
   .regular ⟨.polynomial 47,[33, 295, 12, 308, 36],⟨areaIndex (0,5,8),true,(99963/1000000)⟩⟩, .regular ⟨.polynomial 30,[35, 19, 322, 309, 256],⟨areaIndex (1,5,8),true,(29557/250000)⟩⟩,
   .regular ⟨.polynomial 31,[10, 297, 310, 7, 38],⟨areaIndex (4,5,8),true,(1561/15625)⟩⟩, .regular ⟨.polynomial 32,[318, 13, 308, 6, 11, 323, 258],⟨areaIndex (1,4,7),true,(165073/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[6, 312, 24, 37, 332, 129, 265],⟨areaIndex (0,3,8),true,(40229/250000)⟩⟩, .regular ⟨.polynomial 34,[333, 11, 9, 38, 18, 313, 266],⟨areaIndex (0,8,9),true,(222399/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[52, 12, 10, 40, 45, 314, 267],⟨areaIndex (1,8,9),true,(49319/200000)⟩⟩, .regular ⟨.polynomial 54,[344, 302, 335, 16, 247, 12, 293],⟨areaIndex (1,4,8),true,(50821/500000)⟩⟩,
   .regular ⟨.polynomial 36,[342, 304, 22, 314, 41, 307, 269],⟨areaIndex (0,7,9),true,(124197/1000000)⟩⟩, .regular ⟨.polynomial 10,[20, 305, 330, 315, 43, 311, 264],⟨areaIndex (1,7,9),true,(131279/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(131279/1000000)⟩, ⟨areaIndex (0,7,9),true,(124197/1000000)⟩, ⟨areaIndex (1,4,8),true,(50821/500000)⟩,
   ⟨areaIndex (1,8,9),true,(49319/200000)⟩, ⟨areaIndex (0,8,9),true,(222399/1000000)⟩, ⟨areaIndex (0,3,8),true,(40229/250000)⟩,
   ⟨areaIndex (1,4,7),true,(165073/1000000)⟩, ⟨areaIndex (4,5,8),true,(1561/15625)⟩, ⟨areaIndex (1,5,8),true,(29557/250000)⟩,
   ⟨areaIndex (0,5,8),true,(99963/1000000)⟩, ⟨areaIndex (2,4,8),true,(4179/25000)⟩, ⟨areaIndex (1,3,4),true,(110503/500000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 37,[338, 9, 7],⟨areaIndex (0,4,5),true,(292867/1000000)⟩⟩, .regular ⟨.polynomial 38,[10, 5, 306],⟨areaIndex (0,5,9),true,(207681/500000)⟩⟩,
   .regular ⟨.polynomial 11,[15, 332, 325],⟨areaIndex (1,2,3),true,(168687/500000)⟩⟩, .regular ⟨.polynomial 39,[5, 11, 10],⟨areaIndex (1,4,5),true,(159887/500000)⟩⟩,
   .regular ⟨.polynomial 40,[10, 4, 313],⟨areaIndex (1,4,9),true,(48669/125000)⟩⟩, .regular ⟨.polynomial 51,[13, 46, 312],⟨areaIndex (1,5,7),true,(183221/500000)⟩⟩,
   .regular ⟨.polynomial 12,[16, 324, 13],⟨areaIndex (2,4,5),true,(5626/15625)⟩⟩, .regular ⟨.polynomial 17,[22],⟨areaIndex (2,5,9),false,(131023/200000)⟩⟩,
   .regular ⟨.polynomial 17,[24],⟨areaIndex (4,5,9),false,(33241/50000)⟩⟩, .regular ⟨.polynomial 19,[6],⟨areaIndex (1,2,5),true,(168687/500000)⟩⟩,
   .regular ⟨.polynomial 20,[9],⟨areaIndex (0,2,5),true,(292867/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[309, 18, 20, 349, 359, 22, 342],⟨areaIndex (1,3,8),true,(114949/500000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(114949/500000)⟩, ⟨areaIndex (0,2,5),true,(292867/1000000)⟩, ⟨areaIndex (1,2,5),true,(168687/500000)⟩,
   ⟨areaIndex (4,5,9),false,(33241/50000)⟩, ⟨areaIndex (2,5,9),false,(131023/200000)⟩, ⟨areaIndex (2,4,5),true,(5626/15625)⟩,
   ⟨areaIndex (1,5,7),true,(183221/500000)⟩, ⟨areaIndex (1,4,9),true,(48669/125000)⟩, ⟨areaIndex (1,4,5),true,(159887/500000)⟩,
   ⟨areaIndex (1,2,3),true,(168687/500000)⟩, ⟨areaIndex (0,5,9),true,(207681/500000)⟩, ⟨areaIndex (0,4,5),true,(292867/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[310, 19, 21, 350, 45, 18, 6],⟨areaIndex (1,7,8),true,(155483/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[311, 20, 22, 351, 358, 338, 148],⟨areaIndex (2,3,8),true,(339269/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[312, 21, 23, 352, 40, 335, 31],⟨areaIndex (2,7,8),true,(8019/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[310, 338, 345, 28, 362, 359, 27],⟨areaIndex (0,4,7),true,(171123/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[311, 339, 346, 29, 12, 9, 331],⟨areaIndex (4,5,7),true,(159177/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[311, 45, 25, 5, 349, 339, 33],⟨areaIndex (2,8,9),true,(149229/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[311, 330, 18, 348, 20, 48, 32],⟨areaIndex (4,7,8),true,(134261/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,2,5, false⟩,[311, 328, 19, 25, 9, 290, 11],⟨areaIndex (2,5,7),false,(119043/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[285, 199, 37, 343, 369, 368, 366],⟨areaIndex (0,1,7),true,(60053/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[286, 200, 38, 344, 18, 11],⟨areaIndex (1,2,7),true,(75729/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[287, 50, 340, 8, 12, 353],⟨areaIndex (1,5,8),true,(118283/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[3, 330, 8, 341, 348, 338, 337],⟨areaIndex (3,4,8),true,(122061/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(122061/1000000)⟩, ⟨areaIndex (1,5,8),true,(118283/1000000)⟩, ⟨areaIndex (1,2,7),true,(75729/500000)⟩,
   ⟨areaIndex (0,1,7),true,(60053/500000)⟩, ⟨areaIndex (2,5,7),false,(119043/200000)⟩, ⟨areaIndex (4,7,8),true,(134261/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(149229/1000000)⟩, ⟨areaIndex (4,5,7),true,(159177/1000000)⟩, ⟨areaIndex (0,4,7),true,(171123/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(8019/62500)⟩, ⟨areaIndex (2,3,8),true,(339269/1000000)⟩, ⟨areaIndex (1,7,8),true,(155483/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,5), 8,0,5, true⟩,[16, 329, 6, 342, 13, 22],⟨areaIndex (0,5,8),true,(5027/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[17, 330, 7, 343, 160, 183],⟨areaIndex (3,5,8),true,(151063/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,4,5, false⟩,[18, 331, 8, 344, 19, 41],⟨areaIndex (4,5,8),true,(50037/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,0,2, false⟩,[18, 333, 336, 10, 371, 16, 369],⟨areaIndex (0,2,7),true,(32193/200000)⟩⟩,
   .regular ⟨.polynomial 41,[33, 3, 2],⟨areaIndex (0,3,5),true,(412519/1000000)⟩⟩, .regular ⟨.polynomial 52,[367, 4, 2],⟨areaIndex (0,4,5),true,(146807/500000)⟩⟩,
   .regular ⟨.polynomial 24,[14, 31, 339],⟨areaIndex (0,4,9),true,(2427/6250)⟩⟩, .regular ⟨.polynomial 42,[6, 35, 336],⟨areaIndex (0,5,9),true,(415939/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[10, 362, 355],⟨areaIndex (1,2,3),true,(168729/500000)⟩⟩, .regular ⟨.polynomial 43,[10, 20, 340],⟨areaIndex (1,5,7),true,(183383/500000)⟩⟩,
   .regular ⟨.polynomial 53,[11, 37, 339],⟨areaIndex (1,5,9),true,(228939/500000)⟩⟩, .regular ⟨.polynomial 44,[45, 353, 8],⟨areaIndex (2,4,5),true,(180117/500000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(180117/500000)⟩, ⟨areaIndex (1,5,9),true,(228939/500000)⟩, ⟨areaIndex (1,5,7),true,(183383/500000)⟩,
   ⟨areaIndex (1,2,3),true,(168729/500000)⟩, ⟨areaIndex (0,5,9),true,(415939/1000000)⟩, ⟨areaIndex (0,4,9),true,(2427/6250)⟩,
   ⟨areaIndex (0,4,5),true,(146807/500000)⟩, ⟨areaIndex (0,3,5),true,(412519/1000000)⟩, ⟨areaIndex (0,2,7),true,(32193/200000)⟩,
   ⟨areaIndex (4,5,8),true,(50037/500000)⟩, ⟨areaIndex (3,5,8),true,(151063/1000000)⟩, ⟨areaIndex (0,5,8),true,(5027/50000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 26,[354, 21, 343],⟨areaIndex (2,5,7),true,(4911/15625)⟩⟩, .regular ⟨.polynomial 27,[355, 19, 342],⟨areaIndex (2,5,9),true,(335229/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[21, 347, 344],⟨areaIndex (4,5,9),true,(345177/1000000)⟩⟩, .regular ⟨.polynomial 28,[20, 348, 343],⟨areaIndex (4,8,9),true,(320261/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[7, 3, 30, 363, 305],⟨areaIndex (1,2,7),true,(37883/250000)⟩⟩, .regular ⟨.polynomial 46,[386, 356, 12, 366, 306],⟨areaIndex (0,3,4),true,(162951/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[9, 357, 373, 367, 307],⟨areaIndex (1,3,4),true,(22103/100000)⟩⟩, .regular ⟨.polynomial 5,[387, 3, 381, 363, 340],⟨areaIndex (2,4,8),true,(83693/500000)⟩⟩,
   .regular ⟨.polynomial 47,[33, 349, 12, 362, 36],⟨areaIndex (0,5,8),true,(100621/1000000)⟩⟩, .regular ⟨.polynomial 30,[35, 19, 376, 363, 310],⟨areaIndex (1,5,8),true,(118333/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[10, 351, 364, 7, 38],⟨areaIndex (4,5,8),true,(5007/50000)⟩⟩, .regular ⟨.polynomial 32,[372, 13, 362, 6, 11, 377, 312],⟨areaIndex (1,4,7),true,(82647/500000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(82647/500000)⟩, ⟨areaIndex (4,5,8),true,(5007/50000)⟩, ⟨areaIndex (1,5,8),true,(118333/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(100621/1000000)⟩, ⟨areaIndex (2,4,8),true,(83693/500000)⟩, ⟨areaIndex (1,3,4),true,(22103/100000)⟩,
   ⟨areaIndex (0,3,4),true,(162951/1000000)⟩, ⟨areaIndex (1,2,7),true,(37883/250000)⟩, ⟨areaIndex (4,8,9),true,(320261/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(345177/1000000)⟩, ⟨areaIndex (2,5,9),true,(335229/1000000)⟩, ⟨areaIndex (2,5,7),true,(4911/15625)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 33,[6, 366, 24, 37, 386, 183, 319],⟨areaIndex (0,3,8),true,(40311/250000)⟩⟩, .regular ⟨.polynomial 34,[387, 11, 9, 38, 18, 367, 320],⟨areaIndex (0,8,9),true,(223417/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[52, 12, 10, 40, 45, 368, 321],⟨areaIndex (1,8,9),true,(123669/500000)⟩⟩, .regular ⟨.polynomial 54,[398, 356, 389, 16, 301, 12, 347],⟨areaIndex (1,4,8),true,(50923/500000)⟩⟩,
   .regular ⟨.polynomial 36,[396, 358, 22, 368, 41, 361, 323],⟨areaIndex (0,7,9),true,(124533/1000000)⟩⟩, .regular ⟨.polynomial 10,[20, 359, 384, 369, 43, 365, 318],⟨areaIndex (1,7,9),true,(131337/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[392, 9, 7],⟨areaIndex (0,4,5),true,(293761/1000000)⟩⟩, .regular ⟨.polynomial 38,[10, 5, 360],⟨areaIndex (0,5,9),true,(208519/500000)⟩⟩,
   .regular ⟨.polynomial 11,[15, 386, 379],⟨areaIndex (1,2,3),true,(84383/250000)⟩⟩, .regular ⟨.polynomial 39,[5, 11, 10],⟨areaIndex (1,4,5),true,(320319/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[10, 4, 367],⟨areaIndex (1,4,9),true,(389631/1000000)⟩⟩, .regular ⟨.polynomial 51,[13, 46, 366],⟨areaIndex (1,5,7),true,(11463/31250)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(11463/31250)⟩, ⟨areaIndex (1,4,9),true,(389631/1000000)⟩, ⟨areaIndex (1,4,5),true,(320319/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(84383/250000)⟩, ⟨areaIndex (0,5,9),true,(208519/500000)⟩, ⟨areaIndex (0,4,5),true,(293761/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(131337/1000000)⟩, ⟨areaIndex (0,7,9),true,(124533/1000000)⟩, ⟨areaIndex (1,4,8),true,(50923/500000)⟩,
   ⟨areaIndex (1,8,9),true,(123669/500000)⟩, ⟨areaIndex (0,8,9),true,(223417/1000000)⟩, ⟨areaIndex (0,3,8),true,(40311/250000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 12,[16, 378, 13],⟨areaIndex (2,4,5),true,(180263/500000)⟩⟩, .regular ⟨.polynomial 17,[22],⟨areaIndex (2,5,9),false,(654823/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[24],⟨areaIndex (4,5,9),false,(664771/1000000)⟩⟩, .regular ⟨.polynomial 19,[6],⟨areaIndex (1,2,5),true,(84383/250000)⟩⟩,
   .regular ⟨.polynomial 20,[9],⟨areaIndex (0,2,5),true,(293761/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[363, 18, 20, 403, 413, 22, 396],⟨areaIndex (1,3,8),true,(229943/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[364, 19, 21, 404, 45, 18, 6],⟨areaIndex (1,7,8),true,(155609/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[365, 20, 22, 405, 412, 392, 202],⟨areaIndex (2,3,8),true,(339291/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[366, 21, 23, 406, 40, 389, 31],⟨areaIndex (2,7,8),true,(128369/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[364, 392, 399, 28, 416, 413, 27],⟨areaIndex (0,4,7),true,(85611/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[365, 393, 400, 29, 12, 9, 385],⟨areaIndex (4,5,7),true,(9957/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[365, 45, 25, 5, 403, 393, 33],⟨areaIndex (2,8,9),true,(149251/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(149251/1000000)⟩, ⟨areaIndex (4,5,7),true,(9957/62500)⟩, ⟨areaIndex (0,4,7),true,(85611/500000)⟩,
   ⟨areaIndex (2,7,8),true,(128369/1000000)⟩, ⟨areaIndex (2,3,8),true,(339291/1000000)⟩, ⟨areaIndex (1,7,8),true,(155609/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(229943/1000000)⟩, ⟨areaIndex (0,2,5),true,(293761/1000000)⟩, ⟨areaIndex (1,2,5),true,(84383/250000)⟩,
   ⟨areaIndex (4,5,9),false,(664771/1000000)⟩, ⟨areaIndex (2,5,9),false,(654823/1000000)⟩, ⟨areaIndex (2,4,5),true,(180263/500000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[365, 384, 18, 402, 20, 48, 32],⟨areaIndex (4,7,8),true,(134473/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,2,5, false⟩,[365, 382, 19, 25, 9, 344, 11],⟨areaIndex (2,5,7),false,(297563/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[339, 253, 37, 397, 17, 10],⟨areaIndex (1,2,7),true,(75787/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[340, 49, 393, 7, 11, 406],⟨areaIndex (1,5,8),true,(118359/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[2, 383, 7, 394, 401, 391, 390],⟨areaIndex (3,4,8),true,(61033/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,0,5, true⟩,[15, 382, 5, 395, 12, 21],⟨areaIndex (0,5,8),true,(100949/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[16, 383, 6, 396, 213, 236],⟨areaIndex (3,5,8),true,(151131/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,4,5, false⟩,[17, 384, 7, 397, 18, 40],⟨areaIndex (4,5,8),true,(50113/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,0,2, false⟩,[17, 386, 389, 9, 424, 15, 422],⟨areaIndex (0,2,7),true,(32219/200000)⟩⟩, .regular ⟨.polynomial 41,[32, 3, 2],⟨areaIndex (0,3,5),true,(103331/250000)⟩⟩,
   .regular ⟨.polynomial 52,[420, 4, 2],⟨areaIndex (0,4,5),true,(11767/40000)⟩⟩, .regular ⟨.polynomial 24,[13, 30, 392],⟨areaIndex (0,4,9),true,(77751/200000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(77751/200000)⟩, ⟨areaIndex (0,4,5),true,(11767/40000)⟩, ⟨areaIndex (0,3,5),true,(103331/250000)⟩,
   ⟨areaIndex (0,2,7),true,(32219/200000)⟩, ⟨areaIndex (4,5,8),true,(50113/500000)⟩, ⟨areaIndex (3,5,8),true,(151131/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(100949/1000000)⟩, ⟨areaIndex (3,4,8),true,(61033/500000)⟩, ⟨areaIndex (1,5,8),true,(118359/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(75787/500000)⟩, ⟨areaIndex (2,5,7),false,(297563/500000)⟩, ⟨areaIndex (4,7,8),true,(134473/1000000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 42,[6, 34, 389],⟨areaIndex (0,5,9),true,(208683/500000)⟩⟩, .regular ⟨.polynomial 25,[10, 415, 408],⟨areaIndex (1,2,3),true,(168787/500000)⟩⟩,
   .regular ⟨.polynomial 43,[10, 19, 393],⟨areaIndex (1,5,7),true,(45871/125000)⟩⟩, .regular ⟨.polynomial 53,[11, 36, 392],⟨areaIndex (1,5,9),true,(458697/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[44, 406, 8],⟨areaIndex (2,4,5),true,(90153/250000)⟩⟩, .regular ⟨.polynomial 26,[407, 20, 396],⟨areaIndex (2,5,7),true,(314369/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[408, 18, 395],⟨areaIndex (2,5,9),true,(335251/1000000)⟩⟩, .regular ⟨.polynomial 0,[20, 400, 397],⟨areaIndex (4,5,9),true,(10791/31250)⟩⟩,
   .regular ⟨.polynomial 28,[19, 401, 396],⟨areaIndex (4,8,9),true,(320473/1000000)⟩⟩, .regular ⟨.polynomial 45,[7, 3, 29, 416, 358],⟨areaIndex (1,2,7),true,(151613/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[439, 409, 12, 419, 359],⟨areaIndex (0,3,4),true,(163199/1000000)⟩⟩, .regular ⟨.polynomial 3,[9, 410, 426, 420, 360],⟨areaIndex (1,3,4),true,(110521/500000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(110521/500000)⟩, ⟨areaIndex (0,3,4),true,(163199/1000000)⟩, ⟨areaIndex (1,2,7),true,(151613/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(320473/1000000)⟩, ⟨areaIndex (4,5,9),true,(10791/31250)⟩, ⟨areaIndex (2,5,9),true,(335251/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(314369/1000000)⟩, ⟨areaIndex (2,4,5),true,(90153/250000)⟩, ⟨areaIndex (1,5,9),true,(458697/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(45871/125000)⟩, ⟨areaIndex (1,2,3),true,(168787/500000)⟩, ⟨areaIndex (0,5,9),true,(208683/500000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 5,[440, 3, 434, 416, 393],⟨areaIndex (2,4,8),true,(167477/1000000)⟩⟩, .regular ⟨.polynomial 47,[32, 402, 12, 415, 35],⟨areaIndex (0,5,8),true,(25249/250000)⟩⟩,
   .regular ⟨.polynomial 30,[34, 19, 429, 416, 363],⟨areaIndex (1,5,8),true,(23677/200000)⟩⟩, .regular ⟨.polynomial 31,[10, 404, 417, 7, 37],⟨areaIndex (4,5,8),true,(100257/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[425, 13, 415, 6, 11, 430, 365],⟨areaIndex (1,4,7),true,(165403/1000000)⟩⟩, .regular ⟨.polynomial 33,[6, 419, 24, 36, 439, 236, 372],⟨areaIndex (0,3,8),true,(161429/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[440, 11, 9, 37, 18, 420, 373],⟨areaIndex (0,8,9),true,(223959/1000000)⟩⟩, .regular ⟨.polynomial 49,[51, 12, 10, 39, 44, 421, 374],⟨areaIndex (1,8,9),true,(247641/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[451, 409, 442, 16, 354, 12, 400],⟨areaIndex (1,4,8),true,(25487/250000)⟩⟩, .regular ⟨.polynomial 36,[449, 411, 22, 421, 40, 414, 376],⟨areaIndex (0,7,9),true,(124721/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[20, 412, 437, 422, 42, 418, 371],⟨areaIndex (1,7,9),true,(26273/200000)⟩⟩, .regular ⟨.polynomial 37,[445, 9, 7],⟨areaIndex (0,4,5),true,(294253/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(294253/1000000)⟩, ⟨areaIndex (1,7,9),true,(26273/200000)⟩, ⟨areaIndex (0,7,9),true,(124721/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(25487/250000)⟩, ⟨areaIndex (1,8,9),true,(247641/1000000)⟩, ⟨areaIndex (0,8,9),true,(223959/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(161429/1000000)⟩, ⟨areaIndex (1,4,7),true,(165403/1000000)⟩, ⟨areaIndex (4,5,8),true,(100257/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(23677/200000)⟩, ⟨areaIndex (0,5,8),true,(25249/250000)⟩, ⟨areaIndex (2,4,8),true,(167477/1000000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 38,[10, 5, 413],⟨areaIndex (0,5,9),true,(83591/200000)⟩⟩, .regular ⟨.polynomial 11,[15, 439, 432],⟨areaIndex (1,2,3),true,(337613/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[5, 11, 10],⟨areaIndex (1,4,5),true,(32059/100000)⟩⟩, .regular ⟨.polynomial 12,[14, 429, 11],⟨areaIndex (2,4,5),true,(180367/500000)⟩⟩,
   .regular ⟨.polynomial 17,[20],⟨areaIndex (2,5,9),false,(20459/31250)⟩⟩, .regular ⟨.polynomial 17,[22],⟨areaIndex (4,5,9),false,(664749/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[4],⟨areaIndex (1,2,5),true,(337613/1000000)⟩⟩, .regular ⟨.polynomial 20,[7],⟨areaIndex (0,2,5),true,(294253/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[414, 16, 18, 454, 464, 20, 447],⟨areaIndex (1,3,8),true,(229969/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[415, 17, 19, 455, 462, 442, 252],⟨areaIndex (2,3,8),true,(169651/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[416, 18, 20, 456, 37, 439, 28],⟨areaIndex (2,7,8),true,(32101/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[414, 442, 449, 25, 466, 463, 24],⟨areaIndex (0,4,7),true,(2141/12500)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(2141/12500)⟩, ⟨areaIndex (2,7,8),true,(32101/250000)⟩, ⟨areaIndex (2,3,8),true,(169651/500000)⟩,
   ⟨areaIndex (1,3,8),true,(229969/1000000)⟩, ⟨areaIndex (0,2,5),true,(294253/1000000)⟩, ⟨areaIndex (1,2,5),true,(337613/1000000)⟩,
   ⟨areaIndex (4,5,9),false,(664749/1000000)⟩, ⟨areaIndex (2,5,9),false,(20459/31250)⟩, ⟨areaIndex (2,4,5),true,(180367/500000)⟩,
   ⟨areaIndex (1,4,5),true,(32059/100000)⟩, ⟨areaIndex (1,2,3),true,(337613/1000000)⟩, ⟨areaIndex (0,5,9),true,(83591/200000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[415, 443, 450, 26, 9, 8, 435],⟨areaIndex (4,5,7),true,(9961/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[415, 42, 22, 4, 453, 443, 30],⟨areaIndex (2,8,9),true,(149263/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[415, 434, 15, 452, 17, 45, 29],⟨areaIndex (4,7,8),true,(33643/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,2,5, false⟩,[415, 432, 16, 22, 8, 394, 10],⟨areaIndex (2,5,7),false,(595083/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[389, 303, 34, 447, 14, 9],⟨areaIndex (1,2,7),true,(30327/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[390, 46, 443, 7, 10, 456],⟨areaIndex (1,5,8),true,(59199/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[2, 433, 7, 444, 451, 441, 440],⟨areaIndex (3,4,8),true,(30517/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,0,5, true⟩,[14, 432, 5, 445, 11, 18],⟨areaIndex (0,5,8),true,(10117/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[15, 433, 6, 446, 263, 286],⟨areaIndex (3,5,8),true,(75581/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,4,5, false⟩,[16, 434, 7, 447, 17, 37],⟨areaIndex (4,5,8),true,(20059/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,0,2, false⟩,[16, 436, 439, 9, 474, 14, 472],⟨areaIndex (0,2,7),true,(80583/500000)⟩⟩, .regular ⟨.polynomial 41,[29, 3, 2],⟨areaIndex (0,3,5),true,(413761/1000000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(413761/1000000)⟩, ⟨areaIndex (0,2,7),true,(80583/500000)⟩, ⟨areaIndex (4,5,8),true,(20059/200000)⟩,
   ⟨areaIndex (3,5,8),true,(75581/500000)⟩, ⟨areaIndex (0,5,8),true,(10117/100000)⟩, ⟨areaIndex (3,4,8),true,(30517/250000)⟩,
   ⟨areaIndex (1,5,8),true,(59199/500000)⟩, ⟨areaIndex (1,2,7),true,(30327/200000)⟩, ⟨areaIndex (2,5,7),false,(595083/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(33643/250000)⟩, ⟨areaIndex (2,8,9),true,(149263/1000000)⟩, ⟨areaIndex (4,5,7),true,(9961/62500)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 52,[470, 4, 2],⟨areaIndex (0,4,5),true,(58893/200000)⟩⟩, .regular ⟨.polynomial 24,[13, 27, 442],⟨areaIndex (0,4,9),true,(389001/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[6, 31, 439],⟨areaIndex (0,5,9),true,(418129/1000000)⟩⟩, .regular ⟨.polynomial 25,[10, 465, 458],⟨areaIndex (1,2,3),true,(67527/200000)⟩⟩,
   .regular ⟨.polynomial 53,[10, 32, 441],⟨areaIndex (1,5,9),true,(459039/1000000)⟩⟩, .regular ⟨.polynomial 44,[40, 455, 7],⟨areaIndex (2,4,5),true,(90193/250000)⟩⟩,
   .regular ⟨.polynomial 26,[456, 19, 445],⟨areaIndex (2,5,7),true,(78601/250000)⟩⟩, .regular ⟨.polynomial 27,[457, 17, 444],⟨areaIndex (2,5,9),true,(335263/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[19, 449, 446],⟨areaIndex (4,5,9),true,(10793/31250)⟩⟩, .regular ⟨.polynomial 28,[18, 450, 445],⟨areaIndex (4,8,9),true,(80143/250000)⟩⟩,
   .regular ⟨.polynomial 45,[6, 3, 27, 465, 407],⟨areaIndex (1,2,7),true,(30331/200000)⟩⟩, .regular ⟨.polynomial 46,[488, 458, 11, 468, 408],⟨areaIndex (0,3,4),true,(163333/1000000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(163333/1000000)⟩, ⟨areaIndex (1,2,7),true,(30331/200000)⟩, ⟨areaIndex (4,8,9),true,(80143/250000)⟩,
   ⟨areaIndex (4,5,9),true,(10793/31250)⟩, ⟨areaIndex (2,5,9),true,(335263/1000000)⟩, ⟨areaIndex (2,5,7),true,(78601/250000)⟩,
   ⟨areaIndex (2,4,5),true,(90193/250000)⟩, ⟨areaIndex (1,5,9),true,(459039/1000000)⟩, ⟨areaIndex (1,2,3),true,(67527/200000)⟩,
   ⟨areaIndex (0,5,9),true,(418129/1000000)⟩, ⟨areaIndex (0,4,9),true,(389001/1000000)⟩, ⟨areaIndex (0,4,5),true,(58893/200000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 3,[8, 459, 475, 469, 409],⟨areaIndex (1,3,4),true,(27631/125000)⟩⟩, .regular ⟨.polynomial 5,[489, 3, 483, 465, 442],⟨areaIndex (2,4,8),true,(1047/6250)⟩⟩,
   .regular ⟨.polynomial 47,[30, 451, 11, 464, 33],⟨areaIndex (0,5,8),true,(20239/200000)⟩⟩, .regular ⟨.polynomial 30,[32, 18, 478, 465, 412],⟨areaIndex (1,5,8),true,(11841/100000)⟩⟩,
   .regular ⟨.polynomial 31,[10, 453, 466, 7, 35],⟨areaIndex (4,5,8),true,(10031/100000)⟩⟩, .regular ⟨.polynomial 34,[487, 9, 7, 33, 15, 467, 420],⟨areaIndex (0,8,9),true,(56063/250000)⟩⟩,
   .regular ⟨.polynomial 54,[497, 455, 488, 13, 400, 9, 446],⟨areaIndex (1,4,8),true,(101991/1000000)⟩⟩, .regular ⟨.polynomial 36,[495, 457, 18, 467, 35, 460, 422],⟨areaIndex (0,7,9),true,(62411/500000)⟩⟩,
   .regular ⟨.polynomial 10,[16, 458, 483, 468, 37, 464, 417],⟨areaIndex (1,7,9),true,(6569/50000)⟩⟩, .regular ⟨.polynomial 37,[491, 6, 4],⟨areaIndex (0,4,5),true,(58901/200000)⟩⟩,
   .regular ⟨.polynomial 38,[7, 4, 459],⟨areaIndex (0,5,9),true,(418447/1000000)⟩⟩, .regular ⟨.polynomial 11,[12, 485, 478],⟨areaIndex (1,2,3),true,(67531/200000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(67531/200000)⟩, ⟨areaIndex (0,5,9),true,(418447/1000000)⟩, ⟨areaIndex (0,4,5),true,(58901/200000)⟩,
   ⟨areaIndex (1,7,9),true,(6569/50000)⟩, ⟨areaIndex (0,7,9),true,(62411/500000)⟩, ⟨areaIndex (1,4,8),true,(101991/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(56063/250000)⟩, ⟨areaIndex (4,5,8),true,(10031/100000)⟩, ⟨areaIndex (1,5,8),true,(11841/100000)⟩,
   ⟨areaIndex (0,5,8),true,(20239/200000)⟩, ⟨areaIndex (2,4,8),true,(1047/6250)⟩, ⟨areaIndex (1,3,4),true,(27631/125000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 39,[5, 8, 7],⟨areaIndex (1,4,5),true,(320711/1000000)⟩⟩, .regular ⟨.polynomial 12,[11, 475, 8],⟨areaIndex (2,4,5),true,(36083/100000)⟩⟩,
   .regular ⟨.polynomial 17,[17],⟨areaIndex (2,5,9),false,(20457/31250)⟩⟩, .regular ⟨.polynomial 19,[3],⟨areaIndex (1,2,5),true,(67531/200000)⟩⟩,
   .regular ⟨.polynomial 20,[6],⟨areaIndex (0,2,5),true,(58901/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[459, 12, 14, 499, 509, 16, 492],⟨areaIndex (1,3,8),true,(229983/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[460, 13, 15, 500, 31, 483, 23],⟨areaIndex (2,7,8),true,(64211/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[458, 486, 493, 20, 510, 507, 19],⟨areaIndex (0,4,7),true,(10707/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[459, 487, 494, 21, 7, 6, 479],⟨areaIndex (4,5,7),true,(31881/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[459, 36, 17, 3, 497, 487, 25],⟨areaIndex (2,8,9),true,(149269/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[459, 478, 13, 496, 15, 39, 24],⟨areaIndex (4,7,8),true,(26923/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[432, 346, 28, 490, 11, 7],⟨areaIndex (1,2,7),true,(151667/1000000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(151667/1000000)⟩, ⟨areaIndex (4,7,8),true,(26923/200000)⟩, ⟨areaIndex (2,8,9),true,(149269/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(31881/200000)⟩, ⟨areaIndex (0,4,7),true,(10707/62500)⟩, ⟨areaIndex (2,7,8),true,(64211/500000)⟩,
   ⟨areaIndex (1,3,8),true,(229983/1000000)⟩, ⟨areaIndex (0,2,5),true,(58901/200000)⟩, ⟨areaIndex (1,2,5),true,(67531/200000)⟩,
   ⟨areaIndex (2,5,9),false,(20457/31250)⟩, ⟨areaIndex (2,4,5),true,(36083/100000)⟩, ⟨areaIndex (1,4,5),true,(320711/1000000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,5), 8,0,5, true⟩,[9, 473, 2, 486, 7, 13],⟨areaIndex (0,5,8),true,(50643/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[10, 474, 3, 487, 304, 327],⟨areaIndex (3,5,8),true,(151177/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,4,5, false⟩,[11, 475, 4, 488, 12, 29],⟨areaIndex (4,5,8),true,(12541/125000)⟩⟩, .regular ⟨.polynomial 24,[7, 19, 480],⟨areaIndex (0,4,9),true,(194567/500000)⟩⟩,
   .regular ⟨.polynomial 42,[3, 22, 477],⟨areaIndex (0,5,9),true,(209269/500000)⟩⟩, .regular ⟨.polynomial 25,[5, 503, 496],⟨areaIndex (1,2,3),true,(337667/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[28, 492, 3],⟨areaIndex (2,4,5),true,(22553/62500)⟩⟩, .regular ⟨.polynomial 26,[493, 12, 482],⟨areaIndex (2,5,7),true,(157211/500000)⟩⟩,
   .regular ⟨.polynomial 27,[494, 10, 481],⟨areaIndex (2,5,9),true,(335269/1000000)⟩⟩, .regular ⟨.polynomial 0,[12, 486, 483],⟨areaIndex (4,5,9),true,(69081/200000)⟩⟩,
   .regular ⟨.polynomial 28,[11, 487, 482],⟨areaIndex (4,8,9),true,(64123/200000)⟩⟩, .regular ⟨.polynomial 45,[5, 3, 19, 502, 444],⟨areaIndex (1,2,7),true,(151677/1000000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(151677/1000000)⟩, ⟨areaIndex (4,8,9),true,(64123/200000)⟩, ⟨areaIndex (4,5,9),true,(69081/200000)⟩,
   ⟨areaIndex (2,5,9),true,(335269/1000000)⟩, ⟨areaIndex (2,5,7),true,(157211/500000)⟩, ⟨areaIndex (2,4,5),true,(22553/62500)⟩,
   ⟨areaIndex (1,2,3),true,(337667/1000000)⟩, ⟨areaIndex (0,5,9),true,(209269/500000)⟩, ⟨areaIndex (0,4,9),true,(194567/500000)⟩,
   ⟨areaIndex (4,5,8),true,(12541/125000)⟩, ⟨areaIndex (3,5,8),true,(151177/1000000)⟩, ⟨areaIndex (0,5,8),true,(50643/500000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 3,[6, 495, 511, 505, 445],⟨areaIndex (1,3,4),true,(221051/1000000)⟩⟩, .regular ⟨.polynomial 47,[20, 486, 8, 499, 22],⟨areaIndex (0,5,8),true,(101299/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[22, 12, 513, 500, 447],⟨areaIndex (1,5,8),true,(59211/500000)⟩⟩, .regular ⟨.polynomial 31,[8, 488, 501, 5, 24],⟨areaIndex (4,5,8),true,(50167/500000)⟩⟩,
   .regular ⟨.polynomial 34,[522, 7, 5, 23, 12, 502, 455],⟨areaIndex (0,8,9),true,(224399/1000000)⟩⟩, .regular ⟨.polynomial 10,[11, 491, 516, 501, 25, 497, 450],⟨areaIndex (1,7,9),true,(131387/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[524, 4, 2],⟨areaIndex (0,4,5),true,(294633/1000000)⟩⟩, .regular ⟨.polynomial 38,[5, 2, 492],⟨areaIndex (0,5,9),true,(209349/500000)⟩⟩,
   .regular ⟨.polynomial 11,[8, 518, 511],⟨areaIndex (1,2,3),true,(337677/1000000)⟩⟩, .regular ⟨.polynomial 55,[519, 3, 501],⟨areaIndex (1,3,9),true,(317387/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[12],⟨areaIndex (2,5,9),false,(130919/200000)⟩⟩, .regular ⟨.polynomial 19,[2],⟨areaIndex (1,2,5),true,(337677/1000000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(337677/1000000)⟩, ⟨areaIndex (2,5,9),false,(130919/200000)⟩, ⟨areaIndex (1,3,9),true,(317387/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(337677/1000000)⟩, ⟨areaIndex (0,5,9),true,(209349/500000)⟩, ⟨areaIndex (0,4,5),true,(294633/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(131387/1000000)⟩, ⟨areaIndex (0,8,9),true,(224399/1000000)⟩, ⟨areaIndex (4,5,8),true,(50167/500000)⟩,
   ⟨areaIndex (1,5,8),true,(59211/500000)⟩, ⟨areaIndex (0,5,8),true,(101299/1000000)⟩, ⟨areaIndex (1,3,4),true,(221051/1000000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 20,[5],⟨areaIndex (0,2,5),true,(294633/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[491, 9, 11, 531, 541, 12, 524],⟨areaIndex (1,3,8),true,(22999/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[488, 24, 11, 0, 526, 516, 17],⟨areaIndex (2,8,9),true,(18659/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[460, 374, 19, 518, 6, 3],⟨areaIndex (1,2,7),true,(151683/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,0,5, true⟩,[5, 501, 1, 514, 3, 8],⟨areaIndex (0,5,8),true,(3167/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[6, 502, 2, 515, 332, 355],⟨areaIndex (3,5,8),true,(151183/1000000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(151183/1000000)⟩, ⟨areaIndex (0,5,8),true,(3167/31250)⟩, ⟨areaIndex (1,2,7),true,(151683/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(18659/125000)⟩, ⟨areaIndex (1,3,8),true,(22999/100000)⟩, ⟨areaIndex (0,2,5),true,(294633/1000000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(294633/1000000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(3167/31250)⟩,
   ⟨areaIndex (0,5,9),true,(209349/500000)⟩, ⟨areaIndex (0,8,9),true,(224399/1000000)⟩, ⟨areaIndex (1,2,3),true,(337677/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(151683/1000000)⟩, ⟨areaIndex (1,3,9),true,(317387/1000000)⟩, ⟨areaIndex (1,7,9),true,(131387/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(151183/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(64123/200000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩]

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
  have hsub : exported.all (state40.contains) = true := by decide +kernel
  intro e he
  exact hb41 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmppmmpmpStage0
