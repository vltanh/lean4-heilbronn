module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage SE_HA/rmppmmmp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmppmmmpStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(117919/200000)), ((21139/200000),(201211/500000)), ((510269/1000000),(881577/1000000)), ((606061/1000000),(907/1000)), ((79249/250000),(135963/200000)), ((606061/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((17629/31250),(881851/1000000)), ((122627/500000),(683183/1000000)), ((21133/200000),(115843/250000)), ((196733/500000),(856579/1000000)), ((71/100),(1)), ((119863/1000000),(50587/100000))]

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
   Bracket.fact (4,7,9) false, Bracket.fact (5,8,9) true, Bracket.fact (0,4,7) false,
   Bracket.fact (1,4,7) false, Bracket.fact (1,3,8) true, Bracket.fact (1,4,8) true,
   Bracket.fact (2,4,8) true, Bracket.fact (4,8,9) true, Bracket.fact (5,7,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(814107/1000000)⟩, ⟨areaIndex (3,4,9),false,(141146929887/250000000000)⟩, ⟨areaIndex (2,7,9),false,(41015024057/125000000000)⟩,
   ⟨areaIndex (2,5,9),false,(74786077903/100000000000)⟩, ⟨areaIndex (2,3,9),false,(385485390147/1000000000000)⟩, ⟨areaIndex (2,3,4),false,(665029611/1000000000)⟩,
   ⟨areaIndex (1,5,9),false,(18955458593/20000000000)⟩, ⟨areaIndex (1,4,5),false,(135963/200000)⟩, ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩,
   ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,3,4),false,(766243704639/1000000000000)⟩, ⟨areaIndex (1,2,5),false,(387941/500000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,5,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,5),false,(119666066931/200000000000)⟩,
   ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,3,4),false,(90751772349/125000000000)⟩,
   ⟨areaIndex (0,2,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,2,4),false,(428696600697/500000000000)⟩, ⟨areaIndex (0,2,3),false,(173882389537/200000000000)⟩,
   ⟨areaIndex (0,1,8),false,(95160512397/250000000000)⟩, ⟨areaIndex (0,1,3),false,(71732575491/100000000000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(3915930837/25000000000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(25107430433/250000000000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(279/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,7),true,(279/1000)⟩, ⟨areaIndex (2,4,5),true,(79249/250000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩,
   ⟨areaIndex (1,5,9),true,(279/1000)⟩, ⟨areaIndex (1,5,8),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(279/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(606061/1000000)⟩, ⟨areaIndex (1,3,4),true,(345982549/1000000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,9),true,(3179280401/10000000000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(14194567467/125000000000)⟩,
   ⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,4),true,(7785132797/40000000000)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(79263241113/200000000000)⟩,
   ⟨areaIndex (0,2,3),true,(183977383631/500000000000)⟩, ⟨areaIndex (0,1,8),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(131022171763/1000000000000)⟩, ⟨areaIndex (0,1,3),true,(17125169761/100000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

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
   box_seed hbox hs (3,4,9) true false
      [((1),[4, 13]), ((-1),[3, 4]), ((-1),[13]), ((-1),[12]), ((1),[]), ((1),[3, 12])] (141146929887/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,7,9) false false
      [((-1),[8, 13]), ((1),[2, 13]), ((1),[9, 12]), ((-1),[2, 9])] (41015024057/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (74786077903/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,9) false false
      [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3])] (385485390147/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (665029611/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (18955458593/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (766243704639/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (119666066931/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (90751772349/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (428696600697/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (173882389537/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,8) true false
      [((1),[1, 11]), ((-1),[0, 1]), ((1),[0, 10])] (95160512397/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (71732575491/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (4,5,9) true true
      [((1),[4, 13]), ((1),[5, 12]), ((-1),[4, 5]), ((-1),[12])] (3915930837/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (4,5,7) true true
      [((1),[4, 9]), ((1),[5, 8]), ((-1),[4, 5]), ((-1),[8])] (25107430433/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (79249/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (606061/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (345982549/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,9) false true
      [((1),[4, 13]), ((-1),[0, 4]), ((-1),[12]), ((1),[0, 12])] (3179280401/10000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,7) false true
      [((1),[4, 9]), ((-1),[0, 4]), ((-1),[8]), ((1),[0, 8])] (14194567467/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (7785132797/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (79263241113/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (183977383631/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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

def relation0 : Relation := .fan (1,2,3) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨2,0,1,3,4⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨5,2,3,8,9⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .six 0 4 2 5 7 8

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .six 0 4 2 5 8 9

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .six 0 8 1 2 3 5

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .six 2 3 4 5 7 9

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 3 5 0 2 4 8

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 4 7 2 3 5 9

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 5 9 1 2 3 7

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 7 9 0 2 3 4

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 7 9 1 2 3 4

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 7 9 2 3 4 5

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .affine (0,3,7,9)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (1,2,3,7)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (1,3,7,9)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (2,3,4,7)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (2,4,5,8)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (2,5,7,8)

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .affine (2,5,8,9)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (3,5,7,9)

def clause23 : Clause := [(relation23.index facts false).getD []]

def terms24 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms25 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms25 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms26 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms27 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms27,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms28 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms29 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(3,7,8)]), ((1),[(5,7,8)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 3 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation30 : Relation := .fan (0,2,3) 7

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .fan (2,5,9) 8

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .plucker ⟨2,0,3,5,7⟩

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .plucker ⟨2,1,3,5,7⟩

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .plucker ⟨5,1,2,3,8⟩

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .six 2 5 0 3 4 8

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .six 2 5 0 3 8 9

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .six 2 5 0 4 7 8

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .six 2 5 1 3 4 7

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .six 2 5 1 3 7 8

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .six 2 5 1 3 8 9

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .six 4 8 0 1 3 5

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .six 4 8 0 2 3 5

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .six 7 9 1 2 3 5

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .affine (0,2,3,7)

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .affine (0,5,7,8)

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .affine (1,4,5,8)

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .affine (1,5,7,8)

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .fan (0,5,7) 8

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .fan (2,3,8) 7

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .plucker ⟨4,0,2,3,8⟩

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .plucker ⟨5,0,2,7,8⟩

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .affine (0,4,5,8)

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .fan (1,5,7) 8

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .plucker ⟨5,1,2,7,8⟩

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .six 4 8 1 2 3 5

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .six 1 3 2 5 8 9

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .affine (2,3,5,7)

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .fan (2,3,5) 7

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .fan (3,8,9) 7

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .plucker ⟨2,1,3,4,5⟩

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .plucker ⟨5,2,3,4,9⟩

def clause61 : Clause := [(relation61.index facts false).getD []]

def relation62 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .affine (0,3,5,8)

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .affine (1,5,8,9)

def clause64 : Clause := [(relation64.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   clause24_holds S hbox hs,
   clause25_holds S hs,
   clause26_holds S hs,
   clause27_holds S hs,
   clause28_holds S hs,
   clause29_holds S hs,
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[12, 45, 39],⟨areaIndex (1,2,7),false,(127/250)⟩⟩, .regular ⟨.polynomial 1,[66, 47, 63, 50, 23],⟨areaIndex (1,2,5),true,(57373/500000)⟩⟩,
   .regular ⟨.polynomial 2,[67, 43, 61, 51, 22],⟨areaIndex (1,2,4),true,(4907/31250)⟩⟩, .regular ⟨.polynomial 3,[49, 42, 48, 43, 15],⟨areaIndex (3,5,7),true,(34843/200000)⟩⟩,
   .regular ⟨.polynomial 4,[44, 34, 42, 36, 9],⟨areaIndex (3,5,9),true,(304159/1000000)⟩⟩, .regular ⟨.polynomial 5,[45, 28, 40, 0, 8],⟨areaIndex (3,5,8),true,(993/8000)⟩⟩,
   .regular ⟨.polynomial 6,[42, 58, 30, 65, 41, 59, 20],⟨areaIndex (2,7,8),true,(15327/125000)⟩⟩, .regular ⟨.polynomial 7,[42, 58, 30, 66, 41, 59, 21],⟨areaIndex (2,8,9),true,(77191/500000)⟩⟩,
   .regular ⟨.polynomial 8,[57, 58, 48, 69, 6, 63, 17],⟨areaIndex (0,2,8),true,(25541/250000)⟩⟩, .regular ⟨.polynomial 9,[37, 47, 34, 49, 35, 48, 14],⟨areaIndex (5,7,9),true,(133/1000)⟩⟩,
   .regular ⟨.polynomial 10,[69, 4, 62, 50, 1, 42, 26],⟨areaIndex (2,4,8),true,(140019/1000000)⟩⟩, .regular ⟨.polynomial 11,[51, 36, 45, 42, 49, 39, 11],⟨areaIndex (2,4,7),true,(122623/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(122623/1000000)⟩, ⟨areaIndex (2,4,8),true,(140019/1000000)⟩, ⟨areaIndex (5,7,9),true,(133/1000)⟩,
   ⟨areaIndex (0,2,8),true,(25541/250000)⟩, ⟨areaIndex (2,8,9),true,(77191/500000)⟩, ⟨areaIndex (2,7,8),true,(15327/125000)⟩,
   ⟨areaIndex (3,5,8),true,(993/8000)⟩, ⟨areaIndex (3,5,9),true,(304159/1000000)⟩, ⟨areaIndex (3,5,7),true,(34843/200000)⟩,
   ⟨areaIndex (1,2,4),true,(4907/31250)⟩, ⟨areaIndex (1,2,5),true,(57373/500000)⟩, ⟨areaIndex (1,2,7),false,(127/250)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[61, 2, 51, 54, 57, 46, 12],⟨areaIndex (1,2,7),true,(109323/1000000)⟩⟩, .regular ⟨.polynomial 13,[73, 38, 70, 46, 72, 42, 18],⟨areaIndex (0,7,9),true,(26819/200000)⟩⟩,
   .regular ⟨.polynomial 14,[63, 39, 61, 47, 11, 43, 19],⟨areaIndex (1,7,9),true,(54679/500000)⟩⟩, .regular ⟨.polynomial 15,[47, 48, 52, 44, 55, 40, 20],⟨areaIndex (5,7,9),true,(77193/500000)⟩⟩,
   .regular ⟨.polynomial 16,[72, 2, 45],⟨areaIndex (0,3,9),true,(64019/200000)⟩⟩, .regular ⟨.polynomial 17,[4, 62, 56],⟨areaIndex (1,2,3),true,(295323/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[63, 3, 47],⟨areaIndex (1,3,9),true,(147679/500000)⟩⟩, .regular ⟨.polynomial 19,[58, 7, 50],⟨areaIndex (2,3,4),true,(308623/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[9, 55, 47],⟨areaIndex (2,4,5),true,(326019/1000000)⟩⟩, .regular ⟨.polynomial 21,[56, 14, 45],⟨areaIndex (2,5,7),true,(38577/125000)⟩⟩,
   .regular ⟨.polynomial 22,[57, 14, 45],⟨areaIndex (2,5,9),true,(170191/500000)⟩⟩, .regular ⟨.polynomial 23,[19, 52, 7],⟨areaIndex (3,5,9),true,(421601/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(421601/1000000)⟩, ⟨areaIndex (2,5,9),true,(170191/500000)⟩, ⟨areaIndex (2,5,7),true,(38577/125000)⟩,
   ⟨areaIndex (2,4,5),true,(326019/1000000)⟩, ⟨areaIndex (2,3,4),true,(308623/1000000)⟩, ⟨areaIndex (1,3,9),true,(147679/500000)⟩,
   ⟨areaIndex (1,2,3),true,(295323/1000000)⟩, ⟨areaIndex (0,3,9),true,(64019/200000)⟩, ⟨areaIndex (5,7,9),true,(77193/500000)⟩,
   ⟨areaIndex (1,7,9),true,(54679/500000)⟩, ⟨areaIndex (0,7,9),true,(26819/200000)⟩, ⟨areaIndex (1,2,7),true,(109323/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[56],⟨areaIndex (3,5,9),false,(787137/1000000)⟩⟩, .regular ⟨.polynomial 25,[7],⟨areaIndex (1,2,5),true,(295323/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[80],⟨areaIndex (0,2,5),true,(279/1000)⟩⟩, .regular ⟨.polynomial 27,[59],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 28,[8],⟨areaIndex (2,4,5),false,(691377/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[44, 58, 15, 85, 94, 11, 77],⟨areaIndex (1,2,7),true,(127467/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[44, 57, 80, 82, 94, 77, 76],⟨areaIndex (1,3,8),true,(132997/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[45, 58, 81, 83, 91, 11, 71],⟨areaIndex (2,3,8),true,(75549/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[46, 59, 82, 84, 88, 63, 28],⟨areaIndex (3,7,8),true,(105623/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[47, 60, 83, 85, 16, 63, 9],⟨areaIndex (3,8,9),true,(9611/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[46, 73, 79, 4, 97, 93, 91],⟨areaIndex (0,4,7),true,(35651/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[47, 74, 80, 5, 79, 14, 67],⟨areaIndex (4,5,7),true,(2983/20000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(2983/20000)⟩, ⟨areaIndex (0,4,7),true,(35651/200000)⟩, ⟨areaIndex (3,8,9),true,(9611/31250)⟩,
   ⟨areaIndex (3,7,8),true,(105623/1000000)⟩, ⟨areaIndex (2,3,8),true,(75549/200000)⟩, ⟨areaIndex (1,3,8),true,(132997/500000)⟩,
   ⟨areaIndex (1,2,7),true,(127467/1000000)⟩, ⟨areaIndex (2,4,5),false,(691377/1000000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (0,2,5),true,(279/1000)⟩, ⟨areaIndex (1,2,5),true,(295323/1000000)⟩, ⟨areaIndex (3,5,9),false,(787137/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[45, 30, 79, 5, 84, 74, 13],⟨areaIndex (2,8,9),true,(31891/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[9, 33, 15, 76, 102, 101, 99],⟨areaIndex (0,1,7),true,(957/8000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[10, 32, 73, 6, 103, 102, 100],⟨areaIndex (0,1,8),true,(101023/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[42, 62, 2, 74, 19, 71, 69],⟨areaIndex (3,4,8),true,(142943/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[43, 63, 3, 75, 80, 16],⟨areaIndex (3,5,8),true,(13873/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,4,7, true⟩,[44, 64, 4, 76, 29, 5, 66],⟨areaIndex (4,7,8),true,(21731/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,0,2, false⟩,[43, 67, 71, 73, 102, 101, 100],⟨areaIndex (0,2,7),true,(188253/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[44, 68, 72, 74, 83, 22, 20],⟨areaIndex (2,5,7),true,(388999/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[45, 69, 73, 75, 3, 71, 67],⟨areaIndex (5,7,8),true,(25133/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[20, 29, 74, 41, 27, 19, 93],⟨areaIndex (1,2,7),true,(156587/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[13, 1],⟨areaIndex (2,3,5),true,(142601/200000)⟩⟩, .regular ⟨.polynomial 30,[4, 103, 86],⟨areaIndex (0,2,3),true,(374253/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(374253/1000000)⟩, ⟨areaIndex (2,3,5),true,(142601/200000)⟩, ⟨areaIndex (1,2,7),true,(156587/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(25133/250000)⟩, ⟨areaIndex (2,5,7),true,(388999/1000000)⟩, ⟨areaIndex (0,2,7),true,(188253/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(21731/200000)⟩, ⟨areaIndex (3,5,8),true,(13873/100000)⟩, ⟨areaIndex (3,4,8),true,(142943/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(101023/1000000)⟩, ⟨areaIndex (0,1,7),true,(957/8000)⟩, ⟨areaIndex (2,8,9),true,(31891/200000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 0,[2, 93, 87],⟨areaIndex (1,2,3),true,(342587/1000000)⟩⟩, .regular ⟨.polynomial 31,[84, 12, 72],⟨areaIndex (2,5,9),true,(69091/200000)⟩⟩,
   .regular ⟨.polynomial 32,[2, 6, 23, 89, 22],⟨areaIndex (0,2,7),true,(189119/1000000)⟩⟩, .regular ⟨.polynomial 33,[2, 7, 25, 90, 23],⟨areaIndex (1,2,7),true,(177211/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[98, 91, 97, 5, 64],⟨areaIndex (3,5,7),true,(88381/500000)⟩⟩, .regular ⟨.polynomial 34,[27, 12, 99, 88, 25],⟨areaIndex (1,5,8),true,(53657/500000)⟩⟩,
   .regular ⟨.polynomial 7,[89, 105, 77, 113, 4, 106, 68],⟨areaIndex (2,8,9),true,(164711/1000000)⟩⟩, .regular ⟨.polynomial 35,[112, 90, 15, 28, 107, 8, 26],⟨areaIndex (0,3,8),true,(179773/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[0, 6, 22, 29, 39, 91, 28],⟨areaIndex (0,8,9),true,(195897/1000000)⟩⟩, .regular ⟨.polynomial 37,[22, 92, 15, 30, 109, 13, 28],⟨areaIndex (0,7,8),true,(2403/20000)⟩⟩,
   .regular ⟨.polynomial 38,[105, 14, 89, 32, 103, 37, 30],⟨areaIndex (1,4,7),true,(3314/15625)⟩⟩, .regular ⟨.polynomial 39,[104, 94, 26, 33, 28, 15, 31],⟨areaIndex (1,7,8),true,(19751/125000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(19751/125000)⟩, ⟨areaIndex (1,4,7),true,(3314/15625)⟩, ⟨areaIndex (0,7,8),true,(2403/20000)⟩,
   ⟨areaIndex (0,8,9),true,(195897/1000000)⟩, ⟨areaIndex (0,3,8),true,(179773/1000000)⟩, ⟨areaIndex (2,8,9),true,(164711/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(53657/500000)⟩, ⟨areaIndex (3,5,7),true,(88381/500000)⟩, ⟨areaIndex (1,2,7),true,(177211/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(189119/1000000)⟩, ⟨areaIndex (2,5,9),true,(69091/200000)⟩, ⟨areaIndex (1,2,3),true,(342587/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 40,[29, 10, 26, 34, 41, 95, 32],⟨areaIndex (1,8,9),true,(46347/200000)⟩⟩, .regular ⟨.polynomial 11,[14, 86, 11, 92, 99, 25, 36],⟨areaIndex (2,4,7),true,(71339/500000)⟩⟩,
   .regular ⟨.polynomial 41,[126, 89, 108, 114, 124, 22, 78],⟨areaIndex (1,4,8),true,(97239/1000000)⟩⟩, .regular ⟨.polynomial 42,[15, 90, 16, 115, 36, 23, 79],⟨areaIndex (2,4,8),true,(160197/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[15, 48, 110, 97, 38, 93, 36],⟨areaIndex (1,7,9),true,(150737/1000000)⟩⟩, .regular ⟨.polynomial 44,[14, 121, 104],⟨areaIndex (0,2,3),true,(375119/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[116, 8, 21],⟨areaIndex (0,5,7),true,(156841/500000)⟩⟩, .regular ⟨.polynomial 17,[15, 112, 106],⟨areaIndex (1,2,3),true,(363211/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[5, 14, 95],⟨areaIndex (1,4,5),true,(297553/1000000)⟩⟩, .regular ⟨.polynomial 47,[15, 9, 24],⟨areaIndex (1,5,7),true,(182927/500000)⟩⟩,
   .regular ⟨.polynomial 19,[109, 8, 101],⟨areaIndex (2,3,4),true,(164339/500000)⟩⟩, .regular ⟨.polynomial 20,[7, 106, 98],⟨areaIndex (2,4,5),true,(346197/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(346197/1000000)⟩, ⟨areaIndex (2,3,4),true,(164339/500000)⟩, ⟨areaIndex (1,5,7),true,(182927/500000)⟩,
   ⟨areaIndex (1,4,5),true,(297553/1000000)⟩, ⟨areaIndex (1,2,3),true,(363211/1000000)⟩, ⟨areaIndex (0,5,7),true,(156841/500000)⟩,
   ⟨areaIndex (0,2,3),true,(375119/1000000)⟩, ⟨areaIndex (1,7,9),true,(150737/1000000)⟩, ⟨areaIndex (2,4,8),true,(160197/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(97239/1000000)⟩, ⟨areaIndex (2,4,7),true,(71339/500000)⟩, ⟨areaIndex (1,8,9),true,(46347/200000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 22,[107, 17, 95],⟨areaIndex (2,5,9),true,(350711/1000000)⟩⟩, .regular ⟨.polynomial 25,[5],⟨areaIndex (1,2,5),true,(363211/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[3],⟨areaIndex (2,4,5),false,(335661/500000)⟩⟩, .regular ⟨.polynomial 28,[3],⟨areaIndex (2,3,4),false,(653803/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[90, 103, 126, 128, 38, 17, 6],⟨areaIndex (1,7,8),true,(172269/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[91, 104, 127, 129, 11, 6, 30],⟨areaIndex (2,3,8),true,(395633/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[92, 105, 128, 130, 27, 16, 34],⟨areaIndex (2,7,8),true,(94091/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[93, 106, 129, 131, 135, 110, 26],⟨areaIndex (3,7,8),true,(106019/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[92, 119, 125, 28, 143, 139, 137],⟨areaIndex (0,4,7),true,(91407/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[93, 120, 126, 29, 7, 53],⟨areaIndex (2,5,7),false,(307621/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[94, 121, 127, 30, 13, 10, 114],⟨areaIndex (4,5,7),true,(154341/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[91, 112, 18, 128, 44, 27, 26],⟨areaIndex (0,7,8),true,(6521/50000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(6521/50000)⟩, ⟨areaIndex (4,5,7),true,(154341/1000000)⟩, ⟨areaIndex (2,5,7),false,(307621/500000)⟩,
   ⟨areaIndex (0,4,7),true,(91407/500000)⟩, ⟨areaIndex (3,7,8),true,(106019/1000000)⟩, ⟨areaIndex (2,7,8),true,(94091/500000)⟩,
   ⟨areaIndex (2,3,8),true,(395633/1000000)⟩, ⟨areaIndex (1,7,8),true,(172269/1000000)⟩, ⟨areaIndex (2,3,4),false,(653803/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(335661/500000)⟩, ⟨areaIndex (1,2,5),true,(363211/1000000)⟩, ⟨areaIndex (2,5,9),true,(350711/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,5), 8,4,7, true⟩,[90, 107, 23, 30, 25, 1, 109],⟨areaIndex (4,7,8),true,(29921/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[57, 32, 41, 124, 150, 149, 147],⟨areaIndex (0,1,7),true,(126561/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[58, 33, 42, 125, 20, 59],⟨areaIndex (0,2,7),true,(18949/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[59, 34, 43, 126, 19, 13],⟨areaIndex (1,2,7),true,(96509/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,0,5, true⟩,[6, 43, 9, 123, 61, 21],⟨areaIndex (0,5,8),true,(18601/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,2,4, true⟩,[7, 44, 10, 124, 14, 27],⟨areaIndex (2,4,8),false,(438583/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[8, 45, 11, 125, 43, 37],⟨areaIndex (3,5,8),true,(71613/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[94, 114, 36, 126, 20, 123, 121],⟨areaIndex (3,4,8),true,(145437/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[93, 117, 121, 123, 45, 20, 19],⟨areaIndex (2,5,7),true,(407361/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[94, 118, 122, 124, 15, 29, 38],⟨areaIndex (2,7,8),true,(99861/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[95, 119, 123, 125, 3, 121, 117],⟨areaIndex (5,7,8),true,(101273/1000000)⟩⟩, .regular ⟨.polynomial 29,[15, 0],⟨areaIndex (2,3,5),true,(357071/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(357071/500000)⟩, ⟨areaIndex (5,7,8),true,(101273/1000000)⟩, ⟨areaIndex (2,7,8),true,(99861/500000)⟩,
   ⟨areaIndex (2,5,7),true,(407361/1000000)⟩, ⟨areaIndex (3,4,8),true,(145437/1000000)⟩, ⟨areaIndex (3,5,8),true,(71613/500000)⟩,
   ⟨areaIndex (2,4,8),false,(438583/1000000)⟩, ⟨areaIndex (0,5,8),true,(18601/200000)⟩, ⟨areaIndex (1,2,7),true,(96509/500000)⟩,
   ⟨areaIndex (0,2,7),true,(18949/100000)⟩, ⟨areaIndex (0,1,7),true,(126561/1000000)⟩, ⟨areaIndex (4,7,8),true,(29921/250000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 30,[9, 152, 135],⟨areaIndex (0,2,3),true,(37549/100000)⟩⟩, .regular ⟨.polynomial 48,[8, 13, 2],⟨areaIndex (0,5,7),true,(162349/500000)⟩⟩,
   .regular ⟨.polynomial 0,[10, 143, 137],⟨areaIndex (1,2,3),true,(189509/500000)⟩⟩, .regular ⟨.polynomial 49,[138, 5, 19],⟨areaIndex (2,3,8),true,(398741/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[1, 7, 26, 139, 72],⟨areaIndex (1,2,7),true,(20747/100000)⟩⟩, .regular ⟨.polynomial 3,[147, 140, 146, 5, 113],⟨areaIndex (3,5,7),true,(88457/500000)⟩⟩,
   .regular ⟨.polynomial 50,[161, 10, 154, 31, 12],⟨areaIndex (0,3,4),true,(50279/250000)⟩⟩, .regular ⟨.polynomial 51,[76, 8, 5, 138, 21],⟨areaIndex (0,5,8),true,(47503/500000)⟩⟩,
   .regular ⟨.polynomial 34,[30, 13, 150, 139, 76],⟨areaIndex (1,5,8),true,(59749/500000)⟩⟩, .regular ⟨.polynomial 7,[140, 156, 128, 164, 32, 157, 119],⟨areaIndex (2,8,9),true,(20691/125000)⟩⟩,
   .regular ⟨.polynomial 8,[7, 2, 10, 67, 32, 50, 115],⟨areaIndex (0,2,8),true,(175171/1000000)⟩⟩, .regular ⟨.polynomial 35,[4, 142, 15, 80, 159, 11, 32],⟨areaIndex (0,3,8),true,(46809/250000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(46809/250000)⟩, ⟨areaIndex (0,2,8),true,(175171/1000000)⟩, ⟨areaIndex (2,8,9),true,(20691/125000)⟩,
   ⟨areaIndex (1,5,8),true,(59749/500000)⟩, ⟨areaIndex (0,5,8),true,(47503/500000)⟩, ⟨areaIndex (0,3,4),true,(50279/250000)⟩,
   ⟨areaIndex (3,5,7),true,(88457/500000)⟩, ⟨areaIndex (1,2,7),true,(20747/100000)⟩, ⟨areaIndex (2,3,8),true,(398741/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(189509/500000)⟩, ⟨areaIndex (0,5,7),true,(162349/500000)⟩, ⟨areaIndex (0,2,3),true,(37549/100000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 37,[27, 143, 23, 81, 160, 15, 33],⟨areaIndex (0,7,8),true,(65749/500000)⟩⟩, .regular ⟨.polynomial 38,[156, 16, 140, 35, 154, 37, 81],⟨areaIndex (1,4,7),true,(22813/100000)⟩⟩,
   .regular ⟨.polynomial 11,[14, 135, 37, 141, 148, 27, 85],⟨areaIndex (2,4,7),true,(144047/1000000)⟩⟩, .regular ⟨.polynomial 41,[175, 138, 157, 163, 173, 19, 127],⟨areaIndex (1,4,8),true,(48751/500000)⟩⟩,
   .regular ⟨.polynomial 42,[15, 139, 16, 164, 85, 20, 128],⟨areaIndex (2,4,8),true,(161239/1000000)⟩⟩, .regular ⟨.polynomial 15,[145, 146, 41, 142, 17, 138, 37],⟨areaIndex (5,7,9),true,(20507/125000)⟩⟩,
   .regular ⟨.polynomial 52,[166, 10, 141],⟨areaIndex (0,4,5),true,(140503/500000)⟩⟩, .regular ⟨.polynomial 45,[11, 6, 20],⟨areaIndex (0,5,7),true,(327777/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[15, 161, 155],⟨areaIndex (1,2,3),true,(39347/100000)⟩⟩, .regular ⟨.polynomial 46,[5, 12, 144],⟨areaIndex (1,4,5),true,(31/100)⟩⟩,
   .regular ⟨.polynomial 47,[13, 41, 23],⟨areaIndex (1,5,7),true,(4913/12500)⟩⟩, .regular ⟨.polynomial 19,[158, 8, 150],⟨areaIndex (2,3,4),true,(330047/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(330047/1000000)⟩, ⟨areaIndex (1,5,7),true,(4913/12500)⟩, ⟨areaIndex (1,4,5),true,(31/100)⟩,
   ⟨areaIndex (1,2,3),true,(39347/100000)⟩, ⟨areaIndex (0,5,7),true,(327777/1000000)⟩, ⟨areaIndex (0,4,5),true,(140503/500000)⟩,
   ⟨areaIndex (5,7,9),true,(20507/125000)⟩, ⟨areaIndex (2,4,8),true,(161239/1000000)⟩, ⟨areaIndex (1,4,8),true,(48751/500000)⟩,
   ⟨areaIndex (2,4,7),true,(144047/1000000)⟩, ⟨areaIndex (1,4,7),true,(22813/100000)⟩, ⟨areaIndex (0,7,8),true,(65749/500000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 20,[7, 155, 147],⟨areaIndex (2,4,5),true,(347239/1000000)⟩⟩, .regular ⟨.polynomial 22,[156, 15, 144],⟨areaIndex (2,5,9),true,(43941/125000)⟩⟩,
   .regular ⟨.polynomial 25,[5],⟨areaIndex (1,2,5),true,(39347/100000)⟩⟩, .regular ⟨.polynomial 26,[8],⟨areaIndex (0,2,5),true,(140503/500000)⟩⟩,
   .regular ⟨.polynomial 28,[4],⟨areaIndex (2,4,5),false,(669953/1000000)⟩⟩, .regular ⟨.polynomial 28,[4],⟨areaIndex (2,3,4),false,(652761/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[140, 153, 22, 178, 40, 16, 7],⟨areaIndex (1,7,8),true,(46027/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[141, 154, 23, 179, 183, 158, 25],⟨areaIndex (3,7,8),true,(53021/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[140, 167, 173, 27, 89, 21, 20],⟨areaIndex (0,7,8),true,(34183/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[141, 168, 174, 28, 6, 101],⟨areaIndex (2,5,7),false,(611187/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[142, 169, 175, 29, 12, 9, 162],⟨areaIndex (4,5,7),true,(39037/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[103, 29, 38, 170, 196, 195, 193],⟨areaIndex (0,1,7),true,(25629/200000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(25629/200000)⟩, ⟨areaIndex (4,5,7),true,(39037/250000)⟩, ⟨areaIndex (2,5,7),false,(611187/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(34183/250000)⟩, ⟨areaIndex (3,7,8),true,(53021/500000)⟩, ⟨areaIndex (1,7,8),true,(46027/250000)⟩,
   ⟨areaIndex (2,3,4),false,(652761/1000000)⟩, ⟨areaIndex (2,4,5),false,(669953/1000000)⟩, ⟨areaIndex (0,2,5),true,(140503/500000)⟩,
   ⟨areaIndex (1,2,5),true,(39347/100000)⟩, ⟨areaIndex (2,5,9),true,(43941/125000)⟩, ⟨areaIndex (2,4,5),true,(347239/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[104, 30, 39, 171, 15, 9],⟨areaIndex (1,2,7),true,(217063/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,0,5, true⟩,[3, 38, 39, 168, 9, 17],⟨areaIndex (0,5,8),true,(96437/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,1,5, true⟩,[4, 39, 40, 169, 11, 15],⟨areaIndex (1,5,8),true,(125003/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,2,4, true⟩,[5, 40, 41, 170, 10, 24],⟨areaIndex (2,4,8),false,(217541/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[6, 41, 42, 171, 40, 34],⟨areaIndex (3,5,8),true,(36313/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[140, 160, 31, 172, 17, 169, 167],⟨areaIndex (3,4,8),true,(145607/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[139, 163, 167, 169, 42, 17, 16],⟨areaIndex (2,5,7),true,(204191/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[140, 164, 168, 170, 39, 26, 33],⟨areaIndex (2,7,8),true,(201067/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[141, 165, 169, 171, 3, 167, 163],⟨areaIndex (5,7,8),true,(101607/1000000)⟩⟩, .regular ⟨.polynomial 29,[13, 0],⟨areaIndex (2,3,5),true,(714499/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[8, 13, 1],⟨areaIndex (0,5,7),true,(41847/125000)⟩⟩, .regular ⟨.polynomial 0,[10, 188, 182],⟨areaIndex (1,2,3),true,(403063/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(403063/1000000)⟩, ⟨areaIndex (0,5,7),true,(41847/125000)⟩, ⟨areaIndex (2,3,5),true,(714499/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(101607/1000000)⟩, ⟨areaIndex (2,7,8),true,(201067/1000000)⟩, ⟨areaIndex (2,5,7),true,(204191/500000)⟩,
   ⟨areaIndex (3,4,8),true,(145607/1000000)⟩, ⟨areaIndex (3,5,8),true,(36313/250000)⟩, ⟨areaIndex (2,4,8),false,(217541/500000)⟩,
   ⟨areaIndex (1,5,8),true,(125003/1000000)⟩, ⟨areaIndex (0,5,8),true,(96437/1000000)⟩, ⟨areaIndex (1,2,7),true,(217063/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 53,[9, 17, 3],⟨areaIndex (1,5,7),true,(205359/500000)⟩⟩, .regular ⟨.polynomial 49,[184, 5, 17],⟨areaIndex (2,3,8),true,(400109/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[2, 7, 23, 185, 118],⟨areaIndex (1,2,7),true,(110913/500000)⟩⟩, .regular ⟨.polynomial 3,[193, 186, 192, 5, 159],⟨areaIndex (3,5,7),true,(88481/500000)⟩⟩,
   .regular ⟨.polynomial 50,[207, 10, 200, 28, 12],⟨areaIndex (0,3,4),true,(203181/1000000)⟩⟩, .regular ⟨.polynomial 51,[25, 8, 6, 184, 19],⟨areaIndex (0,5,8),true,(12207/125000)⟩⟩,
   .regular ⟨.polynomial 54,[27, 9, 5, 185, 20],⟨areaIndex (1,5,8),true,(31977/250000)⟩⟩, .regular ⟨.polynomial 7,[186, 202, 174, 210, 29, 203, 165],⟨areaIndex (2,8,9),true,(33131/200000)⟩⟩,
   .regular ⟨.polynomial 8,[8, 2, 10, 113, 29, 44, 161],⟨areaIndex (0,2,8),true,(46763/250000)⟩⟩, .regular ⟨.polynomial 35,[4, 188, 15, 29, 205, 11, 28],⟨areaIndex (0,3,8),true,(188461/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[201, 15, 185, 31, 199, 33, 126],⟨areaIndex (1,4,7),true,(231729/1000000)⟩⟩, .regular ⟨.polynomial 11,[13, 180, 33, 186, 193, 24, 130],⟨areaIndex (2,4,7),true,(144399/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(144399/1000000)⟩, ⟨areaIndex (1,4,7),true,(231729/1000000)⟩, ⟨areaIndex (0,3,8),true,(188461/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(46763/250000)⟩, ⟨areaIndex (2,8,9),true,(33131/200000)⟩, ⟨areaIndex (1,5,8),true,(31977/250000)⟩,
   ⟨areaIndex (0,5,8),true,(12207/125000)⟩, ⟨areaIndex (0,3,4),true,(203181/1000000)⟩, ⟨areaIndex (3,5,7),true,(88481/500000)⟩,
   ⟨areaIndex (1,2,7),true,(110913/500000)⟩, ⟨areaIndex (2,3,8),true,(400109/1000000)⟩, ⟨areaIndex (1,5,7),true,(205359/500000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 41,[220, 183, 202, 208, 218, 18, 172],⟨areaIndex (1,4,8),true,(1219/12500)⟩⟩, .regular ⟨.polynomial 55,[13, 184, 15, 0, 34, 19, 166],⟨areaIndex (2,4,8),true,(166087/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[14, 44, 204, 191, 35, 187, 130],⟨areaIndex (1,7,9),true,(5481/31250)⟩⟩, .regular ⟨.polynomial 15,[191, 192, 38, 188, 17, 184, 33],⟨areaIndex (5,7,9),true,(164517/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[212, 10, 187],⟨areaIndex (0,4,5),true,(35457/125000)⟩⟩, .regular ⟨.polynomial 45,[11, 32, 20],⟨areaIndex (0,5,7),true,(67199/200000)⟩⟩,
   .regular ⟨.polynomial 17,[15, 207, 201],⟨areaIndex (1,2,3),true,(203913/500000)⟩⟩, .regular ⟨.polynomial 18,[208, 4, 192],⟨areaIndex (1,3,9),true,(22587/62500)⟩⟩,
   .regular ⟨.polynomial 46,[7, 13, 191],⟨areaIndex (1,4,5),true,(79607/250000)⟩⟩, .regular ⟨.polynomial 47,[14, 38, 24],⟨areaIndex (1,5,7),true,(413623/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[205, 10, 197],⟨areaIndex (2,3,4),true,(330399/1000000)⟩⟩, .regular ⟨.polynomial 20,[9, 202, 194],⟨areaIndex (2,4,5),true,(352087/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(352087/1000000)⟩, ⟨areaIndex (2,3,4),true,(330399/1000000)⟩, ⟨areaIndex (1,5,7),true,(413623/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(79607/250000)⟩, ⟨areaIndex (1,3,9),true,(22587/62500)⟩, ⟨areaIndex (1,2,3),true,(203913/500000)⟩,
   ⟨areaIndex (0,5,7),true,(67199/200000)⟩, ⟨areaIndex (0,4,5),true,(35457/125000)⟩, ⟨areaIndex (5,7,9),true,(164517/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(5481/31250)⟩, ⟨areaIndex (2,4,8),true,(166087/1000000)⟩, ⟨areaIndex (1,4,8),true,(1219/12500)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 22,[203, 16, 191],⟨areaIndex (2,5,9),true,(70331/200000)⟩⟩, .regular ⟨.polynomial 25,[6],⟨areaIndex (1,2,5),true,(203913/500000)⟩⟩,
   .regular ⟨.polynomial 26,[9],⟨areaIndex (0,2,5),true,(35457/125000)⟩⟩, .regular ⟨.polynomial 28,[4],⟨areaIndex (2,4,5),false,(669601/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[4],⟨areaIndex (2,3,4),false,(647913/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[187, 200, 23, 225, 237, 220, 219],⟨areaIndex (1,3,8),true,(267353/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[188, 201, 24, 226, 42, 19, 8],⟨areaIndex (1,7,8),true,(189423/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[189, 202, 25, 227, 231, 206, 27],⟨areaIndex (3,7,8),true,(2121/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[188, 215, 221, 29, 137, 23, 22],⟨areaIndex (0,7,8),true,(140499/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[189, 216, 222, 30, 7, 149],⟨areaIndex (2,5,7),false,(609263/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[190, 217, 223, 31, 13, 10, 210],⟨areaIndex (4,5,7),true,(157927/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[151, 31, 40, 218, 244, 243, 241],⟨areaIndex (0,1,7),true,(128233/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(128233/1000000)⟩, ⟨areaIndex (4,5,7),true,(157927/1000000)⟩, ⟨areaIndex (2,5,7),false,(609263/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(140499/1000000)⟩, ⟨areaIndex (3,7,8),true,(2121/20000)⟩, ⟨areaIndex (1,7,8),true,(189423/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(267353/1000000)⟩, ⟨areaIndex (2,3,4),false,(647913/1000000)⟩, ⟨areaIndex (2,4,5),false,(669601/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(35457/125000)⟩, ⟨areaIndex (1,2,5),true,(203913/500000)⟩, ⟨areaIndex (2,5,9),true,(70331/200000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[152, 32, 41, 219, 17, 10],⟨areaIndex (1,2,7),true,(112721/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,0,5, true⟩,[3, 40, 41, 216, 10, 19],⟨areaIndex (0,5,8),true,(3081/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,1,5, true⟩,[4, 41, 42, 217, 12, 16],⟨areaIndex (1,5,8),true,(2623/20000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,2,4, true⟩,[5, 42, 43, 218, 11, 27],⟨areaIndex (2,4,8),false,(5421/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[6, 43, 44, 219, 42, 36],⟨areaIndex (3,5,8),true,(146169/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[188, 208, 33, 220, 18, 217, 215],⟨areaIndex (3,4,8),true,(145651/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[187, 211, 215, 217, 44, 18, 17],⟨areaIndex (2,5,7),true,(205747/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[188, 212, 216, 218, 41, 29, 35],⟨areaIndex (2,7,8),true,(40869/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[189, 213, 217, 219, 3, 215, 211],⟨areaIndex (5,7,8),true,(50879/500000)⟩⟩, .regular ⟨.polynomial 29,[13, 0],⟨areaIndex (2,3,5),true,(357329/500000)⟩⟩,
   .regular ⟨.polynomial 48,[8, 13, 1],⟨areaIndex (0,5,7),true,(340849/1000000)⟩⟩, .regular ⟨.polynomial 0,[10, 236, 230],⟨areaIndex (1,2,3),true,(205721/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(205721/500000)⟩, ⟨areaIndex (0,5,7),true,(340849/1000000)⟩, ⟨areaIndex (2,3,5),true,(357329/500000)⟩,
   ⟨areaIndex (5,7,8),true,(50879/500000)⟩, ⟨areaIndex (2,7,8),true,(40869/200000)⟩, ⟨areaIndex (2,5,7),true,(205747/500000)⟩,
   ⟨areaIndex (3,4,8),true,(145651/1000000)⟩, ⟨areaIndex (3,5,8),true,(146169/1000000)⟩, ⟨areaIndex (2,4,8),false,(5421/12500)⟩,
   ⟨areaIndex (1,5,8),true,(2623/20000)⟩, ⟨areaIndex (0,5,8),true,(3081/31250)⟩, ⟨areaIndex (1,2,7),true,(112721/500000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 53,[9, 17, 3],⟨areaIndex (1,5,7),true,(422331/1000000)⟩⟩, .regular ⟨.polynomial 49,[232, 5, 17],⟨areaIndex (2,3,8),true,(80679/200000)⟩⟩,
   .regular ⟨.polynomial 33,[2, 7, 24, 233, 166],⟨areaIndex (1,2,7),true,(114241/500000)⟩⟩, .regular ⟨.polynomial 3,[241, 234, 240, 5, 207],⟨areaIndex (3,5,7),true,(176983/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[255, 10, 248, 29, 12],⟨areaIndex (0,3,4),true,(101977/500000)⟩⟩, .regular ⟨.polynomial 51,[26, 8, 6, 232, 19],⟨areaIndex (0,5,8),true,(24851/250000)⟩⟩,
   .regular ⟨.polynomial 54,[28, 9, 5, 233, 20],⟨areaIndex (1,5,8),true,(6629/50000)⟩⟩, .regular ⟨.polynomial 8,[7, 1, 9, 160, 29, 45, 208],⟨areaIndex (0,2,8),true,(1199/6250)⟩⟩,
   .regular ⟨.polynomial 56,[235, 36, 223, 8, 31, 26, 209],⟨areaIndex (2,8,9),true,(10471/62500)⟩⟩, .regular ⟨.polynomial 35,[4, 236, 15, 30, 253, 11, 29],⟨areaIndex (0,3,8),true,(37857/200000)⟩⟩,
   .regular ⟨.polynomial 38,[249, 15, 233, 32, 247, 34, 174],⟨areaIndex (1,4,7),true,(117443/500000)⟩⟩, .regular ⟨.polynomial 11,[13, 228, 34, 234, 241, 24, 178],⟨areaIndex (2,4,7),true,(144643/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(144643/1000000)⟩, ⟨areaIndex (1,4,7),true,(117443/500000)⟩, ⟨areaIndex (0,3,8),true,(37857/200000)⟩,
   ⟨areaIndex (2,8,9),true,(10471/62500)⟩, ⟨areaIndex (0,2,8),true,(1199/6250)⟩, ⟨areaIndex (1,5,8),true,(6629/50000)⟩,
   ⟨areaIndex (0,5,8),true,(24851/250000)⟩, ⟨areaIndex (0,3,4),true,(101977/500000)⟩, ⟨areaIndex (3,5,7),true,(176983/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(114241/500000)⟩, ⟨areaIndex (2,3,8),true,(80679/200000)⟩, ⟨areaIndex (1,5,7),true,(422331/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 41,[268, 231, 250, 256, 266, 18, 220],⟨areaIndex (1,4,8),true,(3901/40000)⟩⟩, .regular ⟨.polynomial 55,[13, 232, 15, 0, 35, 19, 214],⟨areaIndex (2,4,8),true,(84511/500000)⟩⟩,
   .regular ⟨.polynomial 43,[14, 46, 252, 239, 36, 235, 178],⟨areaIndex (1,7,9),true,(178589/1000000)⟩⟩, .regular ⟨.polynomial 15,[239, 240, 39, 236, 17, 232, 34],⟨areaIndex (5,7,9),true,(166467/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[260, 10, 235],⟨areaIndex (0,4,5),true,(71351/250000)⟩⟩, .regular ⟨.polynomial 45,[11, 32, 20],⟨areaIndex (0,5,7),true,(341661/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[15, 255, 249],⟨areaIndex (1,2,3),true,(207241/500000)⟩⟩, .regular ⟨.polynomial 18,[256, 4, 240],⟨areaIndex (1,3,9),true,(364589/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[7, 13, 239],⟨areaIndex (1,4,5),true,(64621/200000)⟩⟩, .regular ⟨.polynomial 47,[14, 38, 24],⟨areaIndex (1,5,7),true,(423761/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[253, 10, 245],⟨areaIndex (2,3,4),true,(330643/1000000)⟩⟩, .regular ⟨.polynomial 20,[9, 250, 242],⟨areaIndex (2,4,5),true,(177511/500000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(177511/500000)⟩, ⟨areaIndex (2,3,4),true,(330643/1000000)⟩, ⟨areaIndex (1,5,7),true,(423761/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(64621/200000)⟩, ⟨areaIndex (1,3,9),true,(364589/1000000)⟩, ⟨areaIndex (1,2,3),true,(207241/500000)⟩,
   ⟨areaIndex (0,5,7),true,(341661/1000000)⟩, ⟨areaIndex (0,4,5),true,(71351/250000)⟩, ⟨areaIndex (5,7,9),true,(166467/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(178589/1000000)⟩, ⟨areaIndex (2,4,8),true,(84511/500000)⟩, ⟨areaIndex (1,4,8),true,(3901/40000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 22,[251, 15, 239],⟨areaIndex (2,5,9),true,(5524/15625)⟩⟩, .regular ⟨.polynomial 25,[6],⟨areaIndex (1,2,5),true,(207241/500000)⟩⟩,
   .regular ⟨.polynomial 26,[9],⟨areaIndex (0,2,5),true,(71351/250000)⟩⟩, .regular ⟨.polynomial 28,[4],⟨areaIndex (2,4,5),false,(669357/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[4],⟨areaIndex (2,3,4),false,(322489/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[235, 248, 23, 273, 285, 268, 267],⟨areaIndex (1,3,8),true,(33483/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[236, 249, 24, 274, 42, 19, 8],⟨areaIndex (1,7,8),true,(95943/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[237, 250, 25, 275, 279, 254, 27],⟨areaIndex (3,7,8),true,(106053/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[236, 263, 269, 29, 185, 24, 22],⟨areaIndex (0,7,8),true,(142251/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[237, 264, 270, 30, 7, 197],⟨areaIndex (2,5,7),false,(608371/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[238, 265, 271, 31, 13, 10, 258],⟨areaIndex (4,5,7),true,(158947/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[199, 31, 40, 266, 292, 291, 289],⟨areaIndex (0,1,7),true,(128501/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(128501/1000000)⟩, ⟨areaIndex (4,5,7),true,(158947/1000000)⟩, ⟨areaIndex (2,5,7),false,(608371/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(142251/1000000)⟩, ⟨areaIndex (3,7,8),true,(106053/1000000)⟩, ⟨areaIndex (1,7,8),true,(95943/500000)⟩,
   ⟨areaIndex (1,3,8),true,(33483/125000)⟩, ⟨areaIndex (2,3,4),false,(322489/500000)⟩, ⟨areaIndex (2,4,5),false,(669357/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(71351/250000)⟩, ⟨areaIndex (1,2,5),true,(207241/500000)⟩, ⟨areaIndex (2,5,9),true,(5524/15625)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[200, 32, 41, 267, 17, 10],⟨areaIndex (1,2,7),true,(14409/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,0,5, true⟩,[3, 40, 41, 264, 10, 19],⟨areaIndex (0,5,8),true,(49983/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,1,5, true⟩,[4, 41, 42, 265, 12, 16],⟨areaIndex (1,5,8),true,(67053/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,2,4, true⟩,[5, 42, 43, 266, 11, 27],⟨areaIndex (2,4,8),false,(86593/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[6, 43, 44, 267, 42, 36],⟨areaIndex (3,5,8),true,(14659/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[236, 256, 32, 268, 18, 265, 263],⟨areaIndex (3,4,8),true,(145681/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[235, 259, 263, 265, 44, 18, 17],⟨areaIndex (2,5,7),true,(82653/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[236, 260, 264, 266, 41, 29, 34],⟨areaIndex (2,7,8),true,(206631/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[237, 261, 265, 267, 3, 263, 259],⟨areaIndex (5,7,8),true,(101827/1000000)⟩⟩, .regular ⟨.polynomial 29,[13, 0],⟨areaIndex (2,3,5),true,(71473/100000)⟩⟩,
   .regular ⟨.polynomial 48,[8, 13, 1],⟨areaIndex (0,5,7),true,(86011/250000)⟩⟩, .regular ⟨.polynomial 0,[10, 284, 278],⟨areaIndex (1,2,3),true,(13017/31250)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(13017/31250)⟩, ⟨areaIndex (0,5,7),true,(86011/250000)⟩, ⟨areaIndex (2,3,5),true,(71473/100000)⟩,
   ⟨areaIndex (5,7,8),true,(101827/1000000)⟩, ⟨areaIndex (2,7,8),true,(206631/1000000)⟩, ⟨areaIndex (2,5,7),true,(82653/200000)⟩,
   ⟨areaIndex (3,4,8),true,(145681/1000000)⟩, ⟨areaIndex (3,5,8),true,(14659/100000)⟩, ⟨areaIndex (2,4,8),false,(86593/200000)⟩,
   ⟨areaIndex (1,5,8),true,(67053/500000)⟩, ⟨areaIndex (0,5,8),true,(49983/500000)⟩, ⟨areaIndex (1,2,7),true,(14409/62500)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 53,[9, 17, 3],⟨areaIndex (1,5,7),true,(427819/1000000)⟩⟩, .regular ⟨.polynomial 49,[280, 5, 17],⟨areaIndex (2,3,8),true,(101421/250000)⟩⟩,
   .regular ⟨.polynomial 33,[2, 7, 24, 281, 214],⟨areaIndex (1,2,7),true,(232293/1000000)⟩⟩, .regular ⟨.polynomial 3,[289, 282, 288, 5, 255],⟨areaIndex (3,5,7),true,(176993/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[303, 10, 296, 29, 12],⟨areaIndex (0,3,4),true,(204371/1000000)⟩⟩, .regular ⟨.polynomial 51,[26, 8, 6, 280, 19],⟨areaIndex (0,5,8),true,(50181/500000)⟩⟩,
   .regular ⟨.polynomial 54,[28, 9, 5, 281, 20],⟨areaIndex (1,5,8),true,(67387/500000)⟩⟩, .regular ⟨.polynomial 8,[7, 1, 9, 208, 29, 45, 256],⟨areaIndex (0,2,8),true,(311/1600)⟩⟩,
   .regular ⟨.polynomial 56,[283, 36, 271, 8, 31, 26, 257],⟨areaIndex (2,8,9),true,(84503/500000)⟩⟩, .regular ⟨.polynomial 35,[4, 284, 15, 30, 301, 11, 29],⟨areaIndex (0,3,8),true,(37963/200000)⟩⟩,
   .regular ⟨.polynomial 38,[297, 15, 281, 32, 295, 34, 222],⟨areaIndex (1,4,7),true,(47309/200000)⟩⟩, .regular ⟨.polynomial 11,[13, 276, 34, 282, 289, 24, 226],⟨areaIndex (2,4,7),true,(72497/500000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(72497/500000)⟩, ⟨areaIndex (1,4,7),true,(47309/200000)⟩, ⟨areaIndex (0,3,8),true,(37963/200000)⟩,
   ⟨areaIndex (2,8,9),true,(84503/500000)⟩, ⟨areaIndex (0,2,8),true,(311/1600)⟩, ⟨areaIndex (1,5,8),true,(67387/500000)⟩,
   ⟨areaIndex (0,5,8),true,(50181/500000)⟩, ⟨areaIndex (0,3,4),true,(204371/1000000)⟩, ⟨areaIndex (3,5,7),true,(176993/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(232293/1000000)⟩, ⟨areaIndex (2,3,8),true,(101421/250000)⟩, ⟨areaIndex (1,5,7),true,(427819/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 41,[316, 279, 298, 304, 314, 18, 268],⟨areaIndex (1,4,8),true,(12191/125000)⟩⟩, .regular ⟨.polynomial 55,[13, 280, 15, 0, 35, 19, 262],⟨areaIndex (2,4,8),true,(85251/500000)⟩⟩,
   .regular ⟨.polynomial 43,[14, 46, 300, 287, 36, 283, 226],⟨areaIndex (1,7,9),true,(45273/250000)⟩⟩, .regular ⟨.polynomial 15,[287, 288, 39, 284, 17, 280, 34],⟨areaIndex (5,7,9),true,(83829/500000)⟩⟩,
   .regular ⟨.polynomial 52,[308, 10, 283],⟨areaIndex (0,4,5),true,(143181/500000)⟩⟩, .regular ⟨.polynomial 45,[11, 32, 20],⟨areaIndex (0,5,7),true,(8611/25000)⟩⟩,
   .regular ⟨.polynomial 17,[15, 303, 297],⟨areaIndex (1,2,3),true,(418293/1000000)⟩⟩, .regular ⟨.polynomial 18,[304, 4, 288],⟨areaIndex (1,3,9),true,(91773/250000)⟩⟩,
   .regular ⟨.polynomial 46,[7, 13, 287],⟨areaIndex (1,4,5),true,(162651/500000)⟩⟩, .regular ⟨.polynomial 47,[14, 38, 24],⟨areaIndex (1,5,7),true,(428487/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[301, 10, 293],⟨areaIndex (2,3,4),true,(165497/500000)⟩⟩, .regular ⟨.polynomial 20,[9, 298, 290],⟨areaIndex (2,4,5),true,(178251/500000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(178251/500000)⟩, ⟨areaIndex (2,3,4),true,(165497/500000)⟩, ⟨areaIndex (1,5,7),true,(428487/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(162651/500000)⟩, ⟨areaIndex (1,3,9),true,(91773/250000)⟩, ⟨areaIndex (1,2,3),true,(418293/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(8611/25000)⟩, ⟨areaIndex (0,4,5),true,(143181/500000)⟩, ⟨areaIndex (5,7,9),true,(83829/500000)⟩,
   ⟨areaIndex (1,7,9),true,(45273/250000)⟩, ⟨areaIndex (2,4,8),true,(85251/500000)⟩, ⟨areaIndex (1,4,8),true,(12191/125000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 22,[299, 15, 287],⟨areaIndex (2,5,9),true,(177503/500000)⟩⟩, .regular ⟨.polynomial 25,[6],⟨areaIndex (1,2,5),true,(418293/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[9],⟨areaIndex (0,2,5),true,(143181/500000)⟩⟩, .regular ⟨.polynomial 28,[4],⟨areaIndex (2,4,5),false,(334503/500000)⟩⟩,
   .regular ⟨.polynomial 28,[4],⟨areaIndex (2,3,4),false,(321749/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[283, 296, 23, 321, 333, 316, 315],⟨areaIndex (1,3,8),true,(268143/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[284, 297, 24, 322, 42, 19, 8],⟨areaIndex (1,7,8),true,(193251/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[285, 298, 25, 323, 327, 302, 27],⟨areaIndex (3,7,8),true,(21211/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[284, 311, 317, 29, 233, 24, 22],⟨areaIndex (0,7,8),true,(35813/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[285, 312, 318, 30, 7, 245],⟨areaIndex (2,5,7),false,(30393/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[286, 313, 319, 31, 13, 10, 306],⟨areaIndex (4,5,7),true,(1993/12500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[247, 31, 40, 314, 340, 339, 337],⟨areaIndex (0,1,7),true,(64327/500000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(64327/500000)⟩, ⟨areaIndex (4,5,7),true,(1993/12500)⟩, ⟨areaIndex (2,5,7),false,(30393/50000)⟩,
   ⟨areaIndex (0,7,8),true,(35813/250000)⟩, ⟨areaIndex (3,7,8),true,(21211/200000)⟩, ⟨areaIndex (1,7,8),true,(193251/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(268143/1000000)⟩, ⟨areaIndex (2,3,4),false,(321749/500000)⟩, ⟨areaIndex (2,4,5),false,(334503/500000)⟩,
   ⟨areaIndex (0,2,5),true,(143181/500000)⟩, ⟨areaIndex (1,2,5),true,(418293/1000000)⟩, ⟨areaIndex (2,5,9),true,(177503/500000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[248, 32, 41, 315, 17, 10],⟨areaIndex (1,2,7),true,(5837/25000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,0,5, true⟩,[3, 40, 41, 312, 10, 19],⟨areaIndex (0,5,8),true,(25167/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,1,5, true⟩,[4, 41, 42, 313, 12, 16],⟨areaIndex (1,5,8),true,(135627/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,2,4, true⟩,[5, 42, 43, 314, 11, 27],⟨areaIndex (2,4,8),false,(216199/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[6, 43, 44, 315, 42, 36],⟨areaIndex (3,5,8),true,(18351/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[284, 304, 32, 316, 18, 313, 311],⟨areaIndex (3,4,8),true,(5829/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[283, 307, 311, 313, 44, 18, 17],⟨areaIndex (2,5,7),true,(207253/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[284, 308, 312, 314, 41, 29, 34],⟨areaIndex (2,7,8),true,(104119/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[285, 309, 313, 315, 3, 311, 307],⟨areaIndex (5,7,8),true,(101863/1000000)⟩⟩, .regular ⟨.polynomial 29,[13, 0],⟨areaIndex (2,3,5),true,(44673/62500)⟩⟩,
   .regular ⟨.polynomial 48,[8, 13, 1],⟨areaIndex (0,5,7),true,(345783/1000000)⟩⟩, .regular ⟨.polynomial 0,[10, 332, 326],⟨areaIndex (1,2,3),true,(10487/25000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(10487/25000)⟩, ⟨areaIndex (0,5,7),true,(345783/1000000)⟩, ⟨areaIndex (2,3,5),true,(44673/62500)⟩,
   ⟨areaIndex (5,7,8),true,(101863/1000000)⟩, ⟨areaIndex (2,7,8),true,(104119/500000)⟩, ⟨areaIndex (2,5,7),true,(207253/500000)⟩,
   ⟨areaIndex (3,4,8),true,(5829/40000)⟩, ⟨areaIndex (3,5,8),true,(18351/125000)⟩, ⟨areaIndex (2,4,8),false,(216199/500000)⟩,
   ⟨areaIndex (1,5,8),true,(135627/1000000)⟩, ⟨areaIndex (0,5,8),true,(25167/250000)⟩, ⟨areaIndex (1,2,7),true,(5837/25000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 53,[9, 17, 3],⟨areaIndex (1,5,7),true,(430741/1000000)⟩⟩, .regular ⟨.polynomial 49,[328, 5, 17],⟨areaIndex (2,3,8),true,(407293/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[2, 7, 24, 329, 262],⟨areaIndex (1,2,7),true,(46919/200000)⟩⟩, .regular ⟨.polynomial 3,[337, 330, 336, 5, 303],⟨areaIndex (3,5,7),true,(88499/500000)⟩⟩,
   .regular ⟨.polynomial 50,[351, 10, 344, 29, 12],⟨areaIndex (0,3,4),true,(102377/500000)⟩⟩, .regular ⟨.polynomial 51,[26, 8, 6, 328, 19],⟨areaIndex (0,5,8),true,(10089/100000)⟩⟩,
   .regular ⟨.polynomial 54,[28, 9, 5, 329, 20],⟨areaIndex (1,5,8),true,(135997/1000000)⟩⟩, .regular ⟨.polynomial 8,[7, 1, 9, 256, 29, 45, 304],⟨areaIndex (0,2,8),true,(48963/250000)⟩⟩,
   .regular ⟨.polynomial 56,[331, 36, 319, 8, 31, 26, 305],⟨areaIndex (2,8,9),true,(85007/500000)⟩⟩, .regular ⟨.polynomial 35,[4, 332, 15, 30, 349, 11, 29],⟨areaIndex (0,3,8),true,(190201/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[345, 15, 329, 32, 343, 34, 270],⟨areaIndex (1,4,7),true,(5939/25000)⟩⟩, .regular ⟨.polynomial 11,[13, 324, 34, 330, 337, 24, 274],⟨areaIndex (2,4,7),true,(145231/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(145231/1000000)⟩, ⟨areaIndex (1,4,7),true,(5939/25000)⟩, ⟨areaIndex (0,3,8),true,(190201/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(85007/500000)⟩, ⟨areaIndex (0,2,8),true,(48963/250000)⟩, ⟨areaIndex (1,5,8),true,(135997/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(10089/100000)⟩, ⟨areaIndex (0,3,4),true,(102377/500000)⟩, ⟨areaIndex (3,5,7),true,(88499/500000)⟩,
   ⟨areaIndex (1,2,7),true,(46919/200000)⟩, ⟨areaIndex (2,3,8),true,(407293/1000000)⟩, ⟨areaIndex (1,5,7),true,(430741/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 41,[364, 327, 346, 352, 362, 18, 316],⟨areaIndex (1,4,8),true,(97533/1000000)⟩⟩, .regular ⟨.polynomial 55,[13, 328, 15, 0, 35, 19, 310],⟨areaIndex (2,4,8),true,(34273/200000)⟩⟩,
   .regular ⟨.polynomial 43,[14, 46, 348, 335, 36, 331, 274],⟨areaIndex (1,7,9),true,(182573/1000000)⟩⟩, .regular ⟨.polynomial 15,[335, 336, 39, 332, 17, 328, 34],⟨areaIndex (5,7,9),true,(168263/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[356, 10, 331],⟨areaIndex (0,4,5),true,(28689/100000)⟩⟩, .regular ⟨.polynomial 45,[11, 32, 20],⟨areaIndex (0,5,7),true,(69201/200000)⟩⟩,
   .regular ⟨.polynomial 17,[15, 351, 345],⟨areaIndex (1,2,3),true,(84119/200000)⟩⟩, .regular ⟨.polynomial 18,[352, 4, 336],⟨areaIndex (1,3,9),true,(368573/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[7, 13, 335],⟨areaIndex (1,4,5),true,(32653/100000)⟩⟩, .regular ⟨.polynomial 47,[14, 38, 24],⟨areaIndex (1,5,7),true,(431111/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[349, 10, 341],⟨areaIndex (2,3,4),true,(331231/1000000)⟩⟩, .regular ⟨.polynomial 20,[9, 346, 338],⟨areaIndex (2,4,5),true,(71473/200000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(71473/200000)⟩, ⟨areaIndex (2,3,4),true,(331231/1000000)⟩, ⟨areaIndex (1,5,7),true,(431111/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(32653/100000)⟩, ⟨areaIndex (1,3,9),true,(368573/1000000)⟩, ⟨areaIndex (1,2,3),true,(84119/200000)⟩,
   ⟨areaIndex (0,5,7),true,(69201/200000)⟩, ⟨areaIndex (0,4,5),true,(28689/100000)⟩, ⟨areaIndex (5,7,9),true,(168263/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(182573/1000000)⟩, ⟨areaIndex (2,4,8),true,(34273/200000)⟩, ⟨areaIndex (1,4,8),true,(97533/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 22,[347, 15, 335],⟨areaIndex (2,5,9),true,(178007/500000)⟩⟩, .regular ⟨.polynomial 25,[6],⟨areaIndex (1,2,5),true,(84119/200000)⟩⟩,
   .regular ⟨.polynomial 26,[9],⟨areaIndex (0,2,5),true,(28689/100000)⟩⟩, .regular ⟨.polynomial 28,[4],⟨areaIndex (2,4,5),false,(668769/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[4],⟨areaIndex (2,3,4),false,(128527/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[331, 344, 23, 369, 381, 364, 363],⟨areaIndex (1,3,8),true,(134149/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[332, 345, 24, 370, 42, 19, 8],⟨areaIndex (1,7,8),true,(194029/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[333, 346, 25, 371, 375, 350, 27],⟨areaIndex (3,7,8),true,(13257/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[332, 359, 365, 29, 281, 24, 22],⟨areaIndex (0,7,8),true,(1151/8000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[333, 360, 366, 30, 7, 293],⟨areaIndex (2,5,7),false,(9493/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[334, 361, 367, 31, 13, 10, 354],⟨areaIndex (4,5,7),true,(3993/25000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[295, 31, 40, 362, 388, 387, 385],⟨areaIndex (0,1,7),true,(128761/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(128761/1000000)⟩, ⟨areaIndex (4,5,7),true,(3993/25000)⟩, ⟨areaIndex (2,5,7),false,(9493/15625)⟩,
   ⟨areaIndex (0,7,8),true,(1151/8000)⟩, ⟨areaIndex (3,7,8),true,(13257/125000)⟩, ⟨areaIndex (1,7,8),true,(194029/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(134149/500000)⟩, ⟨areaIndex (2,3,4),false,(128527/200000)⟩, ⟨areaIndex (2,4,5),false,(668769/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(28689/100000)⟩, ⟨areaIndex (1,2,5),true,(84119/200000)⟩, ⟨areaIndex (2,5,9),true,(178007/500000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[296, 32, 41, 363, 17, 10],⟨areaIndex (1,2,7),true,(235341/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,0,5, true⟩,[3, 40, 41, 360, 10, 19],⟨areaIndex (0,5,8),true,(12633/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,1,5, true⟩,[4, 41, 42, 361, 12, 16],⟨areaIndex (1,5,8),true,(136509/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,2,4, true⟩,[5, 42, 43, 362, 11, 27],⟨areaIndex (2,4,8),false,(432041/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[6, 43, 44, 363, 42, 36],⟨areaIndex (3,5,8),true,(36733/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[332, 352, 32, 364, 18, 361, 359],⟨areaIndex (3,4,8),true,(29151/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[331, 355, 359, 361, 44, 18, 17],⟨areaIndex (2,5,7),true,(415331/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[332, 356, 360, 362, 41, 29, 34],⟨areaIndex (2,7,8),true,(209321/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[333, 357, 361, 363, 3, 359, 355],⟨areaIndex (5,7,8),true,(101883/1000000)⟩⟩, .regular ⟨.polynomial 29,[13, 0],⟨areaIndex (2,3,5),true,(714789/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[8, 13, 1],⟨areaIndex (0,5,7),true,(173411/500000)⟩⟩, .regular ⟨.polynomial 0,[10, 380, 374],⟨areaIndex (1,2,3),true,(421341/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(421341/1000000)⟩, ⟨areaIndex (0,5,7),true,(173411/500000)⟩, ⟨areaIndex (2,3,5),true,(714789/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(101883/1000000)⟩, ⟨areaIndex (2,7,8),true,(209321/1000000)⟩, ⟨areaIndex (2,5,7),true,(415331/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(29151/200000)⟩, ⟨areaIndex (3,5,8),true,(36733/250000)⟩, ⟨areaIndex (2,4,8),false,(432041/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(136509/1000000)⟩, ⟨areaIndex (0,5,8),true,(12633/125000)⟩, ⟨areaIndex (1,2,7),true,(235341/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 53,[9, 17, 3],⟨areaIndex (1,5,7),true,(432421/1000000)⟩⟩, .regular ⟨.polynomial 49,[376, 5, 17],⟨areaIndex (2,3,8),true,(408377/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[2, 7, 24, 377, 310],⟨areaIndex (1,2,7),true,(47213/200000)⟩⟩, .regular ⟨.polynomial 3,[385, 378, 384, 5, 351],⟨areaIndex (3,5,7),true,(177001/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[399, 10, 392, 29, 12],⟨areaIndex (0,3,4),true,(102501/500000)⟩⟩, .regular ⟨.polynomial 51,[26, 8, 6, 376, 19],⟨areaIndex (0,5,8),true,(101199/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[28, 9, 5, 377, 20],⟨areaIndex (1,5,8),true,(136723/1000000)⟩⟩, .regular ⟨.polynomial 8,[7, 1, 9, 304, 29, 45, 352],⟨areaIndex (0,2,8),true,(196781/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[379, 36, 367, 8, 31, 26, 353],⟨areaIndex (2,8,9),true,(170657/1000000)⟩⟩, .regular ⟨.polynomial 35,[4, 380, 15, 30, 397, 11, 29],⟨areaIndex (0,3,8),true,(190433/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[393, 15, 377, 32, 391, 34, 318],⟨areaIndex (1,4,7),true,(1191/5000)⟩⟩, .regular ⟨.polynomial 11,[13, 372, 34, 378, 385, 24, 322],⟨areaIndex (2,4,7),true,(29077/200000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(29077/200000)⟩, ⟨areaIndex (1,4,7),true,(1191/5000)⟩, ⟨areaIndex (0,3,8),true,(190433/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(170657/1000000)⟩, ⟨areaIndex (0,2,8),true,(196781/1000000)⟩, ⟨areaIndex (1,5,8),true,(136723/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(101199/1000000)⟩, ⟨areaIndex (0,3,4),true,(102501/500000)⟩, ⟨areaIndex (3,5,7),true,(177001/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(47213/200000)⟩, ⟨areaIndex (2,3,8),true,(408377/1000000)⟩, ⟨areaIndex (1,5,7),true,(432421/1000000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 41,[412, 375, 394, 400, 410, 18, 364],⟨areaIndex (1,4,8),true,(1524/15625)⟩⟩, .regular ⟨.polynomial 55,[13, 376, 15, 0, 35, 19, 358],⟨areaIndex (2,4,8),true,(34379/200000)⟩⟩,
   .regular ⟨.polynomial 43,[14, 46, 396, 383, 36, 379, 322],⟨areaIndex (1,7,9),true,(91717/500000)⟩⟩, .regular ⟨.polynomial 15,[383, 384, 39, 380, 17, 376, 34],⟨areaIndex (5,7,9),true,(168617/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[404, 10, 379],⟨areaIndex (0,4,5),true,(287199/1000000)⟩⟩, .regular ⟨.polynomial 45,[11, 32, 20],⟨areaIndex (0,5,7),true,(346957/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[15, 399, 393],⟨areaIndex (1,2,3),true,(84413/200000)⟩⟩, .regular ⟨.polynomial 18,[400, 4, 384],⟨areaIndex (1,3,9),true,(184717/500000)⟩⟩,
   .regular ⟨.polynomial 46,[7, 13, 383],⟨areaIndex (1,4,5),true,(327259/1000000)⟩⟩, .regular ⟨.polynomial 47,[14, 38, 24],⟨areaIndex (1,5,7),true,(86527/200000)⟩⟩,
   .regular ⟨.polynomial 19,[397, 10, 389],⟨areaIndex (2,3,4),true,(66277/200000)⟩⟩, .regular ⟨.polynomial 20,[9, 394, 386],⟨areaIndex (2,4,5),true,(71579/200000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(71579/200000)⟩, ⟨areaIndex (2,3,4),true,(66277/200000)⟩, ⟨areaIndex (1,5,7),true,(86527/200000)⟩,
   ⟨areaIndex (1,4,5),true,(327259/1000000)⟩, ⟨areaIndex (1,3,9),true,(184717/500000)⟩, ⟨areaIndex (1,2,3),true,(84413/200000)⟩,
   ⟨areaIndex (0,5,7),true,(346957/1000000)⟩, ⟨areaIndex (0,4,5),true,(287199/1000000)⟩, ⟨areaIndex (5,7,9),true,(168617/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(91717/500000)⟩, ⟨areaIndex (2,4,8),true,(34379/200000)⟩, ⟨areaIndex (1,4,8),true,(1524/15625)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 22,[395, 15, 383],⟨areaIndex (2,5,9),true,(356657/1000000)⟩⟩, .regular ⟨.polynomial 25,[6],⟨areaIndex (1,2,5),true,(84413/200000)⟩⟩,
   .regular ⟨.polynomial 26,[9],⟨areaIndex (0,2,5),true,(287199/1000000)⟩⟩, .regular ⟨.polynomial 28,[4],⟨areaIndex (2,4,5),false,(133723/200000)⟩⟩,
   .regular ⟨.polynomial 28,[4],⟨areaIndex (2,3,4),false,(128421/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[379, 392, 23, 417, 429, 412, 411],⟨areaIndex (1,3,8),true,(67097/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[380, 393, 24, 418, 42, 19, 8],⟨areaIndex (1,7,8),true,(97251/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[379, 406, 412, 28, 328, 23, 21],⟨areaIndex (0,7,8),true,(36067/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[380, 407, 413, 29, 6, 340],⟨areaIndex (2,5,7),false,(121471/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[381, 408, 414, 30, 12, 9, 401],⟨areaIndex (4,5,7),true,(159889/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[342, 30, 39, 409, 435, 434, 432],⟨areaIndex (0,1,7),true,(2013/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[343, 31, 40, 410, 16, 9],⟨areaIndex (1,2,7),true,(236547/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(236547/1000000)⟩, ⟨areaIndex (0,1,7),true,(2013/15625)⟩, ⟨areaIndex (4,5,7),true,(159889/1000000)⟩,
   ⟨areaIndex (2,5,7),false,(121471/200000)⟩, ⟨areaIndex (0,7,8),true,(36067/250000)⟩, ⟨areaIndex (1,7,8),true,(97251/500000)⟩,
   ⟨areaIndex (1,3,8),true,(67097/250000)⟩, ⟨areaIndex (2,3,4),false,(128421/200000)⟩, ⟨areaIndex (2,4,5),false,(133723/200000)⟩,
   ⟨areaIndex (0,2,5),true,(287199/1000000)⟩, ⟨areaIndex (1,2,5),true,(84413/200000)⟩, ⟨areaIndex (2,5,9),true,(356657/1000000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,5), 8,0,5, true⟩,[3, 39, 40, 407, 9, 18],⟨areaIndex (0,5,8),true,(12663/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,1,5, true⟩,[4, 40, 41, 408, 11, 15],⟨areaIndex (1,5,8),true,(137047/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,2,4, true⟩,[5, 41, 42, 409, 10, 26],⟨areaIndex (2,4,8),false,(215907/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[6, 42, 43, 410, 41, 35],⟨areaIndex (3,5,8),true,(147007/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[379, 399, 31, 411, 17, 408, 406],⟨areaIndex (3,4,8),true,(72887/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[378, 402, 406, 408, 43, 17, 16],⟨areaIndex (2,5,7),true,(415853/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[379, 403, 407, 409, 40, 28, 33],⟨areaIndex (2,7,8),true,(105009/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[380, 404, 408, 410, 3, 406, 402],⟨areaIndex (5,7,8),true,(12737/125000)⟩⟩,
   .regular ⟨.polynomial 29,[60, 0],⟨areaIndex (2,3,5),true,(357401/500000)⟩⟩, .regular ⟨.polynomial 48,[8, 13, 1],⟨areaIndex (0,5,7),true,(86867/250000)⟩⟩,
   .regular ⟨.polynomial 0,[10, 427, 421],⟨areaIndex (1,2,3),true,(422547/1000000)⟩⟩, .regular ⟨.polynomial 53,[9, 16, 3],⟨areaIndex (1,5,7),true,(86689/200000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(86689/200000)⟩, ⟨areaIndex (1,2,3),true,(422547/1000000)⟩, ⟨areaIndex (0,5,7),true,(86867/250000)⟩,
   ⟨areaIndex (2,3,5),true,(357401/500000)⟩, ⟨areaIndex (5,7,8),true,(12737/125000)⟩, ⟨areaIndex (2,7,8),true,(105009/500000)⟩,
   ⟨areaIndex (2,5,7),true,(415853/1000000)⟩, ⟨areaIndex (3,4,8),true,(72887/500000)⟩, ⟨areaIndex (3,5,8),true,(147007/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(215907/500000)⟩, ⟨areaIndex (1,5,8),true,(137047/1000000)⟩, ⟨areaIndex (0,5,8),true,(12663/125000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 49,[423, 5, 64],⟨areaIndex (2,3,8),true,(204537/500000)⟩⟩, .regular ⟨.polynomial 33,[2, 7, 23, 424, 357],⟨areaIndex (1,2,7),true,(237011/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[432, 425, 431, 5, 398],⟨areaIndex (3,5,7),true,(177003/1000000)⟩⟩, .regular ⟨.polynomial 50,[446, 10, 439, 28, 12],⟨areaIndex (0,3,4),true,(205161/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[25, 8, 6, 423, 19],⟨areaIndex (0,5,8),true,(25347/250000)⟩⟩, .regular ⟨.polynomial 54,[27, 9, 5, 424, 20],⟨areaIndex (1,5,8),true,(6859/50000)⟩⟩,
   .regular ⟨.polynomial 8,[7, 1, 9, 351, 28, 44, 399],⟨areaIndex (0,2,8),true,(197367/1000000)⟩⟩, .regular ⟨.polynomial 56,[426, 35, 414, 8, 30, 25, 400],⟨areaIndex (2,8,9),true,(85529/500000)⟩⟩,
   .regular ⟨.polynomial 35,[4, 427, 15, 29, 444, 11, 28],⟨areaIndex (0,3,8),true,(190577/1000000)⟩⟩, .regular ⟨.polynomial 38,[440, 15, 424, 31, 438, 33, 365],⟨areaIndex (1,4,7),true,(59651/250000)⟩⟩,
   .regular ⟨.polynomial 11,[13, 419, 33, 425, 432, 24, 369],⟨areaIndex (2,4,7),true,(145483/1000000)⟩⟩, .regular ⟨.polynomial 41,[459, 422, 441, 447, 457, 18, 411],⟨areaIndex (1,4,8),true,(48769/500000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(48769/500000)⟩, ⟨areaIndex (2,4,7),true,(145483/1000000)⟩, ⟨areaIndex (1,4,7),true,(59651/250000)⟩,
   ⟨areaIndex (0,3,8),true,(190577/1000000)⟩, ⟨areaIndex (2,8,9),true,(85529/500000)⟩, ⟨areaIndex (0,2,8),true,(197367/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(6859/50000)⟩, ⟨areaIndex (0,5,8),true,(25347/250000)⟩, ⟨areaIndex (0,3,4),true,(205161/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(177003/1000000)⟩, ⟨areaIndex (1,2,7),true,(237011/1000000)⟩, ⟨areaIndex (2,3,8),true,(204537/500000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 55,[13, 423, 15, 0, 34, 19, 405],⟨areaIndex (2,4,8),true,(43059/250000)⟩⟩, .regular ⟨.polynomial 43,[14, 45, 443, 430, 35, 426, 369],⟨areaIndex (1,7,9),true,(183973/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[430, 431, 38, 427, 17, 423, 33],⟨areaIndex (5,7,9),true,(33767/200000)⟩⟩, .regular ⟨.polynomial 52,[451, 10, 426],⟨areaIndex (0,4,5),true,(71847/250000)⟩⟩,
   .regular ⟨.polynomial 45,[11, 32, 20],⟨areaIndex (0,5,7),true,(10861/31250)⟩⟩, .regular ⟨.polynomial 17,[15, 446, 440],⟨areaIndex (1,2,3),true,(423011/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[447, 4, 431],⟨areaIndex (1,3,9),true,(369973/1000000)⟩⟩, .regular ⟨.polynomial 46,[7, 13, 430],⟨areaIndex (1,4,5),true,(163859/500000)⟩⟩,
   .regular ⟨.polynomial 47,[14, 37, 24],⟨areaIndex (1,5,7),true,(216789/500000)⟩⟩, .regular ⟨.polynomial 19,[444, 10, 436],⟨areaIndex (2,3,4),true,(331483/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[378, 28, 19],⟨areaIndex (2,3,7),false,(9817/31250)⟩⟩, .regular ⟨.polynomial 20,[10, 442, 434],⟨areaIndex (2,4,5),true,(89559/250000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(89559/250000)⟩, ⟨areaIndex (2,3,7),false,(9817/31250)⟩, ⟨areaIndex (2,3,4),true,(331483/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(216789/500000)⟩, ⟨areaIndex (1,4,5),true,(163859/500000)⟩, ⟨areaIndex (1,3,9),true,(369973/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(423011/1000000)⟩, ⟨areaIndex (0,5,7),true,(10861/31250)⟩, ⟨areaIndex (0,4,5),true,(71847/250000)⟩,
   ⟨areaIndex (5,7,9),true,(33767/200000)⟩, ⟨areaIndex (1,7,9),true,(183973/1000000)⟩, ⟨areaIndex (2,4,8),true,(43059/250000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 22,[443, 16, 431],⟨areaIndex (2,5,9),true,(178529/500000)⟩⟩, .regular ⟨.polynomial 23,[22, 438, 10],⟨areaIndex (3,5,9),true,(219419/500000)⟩⟩,
   .regular ⟨.polynomial 25,[8],⟨areaIndex (1,2,5),true,(423011/1000000)⟩⟩, .regular ⟨.polynomial 26,[11],⟨areaIndex (0,2,5),true,(71847/250000)⟩⟩,
   .regular ⟨.polynomial 28,[6],⟨areaIndex (2,4,5),false,(668517/1000000)⟩⟩, .regular ⟨.polynomial 28,[5],⟨areaIndex (2,3,4),false,(160441/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[428, 441, 25, 466, 478, 461, 460],⟨areaIndex (1,3,8),true,(268443/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[429, 442, 26, 467, 44, 21, 10],⟨areaIndex (1,7,8),true,(487/2500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[428, 455, 461, 30, 377, 25, 23],⟨areaIndex (0,7,8),true,(144517/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[429, 456, 462, 31, 6, 389],⟨areaIndex (2,5,7),false,(151807/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[430, 457, 463, 32, 14, 10, 450],⟨areaIndex (4,5,7),true,(39999/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,7,9, true⟩,[426, 446, 29, 23, 21, 444, 20],⟨areaIndex (7,8,9),true,(4653/40000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(4653/40000)⟩, ⟨areaIndex (4,5,7),true,(39999/250000)⟩, ⟨areaIndex (2,5,7),false,(151807/250000)⟩,
   ⟨areaIndex (0,7,8),true,(144517/1000000)⟩, ⟨areaIndex (1,7,8),true,(487/2500)⟩, ⟨areaIndex (1,3,8),true,(268443/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(160441/250000)⟩, ⟨areaIndex (2,4,5),false,(668517/1000000)⟩, ⟨areaIndex (0,2,5),true,(71847/250000)⟩,
   ⟨areaIndex (1,2,5),true,(423011/1000000)⟩, ⟨areaIndex (3,5,9),true,(219419/500000)⟩, ⟨areaIndex (2,5,9),true,(178529/500000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[392, 33, 42, 459, 485, 484, 482],⟨areaIndex (0,1,7),true,(128877/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[393, 34, 43, 460, 19, 10],⟨areaIndex (1,2,7),true,(237321/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,0,5, true⟩,[4, 42, 43, 457, 10, 21],⟨areaIndex (0,5,8),true,(50727/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,1,2, true⟩,[5, 43, 44, 458, 434, 422],⟨areaIndex (1,2,8),false,(302329/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,1,3, true⟩,[6, 44, 45, 459, 22, 433, 469],⟨areaIndex (1,3,8),false,(587139/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,1,5, true⟩,[7, 45, 46, 460, 14, 20],⟨areaIndex (1,5,8),true,(34347/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,2,3, true⟩,[8, 46, 47, 461, 398, 19],⟨areaIndex (2,3,8),false,(332001/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,2,4, true⟩,[9, 47, 48, 462, 14, 32],⟨areaIndex (2,4,8),false,(431669/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[10, 48, 49, 463, 47, 41],⟨areaIndex (3,5,8),true,(9191/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[432, 452, 37, 464, 23, 461, 459],⟨areaIndex (3,4,8),true,(72893/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[431, 455, 459, 461, 49, 22, 21],⟨areaIndex (2,5,7),true,(20809/50000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[432, 456, 460, 462, 46, 34, 39],⟨areaIndex (2,7,8),true,(105229/500000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(105229/500000)⟩, ⟨areaIndex (2,5,7),true,(20809/50000)⟩, ⟨areaIndex (3,4,8),true,(72893/500000)⟩,
   ⟨areaIndex (3,5,8),true,(9191/62500)⟩, ⟨areaIndex (2,4,8),false,(431669/1000000)⟩, ⟨areaIndex (2,3,8),false,(332001/500000)⟩,
   ⟨areaIndex (1,5,8),true,(34347/250000)⟩, ⟨areaIndex (1,3,8),false,(587139/1000000)⟩, ⟨areaIndex (1,2,8),false,(302329/500000)⟩,
   ⟨areaIndex (0,5,8),true,(50727/500000)⟩, ⟨areaIndex (1,2,7),true,(237321/1000000)⟩, ⟨areaIndex (0,1,7),true,(128877/1000000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[433, 457, 461, 463, 3, 459, 455],⟨areaIndex (5,7,8),true,(6369/62500)⟩⟩, .regular ⟨.polynomial 29,[113, 0],⟨areaIndex (2,3,5),true,(71481/100000)⟩⟩,
   .regular ⟨.polynomial 48,[11, 17, 1],⟨areaIndex (0,5,7),true,(2783/8000)⟩⟩, .regular ⟨.polynomial 0,[13, 480, 474],⟨areaIndex (1,2,3),true,(423321/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[10, 20, 3],⟨areaIndex (1,5,7),true,(108523/250000)⟩⟩, .regular ⟨.polynomial 58,[409, 476, 6],⟨areaIndex (3,5,7),false,(19891/50000)⟩⟩,
   .regular ⟨.polynomial 49,[477, 6, 118],⟨areaIndex (2,3,8),true,(204757/500000)⟩⟩, .regular ⟨.polynomial 59,[119, 468, 19],⟨areaIndex (3,8,9),true,(315381/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[4, 32, 29, 34, 412],⟨areaIndex (1,2,4),true,(80449/250000)⟩⟩, .regular ⟨.polynomial 33,[5, 10, 30, 480, 413],⟨areaIndex (1,2,7),true,(14851/62500)⟩⟩,
   .regular ⟨.polynomial 3,[488, 481, 487, 8, 454],⟨areaIndex (3,5,7),true,(44251/250000)⟩⟩, .regular ⟨.polynomial 50,[502, 13, 495, 37, 15],⟨areaIndex (0,3,4),true,(102631/500000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(102631/500000)⟩, ⟨areaIndex (3,5,7),true,(44251/250000)⟩, ⟨areaIndex (1,2,7),true,(14851/62500)⟩,
   ⟨areaIndex (1,2,4),true,(80449/250000)⟩, ⟨areaIndex (3,8,9),true,(315381/1000000)⟩, ⟨areaIndex (2,3,8),true,(204757/500000)⟩,
   ⟨areaIndex (3,5,7),false,(19891/50000)⟩, ⟨areaIndex (1,5,7),true,(108523/250000)⟩, ⟨areaIndex (1,2,3),true,(423321/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(2783/8000)⟩, ⟨areaIndex (2,3,5),true,(71481/100000)⟩, ⟨areaIndex (5,7,8),true,(6369/62500)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 51,[32, 11, 9, 479, 26],⟨areaIndex (0,5,8),true,(101507/1000000)⟩⟩, .regular ⟨.polynomial 54,[34, 12, 8, 480, 27],⟨areaIndex (1,5,8),true,(2148/15625)⟩⟩,
   .regular ⟨.polynomial 61,[38, 36, 37, 478, 418],⟨areaIndex (4,5,9),true,(104969/500000)⟩⟩, .regular ⟨.polynomial 62,[13, 14, 482, 4, 29],⟨areaIndex (3,5,8),true,(147067/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[483, 45, 471, 12, 39, 33, 457],⟨areaIndex (2,8,9),true,(171309/1000000)⟩⟩, .regular ⟨.polynomial 35,[5, 484, 19, 37, 501, 15, 36],⟨areaIndex (0,3,8),true,(95333/500000)⟩⟩,
   .regular ⟨.polynomial 38,[497, 19, 481, 39, 495, 42, 422],⟨areaIndex (1,4,7),true,(238861/1000000)⟩⟩, .regular ⟨.polynomial 40,[36, 42, 11, 40, 48, 486, 423],⟨areaIndex (1,8,9),true,(145351/500000)⟩⟩,
   .regular ⟨.polynomial 11,[18, 477, 43, 483, 490, 33, 427],⟨areaIndex (2,4,7),true,(18193/125000)⟩⟩, .regular ⟨.polynomial 41,[517, 480, 499, 505, 515, 23, 469],⟨areaIndex (1,4,8),true,(97539/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[18, 481, 20, 0, 43, 24, 463],⟨areaIndex (2,4,8),true,(86227/500000)⟩⟩, .regular ⟨.polynomial 43,[19, 56, 501, 488, 44, 484, 427],⟨areaIndex (1,7,9),true,(46079/250000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(46079/250000)⟩, ⟨areaIndex (2,4,8),true,(86227/500000)⟩, ⟨areaIndex (1,4,8),true,(97539/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(18193/125000)⟩, ⟨areaIndex (1,8,9),true,(145351/500000)⟩, ⟨areaIndex (1,4,7),true,(238861/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(95333/500000)⟩, ⟨areaIndex (2,8,9),true,(171309/1000000)⟩, ⟨areaIndex (3,5,8),true,(147067/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(104969/500000)⟩, ⟨areaIndex (1,5,8),true,(2148/15625)⟩, ⟨areaIndex (0,5,8),true,(101507/1000000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 15,[488, 489, 48, 485, 22, 481, 42],⟨areaIndex (5,7,9),true,(6759/40000)⟩⟩, .regular ⟨.polynomial 63,[7, 12, 9],⟨areaIndex (0,3,5),true,(10981/25000)⟩⟩,
   .regular ⟨.polynomial 52,[510, 13, 485],⟨areaIndex (0,4,5),true,(287507/1000000)⟩⟩, .regular ⟨.polynomial 45,[14, 42, 26],⟨areaIndex (0,5,7),true,(43491/125000)⟩⟩,
   .regular ⟨.polynomial 17,[18, 505, 499],⟨areaIndex (1,2,3),true,(6619/15625)⟩⟩, .regular ⟨.polynomial 18,[506, 5, 490],⟨areaIndex (1,3,9),true,(92579/250000)⟩⟩,
   .regular ⟨.polynomial 46,[8, 16, 489],⟨areaIndex (1,4,5),true,(328011/1000000)⟩⟩, .regular ⟨.polynomial 47,[17, 47, 30],⟨areaIndex (1,5,7),true,(6784/15625)⟩⟩,
   .regular ⟨.polynomial 64,[18, 12, 487],⟨areaIndex (1,5,9),true,(260587/500000)⟩⟩, .regular ⟨.polynomial 19,[504, 12, 496],⟨areaIndex (2,3,4),true,(41443/125000)⟩⟩,
   .regular ⟨.polynomial 20,[11, 501, 493],⟨areaIndex (2,4,5),true,(179227/500000)⟩⟩, .regular ⟨.polynomial 22,[502, 18, 490],⟨areaIndex (2,5,9),true,(357309/1000000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(357309/1000000)⟩, ⟨areaIndex (2,4,5),true,(179227/500000)⟩, ⟨areaIndex (2,3,4),true,(41443/125000)⟩,
   ⟨areaIndex (1,5,9),true,(260587/500000)⟩, ⟨areaIndex (1,5,7),true,(6784/15625)⟩, ⟨areaIndex (1,4,5),true,(328011/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(92579/250000)⟩, ⟨areaIndex (1,2,3),true,(6619/15625)⟩, ⟨areaIndex (0,5,7),true,(43491/125000)⟩,
   ⟨areaIndex (0,4,5),true,(287507/1000000)⟩, ⟨areaIndex (0,3,5),true,(10981/25000)⟩, ⟨areaIndex (5,7,9),true,(6759/40000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 23,[25, 497, 11],⟨areaIndex (3,5,9),true,(438979/1000000)⟩⟩, .regular ⟨.polynomial 25,[8],⟨areaIndex (1,2,5),true,(6619/15625)⟩⟩,
   .regular ⟨.polynomial 26,[11],⟨areaIndex (0,2,5),true,(287507/1000000)⟩⟩, .regular ⟨.polynomial 27,[37],⟨areaIndex (3,4,5),false,(28519/100000)⟩⟩,
   .regular ⟨.polynomial 28,[6],⟨areaIndex (2,4,5),false,(83557/125000)⟩⟩, .regular ⟨.polynomial 28,[6],⟨areaIndex (2,3,4),false,(320773/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[488, 501, 29, 526, 538, 521, 520],⟨areaIndex (1,3,8),true,(134239/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[489, 502, 30, 527, 54, 24, 11],⟨areaIndex (1,7,8),true,(194989/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[488, 515, 521, 34, 539, 535, 32],⟨areaIndex (0,4,7),true,(191991/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[489, 516, 522, 35, 7, 449],⟨areaIndex (2,5,7),false,(607147/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[490, 517, 523, 36, 15, 11, 510],⟨areaIndex (4,5,7),true,(32013/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,5,9, true⟩,[491, 518, 524, 37, 14, 11, 454],⟨areaIndex (5,7,9),false,(229227/500000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (5,7,9),false,(229227/500000)⟩, ⟨areaIndex (4,5,7),true,(32013/200000)⟩, ⟨areaIndex (2,5,7),false,(607147/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(191991/1000000)⟩, ⟨areaIndex (1,7,8),true,(194989/1000000)⟩, ⟨areaIndex (1,3,8),true,(134239/500000)⟩,
   ⟨areaIndex (2,3,4),false,(320773/500000)⟩, ⟨areaIndex (2,4,5),false,(83557/125000)⟩, ⟨areaIndex (3,4,5),false,(28519/100000)⟩,
   ⟨areaIndex (0,2,5),true,(287507/1000000)⟩, ⟨areaIndex (1,2,5),true,(6619/15625)⟩, ⟨areaIndex (3,5,9),true,(438979/1000000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 8,7,9, true⟩,[487, 507, 34, 26, 24, 505, 23],⟨areaIndex (7,8,9),true,(116393/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,4, false⟩,[453, 38, 50, 520, 500, 498, 22],⟨areaIndex (0,4,7),false,(679717/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[454, 39, 51, 521, 21, 12],⟨areaIndex (1,2,7),true,(237813/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,4,5, true⟩,[455, 40, 52, 522, 10, 11],⟨areaIndex (4,5,7),false,(424053/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, true⟩,[456, 36, 519, 45, 10, 12],⟨areaIndex (3,4,8),false,(414869/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,5,7, false⟩,[457, 37, 520, 46, 7, 42],⟨areaIndex (5,7,8),false,(50523/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,8, false⟩,[59, 166, 54, 525, 62, 61],⟨areaIndex (1,7,8),false,(514417/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,0,5, true⟩,[9, 54, 55, 522, 16, 27],⟨areaIndex (0,5,8),true,(101549/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,1,3, true⟩,[10, 55, 56, 523, 27, 497, 533],⟨areaIndex (1,3,8),false,(117393/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,1,4, true⟩,[11, 56, 57, 524, 48, 496, 38],⟨areaIndex (1,4,8),false,(185493/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,2,7, true⟩,[12, 57, 58, 525, 12],⟨areaIndex (2,7,8),false,(412243/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[13, 58, 59, 526, 57, 48],⟨areaIndex (3,5,8),true,(73543/500000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(73543/500000)⟩, ⟨areaIndex (2,7,8),false,(412243/1000000)⟩, ⟨areaIndex (1,4,8),false,(185493/500000)⟩,
   ⟨areaIndex (1,3,8),false,(117393/200000)⟩, ⟨areaIndex (0,5,8),true,(101549/1000000)⟩, ⟨areaIndex (1,7,8),false,(514417/1000000)⟩,
   ⟨areaIndex (5,7,8),false,(50523/200000)⟩, ⟨areaIndex (3,4,8),false,(414869/1000000)⟩, ⟨areaIndex (4,5,7),false,(424053/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(237813/1000000)⟩, ⟨areaIndex (0,4,7),false,(679717/1000000)⟩, ⟨areaIndex (7,8,9),true,(116393/1000000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,5), 8,3,7, false⟩,[14, 59, 60, 527, 531, 54],⟨areaIndex (3,7,8),false,(50901/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,7,9, false⟩,[15, 60, 61, 528, 495, 13],⟨areaIndex (7,8,9),false,(73271/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[497, 517, 45, 529, 28, 526, 524],⟨areaIndex (3,4,8),true,(72897/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[496, 520, 524, 526, 61, 28, 27],⟨areaIndex (2,5,7),true,(83277/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[497, 521, 525, 527, 57, 41, 47],⟨areaIndex (2,7,8),true,(42147/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[498, 522, 526, 528, 5, 524, 520],⟨areaIndex (5,7,8),true,(101909/1000000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(101909/1000000)⟩, ⟨areaIndex (2,7,8),true,(42147/200000)⟩, ⟨areaIndex (2,5,7),true,(83277/200000)⟩,
   ⟨areaIndex (3,4,8),true,(72897/500000)⟩, ⟨areaIndex (7,8,9),false,(73271/200000)⟩, ⟨areaIndex (3,7,8),false,(50901/200000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(131022171763/1000000000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,8),true,(101023/1000000)⟩,
   ⟨areaIndex (0,1,8),false,(95160512397/250000000000)⟩, ⟨areaIndex (0,2,4),true,(79263241113/200000000000)⟩, ⟨areaIndex (0,2,5),true,(287507/1000000)⟩,
   ⟨areaIndex (0,2,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,3,4),true,(102631/500000)⟩, ⟨areaIndex (0,3,5),true,(10981/25000)⟩,
   ⟨areaIndex (0,3,8),true,(95333/500000)⟩, ⟨areaIndex (0,4,5),true,(287507/1000000)⟩, ⟨areaIndex (0,4,5),false,(119666066931/200000000000)⟩,
   ⟨areaIndex (0,4,7),true,(191991/1000000)⟩, ⟨areaIndex (0,4,7),false,(679717/1000000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,9),true,(3179280401/10000000000)⟩, ⟨areaIndex (0,5,8),true,(101549/1000000)⟩, ⟨areaIndex (0,5,9),false,(880137/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(6619/15625)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (1,2,5),true,(6619/15625)⟩,
   ⟨areaIndex (1,2,5),false,(387941/500000)⟩, ⟨areaIndex (1,2,7),true,(237813/1000000)⟩, ⟨areaIndex (1,3,4),true,(345982549/1000000000)⟩,
   ⟨areaIndex (1,3,4),false,(766243704639/1000000000000)⟩, ⟨areaIndex (1,3,5),true,(606061/1000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,8),true,(134239/500000)⟩, ⟨areaIndex (1,3,8),false,(117393/200000)⟩,
   ⟨areaIndex (1,3,9),true,(92579/250000)⟩, ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩, ⟨areaIndex (1,4,8),true,(97539/1000000)⟩,
   ⟨areaIndex (1,4,8),false,(185493/500000)⟩, ⟨areaIndex (1,5,9),true,(260587/500000)⟩, ⟨areaIndex (1,7,8),true,(194989/1000000)⟩,
   ⟨areaIndex (1,7,8),false,(514417/1000000)⟩, ⟨areaIndex (2,3,4),false,(320773/500000)⟩, ⟨areaIndex (2,3,5),true,(71481/100000)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,9),false,(385485390147/1000000000000)⟩, ⟨areaIndex (2,4,5),true,(179227/500000)⟩, ⟨areaIndex (2,4,5),false,(83557/125000)⟩,
   ⟨areaIndex (2,4,7),true,(18193/125000)⟩, ⟨areaIndex (2,5,7),true,(83277/200000)⟩, ⟨areaIndex (2,5,7),false,(607147/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(357309/1000000)⟩, ⟨areaIndex (2,5,9),false,(74786077903/100000000000)⟩,
   ⟨areaIndex (2,7,8),true,(42147/200000)⟩, ⟨areaIndex (2,7,8),false,(412243/1000000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,9),false,(41015024057/125000000000)⟩, ⟨areaIndex (2,8,9),true,(171309/1000000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(72897/500000)⟩, ⟨areaIndex (3,4,8),false,(414869/1000000)⟩,
   ⟨areaIndex (3,4,9),true,(279/1000)⟩, ⟨areaIndex (3,5,7),true,(44251/250000)⟩, ⟨areaIndex (3,5,8),true,(73543/500000)⟩,
   ⟨areaIndex (3,5,9),true,(438979/1000000)⟩, ⟨areaIndex (3,5,9),false,(787137/1000000)⟩, ⟨areaIndex (3,7,8),true,(13257/125000)⟩,
   ⟨areaIndex (3,7,8),false,(50901/200000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(32013/200000)⟩,
   ⟨areaIndex (4,5,7),false,(424053/1000000)⟩, ⟨areaIndex (4,5,9),true,(104969/500000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(101909/1000000)⟩, ⟨areaIndex (5,7,8),false,(50523/200000)⟩, ⟨areaIndex (5,7,9),true,(6759/40000)⟩,
   ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (7,8,9),true,(116393/1000000)⟩, ⟨areaIndex (7,8,9),false,(73271/200000)⟩]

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
  have hsub : exported.all (state41.contains) = true := by decide +kernel
  intro e he
  exact hb42 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmppmmmpStage0
