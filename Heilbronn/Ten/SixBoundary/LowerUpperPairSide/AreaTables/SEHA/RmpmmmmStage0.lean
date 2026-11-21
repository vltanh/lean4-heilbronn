module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage SE_HA/rmpmmmm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmmmmStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(169177/250000)), ((21139/200000),(201211/500000)), ((45589/100000),(881577/1000000)), ((606061/1000000),(907/1000)), ((21139/200000),(881577/1000000)), ((606061/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((23469/62500),(881851/1000000)), ((10603/62500),(683183/1000000)), ((21133/200000),(645551/1000000)), ((264237/1000000),(856579/1000000)), ((71/100),(1)), ((119863/1000000),(297513/500000))]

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
   Bracket.fact (2,4,8) false, Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false,
   Bracket.fact (1,3,8) true, Bracket.fact (1,4,8) false, Bracket.fact (4,8,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (3,4,9),false,(347/500)⟩, ⟨areaIndex (2,5,7),false,(73741729787/100000000000)⟩, ⟨areaIndex (2,4,7),false,(133041654137/200000000000)⟩,
   ⟨areaIndex (2,3,9),false,(42828911307/100000000000)⟩, ⟨areaIndex (2,3,5),false,(95760223/100000000)⟩, ⟨areaIndex (2,3,4),false,(172347373/200000000)⟩,
   ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,3,4),false,(178861/200000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩,
   ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,3,4),false,(82874830239/100000000000)⟩, ⟨areaIndex (0,2,5),false,(775908536049/1000000000000)⟩,
   ⟨areaIndex (0,1,3),false,(96172820903/125000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,7),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(279/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(279/1000)⟩,
   ⟨areaIndex (2,4,5),true,(21139/200000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(279/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(347/500)⟩,
   ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(279/1000)⟩, ⟨areaIndex (1,4,5),true,(21139/200000)⟩,
   ⟨areaIndex (1,3,9),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(606061/1000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(279/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩,
   ⟨areaIndex (0,2,3),true,(17075790311/50000000000)⟩, ⟨areaIndex (0,1,9),true,(93/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(21139/200000)⟩, ⟨areaIndex (0,1,3),true,(17125169761/100000000000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.cap_seed hs (3,4,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.2
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (2,5,7) false false
      [((1),[2, 9]), ((1),[5, 8]), ((-1),[2, 5])] (73741729787/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,7) false false
      [((-1),[4, 9]), ((1),[2, 9]), ((1),[8]), ((-1),[2])] (133041654137/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,9) false false
      [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3])] (42828911307/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (95760223/100000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (172347373/200000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (82874830239/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (96172820903/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (21139/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (21139/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (17075790311/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (21139/200000) (by decide) (by decide +kernel) (by decide +kernel)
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

def relation0 : Relation := .fan (2,3,4) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (2,3,4) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨2,3,4,5,8⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨3,0,1,8,9⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨3,1,2,4,5⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨3,1,2,4,7⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨4,2,3,7,8⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨7,1,2,3,4⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨8,2,3,4,9⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 1 5 2 3 4 8

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 2 4 3 5 7 8

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 3 4 2 5 7 8

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 4 8 1 2 3 5

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 5 7 2 3 4 8

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (1,2,3,7)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (1,5,7,8)

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .affine (2,4,8,9)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (2,5,7,8)

def clause20 : Clause := [(relation20.index facts false).getD []]

def terms21 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause21 : Clause := [(terms21.index facts).getD []]

theorem clause21_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause21).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms21 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms21,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms22 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms23 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation24 : Relation := .fan (0,3,5) 8

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .fan (1,2,3) 7

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .fan (1,5,7) 8

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .fan (2,4,9) 8

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .plucker ⟨2,1,3,4,5⟩

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .plucker ⟨2,1,3,5,7⟩

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .plucker ⟨4,1,2,3,5⟩

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .six 2 4 1 3 8 9

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .six 4 8 0 2 3 5

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .affine (0,3,5,8)

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .affine (1,4,8,9)

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .plucker ⟨3,0,1,4,8⟩

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .six 2 3 1 7 8 9

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .six 2 8 1 3 4 5

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .six 5 7 0 1 3 8

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .affine (1,3,7,9)

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .six 3 8 0 1 4 9

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .six 0 8 1 2 3 4

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .fan (0,5,7) 8

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .affine (0,3,4,8)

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

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   clause21_holds S hs,
   clause22_holds S hs,
   clause23_holds S hs,
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   clause44_holds S hbox hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[5, 33, 29],⟨areaIndex (3,4,7),false,(489737/1000000)⟩⟩, .regular ⟨.polynomial 1,[6, 33, 29],⟨areaIndex (3,4,8),false,(489737/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[59, 43, 56, 45, 17],⟨areaIndex (1,2,5),true,(53491/500000)⟩⟩, .regular ⟨.polynomial 3,[37, 31, 35, 33, 8],⟨areaIndex (2,5,8),true,(109117/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[60, 26, 52, 43, 15],⟨areaIndex (1,3,8),true,(93663/1000000)⟩⟩, .regular ⟨.polynomial 5,[48, 30, 46, 40, 9],⟨areaIndex (1,3,4),true,(116581/250000)⟩⟩,
   .regular ⟨.polynomial 6,[0, 39, 46, 41, 15],⟨areaIndex (3,4,7),true,(15549/100000)⟩⟩, .regular ⟨.polynomial 7,[48, 40, 47, 41, 16],⟨areaIndex (3,5,7),true,(34843/200000)⟩⟩,
   .regular ⟨.polynomial 8,[43, 27, 36, 1, 10],⟨areaIndex (3,4,8),true,(118763/1000000)⟩⟩, .regular ⟨.polynomial 9,[63, 43, 59, 6, 15],⟨areaIndex (0,2,5),true,(95327/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[50, 39, 47, 43, 9],⟨areaIndex (1,2,7),true,(52981/500000)⟩⟩, .regular ⟨.polynomial 11,[43, 29, 39, 33, 9],⟨areaIndex (2,8,9),true,(52981/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(52981/500000)⟩, ⟨areaIndex (1,2,7),true,(52981/500000)⟩, ⟨areaIndex (0,2,5),true,(95327/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(118763/1000000)⟩, ⟨areaIndex (3,5,7),true,(34843/200000)⟩, ⟨areaIndex (3,4,7),true,(15549/100000)⟩,
   ⟨areaIndex (1,3,4),true,(116581/250000)⟩, ⟨areaIndex (1,3,8),true,(93663/1000000)⟩, ⟨areaIndex (2,5,8),true,(109117/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(53491/500000)⟩, ⟨areaIndex (3,4,8),false,(489737/1000000)⟩, ⟨areaIndex (3,4,7),false,(489737/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[3, 9, 40, 53, 44, 50, 17],⟨areaIndex (1,5,8),true,(114371/1000000)⟩⟩, .regular ⟨.polynomial 13,[5, 41, 30, 48, 37, 43, 15],⟨areaIndex (3,5,8),true,(68079/500000)⟩⟩,
   .regular ⟨.polynomial 14,[31, 49, 41, 39, 10, 7, 15],⟨areaIndex (3,4,8),true,(122261/1000000)⟩⟩, .regular ⟨.polynomial 15,[58, 35, 56, 43, 12, 0, 19],⟨areaIndex (1,4,8),true,(99613/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[51, 33, 44, 8, 48, 37, 17],⟨areaIndex (3,4,8),true,(144681/1000000)⟩⟩, .regular ⟨.polynomial 17,[6, 57, 50],⟨areaIndex (1,2,3),true,(145981/500000)⟩⟩,
   .regular ⟨.polynomial 18,[5, 54, 35],⟨areaIndex (1,5,7),true,(300371/1000000)⟩⟩, .regular ⟨.polynomial 19,[47, 7, 37],⟨areaIndex (2,4,9),true,(145981/500000)⟩⟩,
   .regular ⟨.polynomial 20,[16, 47, 37],⟨areaIndex (2,5,7),true,(295117/1000000)⟩⟩, .regular ⟨.polynomial 21,[3],⟨areaIndex (1,2,5),true,(145981/500000)⟩⟩,
   .regular ⟨.polynomial 22,[47],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 22,[57],⟨areaIndex (3,4,5),false,(153/500)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(145981/500000)⟩,
   ⟨areaIndex (2,5,7),true,(295117/1000000)⟩, ⟨areaIndex (2,4,9),true,(145981/500000)⟩, ⟨areaIndex (1,5,7),true,(300371/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(145981/500000)⟩, ⟨areaIndex (3,4,8),true,(144681/1000000)⟩, ⟨areaIndex (1,4,8),true,(99613/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(122261/1000000)⟩, ⟨areaIndex (3,5,8),true,(68079/500000)⟩, ⟨areaIndex (1,5,8),true,(114371/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[59],⟨areaIndex (2,4,5),false,(153/500)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,2, false⟩,[37, 11, 70, 73, 82, 7, 3],⟨areaIndex (1,2,8),true,(67523/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[38, 12, 71, 74, 79, 66, 7],⟨areaIndex (1,7,8),true,(114911/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[38, 50, 71, 76, 84, 9, 69],⟨areaIndex (1,2,7),true,(116507/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,1,4, false⟩,[37, 61, 68, 0, 36, 35],⟨areaIndex (1,4,7),false,(379297/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[38, 62, 69, 1, 7, 6],⟨areaIndex (2,5,7),false,(624789/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,2,9, false⟩,[1, 49, 3, 14, 72, 10, 56],⟨areaIndex (2,8,9),true,(61569/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[36, 24, 60, 64, 88, 87, 86],⟨areaIndex (0,1,7),true,(23941/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[37, 15, 60, 64, 89, 88, 87],⟨areaIndex (0,1,8),true,(21111/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[38, 16, 61, 65, 11, 74, 71],⟨areaIndex (1,5,8),true,(23871/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,3,9, false⟩,[39, 17, 62, 66, 37, 34],⟨areaIndex (3,8,9),false,(574491/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,5, false⟩,[12, 27, 14, 68, 49, 47],⟨areaIndex (0,5,7),false,(48117/62500)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,5,7),false,(48117/62500)⟩, ⟨areaIndex (3,8,9),false,(574491/1000000)⟩, ⟨areaIndex (1,5,8),true,(23871/125000)⟩,
   ⟨areaIndex (0,1,8),true,(21111/200000)⟩, ⟨areaIndex (0,1,7),true,(23941/200000)⟩, ⟨areaIndex (2,8,9),true,(61569/500000)⟩,
   ⟨areaIndex (2,5,7),false,(624789/1000000)⟩, ⟨areaIndex (1,4,7),false,(379297/500000)⟩, ⟨areaIndex (1,2,7),true,(116507/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(114911/1000000)⟩, ⟨areaIndex (1,2,8),true,(67523/500000)⟩, ⟨areaIndex (2,4,5),false,(153/500)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,2,4, false⟩,[13, 28, 15, 69, 41, 66],⟨areaIndex (2,4,7),false,(29851/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,4), 8,0,5, true⟩,[0, 56, 64, 65, 27, 84, 83],⟨areaIndex (0,5,8),true,(3823/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[8, 55, 65, 34, 73, 63, 31],⟨areaIndex (3,4,8),true,(48343/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,1,2, false⟩,[4, 55, 62, 63, 21, 13, 81],⟨areaIndex (1,2,7),true,(66007/500000)⟩⟩,
   .regular ⟨.polynomial 24,[88, 2, 26],⟨areaIndex (0,3,5),true,(175747/500000)⟩⟩, .regular ⟨.polynomial 25,[1, 81, 74],⟨areaIndex (1,2,3),true,(159007/500000)⟩⟩,
   .regular ⟨.polynomial 26,[8, 15, 59],⟨areaIndex (1,5,7),true,(398879/1000000)⟩⟩, .regular ⟨.polynomial 27,[71, 12, 61],⟨areaIndex (2,4,9),true,(154569/500000)⟩⟩,
   .regular ⟨.polynomial 28,[2, 74, 22, 79, 21],⟨areaIndex (1,2,4),true,(32557/125000)⟩⟩, .regular ⟨.polynomial 29,[3, 24, 23, 78, 22],⟨areaIndex (1,2,7),true,(133411/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[4, 71, 87, 81, 23],⟨areaIndex (1,3,4),true,(496341/1000000)⟩⟩, .regular ⟨.polynomial 6,[0, 80, 87, 82, 56],⟨areaIndex (3,4,7),true,(19939/125000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(19939/125000)⟩, ⟨areaIndex (1,3,4),true,(496341/1000000)⟩, ⟨areaIndex (1,2,7),true,(133411/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(32557/125000)⟩, ⟨areaIndex (2,4,9),true,(154569/500000)⟩, ⟨areaIndex (1,5,7),true,(398879/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(159007/500000)⟩, ⟨areaIndex (0,3,5),true,(175747/500000)⟩, ⟨areaIndex (1,2,7),true,(66007/500000)⟩,
   ⟨areaIndex (3,4,8),true,(48343/250000)⟩, ⟨areaIndex (0,5,8),true,(3823/31250)⟩, ⟨areaIndex (2,4,7),false,(29851/50000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 30,[3, 73, 86, 83, 55],⟨areaIndex (2,4,5),true,(54553/500000)⟩⟩, .regular ⟨.polynomial 9,[103, 83, 8, 27, 55],⟨areaIndex (0,2,5),true,(21103/125000)⟩⟩,
   .regular ⟨.polynomial 31,[45, 6, 72, 5, 89, 78, 55],⟨areaIndex (1,8,9),true,(148037/1000000)⟩⟩, .regular ⟨.polynomial 13,[43, 79, 68, 86, 75, 2, 14],⟨areaIndex (3,5,8),true,(1903/12500)⟩⟩,
   .regular ⟨.polynomial 32,[103, 72, 11, 80, 2, 13, 29],⟨areaIndex (0,4,8),true,(107051/1000000)⟩⟩, .regular ⟨.polynomial 15,[11, 73, 94, 81, 31, 14, 30],⟨areaIndex (1,4,8),true,(39249/250000)⟩⟩,
   .regular ⟨.polynomial 33,[102, 16, 2],⟨areaIndex (0,3,5),true,(45947/125000)⟩⟩, .regular ⟨.polynomial 17,[9, 95, 88],⟨areaIndex (1,2,3),true,(319411/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[2, 5, 74],⟨areaIndex (1,4,9),true,(398033/1000000)⟩⟩, .regular ⟨.polynomial 21,[1],⟨areaIndex (1,2,5),true,(319411/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,3, false⟩,[71, 19, 5, 106, 114, 11],⟨areaIndex (1,3,8),true,(11957/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[72, 20, 6, 107, 111, 98, 2],⟨areaIndex (1,8,9),true,(30251/200000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(30251/200000)⟩, ⟨areaIndex (1,3,8),true,(11957/125000)⟩, ⟨areaIndex (1,2,5),true,(319411/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(398033/1000000)⟩, ⟨areaIndex (1,2,3),true,(319411/1000000)⟩, ⟨areaIndex (0,3,5),true,(45947/125000)⟩,
   ⟨areaIndex (1,4,8),true,(39249/250000)⟩, ⟨areaIndex (0,4,8),true,(107051/1000000)⟩, ⟨areaIndex (3,5,8),true,(1903/12500)⟩,
   ⟨areaIndex (1,8,9),true,(148037/1000000)⟩, ⟨areaIndex (0,2,5),true,(21103/125000)⟩, ⟨areaIndex (2,4,5),true,(54553/500000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,1,2, false⟩,[72, 8, 22, 108, 117, 4, 2],⟨areaIndex (1,2,8),true,(74197/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[73, 9, 23, 109, 29, 101, 18],⟨areaIndex (1,7,8),true,(6497/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,2,4, false⟩,[71, 95, 102, 16, 17, 67],⟨areaIndex (2,4,7),false,(595879/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[72, 96, 103, 17, 5, 40],⟨areaIndex (2,5,7),false,(621111/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[71, 25, 10, 5, 118, 9, 111],⟨areaIndex (0,5,8),true,(70601/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,2,9, false⟩,[36, 84, 3, 11, 107, 21, 91],⟨areaIndex (2,8,9),true,(65011/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[71, 27, 94, 98, 8, 107, 104],⟨areaIndex (1,5,8),true,(51913/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,2,5, true⟩,[72, 28, 95, 99, 101, 18],⟨areaIndex (2,5,8),true,(55111/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,3,9, false⟩,[73, 29, 96, 100, 71, 68],⟨areaIndex (3,8,9),false,(279739/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[5, 86, 96, 1, 104, 94, 21],⟨areaIndex (3,4,8),true,(194791/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,1,2, false⟩,[1, 86, 93, 94, 14, 9, 112],⟨areaIndex (1,2,7),true,(139843/1000000)⟩⟩, .regular ⟨.polynomial 25,[0, 111, 104],⟨areaIndex (1,2,3),true,(325843/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(325843/1000000)⟩, ⟨areaIndex (1,2,7),true,(139843/1000000)⟩, ⟨areaIndex (3,4,8),true,(194791/1000000)⟩,
   ⟨areaIndex (3,8,9),false,(279739/500000)⟩, ⟨areaIndex (2,5,8),true,(55111/500000)⟩, ⟨areaIndex (1,5,8),true,(51913/250000)⟩,
   ⟨areaIndex (2,8,9),true,(65011/500000)⟩, ⟨areaIndex (0,5,8),true,(70601/500000)⟩, ⟨areaIndex (2,5,7),false,(621111/1000000)⟩,
   ⟨areaIndex (2,4,7),false,(595879/1000000)⟩, ⟨areaIndex (1,7,8),true,(6497/50000)⟩, ⟨areaIndex (1,2,8),true,(74197/500000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 26,[5, 10, 89],⟨areaIndex (1,5,7),true,(6728/15625)⟩⟩, .regular ⟨.polynomial 1,[78, 101, 3],⟨areaIndex (2,3,8),false,(286973/500000)⟩⟩,
   .regular ⟨.polynomial 27,[102, 8, 92],⟨areaIndex (2,4,9),true,(158011/500000)⟩⟩, .regular ⟨.polynomial 28,[3, 26, 17, 110, 52],⟨areaIndex (1,2,4),true,(283597/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[132, 6, 124, 29, 89],⟨areaIndex (1,3,8),true,(95949/1000000)⟩⟩, .regular ⟨.polynomial 5,[5, 102, 118, 112, 54],⟨areaIndex (1,3,4),true,(62143/125000)⟩⟩,
   .regular ⟨.polynomial 6,[0, 111, 118, 113, 87],⟨areaIndex (3,4,7),true,(7981/50000)⟩⟩, .regular ⟨.polynomial 30,[3, 104, 117, 114, 86],⟨areaIndex (2,4,5),true,(111513/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[18, 111, 96, 8, 20, 113, 6],⟨areaIndex (1,7,9),true,(49181/500000)⟩⟩, .regular ⟨.polynomial 31,[4, 6, 103, 5, 120, 109, 86],⟨areaIndex (1,8,9),true,(31423/200000)⟩⟩,
   .regular ⟨.polynomial 13,[74, 110, 99, 117, 106, 2, 19],⟨areaIndex (3,5,8),true,(38227/250000)⟩⟩, .regular ⟨.polynomial 37,[108, 22, 121, 115, 124, 111, 90],⟨areaIndex (2,5,8),true,(11143/100000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(11143/100000)⟩, ⟨areaIndex (3,5,8),true,(38227/250000)⟩, ⟨areaIndex (1,8,9),true,(31423/200000)⟩,
   ⟨areaIndex (1,7,9),true,(49181/500000)⟩, ⟨areaIndex (2,4,5),true,(111513/1000000)⟩, ⟨areaIndex (3,4,7),true,(7981/50000)⟩,
   ⟨areaIndex (1,3,4),true,(62143/125000)⟩, ⟨areaIndex (1,3,8),true,(95949/1000000)⟩, ⟨areaIndex (1,2,4),true,(283597/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(158011/500000)⟩, ⟨areaIndex (2,3,8),false,(286973/500000)⟩, ⟨areaIndex (1,5,7),true,(6728/15625)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 15,[12, 104, 125, 112, 26, 14, 61],⟨areaIndex (1,4,8),true,(164151/1000000)⟩⟩, .regular ⟨.polynomial 38,[141, 102, 133, 12, 52, 77, 49],⟨areaIndex (1,3,8),true,(24147/250000)⟩⟩,
   .regular ⟨.polynomial 33,[134, 21, 3],⟨areaIndex (0,3,5),true,(38711/100000)⟩⟩, .regular ⟨.polynomial 39,[127, 6, 110],⟨areaIndex (1,3,9),true,(142181/500000)⟩⟩,
   .regular ⟨.polynomial 34,[3, 6, 106],⟨areaIndex (1,4,9),true,(207133/500000)⟩⟩, .regular ⟨.polynomial 21,[17],⟨areaIndex (1,2,5),true,(325843/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,2, false⟩,[102, 7, 25, 138, 147, 18, 0],⟨areaIndex (1,2,8),true,(77479/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[103, 8, 26, 139, 59, 131, 18],⟨areaIndex (1,7,8),true,(133311/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,2,4, false⟩,[101, 125, 132, 21, 16, 97],⟨areaIndex (2,4,7),false,(296389/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[102, 126, 133, 22, 3, 70],⟨areaIndex (2,5,7),false,(620249/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[101, 24, 9, 8, 148, 7, 141],⟨areaIndex (0,5,8),true,(18373/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,2,9, false⟩,[66, 114, 3, 10, 137, 20, 121],⟨areaIndex (2,8,9),true,(4131/31250)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(4131/31250)⟩, ⟨areaIndex (0,5,8),true,(18373/125000)⟩, ⟨areaIndex (2,5,7),false,(620249/1000000)⟩,
   ⟨areaIndex (2,4,7),false,(296389/500000)⟩, ⟨areaIndex (1,7,8),true,(133311/1000000)⟩, ⟨areaIndex (1,2,8),true,(77479/500000)⟩,
   ⟨areaIndex (1,2,5),true,(325843/1000000)⟩, ⟨areaIndex (1,4,9),true,(207133/500000)⟩, ⟨areaIndex (1,3,9),true,(142181/500000)⟩,
   ⟨areaIndex (0,3,5),true,(38711/100000)⟩, ⟨areaIndex (1,3,8),true,(24147/250000)⟩, ⟨areaIndex (1,4,8),true,(164151/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[101, 26, 124, 128, 6, 137, 134],⟨areaIndex (1,5,8),true,(104729/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,3,9, false⟩,[102, 27, 125, 129, 100, 97],⟨areaIndex (3,8,9),false,(1747/3125)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[4, 115, 125, 14, 133, 123, 19],⟨areaIndex (3,4,8),true,(97541/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,1,2, false⟩,[1, 115, 122, 123, 27, 8, 141],⟨areaIndex (1,2,7),true,(71021/500000)⟩⟩,
   .regular ⟨.polynomial 25,[0, 140, 133],⟨areaIndex (1,2,3),true,(164021/500000)⟩⟩, .regular ⟨.polynomial 26,[4, 9, 118],⟨areaIndex (1,5,7),true,(435769/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[107, 130, 3],⟨areaIndex (2,3,8),false,(114731/200000)⟩⟩, .regular ⟨.polynomial 27,[131, 7, 121],⟨areaIndex (2,4,9),true,(19887/62500)⟩⟩,
   .regular ⟨.polynomial 28,[3, 24, 14, 139, 81],⟨areaIndex (1,2,4),true,(289653/1000000)⟩⟩, .regular ⟨.polynomial 5,[4, 130, 146, 140, 82],⟨areaIndex (1,3,4),true,(497369/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[0, 139, 146, 141, 115],⟨areaIndex (3,4,7),true,(3193/20000)⟩⟩, .regular ⟨.polynomial 30,[2, 132, 145, 142, 114],⟨areaIndex (2,4,5),true,(112143/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(112143/1000000)⟩, ⟨areaIndex (3,4,7),true,(3193/20000)⟩, ⟨areaIndex (1,3,4),true,(497369/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(289653/1000000)⟩, ⟨areaIndex (2,4,9),true,(19887/62500)⟩, ⟨areaIndex (2,3,8),false,(114731/200000)⟩,
   ⟨areaIndex (1,5,7),true,(435769/1000000)⟩, ⟨areaIndex (1,2,3),true,(164021/500000)⟩, ⟨areaIndex (1,2,7),true,(71021/500000)⟩,
   ⟨areaIndex (3,4,8),true,(97541/500000)⟩, ⟨areaIndex (3,8,9),false,(1747/3125)⟩, ⟨areaIndex (1,5,8),true,(104729/500000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 36,[16, 139, 124, 7, 26, 141, 5],⟨areaIndex (1,7,9),true,(20053/200000)⟩⟩, .regular ⟨.polynomial 31,[23, 5, 131, 4, 21, 137, 114],⟨areaIndex (1,8,9),true,(40033/250000)⟩⟩,
   .regular ⟨.polynomial 13,[102, 138, 127, 145, 134, 2, 17],⟨areaIndex (3,5,8),true,(76903/500000)⟩⟩, .regular ⟨.polynomial 37,[136, 20, 149, 143, 152, 139, 118],⟨areaIndex (2,5,8),true,(112113/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[167, 134, 23, 160, 164, 13, 122],⟨areaIndex (1,3,8),true,(97891/1000000)⟩⟩, .regular ⟨.polynomial 15,[12, 133, 154, 141, 23, 14, 90],⟨areaIndex (1,4,8),true,(82931/500000)⟩⟩,
   .regular ⟨.polynomial 33,[162, 19, 3],⟨areaIndex (0,3,5),true,(39379/100000)⟩⟩, .regular ⟨.polynomial 39,[155, 6, 138],⟨areaIndex (1,3,9),true,(57253/200000)⟩⟩,
   .regular ⟨.polynomial 34,[2, 6, 134],⟨areaIndex (1,4,9),true,(209497/500000)⟩⟩, .regular ⟨.polynomial 21,[16],⟨areaIndex (1,2,5),true,(164021/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,2, false⟩,[130, 7, 23, 166, 175, 17, 0],⟨areaIndex (1,2,8),true,(4909/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[131, 8, 24, 167, 87, 159, 17],⟨areaIndex (1,7,8),true,(26777/200000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(26777/200000)⟩, ⟨areaIndex (1,2,8),true,(4909/31250)⟩, ⟨areaIndex (1,2,5),true,(164021/500000)⟩,
   ⟨areaIndex (1,4,9),true,(209497/500000)⟩, ⟨areaIndex (1,3,9),true,(57253/200000)⟩, ⟨areaIndex (0,3,5),true,(39379/100000)⟩,
   ⟨areaIndex (1,4,8),true,(82931/500000)⟩, ⟨areaIndex (1,3,8),true,(97891/1000000)⟩, ⟨areaIndex (2,5,8),true,(112113/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(76903/500000)⟩, ⟨areaIndex (1,8,9),true,(40033/250000)⟩, ⟨areaIndex (1,7,9),true,(20053/200000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,2,4, false⟩,[129, 153, 160, 20, 15, 125],⟨areaIndex (2,4,7),false,(591967/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[130, 154, 161, 21, 3, 98],⟨areaIndex (2,5,7),false,(123991/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[129, 23, 8, 9, 176, 7, 169],⟨areaIndex (0,5,8),true,(29757/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,2,9, false⟩,[94, 142, 3, 9, 165, 19, 149],⟨areaIndex (2,8,9),true,(16593/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[129, 25, 152, 156, 6, 165, 162],⟨areaIndex (1,5,8),true,(21003/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,3,9, false⟩,[130, 26, 153, 157, 128, 125],⟨areaIndex (3,8,9),false,(558951/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[4, 143, 153, 14, 161, 151, 19],⟨areaIndex (3,4,8),true,(195209/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,1,2, false⟩,[1, 143, 150, 151, 26, 8, 169],⟨areaIndex (1,2,7),true,(14277/100000)⟩⟩,
   .regular ⟨.polynomial 25,[0, 168, 161],⟨areaIndex (1,2,3),true,(32877/100000)⟩⟩, .regular ⟨.polynomial 26,[4, 9, 146],⟨areaIndex (1,5,7),true,(87383/200000)⟩⟩,
   .regular ⟨.polynomial 1,[135, 158, 3],⟨areaIndex (2,3,8),false,(71691/125000)⟩⟩, .regular ⟨.polynomial 27,[159, 7, 149],⟨areaIndex (2,4,9),true,(39843/125000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(39843/125000)⟩, ⟨areaIndex (2,3,8),false,(71691/125000)⟩, ⟨areaIndex (1,5,7),true,(87383/200000)⟩,
   ⟨areaIndex (1,2,3),true,(32877/100000)⟩, ⟨areaIndex (1,2,7),true,(14277/100000)⟩, ⟨areaIndex (3,4,8),true,(195209/1000000)⟩,
   ⟨areaIndex (3,8,9),false,(558951/1000000)⟩, ⟨areaIndex (1,5,8),true,(21003/100000)⟩, ⟨areaIndex (2,8,9),true,(16593/125000)⟩,
   ⟨areaIndex (0,5,8),true,(29757/200000)⟩, ⟨areaIndex (2,5,7),false,(123991/200000)⟩, ⟨areaIndex (2,4,7),false,(591967/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 28,[3, 24, 14, 167, 109],⟨areaIndex (1,2,4),true,(145827/500000)⟩⟩, .regular ⟨.polynomial 5,[4, 158, 174, 168, 110],⟨areaIndex (1,3,4),true,(124361/250000)⟩⟩,
   .regular ⟨.polynomial 6,[0, 167, 174, 169, 143],⟨areaIndex (3,4,7),true,(7983/50000)⟩⟩, .regular ⟨.polynomial 30,[2, 160, 173, 170, 142],⟨areaIndex (2,4,5),true,(112351/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[16, 167, 152, 7, 26, 169, 5],⟨areaIndex (1,7,9),true,(100987/1000000)⟩⟩, .regular ⟨.polynomial 31,[24, 5, 159, 4, 21, 165, 142],⟨areaIndex (1,8,9),true,(161529/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[130, 166, 155, 173, 162, 2, 17],⟨areaIndex (3,5,8),true,(3081/20000)⟩⟩, .regular ⟨.polynomial 37,[164, 20, 177, 171, 180, 167, 146],⟨areaIndex (2,5,8),true,(22467/200000)⟩⟩,
   .regular ⟨.polynomial 40,[195, 162, 23, 188, 192, 13, 150],⟨areaIndex (1,3,8),true,(24601/250000)⟩⟩, .regular ⟨.polynomial 15,[12, 161, 182, 169, 23, 14, 118],⟨areaIndex (1,4,8),true,(20807/125000)⟩⟩,
   .regular ⟨.polynomial 33,[190, 19, 3],⟨areaIndex (0,3,5),true,(79167/200000)⟩⟩, .regular ⟨.polynomial 39,[183, 6, 166],⟨areaIndex (1,3,9),true,(286987/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(286987/1000000)⟩, ⟨areaIndex (0,3,5),true,(79167/200000)⟩, ⟨areaIndex (1,4,8),true,(20807/125000)⟩,
   ⟨areaIndex (1,3,8),true,(24601/250000)⟩, ⟨areaIndex (2,5,8),true,(22467/200000)⟩, ⟨areaIndex (3,5,8),true,(3081/20000)⟩,
   ⟨areaIndex (1,8,9),true,(161529/1000000)⟩, ⟨areaIndex (1,7,9),true,(100987/1000000)⟩, ⟨areaIndex (2,4,5),true,(112351/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(7983/50000)⟩, ⟨areaIndex (1,3,4),true,(124361/250000)⟩, ⟨areaIndex (1,2,4),true,(145827/500000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 34,[2, 6, 162],⟨areaIndex (1,4,9),true,(84197/200000)⟩⟩, .regular ⟨.polynomial 21,[16],⟨areaIndex (1,2,5),true,(32877/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,2, false⟩,[158, 7, 23, 194, 203, 17, 0],⟨areaIndex (1,2,8),true,(157769/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[159, 8, 24, 195, 115, 187, 17],⟨areaIndex (1,7,8),true,(67007/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,2,4, false⟩,[157, 181, 188, 20, 15, 153],⟨areaIndex (2,4,7),false,(591699/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[158, 182, 189, 21, 3, 126],⟨areaIndex (2,5,7),false,(619857/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[157, 23, 8, 9, 204, 7, 197],⟨areaIndex (0,5,8),true,(74683/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,2,9, false⟩,[122, 170, 3, 9, 193, 19, 177],⟨areaIndex (2,8,9),true,(1661/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[157, 25, 180, 184, 6, 193, 190],⟨areaIndex (1,5,8),true,(52557/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,3,9, false⟩,[158, 26, 181, 185, 156, 153],⟨areaIndex (3,8,9),false,(8733/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[4, 171, 181, 14, 189, 179, 19],⟨areaIndex (3,4,8),true,(195251/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,1,2, false⟩,[1, 171, 178, 179, 26, 8, 197],⟨areaIndex (1,2,7),true,(4469/31250)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(4469/31250)⟩, ⟨areaIndex (3,4,8),true,(195251/1000000)⟩, ⟨areaIndex (3,8,9),false,(8733/15625)⟩,
   ⟨areaIndex (1,5,8),true,(52557/250000)⟩, ⟨areaIndex (2,8,9),true,(1661/12500)⟩, ⟨areaIndex (0,5,8),true,(74683/500000)⟩,
   ⟨areaIndex (2,5,7),false,(619857/1000000)⟩, ⟨areaIndex (2,4,7),false,(591699/1000000)⟩, ⟨areaIndex (1,7,8),true,(67007/500000)⟩,
   ⟨areaIndex (1,2,8),true,(157769/1000000)⟩, ⟨areaIndex (1,2,5),true,(32877/100000)⟩, ⟨areaIndex (1,4,9),true,(84197/200000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 25,[0, 196, 189],⟨areaIndex (1,2,3),true,(20563/62500)⟩⟩, .regular ⟨.polynomial 26,[4, 9, 174],⟨areaIndex (1,5,7),true,(218621/500000)⟩⟩,
   .regular ⟨.polynomial 1,[163, 186, 3],⟨areaIndex (2,3,8),false,(286743/500000)⟩⟩, .regular ⟨.polynomial 27,[187, 7, 177],⟨areaIndex (2,4,9),true,(1993/6250)⟩⟩,
   .regular ⟨.polynomial 28,[3, 24, 14, 195, 137],⟨areaIndex (1,2,4),true,(73079/250000)⟩⟩, .regular ⟨.polynomial 5,[4, 186, 202, 196, 138],⟨areaIndex (1,3,4),true,(124367/250000)⟩⟩,
   .regular ⟨.polynomial 6,[0, 195, 202, 197, 171],⟨areaIndex (3,4,7),true,(159663/1000000)⟩⟩, .regular ⟨.polynomial 30,[2, 188, 201, 198, 170],⟨areaIndex (2,4,5),true,(112419/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[16, 195, 180, 7, 26, 197, 5],⟨areaIndex (1,7,9),true,(101281/1000000)⟩⟩, .regular ⟨.polynomial 31,[24, 5, 187, 4, 21, 193, 170],⟨areaIndex (1,8,9),true,(162027/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[158, 194, 183, 201, 190, 2, 17],⟨areaIndex (3,5,8),true,(15413/100000)⟩⟩, .regular ⟨.polynomial 37,[192, 20, 205, 199, 208, 195, 174],⟨areaIndex (2,5,8),true,(22481/200000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(22481/200000)⟩, ⟨areaIndex (3,5,8),true,(15413/100000)⟩, ⟨areaIndex (1,8,9),true,(162027/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(101281/1000000)⟩, ⟨areaIndex (2,4,5),true,(112419/1000000)⟩, ⟨areaIndex (3,4,7),true,(159663/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(124367/250000)⟩, ⟨areaIndex (1,2,4),true,(73079/250000)⟩, ⟨areaIndex (2,4,9),true,(1993/6250)⟩,
   ⟨areaIndex (2,3,8),false,(286743/500000)⟩, ⟨areaIndex (1,5,7),true,(218621/500000)⟩, ⟨areaIndex (1,2,3),true,(20563/62500)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 40,[223, 190, 23, 216, 220, 13, 178],⟨areaIndex (1,3,8),true,(98619/1000000)⟩⟩, .regular ⟨.polynomial 15,[12, 189, 210, 197, 23, 14, 146],⟨areaIndex (1,4,8),true,(41663/250000)⟩⟩,
   .regular ⟨.polynomial 33,[218, 19, 3],⟨areaIndex (0,3,5),true,(24781/62500)⟩⟩, .regular ⟨.polynomial 39,[211, 6, 194],⟨areaIndex (1,3,9),true,(287281/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[2, 6, 190],⟨areaIndex (1,4,9),true,(421679/1000000)⟩⟩, .regular ⟨.polynomial 21,[16],⟨areaIndex (1,2,5),true,(20563/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,2, false⟩,[186, 7, 23, 222, 231, 17, 0],⟨areaIndex (1,2,8),true,(15799/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[187, 8, 24, 223, 143, 215, 17],⟨areaIndex (1,7,8),true,(134051/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,2,4, false⟩,[185, 209, 216, 20, 15, 181],⟨areaIndex (2,4,7),false,(59161/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[186, 210, 217, 21, 3, 154],⟨areaIndex (2,5,7),false,(24793/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[185, 23, 8, 9, 232, 7, 225],⟨areaIndex (0,5,8),true,(29911/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,2,9, false⟩,[150, 198, 3, 9, 221, 19, 205],⟨areaIndex (2,8,9),true,(26583/200000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(26583/200000)⟩, ⟨areaIndex (0,5,8),true,(29911/200000)⟩, ⟨areaIndex (2,5,7),false,(24793/40000)⟩,
   ⟨areaIndex (2,4,7),false,(59161/100000)⟩, ⟨areaIndex (1,7,8),true,(134051/1000000)⟩, ⟨areaIndex (1,2,8),true,(15799/100000)⟩,
   ⟨areaIndex (1,2,5),true,(20563/62500)⟩, ⟨areaIndex (1,4,9),true,(421679/1000000)⟩, ⟨areaIndex (1,3,9),true,(287281/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(24781/62500)⟩, ⟨areaIndex (1,4,8),true,(41663/250000)⟩, ⟨areaIndex (1,3,8),true,(98619/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[185, 25, 208, 212, 6, 221, 218],⟨areaIndex (1,5,8),true,(210293/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,3,9, false⟩,[186, 26, 209, 213, 184, 181],⟨areaIndex (3,8,9),false,(558899/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[4, 199, 209, 14, 217, 207, 19],⟨areaIndex (3,4,8),true,(3051/15625)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,1,2, false⟩,[1, 199, 206, 207, 26, 8, 225],⟨areaIndex (1,2,7),true,(28617/200000)⟩⟩,
   .regular ⟨.polynomial 25,[0, 224, 217],⟨areaIndex (1,2,3),true,(65817/200000)⟩⟩, .regular ⟨.polynomial 26,[4, 9, 202],⟨areaIndex (1,5,7),true,(13667/31250)⟩⟩,
   .regular ⟨.polynomial 1,[191, 214, 3],⟨areaIndex (2,3,8),false,(573473/1000000)⟩⟩, .regular ⟨.polynomial 27,[215, 7, 205],⟨areaIndex (2,4,9),true,(63783/200000)⟩⟩,
   .regular ⟨.polynomial 28,[3, 24, 14, 223, 165],⟨areaIndex (1,2,4),true,(73133/250000)⟩⟩, .regular ⟨.polynomial 5,[4, 214, 230, 224, 166],⟨areaIndex (1,3,4),true,(124369/250000)⟩⟩,
   .regular ⟨.polynomial 6,[0, 223, 230, 225, 199],⟨areaIndex (3,4,7),true,(9979/62500)⟩⟩, .regular ⟨.polynomial 30,[2, 216, 229, 226, 198],⟨areaIndex (2,4,5),true,(56221/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(56221/500000)⟩, ⟨areaIndex (3,4,7),true,(9979/62500)⟩, ⟨areaIndex (1,3,4),true,(124369/250000)⟩,
   ⟨areaIndex (1,2,4),true,(73133/250000)⟩, ⟨areaIndex (2,4,9),true,(63783/200000)⟩, ⟨areaIndex (2,3,8),false,(573473/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(13667/31250)⟩, ⟨areaIndex (1,2,3),true,(65817/200000)⟩, ⟨areaIndex (1,2,7),true,(28617/200000)⟩,
   ⟨areaIndex (3,4,8),true,(3051/15625)⟩, ⟨areaIndex (3,8,9),false,(558899/1000000)⟩, ⟨areaIndex (1,5,8),true,(210293/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 36,[16, 223, 208, 7, 26, 225, 5],⟨areaIndex (1,7,9),true,(50691/500000)⟩⟩, .regular ⟨.polynomial 31,[24, 5, 215, 4, 21, 221, 198],⟨areaIndex (1,8,9),true,(40553/250000)⟩⟩,
   .regular ⟨.polynomial 13,[186, 222, 211, 229, 218, 2, 17],⟨areaIndex (3,5,8),true,(154157/1000000)⟩⟩, .regular ⟨.polynomial 37,[220, 20, 233, 227, 236, 223, 202],⟨areaIndex (2,5,8),true,(28107/250000)⟩⟩,
   .regular ⟨.polynomial 40,[251, 218, 23, 244, 248, 13, 206],⟨areaIndex (1,3,8),true,(49347/500000)⟩⟩, .regular ⟨.polynomial 15,[12, 217, 238, 225, 23, 14, 174],⟨areaIndex (1,4,8),true,(41679/250000)⟩⟩,
   .regular ⟨.polynomial 33,[246, 19, 3],⟨areaIndex (0,3,5),true,(49589/125000)⟩⟩, .regular ⟨.polynomial 39,[239, 6, 222],⟨areaIndex (1,3,9),true,(143691/500000)⟩⟩,
   .regular ⟨.polynomial 34,[2, 6, 218],⟨areaIndex (1,4,9),true,(52741/125000)⟩⟩, .regular ⟨.polynomial 21,[16],⟨areaIndex (1,2,5),true,(65817/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,2, false⟩,[214, 7, 23, 250, 259, 17, 0],⟨areaIndex (1,2,8),true,(79031/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[215, 8, 24, 251, 171, 243, 17],⟨areaIndex (1,7,8),true,(67031/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(67031/500000)⟩, ⟨areaIndex (1,2,8),true,(79031/500000)⟩, ⟨areaIndex (1,2,5),true,(65817/200000)⟩,
   ⟨areaIndex (1,4,9),true,(52741/125000)⟩, ⟨areaIndex (1,3,9),true,(143691/500000)⟩, ⟨areaIndex (0,3,5),true,(49589/125000)⟩,
   ⟨areaIndex (1,4,8),true,(41679/250000)⟩, ⟨areaIndex (1,3,8),true,(49347/500000)⟩, ⟨areaIndex (2,5,8),true,(28107/250000)⟩,
   ⟨areaIndex (3,5,8),true,(154157/1000000)⟩, ⟨areaIndex (1,8,9),true,(40553/250000)⟩, ⟨areaIndex (1,7,9),true,(50691/500000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,2,4, false⟩,[213, 237, 244, 20, 15, 209],⟨areaIndex (2,4,7),false,(591581/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[214, 238, 245, 21, 3, 182],⟨areaIndex (2,5,7),false,(123963/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[213, 23, 8, 9, 260, 7, 253],⟨areaIndex (0,5,8),true,(149617/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,2,9, false⟩,[178, 226, 3, 9, 249, 19, 233],⟨areaIndex (2,8,9),true,(33231/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[213, 25, 236, 240, 6, 249, 246],⟨areaIndex (1,5,8),true,(105157/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,3,9, false⟩,[214, 26, 237, 241, 212, 209],⟨areaIndex (3,8,9),false,(111779/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[4, 227, 237, 14, 245, 235, 19],⟨areaIndex (3,4,8),true,(195269/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,1,2, false⟩,[1, 227, 234, 235, 26, 8, 253],⟨areaIndex (1,2,7),true,(14311/100000)⟩⟩,
   .regular ⟨.polynomial 24,[260, 5, 17],⟨areaIndex (0,3,5),true,(198387/500000)⟩⟩, .regular ⟨.polynomial 25,[1, 253, 246],⟨areaIndex (1,2,3),true,(32911/100000)⟩⟩,
   .regular ⟨.polynomial 26,[5, 10, 231],⟨areaIndex (1,5,7),true,(6834/15625)⟩⟩, .regular ⟨.polynomial 1,[220, 243, 4],⟨areaIndex (2,3,8),false,(143367/250000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(143367/250000)⟩, ⟨areaIndex (1,5,7),true,(6834/15625)⟩, ⟨areaIndex (1,2,3),true,(32911/100000)⟩,
   ⟨areaIndex (0,3,5),true,(198387/500000)⟩, ⟨areaIndex (1,2,7),true,(14311/100000)⟩, ⟨areaIndex (3,4,8),true,(195269/1000000)⟩,
   ⟨areaIndex (3,8,9),false,(111779/200000)⟩, ⟨areaIndex (1,5,8),true,(105157/500000)⟩, ⟨areaIndex (2,8,9),true,(33231/250000)⟩,
   ⟨areaIndex (0,5,8),true,(149617/1000000)⟩, ⟨areaIndex (2,5,7),false,(123963/200000)⟩, ⟨areaIndex (2,4,7),false,(591581/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 27,[244, 8, 234],⟨areaIndex (2,4,9),true,(79731/250000)⟩⟩, .regular ⟨.polynomial 28,[3, 25, 15, 252, 194],⟨areaIndex (1,2,4),true,(146301/500000)⟩⟩,
   .regular ⟨.polynomial 5,[4, 243, 259, 253, 195],⟨areaIndex (1,3,4),true,(497479/1000000)⟩⟩, .regular ⟨.polynomial 6,[0, 252, 259, 254, 228],⟨areaIndex (3,4,7),true,(31933/200000)⟩⟩,
   .regular ⟨.polynomial 30,[2, 245, 258, 255, 227],⟨areaIndex (2,4,5),true,(112449/1000000)⟩⟩, .regular ⟨.polynomial 9,[275, 255, 8, 19, 227],⟨areaIndex (0,2,5),true,(197051/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[18, 253, 238, 8, 28, 255, 6],⟨areaIndex (1,7,9),true,(101419/1000000)⟩⟩, .regular ⟨.polynomial 31,[26, 6, 245, 5, 23, 251, 228],⟨areaIndex (1,8,9),true,(6491/40000)⟩⟩,
   .regular ⟨.polynomial 13,[216, 252, 241, 259, 248, 3, 19],⟨areaIndex (3,5,8),true,(77083/500000)⟩⟩, .regular ⟨.polynomial 37,[250, 22, 263, 257, 266, 253, 232],⟨areaIndex (2,5,8),true,(28109/250000)⟩⟩,
   .regular ⟨.polynomial 40,[281, 248, 25, 274, 278, 15, 236],⟨areaIndex (1,3,8),true,(98721/1000000)⟩⟩, .regular ⟨.polynomial 32,[278, 247, 14, 255, 5, 16, 204],⟨areaIndex (0,4,8),true,(29531/250000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(29531/250000)⟩, ⟨areaIndex (1,3,8),true,(98721/1000000)⟩, ⟨areaIndex (2,5,8),true,(28109/250000)⟩,
   ⟨areaIndex (3,5,8),true,(77083/500000)⟩, ⟨areaIndex (1,8,9),true,(6491/40000)⟩, ⟨areaIndex (1,7,9),true,(101419/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(197051/1000000)⟩, ⟨areaIndex (2,4,5),true,(112449/1000000)⟩, ⟨areaIndex (3,4,7),true,(31933/200000)⟩,
   ⟨areaIndex (1,3,4),true,(497479/1000000)⟩, ⟨areaIndex (1,2,4),true,(146301/500000)⟩, ⟨areaIndex (2,4,9),true,(79731/250000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 15,[14, 248, 269, 256, 26, 17, 205],⟨areaIndex (1,4,8),true,(166737/1000000)⟩⟩, .regular ⟨.polynomial 33,[277, 22, 4],⟨areaIndex (0,3,5),true,(396783/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[270, 7, 253],⟨areaIndex (1,3,9),true,(287419/1000000)⟩⟩, .regular ⟨.polynomial 34,[2, 7, 249],⟨areaIndex (1,4,9),true,(105503/250000)⟩⟩,
   .regular ⟨.polynomial 21,[18],⟨areaIndex (1,2,5),true,(32911/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,2, false⟩,[245, 8, 26, 281, 290, 19, 0],⟨areaIndex (1,2,8),true,(31617/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[246, 9, 27, 282, 202, 274, 19],⟨areaIndex (1,7,8),true,(67033/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,2,4, false⟩,[244, 268, 275, 23, 17, 240],⟨areaIndex (2,4,7),false,(147893/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[245, 269, 276, 24, 3, 213],⟨areaIndex (2,5,7),false,(619811/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[244, 26, 8, 10, 291, 7, 284],⟨areaIndex (0,5,8),true,(74819/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,2,9, false⟩,[209, 257, 3, 9, 280, 21, 264],⟨areaIndex (2,8,9),true,(132927/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[244, 28, 267, 271, 6, 280, 277],⟨areaIndex (1,5,8),true,(2629/12500)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(2629/12500)⟩, ⟨areaIndex (2,8,9),true,(132927/1000000)⟩, ⟨areaIndex (0,5,8),true,(74819/500000)⟩,
   ⟨areaIndex (2,5,7),false,(619811/1000000)⟩, ⟨areaIndex (2,4,7),false,(147893/250000)⟩, ⟨areaIndex (1,7,8),true,(67033/500000)⟩,
   ⟨areaIndex (1,2,8),true,(31617/200000)⟩, ⟨areaIndex (1,2,5),true,(32911/100000)⟩, ⟨areaIndex (1,4,9),true,(105503/250000)⟩,
   ⟨areaIndex (1,3,9),true,(287419/1000000)⟩, ⟨areaIndex (0,3,5),true,(396783/1000000)⟩, ⟨areaIndex (1,4,8),true,(166737/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,3,9, false⟩,[245, 29, 268, 272, 243, 240],⟨areaIndex (3,8,9),false,(558893/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[4, 258, 268, 15, 276, 266, 21],⟨areaIndex (3,4,8),true,(19527/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,1,2, false⟩,[1, 258, 265, 266, 28, 8, 284],⟨areaIndex (1,2,7),true,(71559/500000)⟩⟩, .regular ⟨.polynomial 24,[291, 5, 18],⟨areaIndex (0,3,5),true,(99201/250000)⟩⟩,
   .regular ⟨.polynomial 25,[1, 284, 277],⟨areaIndex (1,2,3),true,(164559/500000)⟩⟩, .regular ⟨.polynomial 26,[5, 10, 262],⟨areaIndex (1,5,7),true,(218693/500000)⟩⟩,
   .regular ⟨.polynomial 27,[274, 7, 264],⟨areaIndex (2,4,9),true,(318927/1000000)⟩⟩, .regular ⟨.polynomial 28,[2, 26, 14, 282, 224],⟨areaIndex (1,2,4),true,(2341/8000)⟩⟩,
   .regular ⟨.polynomial 30,[0, 273, 286, 283, 255],⟨areaIndex (2,4,5),true,(28113/250000)⟩⟩, .regular ⟨.polynomial 9,[303, 283, 5, 16, 255],⟨areaIndex (0,2,5),true,(197071/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[5, 22, 285, 217, 2, 298, 257],⟨areaIndex (0,2,8),true,(77907/500000)⟩⟩, .regular ⟨.polynomial 31,[24, 4, 273, 3, 20, 279, 256],⟨areaIndex (1,8,9),true,(20287/125000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(20287/125000)⟩, ⟨areaIndex (0,2,8),true,(77907/500000)⟩, ⟨areaIndex (0,2,5),true,(197071/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(28113/250000)⟩, ⟨areaIndex (1,2,4),true,(2341/8000)⟩, ⟨areaIndex (2,4,9),true,(318927/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(218693/500000)⟩, ⟨areaIndex (1,2,3),true,(164559/500000)⟩, ⟨areaIndex (0,3,5),true,(99201/250000)⟩,
   ⟨areaIndex (1,2,7),true,(71559/500000)⟩, ⟨areaIndex (3,4,8),true,(19527/100000)⟩, ⟨areaIndex (3,8,9),false,(558893/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 13,[244, 280, 269, 287, 276, 3, 16],⟨areaIndex (3,5,8),true,(19271/125000)⟩⟩, .regular ⟨.polynomial 37,[278, 19, 291, 285, 294, 281, 260],⟨areaIndex (2,5,8),true,(56219/500000)⟩⟩,
   .regular ⟨.polynomial 40,[309, 276, 22, 302, 306, 12, 264],⟨areaIndex (1,3,8),true,(9873/100000)⟩⟩, .regular ⟨.polynomial 32,[306, 275, 11, 283, 5, 13, 232],⟨areaIndex (0,4,8),true,(29533/250000)⟩⟩,
   .regular ⟨.polynomial 15,[11, 276, 297, 284, 23, 14, 233],⟨areaIndex (1,4,8),true,(20843/125000)⟩⟩, .regular ⟨.polynomial 33,[305, 19, 4],⟨areaIndex (0,3,5),true,(198403/500000)⟩⟩,
   .regular ⟨.polynomial 34,[1, 6, 276],⟨areaIndex (1,4,9),true,(10551/25000)⟩⟩, .regular ⟨.polynomial 21,[14],⟨areaIndex (1,2,5),true,(164559/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,2, false⟩,[272, 7, 22, 308, 317, 15, 0],⟨areaIndex (1,2,8),true,(158093/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[273, 8, 23, 309, 229, 301, 15],⟨areaIndex (1,7,8),true,(134067/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[271, 295, 302, 19, 229, 11, 310],⟨areaIndex (0,7,8),true,(103099/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,2,4, false⟩,[272, 296, 303, 20, 15, 268],⟨areaIndex (2,4,7),false,(591569/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,4,7),false,(591569/1000000)⟩, ⟨areaIndex (0,7,8),true,(103099/1000000)⟩, ⟨areaIndex (1,7,8),true,(134067/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(158093/1000000)⟩, ⟨areaIndex (1,2,5),true,(164559/500000)⟩, ⟨areaIndex (1,4,9),true,(10551/25000)⟩,
   ⟨areaIndex (0,3,5),true,(198403/500000)⟩, ⟨areaIndex (1,4,8),true,(20843/125000)⟩, ⟨areaIndex (0,4,8),true,(29533/250000)⟩,
   ⟨areaIndex (1,3,8),true,(9873/100000)⟩, ⟨areaIndex (2,5,8),true,(56219/500000)⟩, ⟨areaIndex (3,5,8),true,(19271/125000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[273, 297, 304, 21, 4, 241],⟨areaIndex (2,5,7),false,(61981/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[272, 23, 8, 10, 319, 7, 312],⟨areaIndex (0,5,8),true,(37411/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[271, 24, 294, 298, 6, 307, 304],⟨areaIndex (1,5,8),true,(210323/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[2, 284, 294, 13, 302, 292, 47],⟨areaIndex (3,4,8),true,(195271/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,1,2, false⟩,[27, 284, 291, 292, 23, 7, 310],⟨areaIndex (1,2,7),true,(143121/1000000)⟩⟩, .regular ⟨.polynomial 24,[317, 3, 16],⟨areaIndex (0,3,5),true,(99203/250000)⟩⟩,
   .regular ⟨.polynomial 42,[4, 7, 287],⟨areaIndex (0,5,7),true,(345743/1000000)⟩⟩, .regular ⟨.polynomial 25,[2, 311, 304],⟨areaIndex (1,2,3),true,(329121/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[5, 10, 289],⟨areaIndex (1,5,7),true,(43739/100000)⟩⟩, .regular ⟨.polynomial 1,[278, 301, 5],⟨areaIndex (2,3,8),false,(286733/500000)⟩⟩,
   .regular ⟨.polynomial 28,[2, 25, 14, 309, 251],⟨areaIndex (1,2,4),true,(292633/1000000)⟩⟩, .regular ⟨.polynomial 5,[3, 300, 316, 310, 252],⟨areaIndex (1,3,4),true,(12437/25000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(12437/25000)⟩, ⟨areaIndex (1,2,4),true,(292633/1000000)⟩, ⟨areaIndex (2,3,8),false,(286733/500000)⟩,
   ⟨areaIndex (1,5,7),true,(43739/100000)⟩, ⟨areaIndex (1,2,3),true,(329121/1000000)⟩, ⟨areaIndex (0,5,7),true,(345743/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(99203/250000)⟩, ⟨areaIndex (1,2,7),true,(143121/1000000)⟩, ⟨areaIndex (3,4,8),true,(195271/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(210323/1000000)⟩, ⟨areaIndex (0,5,8),true,(37411/250000)⟩, ⟨areaIndex (2,5,7),false,(61981/100000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 30,[283, 251, 1, 301, 311],⟨areaIndex (1,4,5),false,(71021/200000)⟩⟩, .regular ⟨.polynomial 9,[331, 311, 7, 17, 283],⟨areaIndex (0,2,5),true,(197077/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[6, 22, 313, 245, 3, 326, 285],⟨areaIndex (0,2,8),true,(155819/1000000)⟩⟩, .regular ⟨.polynomial 36,[17, 310, 295, 7, 27, 312, 5],⟨areaIndex (1,7,9),true,(20287/200000)⟩⟩,
   .regular ⟨.polynomial 13,[272, 308, 297, 315, 304, 31, 16],⟨areaIndex (3,5,8),true,(154169/1000000)⟩⟩, .regular ⟨.polynomial 40,[336, 303, 22, 329, 333, 13, 291],⟨areaIndex (1,3,8),true,(98733/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[333, 302, 12, 310, 4, 14, 259],⟨areaIndex (0,4,8),true,(59067/500000)⟩⟩, .regular ⟨.polynomial 15,[11, 303, 324, 311, 23, 15, 260],⟨areaIndex (1,4,8),true,(83373/500000)⟩⟩,
   .regular ⟨.polynomial 43,[332, 1, 16],⟨areaIndex (0,3,4),true,(81281/200000)⟩⟩, .regular ⟨.polynomial 33,[333, 19, 4],⟨areaIndex (0,3,5),true,(396813/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[326, 6, 309],⟨areaIndex (1,3,9),true,(57487/200000)⟩⟩, .regular ⟨.polynomial 44,[2],⟨areaIndex (0,1,3),false,(118719/200000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,1,3),false,(118719/200000)⟩, ⟨areaIndex (1,3,9),true,(57487/200000)⟩, ⟨areaIndex (0,3,5),true,(396813/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(81281/200000)⟩, ⟨areaIndex (1,4,8),true,(83373/500000)⟩, ⟨areaIndex (0,4,8),true,(59067/500000)⟩,
   ⟨areaIndex (1,3,8),true,(98733/1000000)⟩, ⟨areaIndex (3,5,8),true,(154169/1000000)⟩, ⟨areaIndex (1,7,9),true,(20287/200000)⟩,
   ⟨areaIndex (0,2,8),true,(155819/1000000)⟩, ⟨areaIndex (0,2,5),true,(197077/1000000)⟩, ⟨areaIndex (1,4,5),false,(71021/200000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 21,[16],⟨areaIndex (1,2,5),true,(329121/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,2, false⟩,[301, 8, 23, 337, 346, 17, 0],⟨areaIndex (1,2,8),true,(31619/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[299, 323, 330, 21, 257, 11, 338],⟨areaIndex (0,7,8),true,(1031/10000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[298, 23, 7, 9, 345, 5, 338],⟨areaIndex (0,5,8),true,(74823/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,3,9, false⟩,[297, 24, 320, 324, 295, 292],⟨areaIndex (3,8,9),false,(139723/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,1,2, false⟩,[0, 309, 316, 317, 21, 3, 335],⟨areaIndex (1,2,7),true,(71561/500000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(71561/500000)⟩, ⟨areaIndex (3,8,9),false,(139723/250000)⟩, ⟨areaIndex (0,5,8),true,(74823/500000)⟩,
   ⟨areaIndex (0,7,8),true,(1031/10000)⟩, ⟨areaIndex (1,2,8),true,(31619/200000)⟩, ⟨areaIndex (1,2,5),true,(329121/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,3),false,(118719/200000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,7),true,(345743/1000000)⟩, ⟨areaIndex (0,5,8),true,(74823/500000)⟩, ⟨areaIndex (0,7,8),true,(1031/10000)⟩,
   ⟨areaIndex (1,2,3),true,(329121/1000000)⟩, ⟨areaIndex (1,2,7),true,(71561/500000)⟩, ⟨areaIndex (1,3,4),true,(12437/25000)⟩,
   ⟨areaIndex (1,3,9),true,(57487/200000)⟩, ⟨areaIndex (1,4,5),false,(71021/200000)⟩, ⟨areaIndex (1,4,8),true,(83373/500000)⟩,
   ⟨areaIndex (1,5,7),true,(43739/100000)⟩, ⟨areaIndex (1,5,8),true,(210323/1000000)⟩, ⟨areaIndex (2,3,4),true,(347/500)⟩,
   ⟨areaIndex (2,4,7),true,(279/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩,
   ⟨areaIndex (3,4,8),true,(195271/1000000)⟩, ⟨areaIndex (3,8,9),true,(279/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩]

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
  have hsub : exported.all (state24.contains) = true := by decide +kernel
  intro e he
  exact hb25 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmmmmStage0
