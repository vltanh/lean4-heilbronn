module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage SE_HA/rmpmmmpmpmp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmmmpmpmpStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(159523/250000)), ((21139/200000),(201211/500000)), ((477181/1000000),(881577/1000000)), ((606061/1000000),(907/1000)), ((21139/200000),(879483/1000000)), ((606061/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((449737/1000000),(881851/1000000)), ((48987/200000),(683183/1000000)), ((39739/200000),(645551/1000000)), ((77367/250000),(823157/1000000)), ((207039/250000),(1)), ((119863/1000000),(538353/1000000))]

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
   Bracket.fact (2,4,8) true, Bracket.fact (1,4,8) false, Bracket.fact (4,7,9) true,
   Bracket.fact (5,7,9) false, Bracket.fact (5,8,9) true, Bracket.fact (0,4,7) false,
   Bracket.fact (1,4,7) false, Bracket.fact (1,3,8) true, Bracket.fact (4,8,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(410770937817/500000000000)⟩, ⟨areaIndex (3,5,9),false,(200779623/250000000)⟩, ⟨areaIndex (2,5,9),false,(779710822893/1000000000000)⟩,
   ⟨areaIndex (1,4,9),false,(178861/200000)⟩, ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩, ⟨areaIndex (1,3,4),false,(178861/200000)⟩,
   ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩,
   ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,3,4),false,(82874830239/100000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,8,9),true,(279/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,9),true,(279/1000)⟩, ⟨areaIndex (3,8,9),true,(279/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,5,9),true,(279/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(279/1000)⟩,
   ⟨areaIndex (2,4,9),true,(279/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(279/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩,
   ⟨areaIndex (1,5,9),true,(7656407049/25000000000)⟩, ⟨areaIndex (1,4,9),true,(347/500)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(606061/1000000)⟩, ⟨areaIndex (1,3,4),true,(279/1000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩,
   ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(279/1000)⟩, ⟨areaIndex (0,5,7),true,(279/1000)⟩,
   ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,2,3),true,(175933723919/500000000000)⟩,
   ⟨areaIndex (0,1,9),true,(24816315657/250000000000)⟩, ⟨areaIndex (0,1,8),true,(93/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(21139/200000)⟩, ⟨areaIndex (0,1,3),true,(17125169761/100000000000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (410770937817/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (200779623/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (779710822893/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,3,9) false false
      [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3])] (140788110957/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,5,9) false true
      [((-1),[1, 13]), ((-1),[5, 12]), ((1),[1, 5])] (7656407049/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (606061/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (175933723919/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true true
      [((-1),[1, 13]), ((1),[0, 1]), ((-1),[0, 12])] (24816315657/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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

def relation0 : Relation := .fan (0,4,9) 8

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .fan (1,4,9) 8

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨4,0,1,5,9⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨4,0,1,8,9⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨5,2,3,8,9⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨8,0,3,4,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨9,0,4,5,7⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨9,1,4,5,7⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .six 0 3 2 5 8 9

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 1 3 4 5 7 9

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 1 4 0 3 8 9

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 4 9 0 1 3 8

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 5 9 1 2 3 7

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 7 8 0 1 4 9

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .affine (0,4,7,8)

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .affine (1,2,3,7)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (1,3,7,9)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (1,4,7,8)

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .affine (2,5,8,9)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (3,5,7,9)

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .affine (4,5,7,9)

def clause21 : Clause := [(relation21.index facts false).getD []]

def terms22 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms23 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms24 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms25 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms25 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms26 : SignedPoly := [((-10137/20000),[]), ((-1),[(0,4,9)]), ((-1),[(0,7,8)]), ((-1),[(7,8,9)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 0 9 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms27 : SignedPoly := [((-10137/20000),[]), ((-1),[(1,4,9)]), ((-1),[(1,7,8)]), ((-1),[(7,8,9)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 1 9 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms27,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation28 : Relation := .fan (0,5,7) 8

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .fan (0,5,9) 8

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .fan (1,2,3) 7

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .fan (1,2,4) 8

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .fan (1,3,4) 8

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .fan (1,5,9) 8

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .fan (2,5,9) 8

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .plucker ⟨8,1,3,4,9⟩

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .six 1 3 4 7 8 9

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .six 1 4 0 7 8 9

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .affine (1,3,4,8)

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .affine (4,7,8,9)

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .plucker ⟨5,1,2,3,8⟩

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .affine (1,5,7,8)

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .plucker ⟨1,0,2,4,9⟩

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .affine (0,5,8,9)

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .fan (0,3,5) 8

def clause44 : Clause := [(relation44.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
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
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   clause22_holds S hbox hs,
   clause23_holds S hbox hs,
   clause24_holds S hs,
   clause25_holds S hs,
   clause26_holds S hs,
   clause27_holds S hs,
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[8, 49, 15],⟨areaIndex (0,8,9),false,(508137/1000000)⟩⟩, .regular ⟨.polynomial 1,[4, 39, 16],⟨areaIndex (1,8,9),false,(104461/200000)⟩⟩,
   .regular ⟨.polynomial 2,[42, 35, 41, 36, 9],⟨areaIndex (3,5,7),true,(34843/200000)⟩⟩, .regular ⟨.polynomial 3,[61, 21, 53, 40, 11],⟨areaIndex (1,4,5),true,(26709/250000)⟩⟩,
   .regular ⟨.polynomial 4,[62, 19, 52, 42, 7],⟨areaIndex (0,4,8),true,(13143/125000)⟩⟩, .regular ⟨.polynomial 5,[39, 17, 33, 26, 7],⟨areaIndex (3,5,8),true,(58027/500000)⟩⟩,
   .regular ⟨.polynomial 6,[58, 21, 1, 25, 5],⟨areaIndex (3,4,8),true,(108793/1000000)⟩⟩, .regular ⟨.polynomial 7,[55, 20, 53, 23, 7],⟨areaIndex (0,7,9),true,(22029/200000)⟩⟩,
   .regular ⟨.polynomial 8,[45, 21, 44, 24, 8],⟨areaIndex (1,7,9),true,(11323/100000)⟩⟩, .regular ⟨.polynomial 9,[37, 60, 21, 62, 36, 61, 18],⟨areaIndex (2,8,9),true,(96141/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[23, 51, 26, 50, 28, 49, 14],⟨areaIndex (4,5,7),true,(38447/250000)⟩⟩, .regular ⟨.polynomial 11,[63, 48, 30, 69, 62, 49, 16],⟨areaIndex (0,8,9),true,(134157/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(134157/1000000)⟩, ⟨areaIndex (4,5,7),true,(38447/250000)⟩, ⟨areaIndex (2,8,9),true,(96141/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(11323/100000)⟩, ⟨areaIndex (0,7,9),true,(22029/200000)⟩, ⟨areaIndex (3,4,8),true,(108793/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(58027/500000)⟩, ⟨areaIndex (0,4,8),true,(13143/125000)⟩, ⟨areaIndex (1,4,5),true,(26709/250000)⟩,
   ⟨areaIndex (3,5,7),true,(34843/200000)⟩, ⟨areaIndex (1,8,9),false,(104461/200000)⟩, ⟨areaIndex (0,8,9),false,(508137/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[71, 27, 64, 49, 67, 34, 20],⟨areaIndex (1,3,8),true,(34361/250000)⟩⟩, .regular ⟨.polynomial 13,[57, 26, 46, 49, 52, 40, 14],⟨areaIndex (1,2,7),true,(100079/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[72, 25, 51, 59, 68, 31, 22],⟨areaIndex (1,7,8),true,(23747/250000)⟩⟩, .regular ⟨.polynomial 15,[10, 60, 32],⟨areaIndex (0,4,7),true,(36393/125000)⟩⟩,
   .regular ⟨.polynomial 16,[2, 55, 49],⟨areaIndex (1,2,3),true,(286079/1000000)⟩⟩, .regular ⟨.polynomial 17,[56, 8, 37],⟨areaIndex (1,3,9),true,(29923/100000)⟩⟩,
   .regular ⟨.polynomial 18,[56, 3, 35],⟨areaIndex (1,4,7),true,(70247/250000)⟩⟩, .regular ⟨.polynomial 19,[47, 9, 31],⟨areaIndex (2,5,9),true,(282141/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[17, 40, 33],⟨areaIndex (3,5,9),true,(72043/200000)⟩⟩, .regular ⟨.polynomial 21,[10, 37, 34],⟨areaIndex (4,5,9),true,(84947/250000)⟩⟩,
   .regular ⟨.polynomial 22,[52],⟨areaIndex (2,4,5),false,(721/1000)⟩⟩, .regular ⟨.polynomial 23,[1],⟨areaIndex (2,5,9),false,(165053/250000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(165053/250000)⟩, ⟨areaIndex (2,4,5),false,(721/1000)⟩, ⟨areaIndex (4,5,9),true,(84947/250000)⟩,
   ⟨areaIndex (3,5,9),true,(72043/200000)⟩, ⟨areaIndex (2,5,9),true,(282141/1000000)⟩, ⟨areaIndex (1,4,7),true,(70247/250000)⟩,
   ⟨areaIndex (1,3,9),true,(29923/100000)⟩, ⟨areaIndex (1,2,3),true,(286079/1000000)⟩, ⟨areaIndex (0,4,7),true,(36393/125000)⟩,
   ⟨areaIndex (1,7,8),true,(23747/250000)⟩, ⟨areaIndex (1,2,7),true,(100079/1000000)⟩, ⟨areaIndex (1,3,8),true,(34361/250000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[4],⟨areaIndex (4,5,9),false,(717859/1000000)⟩⟩, .regular ⟨.polynomial 24,[8],⟨areaIndex (1,2,5),true,(286079/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[50],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[37, 20, 22, 79, 87, 10, 70],⟨areaIndex (1,2,8),true,(2162/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[38, 21, 23, 80, 84, 67, 9],⟨areaIndex (1,7,8),true,(22819/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[39, 22, 24, 81, 83, 11, 66],⟨areaIndex (1,8,9),true,(95687/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,4, false⟩,[38, 46, 22, 14, 88, 33],⟨areaIndex (1,4,7),false,(338361/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[35, 51, 22, 70, 86, 83, 19],⟨areaIndex (0,7,8),true,(98437/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[1, 49, 3, 70, 89, 82, 79],⟨areaIndex (0,5,8),true,(118561/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,2,9, false⟩,[2, 50, 4, 71, 75, 63, 58],⟨areaIndex (2,8,9),true,(124359/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,2,5, false⟩,[37, 50, 25, 15, 8, 11, 10],⟨areaIndex (2,5,7),false,(298587/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[8, 32, 64, 68, 95, 94, 92],⟨areaIndex (0,1,7),true,(11707/100000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(11707/100000)⟩, ⟨areaIndex (2,5,7),false,(298587/500000)⟩, ⟨areaIndex (2,8,9),true,(124359/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(118561/1000000)⟩, ⟨areaIndex (0,7,8),true,(98437/1000000)⟩, ⟨areaIndex (1,4,7),false,(338361/500000)⟩,
   ⟨areaIndex (1,8,9),true,(95687/500000)⟩, ⟨areaIndex (1,7,8),true,(22819/200000)⟩, ⟨areaIndex (1,2,8),true,(2162/15625)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(286079/1000000)⟩, ⟨areaIndex (4,5,9),false,(717859/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[9, 30, 64, 68, 96, 95, 93],⟨areaIndex (0,1,8),true,(101023/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[10, 31, 65, 69, 11, 77],⟨areaIndex (1,5,8),true,(98747/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[3, 52, 64, 66, 73, 62, 61],⟨areaIndex (3,4,8),true,(60983/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[15, 51, 5, 67, 73, 18],⟨areaIndex (3,5,8),true,(297/2000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,0,4, false⟩,[15, 53, 56, 29, 90, 48],⟨areaIndex (0,4,7),false,(320021/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,1,2, false⟩,[16, 54, 57, 30, 84, 15, 83],⟨areaIndex (1,2,7),true,(14211/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,1,4, false⟩,[17, 55, 58, 31, 38, 45],⟨areaIndex (1,4,7),false,(648747/1000000)⟩⟩, .regular ⟨.polynomial 26,[11, 54],⟨areaIndex (0,4,9),true,(698287/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[15, 55],⟨areaIndex (1,4,9),true,(142789/200000)⟩⟩, .regular ⟨.polynomial 28,[12, 13, 59],⟨areaIndex (0,5,7),true,(154999/500000)⟩⟩,
   .regular ⟨.polynomial 29,[13, 34, 58],⟨areaIndex (0,5,9),true,(172859/500000)⟩⟩, .regular ⟨.polynomial 30,[5, 86, 80],⟨areaIndex (1,2,3),true,(32811/100000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(32811/100000)⟩, ⟨areaIndex (0,5,9),true,(172859/500000)⟩, ⟨areaIndex (0,5,7),true,(154999/500000)⟩,
   ⟨areaIndex (1,4,9),true,(142789/200000)⟩, ⟨areaIndex (0,4,9),true,(698287/1000000)⟩, ⟨areaIndex (1,4,7),false,(648747/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(14211/100000)⟩, ⟨areaIndex (0,4,7),false,(320021/500000)⟩, ⟨areaIndex (3,5,8),true,(297/2000)⟩,
   ⟨areaIndex (3,4,8),true,(60983/500000)⟩, ⟨areaIndex (1,5,8),true,(98747/1000000)⟩, ⟨areaIndex (0,1,8),true,(101023/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 31,[20, 86, 79],⟨areaIndex (1,2,4),true,(20273/62500)⟩⟩, .regular ⟨.polynomial 32,[36, 87, 10],⟨areaIndex (1,3,4),true,(35241/100000)⟩⟩,
   .regular ⟨.polynomial 33,[12, 20, 62],⟨areaIndex (1,5,9),true,(383121/1000000)⟩⟩, .regular ⟨.polynomial 34,[79, 17, 63],⟨areaIndex (2,5,9),true,(310359/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[110, 30, 102, 7, 60],⟨areaIndex (1,4,5),true,(29061/250000)⟩⟩, .regular ⟨.polynomial 4,[111, 68, 9, 91, 56],⟨areaIndex (0,4,8),true,(105589/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[41, 69, 92, 73, 52],⟨areaIndex (3,4,8),true,(15387/125000)⟩⟩, .regular ⟨.polynomial 7,[11, 68, 8, 71, 30],⟨areaIndex (0,7,9),true,(33813/250000)⟩⟩,
   .regular ⟨.polynomial 8,[11, 69, 5, 72, 31],⟨areaIndex (1,7,9),true,(71063/500000)⟩⟩, .regular ⟨.polynomial 10,[70, 7, 73, 97, 35, 96, 61],⟨areaIndex (4,5,7),true,(171517/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[69, 8, 73, 97, 74, 45, 62],⟨areaIndex (4,7,8),true,(4063/40000)⟩⟩, .regular ⟨.polynomial 37,[27, 14, 70, 117, 3, 97, 16],⟨areaIndex (0,8,9),true,(14287/100000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(14287/100000)⟩, ⟨areaIndex (4,7,8),true,(4063/40000)⟩, ⟨areaIndex (4,5,7),true,(171517/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(71063/500000)⟩, ⟨areaIndex (0,7,9),true,(33813/250000)⟩, ⟨areaIndex (3,4,8),true,(15387/125000)⟩,
   ⟨areaIndex (0,4,8),true,(105589/1000000)⟩, ⟨areaIndex (1,4,5),true,(29061/250000)⟩, ⟨areaIndex (2,5,9),true,(310359/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(383121/1000000)⟩, ⟨areaIndex (1,3,4),true,(35241/100000)⟩, ⟨areaIndex (1,2,4),true,(20273/62500)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 12,[119, 75, 112, 15, 23, 82, 68],⟨areaIndex (1,3,8),true,(351/2500)⟩⟩, .regular ⟨.polynomial 38,[0, 99, 6],⟨areaIndex (1,3,4),true,(22281/62500)⟩⟩,
   .regular ⟨.polynomial 18,[100, 33, 3],⟨areaIndex (1,4,7),true,(30867/100000)⟩⟩, .regular ⟨.polynomial 21,[5, 79, 76],⟨areaIndex (4,5,9),true,(357517/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[5, 80, 75],⟨areaIndex (4,8,9),true,(11503/40000)⟩⟩, .regular ⟨.polynomial 23,[1],⟨areaIndex (2,5,9),false,(642483/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[14],⟨areaIndex (4,5,9),false,(689641/1000000)⟩⟩, .regular ⟨.polynomial 24,[19],⟨areaIndex (1,2,5),true,(32811/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[78, 13, 14, 120, 32, 107, 5],⟨areaIndex (1,7,8),true,(120777/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,2, false⟩,[78, 29, 36, 121, 129, 21, 1],⟨areaIndex (1,2,8),true,(74757/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,1,9, false⟩,[29, 11, 38, 16, 124, 25, 13],⟨areaIndex (1,8,9),true,(25109/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[75, 91, 14, 110, 34, 123, 11],⟨areaIndex (0,7,8),true,(12581/125000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(12581/125000)⟩, ⟨areaIndex (1,8,9),true,(25109/125000)⟩, ⟨areaIndex (1,2,8),true,(74757/500000)⟩,
   ⟨areaIndex (1,7,8),true,(120777/1000000)⟩, ⟨areaIndex (1,2,5),true,(32811/100000)⟩, ⟨areaIndex (4,5,9),false,(689641/1000000)⟩,
   ⟨areaIndex (2,5,9),false,(642483/1000000)⟩, ⟨areaIndex (4,8,9),true,(11503/40000)⟩, ⟨areaIndex (4,5,9),true,(357517/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(30867/100000)⟩, ⟨areaIndex (1,3,4),true,(22281/62500)⟩, ⟨areaIndex (1,3,8),true,(351/2500)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[29, 13, 3, 110, 129, 122, 26],⟨areaIndex (0,5,8),true,(124107/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,2,9, false⟩,[30, 14, 4, 111, 115, 103, 98],⟨areaIndex (2,8,9),true,(127627/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,1,9, true⟩,[77, 9, 3, 112, 77],⟨areaIndex (1,8,9),false,(51373/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,3,4, false⟩,[78, 10, 4, 113, 13, 97],⟨areaIndex (3,4,8),true,(62153/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[49, 36, 104, 108, 8, 116],⟨areaIndex (1,5,8),true,(115863/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[11, 89, 3, 105, 111, 56],⟨areaIndex (3,5,8),true,(76299/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,0,4, false⟩,[11, 91, 94, 20, 128, 86],⟨areaIndex (0,4,7),false,(315109/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,1,2, false⟩,[12, 92, 95, 21, 30, 11, 121],⟨areaIndex (1,2,7),true,(31181/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,1,4, false⟩,[13, 93, 96, 22, 27, 83],⟨areaIndex (1,4,7),false,(637431/1000000)⟩⟩, .regular ⟨.polynomial 26,[9, 92],⟨areaIndex (0,4,9),true,(350249/500000)⟩⟩,
   .regular ⟨.polynomial 27,[13, 93],⟨areaIndex (1,4,9),true,(720627/1000000)⟩⟩, .regular ⟨.polynomial 28,[10, 11, 97],⟨areaIndex (0,5,7),true,(63551/200000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(63551/200000)⟩, ⟨areaIndex (1,4,9),true,(720627/1000000)⟩, ⟨areaIndex (0,4,9),true,(350249/500000)⟩,
   ⟨areaIndex (1,4,7),false,(637431/1000000)⟩, ⟨areaIndex (1,2,7),true,(31181/200000)⟩, ⟨areaIndex (0,4,7),false,(315109/500000)⟩,
   ⟨areaIndex (3,5,8),true,(76299/500000)⟩, ⟨areaIndex (1,5,8),true,(115863/1000000)⟩, ⟨areaIndex (3,4,8),true,(62153/500000)⟩,
   ⟨areaIndex (1,8,9),false,(51373/100000)⟩, ⟨areaIndex (2,8,9),true,(127627/1000000)⟩, ⟨areaIndex (0,5,8),true,(124107/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 29,[11, 24, 96],⟨areaIndex (0,5,9),true,(359977/1000000)⟩⟩, .regular ⟨.polynomial 30,[5, 124, 118],⟨areaIndex (1,2,3),true,(68381/200000)⟩⟩,
   .regular ⟨.polynomial 31,[16, 124, 117],⟨areaIndex (1,2,4),true,(167757/500000)⟩⟩, .regular ⟨.polynomial 32,[26, 125, 11],⟨areaIndex (1,3,4),true,(178853/500000)⟩⟩,
   .regular ⟨.polynomial 33,[11, 17, 100],⟨areaIndex (1,5,9),true,(81947/200000)⟩⟩, .regular ⟨.polynomial 34,[117, 15, 101],⟨areaIndex (2,5,9),true,(313627/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[148, 26, 140, 7, 98],⟨areaIndex (1,4,5),true,(119079/1000000)⟩⟩, .regular ⟨.polynomial 4,[149, 26, 9, 129, 94],⟨areaIndex (0,4,8),true,(106833/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[24, 14, 132, 120, 65],⟨areaIndex (1,5,8),true,(23469/200000)⟩⟩, .regular ⟨.polynomial 35,[32, 28, 131, 112, 18],⟨areaIndex (3,4,8),true,(129099/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[12, 107, 9, 110, 27],⟨areaIndex (0,7,9),true,(143007/1000000)⟩⟩, .regular ⟨.polynomial 8,[12, 108, 6, 111, 28],⟨areaIndex (1,7,9),true,(9527/62500)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(9527/62500)⟩, ⟨areaIndex (0,7,9),true,(143007/1000000)⟩, ⟨areaIndex (3,4,8),true,(129099/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(23469/200000)⟩, ⟨areaIndex (0,4,8),true,(106833/1000000)⟩, ⟨areaIndex (1,4,5),true,(119079/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(313627/1000000)⟩, ⟨areaIndex (1,5,9),true,(81947/200000)⟩, ⟨areaIndex (1,3,4),true,(178853/500000)⟩,
   ⟨areaIndex (1,2,4),true,(167757/500000)⟩, ⟨areaIndex (1,2,3),true,(68381/200000)⟩, ⟨areaIndex (0,5,9),true,(359977/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 10,[109, 8, 112, 136, 32, 135, 100],⟨areaIndex (4,5,7),true,(174559/1000000)⟩⟩, .regular ⟨.polynomial 36,[108, 9, 32, 136, 113, 36, 101],⟨areaIndex (4,7,8),true,(103799/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[26, 15, 109, 156, 3, 136, 17],⟨areaIndex (0,8,9),true,(150069/1000000)⟩⟩, .regular ⟨.polynomial 12,[158, 34, 151, 16, 62, 121, 107],⟨areaIndex (1,3,8),true,(71387/500000)⟩⟩,
   .regular ⟨.polynomial 38,[0, 138, 6],⟨areaIndex (1,3,4),true,(364873/1000000)⟩⟩, .regular ⟨.polynomial 41,[8, 32, 115],⟨areaIndex (1,5,7),true,(165561/500000)⟩⟩,
   .regular ⟨.polynomial 21,[5, 118, 115],⟨areaIndex (4,5,9),true,(360559/1000000)⟩⟩, .regular ⟨.polynomial 39,[5, 119, 114],⟨areaIndex (4,8,9),true,(289799/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[1],⟨areaIndex (2,5,9),false,(639441/1000000)⟩⟩, .regular ⟨.polynomial 23,[15],⟨areaIndex (4,5,9),false,(686373/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[20],⟨areaIndex (1,2,5),true,(68381/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,2, false⟩,[116, 29, 34, 159, 167, 21, 0],⟨areaIndex (1,2,8),true,(77199/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(77199/500000)⟩, ⟨areaIndex (1,2,5),true,(68381/200000)⟩, ⟨areaIndex (4,5,9),false,(686373/1000000)⟩,
   ⟨areaIndex (2,5,9),false,(639441/1000000)⟩, ⟨areaIndex (4,8,9),true,(289799/1000000)⟩, ⟨areaIndex (4,5,9),true,(360559/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(165561/500000)⟩, ⟨areaIndex (1,3,4),true,(364873/1000000)⟩, ⟨areaIndex (1,3,8),true,(71387/500000)⟩,
   ⟨areaIndex (0,8,9),true,(150069/1000000)⟩, ⟨areaIndex (4,7,8),true,(103799/1000000)⟩, ⟨areaIndex (4,5,7),true,(174559/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[117, 30, 35, 160, 72, 147, 6],⟨areaIndex (1,7,8),true,(61167/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,9, false⟩,[30, 11, 37, 17, 163, 26, 13],⟨areaIndex (1,8,9),true,(207511/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[114, 130, 14, 149, 73, 162, 11],⟨areaIndex (0,7,8),true,(101599/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[30, 13, 2, 149, 168, 161, 27],⟨areaIndex (0,5,8),true,(125791/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,2,9, false⟩,[31, 14, 3, 150, 154, 142, 137],⟨areaIndex (2,8,9),true,(16087/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,1,9, true⟩,[116, 9, 3, 151, 116],⟨areaIndex (1,8,9),false,(255753/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[87, 36, 142, 146, 7, 154],⟨areaIndex (1,5,8),true,(59833/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[10, 127, 2, 143, 149, 94],⟨areaIndex (3,5,8),true,(38331/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,0,4, false⟩,[10, 129, 132, 19, 166, 124],⟨areaIndex (0,4,7),false,(157257/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,1,2, false⟩,[11, 130, 133, 20, 30, 10, 159],⟨areaIndex (1,2,7),true,(4987/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,1,4, false⟩,[12, 131, 134, 21, 27, 121],⟨areaIndex (1,4,7),false,(635823/1000000)⟩⟩, .regular ⟨.polynomial 26,[8, 130],⟨areaIndex (0,4,9),true,(701449/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(701449/1000000)⟩, ⟨areaIndex (1,4,7),false,(635823/1000000)⟩, ⟨areaIndex (1,2,7),true,(4987/31250)⟩,
   ⟨areaIndex (0,4,7),false,(157257/250000)⟩, ⟨areaIndex (3,5,8),true,(38331/250000)⟩, ⟨areaIndex (1,5,8),true,(59833/500000)⟩,
   ⟨areaIndex (1,8,9),false,(255753/500000)⟩, ⟨areaIndex (2,8,9),true,(16087/125000)⟩, ⟨areaIndex (0,5,8),true,(125791/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(101599/1000000)⟩, ⟨areaIndex (1,8,9),true,(207511/1000000)⟩, ⟨areaIndex (1,7,8),true,(61167/500000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 27,[11, 131],⟨areaIndex (1,4,9),true,(90273/125000)⟩⟩, .regular ⟨.polynomial 28,[9, 10, 135],⟨areaIndex (0,5,7),true,(32039/100000)⟩⟩,
   .regular ⟨.polynomial 29,[10, 23, 134],⟨areaIndex (0,5,9),true,(18443/50000)⟩⟩, .regular ⟨.polynomial 30,[5, 162, 156],⟨areaIndex (1,2,3),true,(21599/62500)⟩⟩,
   .regular ⟨.polynomial 31,[16, 162, 155],⟨areaIndex (1,2,4),true,(170199/500000)⟩⟩, .regular ⟨.polynomial 33,[10, 15, 137],⟨areaIndex (1,5,9),true,(420177/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[154, 13, 138],⟨areaIndex (2,5,9),true,(39337/125000)⟩⟩, .regular ⟨.polynomial 3,[185, 24, 177, 6, 135],⟨areaIndex (1,4,5),true,(119609/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[186, 24, 8, 166, 131],⟨areaIndex (0,4,8),true,(21439/200000)⟩⟩, .regular ⟨.polynomial 40,[22, 13, 169, 157, 102],⟨areaIndex (1,5,8),true,(5997/50000)⟩⟩,
   .regular ⟨.polynomial 35,[30, 26, 168, 149, 16],⟨areaIndex (3,4,8),true,(4113/31250)⟩⟩, .regular ⟨.polynomial 7,[11, 144, 8, 147, 25],⟨areaIndex (0,7,9),true,(145021/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(145021/1000000)⟩, ⟨areaIndex (3,4,8),true,(4113/31250)⟩, ⟨areaIndex (1,5,8),true,(5997/50000)⟩,
   ⟨areaIndex (0,4,8),true,(21439/200000)⟩, ⟨areaIndex (1,4,5),true,(119609/1000000)⟩, ⟨areaIndex (2,5,9),true,(39337/125000)⟩,
   ⟨areaIndex (1,5,9),true,(420177/1000000)⟩, ⟨areaIndex (1,2,4),true,(170199/500000)⟩, ⟨areaIndex (1,2,3),true,(21599/62500)⟩,
   ⟨areaIndex (0,5,9),true,(18443/50000)⟩, ⟨areaIndex (0,5,7),true,(32039/100000)⟩, ⟨areaIndex (1,4,9),true,(90273/125000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 8,[11, 145, 6, 148, 26],⟨areaIndex (1,7,9),true,(4837/31250)⟩⟩, .regular ⟨.polynomial 10,[146, 32, 149, 173, 30, 172, 137],⟨areaIndex (4,5,7),true,(43977/250000)⟩⟩,
   .regular ⟨.polynomial 36,[145, 33, 30, 173, 150, 34, 138],⟨areaIndex (4,7,8),true,(105353/1000000)⟩⟩, .regular ⟨.polynomial 37,[24, 14, 146, 193, 3, 173, 16],⟨areaIndex (0,8,9),true,(15207/100000)⟩⟩,
   .regular ⟨.polynomial 12,[195, 32, 188, 15, 99, 158, 144],⟨areaIndex (1,3,8),true,(143371/1000000)⟩⟩, .regular ⟨.polynomial 38,[0, 175, 6],⟨areaIndex (1,3,4),true,(367987/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[8, 29, 152],⟨areaIndex (1,5,7),true,(167637/500000)⟩⟩, .regular ⟨.polynomial 21,[5, 155, 152],⟨areaIndex (4,5,9),true,(90477/250000)⟩⟩,
   .regular ⟨.polynomial 39,[5, 156, 151],⟨areaIndex (4,8,9),true,(291353/1000000)⟩⟩, .regular ⟨.polynomial 23,[1],⟨areaIndex (2,5,9),false,(159523/250000)⟩⟩,
   .regular ⟨.polynomial 23,[15],⟨areaIndex (4,5,9),false,(85663/125000)⟩⟩, .regular ⟨.polynomial 24,[19],⟨areaIndex (1,2,5),true,(21599/62500)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(21599/62500)⟩, ⟨areaIndex (4,5,9),false,(85663/125000)⟩, ⟨areaIndex (2,5,9),false,(159523/250000)⟩,
   ⟨areaIndex (4,8,9),true,(291353/1000000)⟩, ⟨areaIndex (4,5,9),true,(90477/250000)⟩, ⟨areaIndex (1,5,7),true,(167637/500000)⟩,
   ⟨areaIndex (1,3,4),true,(367987/1000000)⟩, ⟨areaIndex (1,3,8),true,(143371/1000000)⟩, ⟨areaIndex (0,8,9),true,(15207/100000)⟩,
   ⟨areaIndex (4,7,8),true,(105353/1000000)⟩, ⟨areaIndex (4,5,7),true,(43977/250000)⟩, ⟨areaIndex (1,7,9),true,(4837/31250)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,1,2, false⟩,[153, 28, 32, 196, 204, 20, 0],⟨areaIndex (1,2,8),true,(155789/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[154, 29, 33, 197, 109, 184, 6],⟨areaIndex (1,7,8),true,(122793/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,1,9, false⟩,[29, 11, 35, 17, 200, 25, 13],⟨areaIndex (1,8,9),true,(104669/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[151, 167, 14, 186, 110, 199, 11],⟨areaIndex (0,7,8),true,(101863/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[29, 13, 2, 186, 205, 198, 26],⟨areaIndex (0,5,8),true,(126259/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,2,9, false⟩,[30, 14, 3, 187, 191, 179, 174],⟨areaIndex (2,8,9),true,(128921/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,1,9, true⟩,[153, 9, 3, 188, 153],⟨areaIndex (1,8,9),false,(7968/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[124, 35, 179, 183, 7, 191],⟨areaIndex (1,5,8),true,(60281/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[10, 164, 2, 180, 186, 131],⟨areaIndex (3,5,8),true,(9603/62500)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,0,4, false⟩,[10, 166, 169, 19, 203, 161],⟨areaIndex (0,4,7),false,(628637/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,1,2, false⟩,[11, 167, 170, 20, 29, 10, 196],⟨areaIndex (1,2,7),true,(3217/20000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,1,4, false⟩,[12, 168, 171, 21, 27, 158],⟨areaIndex (1,4,7),false,(158837/250000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,4,7),false,(158837/250000)⟩, ⟨areaIndex (1,2,7),true,(3217/20000)⟩, ⟨areaIndex (0,4,7),false,(628637/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(9603/62500)⟩, ⟨areaIndex (1,5,8),true,(60281/500000)⟩, ⟨areaIndex (1,8,9),false,(7968/15625)⟩,
   ⟨areaIndex (2,8,9),true,(128921/1000000)⟩, ⟨areaIndex (0,5,8),true,(126259/1000000)⟩, ⟨areaIndex (0,7,8),true,(101863/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(104669/500000)⟩, ⟨areaIndex (1,7,8),true,(122793/1000000)⟩, ⟨areaIndex (1,2,8),true,(155789/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 26,[8, 167],⟨areaIndex (0,4,9),true,(701713/1000000)⟩⟩, .regular ⟨.polynomial 27,[11, 168],⟨areaIndex (1,4,9),true,(722643/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[9, 10, 172],⟨areaIndex (0,5,7),true,(160561/500000)⟩⟩, .regular ⟨.polynomial 29,[10, 23, 171],⟨areaIndex (0,5,9),true,(371329/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[5, 199, 193],⟨areaIndex (1,2,3),true,(6937/20000)⟩⟩, .regular ⟨.polynomial 31,[16, 199, 192],⟨areaIndex (1,2,4),true,(341789/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[10, 15, 174],⟨areaIndex (1,5,9),true,(4229/10000)⟩⟩, .regular ⟨.polynomial 34,[191, 13, 175],⟨areaIndex (2,5,9),true,(314921/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[224, 6, 222, 206, 170],⟨areaIndex (0,1,9),true,(99287/1000000)⟩⟩, .regular ⟨.polynomial 3,[223, 25, 215, 7, 173],⟨areaIndex (1,4,5),true,(119819/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[224, 25, 9, 204, 169],⟨areaIndex (0,4,8),true,(53703/500000)⟩⟩, .regular ⟨.polynomial 40,[23, 14, 207, 195, 140],⟨areaIndex (1,5,8),true,(24137/200000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(24137/200000)⟩, ⟨areaIndex (0,4,8),true,(53703/500000)⟩, ⟨areaIndex (1,4,5),true,(119819/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(99287/1000000)⟩, ⟨areaIndex (2,5,9),true,(314921/1000000)⟩, ⟨areaIndex (1,5,9),true,(4229/10000)⟩,
   ⟨areaIndex (1,2,4),true,(341789/1000000)⟩, ⟨areaIndex (1,2,3),true,(6937/20000)⟩, ⟨areaIndex (0,5,9),true,(371329/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(160561/500000)⟩, ⟨areaIndex (1,4,9),true,(722643/1000000)⟩, ⟨areaIndex (0,4,9),true,(701713/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 35,[31, 27, 206, 187, 17],⟨areaIndex (3,4,8),true,(66397/500000)⟩⟩, .regular ⟨.polynomial 7,[12, 182, 9, 185, 26],⟨areaIndex (0,7,9),true,(72809/500000)⟩⟩,
   .regular ⟨.polynomial 8,[12, 183, 7, 186, 27],⟨areaIndex (1,7,9),true,(155457/1000000)⟩⟩, .regular ⟨.polynomial 10,[184, 33, 187, 211, 31, 210, 175],⟨areaIndex (4,5,7),true,(176497/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[183, 34, 31, 211, 188, 35, 176],⟨areaIndex (4,7,8),true,(1657/15625)⟩⟩, .regular ⟨.polynomial 37,[25, 15, 184, 231, 3, 211, 17],⟨areaIndex (0,8,9),true,(38161/250000)⟩⟩,
   .regular ⟨.polynomial 12,[233, 33, 226, 16, 137, 196, 182],⟨areaIndex (1,3,8),true,(71861/500000)⟩⟩, .regular ⟨.polynomial 38,[0, 213, 6],⟨areaIndex (1,3,4),true,(92379/250000)⟩⟩,
   .regular ⟨.polynomial 41,[8, 30, 190],⟨areaIndex (1,5,7),true,(168239/500000)⟩⟩, .regular ⟨.polynomial 21,[5, 193, 190],⟨areaIndex (4,5,9),true,(362497/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[5, 194, 189],⟨areaIndex (4,8,9),true,(18253/62500)⟩⟩, .regular ⟨.polynomial 23,[1],⟨areaIndex (2,5,9),false,(637503/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(637503/1000000)⟩, ⟨areaIndex (4,8,9),true,(18253/62500)⟩, ⟨areaIndex (4,5,9),true,(362497/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(168239/500000)⟩, ⟨areaIndex (1,3,4),true,(92379/250000)⟩, ⟨areaIndex (1,3,8),true,(71861/500000)⟩,
   ⟨areaIndex (0,8,9),true,(38161/250000)⟩, ⟨areaIndex (4,7,8),true,(1657/15625)⟩, ⟨areaIndex (4,5,7),true,(176497/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(155457/1000000)⟩, ⟨areaIndex (0,7,9),true,(72809/500000)⟩, ⟨areaIndex (3,4,8),true,(66397/500000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 23,[16],⟨areaIndex (4,5,9),false,(685079/1000000)⟩⟩, .regular ⟨.polynomial 24,[20],⟨areaIndex (1,2,5),true,(6937/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,2, false⟩,[191, 29, 33, 234, 242, 21, 0],⟨areaIndex (1,2,8),true,(78119/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[192, 30, 34, 235, 147, 222, 6],⟨areaIndex (1,7,8),true,(122929/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,1,9, false⟩,[30, 11, 36, 17, 19, 26, 13],⟨areaIndex (1,8,9),true,(209891/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[189, 205, 14, 224, 148, 237, 11],⟨areaIndex (0,7,8),true,(101939/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[30, 13, 2, 224, 243, 236, 27],⟨areaIndex (0,5,8),true,(126391/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,2,9, false⟩,[31, 14, 3, 225, 229, 217, 212],⟨areaIndex (2,8,9),true,(128987/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,1,9, true⟩,[191, 9, 3, 226, 191],⟨areaIndex (1,8,9),false,(509257/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[162, 36, 217, 221, 7, 229],⟨areaIndex (1,5,8),true,(1209/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[10, 202, 2, 218, 224, 169],⟨areaIndex (3,5,8),true,(15379/100000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,0,4, false⟩,[10, 204, 207, 19, 241, 199],⟨areaIndex (0,4,7),false,(314277/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,4,7),false,(314277/500000)⟩, ⟨areaIndex (3,5,8),true,(15379/100000)⟩, ⟨areaIndex (1,5,8),true,(1209/10000)⟩,
   ⟨areaIndex (1,8,9),false,(509257/1000000)⟩, ⟨areaIndex (2,8,9),true,(128987/1000000)⟩, ⟨areaIndex (0,5,8),true,(126391/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(101939/1000000)⟩, ⟨areaIndex (1,8,9),true,(209891/1000000)⟩, ⟨areaIndex (1,7,8),true,(122929/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(78119/500000)⟩, ⟨areaIndex (1,2,5),true,(6937/20000)⟩, ⟨areaIndex (4,5,9),false,(685079/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,9), 7,1,2, false⟩,[11, 205, 208, 20, 30, 10, 234],⟨areaIndex (1,2,7),true,(161233/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,1,4, false⟩,[12, 206, 209, 21, 27, 196],⟨areaIndex (1,4,7),false,(127047/200000)⟩⟩,
   .regular ⟨.polynomial 26,[8, 205],⟨areaIndex (0,4,9),true,(701789/1000000)⟩⟩, .regular ⟨.polynomial 27,[11, 206],⟨areaIndex (1,4,9),true,(722779/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[9, 10, 210],⟨areaIndex (0,5,7),true,(32133/100000)⟩⟩, .regular ⟨.polynomial 29,[10, 23, 209],⟨areaIndex (0,5,9),true,(74407/200000)⟩⟩,
   .regular ⟨.polynomial 30,[5, 237, 231],⟨areaIndex (1,2,3),true,(347233/1000000)⟩⟩, .regular ⟨.polynomial 31,[16, 237, 230],⟨areaIndex (1,2,4),true,(171119/500000)⟩⟩,
   .regular ⟨.polynomial 33,[10, 15, 212],⟨areaIndex (1,5,9),true,(423791/1000000)⟩⟩, .regular ⟨.polynomial 34,[229, 13, 213],⟨areaIndex (2,5,9),true,(314987/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[262, 6, 260, 244, 208],⟨areaIndex (0,1,9),true,(99303/1000000)⟩⟩, .regular ⟨.polynomial 3,[261, 25, 253, 7, 211],⟨areaIndex (1,4,5),true,(3747/31250)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(3747/31250)⟩, ⟨areaIndex (0,1,9),true,(99303/1000000)⟩, ⟨areaIndex (2,5,9),true,(314987/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(423791/1000000)⟩, ⟨areaIndex (1,2,4),true,(171119/500000)⟩, ⟨areaIndex (1,2,3),true,(347233/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(74407/200000)⟩, ⟨areaIndex (0,5,7),true,(32133/100000)⟩, ⟨areaIndex (1,4,9),true,(722779/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(701789/1000000)⟩, ⟨areaIndex (1,4,7),false,(127047/200000)⟩, ⟨areaIndex (1,2,7),true,(161233/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 4,[262, 25, 9, 242, 207],⟨areaIndex (0,4,8),true,(13437/125000)⟩⟩, .regular ⟨.polynomial 40,[23, 14, 245, 233, 178],⟨areaIndex (1,5,8),true,(60477/500000)⟩⟩,
   .regular ⟨.polynomial 35,[31, 27, 244, 225, 17],⟨areaIndex (3,4,8),true,(33343/250000)⟩⟩, .regular ⟨.polynomial 7,[12, 220, 9, 223, 26],⟨areaIndex (0,7,9),true,(36443/250000)⟩⟩,
   .regular ⟨.polynomial 8,[12, 221, 7, 224, 27],⟨areaIndex (1,7,9),true,(155647/1000000)⟩⟩, .regular ⟨.polynomial 10,[222, 33, 225, 249, 31, 248, 213],⟨areaIndex (4,5,7),true,(176777/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[221, 34, 31, 249, 226, 35, 214],⟨areaIndex (4,7,8),true,(106389/1000000)⟩⟩, .regular ⟨.polynomial 37,[25, 15, 222, 269, 3, 249, 17],⟨areaIndex (0,8,9),true,(76401/500000)⟩⟩,
   .regular ⟨.polynomial 12,[271, 33, 264, 16, 175, 234, 220],⟨areaIndex (1,3,8),true,(2248/15625)⟩⟩, .regular ⟨.polynomial 38,[0, 251, 6],⟨areaIndex (1,3,4),true,(92561/250000)⟩⟩,
   .regular ⟨.polynomial 41,[8, 30, 228],⟨areaIndex (1,5,7),true,(336883/1000000)⟩⟩, .regular ⟨.polynomial 21,[5, 231, 228],⟨areaIndex (4,5,9),true,(362777/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(362777/1000000)⟩, ⟨areaIndex (1,5,7),true,(336883/1000000)⟩, ⟨areaIndex (1,3,4),true,(92561/250000)⟩,
   ⟨areaIndex (1,3,8),true,(2248/15625)⟩, ⟨areaIndex (0,8,9),true,(76401/500000)⟩, ⟨areaIndex (4,7,8),true,(106389/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(176777/1000000)⟩, ⟨areaIndex (1,7,9),true,(155647/1000000)⟩, ⟨areaIndex (0,7,9),true,(36443/250000)⟩,
   ⟨areaIndex (3,4,8),true,(33343/250000)⟩, ⟨areaIndex (1,5,8),true,(60477/500000)⟩, ⟨areaIndex (0,4,8),true,(13437/125000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 39,[5, 232, 227],⟨areaIndex (4,8,9),true,(292389/1000000)⟩⟩, .regular ⟨.polynomial 23,[1],⟨areaIndex (2,5,9),false,(637223/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[16],⟨areaIndex (4,5,9),false,(685013/1000000)⟩⟩, .regular ⟨.polynomial 24,[20],⟨areaIndex (1,2,5),true,(347233/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,2, false⟩,[229, 29, 33, 272, 280, 21, 0],⟨areaIndex (1,2,8),true,(39093/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[230, 30, 34, 273, 185, 260, 6],⟨areaIndex (1,7,8),true,(4919/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,1,9, false⟩,[30, 11, 36, 17, 19, 26, 13],⟨areaIndex (1,8,9),true,(105027/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[227, 243, 14, 262, 186, 275, 11],⟨areaIndex (0,7,8),true,(2549/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[30, 13, 2, 262, 281, 274, 27],⟨areaIndex (0,5,8),true,(31607/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,2,9, false⟩,[31, 14, 3, 263, 267, 255, 250],⟨areaIndex (2,8,9),true,(129007/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,1,9, true⟩,[229, 9, 3, 264, 229],⟨areaIndex (1,8,9),false,(127229/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[200, 36, 255, 259, 7, 267],⟨areaIndex (1,5,8),true,(121019/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(121019/1000000)⟩, ⟨areaIndex (1,8,9),false,(127229/250000)⟩, ⟨areaIndex (2,8,9),true,(129007/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(31607/250000)⟩, ⟨areaIndex (0,7,8),true,(2549/25000)⟩, ⟨areaIndex (1,8,9),true,(105027/500000)⟩,
   ⟨areaIndex (1,7,8),true,(4919/40000)⟩, ⟨areaIndex (1,2,8),true,(39093/250000)⟩, ⟨areaIndex (1,2,5),true,(347233/1000000)⟩,
   ⟨areaIndex (4,5,9),false,(685013/1000000)⟩, ⟨areaIndex (2,5,9),false,(637223/1000000)⟩, ⟨areaIndex (4,8,9),true,(292389/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[10, 240, 2, 256, 262, 207],⟨areaIndex (3,5,8),true,(76929/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,0,4, false⟩,[10, 242, 245, 19, 279, 237],⟨areaIndex (0,4,7),false,(62853/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,1,2, false⟩,[11, 243, 246, 20, 30, 10, 272],⟨areaIndex (1,2,7),true,(161353/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,1,4, false⟩,[12, 244, 247, 21, 27, 234],⟨areaIndex (1,4,7),false,(317599/500000)⟩⟩,
   .regular ⟨.polynomial 26,[8, 243],⟨areaIndex (0,4,9),true,(70181/100000)⟩⟩, .regular ⟨.polynomial 27,[11, 244],⟨areaIndex (1,4,9),true,(28913/40000)⟩⟩,
   .regular ⟨.polynomial 28,[9, 10, 248],⟨areaIndex (0,5,7),true,(80347/250000)⟩⟩, .regular ⟨.polynomial 29,[10, 23, 247],⟨areaIndex (0,5,9),true,(37223/100000)⟩⟩,
   .regular ⟨.polynomial 30,[5, 275, 269],⟨areaIndex (1,2,3),true,(347353/1000000)⟩⟩, .regular ⟨.polynomial 31,[16, 275, 268],⟨areaIndex (1,2,4),true,(85593/250000)⟩⟩,
   .regular ⟨.polynomial 33,[10, 15, 250],⟨areaIndex (1,5,9),true,(424073/1000000)⟩⟩, .regular ⟨.polynomial 34,[267, 13, 251],⟨areaIndex (2,5,9),true,(315007/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(315007/1000000)⟩, ⟨areaIndex (1,5,9),true,(424073/1000000)⟩, ⟨areaIndex (1,2,4),true,(85593/250000)⟩,
   ⟨areaIndex (1,2,3),true,(347353/1000000)⟩, ⟨areaIndex (0,5,9),true,(37223/100000)⟩, ⟨areaIndex (0,5,7),true,(80347/250000)⟩,
   ⟨areaIndex (1,4,9),true,(28913/40000)⟩, ⟨areaIndex (0,4,9),true,(70181/100000)⟩, ⟨areaIndex (1,4,7),false,(317599/500000)⟩,
   ⟨areaIndex (1,2,7),true,(161353/1000000)⟩, ⟨areaIndex (0,4,7),false,(62853/100000)⟩, ⟨areaIndex (3,5,8),true,(76929/500000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 42,[300, 6, 298, 282, 246],⟨areaIndex (0,1,9),true,(99309/1000000)⟩⟩, .regular ⟨.polynomial 3,[299, 25, 291, 7, 249],⟨areaIndex (1,4,5),true,(119943/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[300, 25, 9, 280, 245],⟨areaIndex (0,4,8),true,(53769/500000)⟩⟩, .regular ⟨.polynomial 40,[23, 14, 283, 271, 216],⟨areaIndex (1,5,8),true,(24209/200000)⟩⟩,
   .regular ⟨.polynomial 35,[31, 27, 282, 263, 17],⟨areaIndex (3,4,8),true,(33411/250000)⟩⟩, .regular ⟨.polynomial 7,[12, 258, 9, 261, 26],⟨areaIndex (0,7,9),true,(29163/200000)⟩⟩,
   .regular ⟨.polynomial 8,[12, 259, 7, 262, 27],⟨areaIndex (1,7,9),true,(155707/1000000)⟩⟩, .regular ⟨.polynomial 10,[260, 33, 263, 287, 31, 286, 251],⟨areaIndex (4,5,7),true,(17691/100000)⟩⟩,
   .regular ⟨.polynomial 36,[259, 34, 31, 287, 264, 35, 252],⟨areaIndex (4,7,8),true,(2131/20000)⟩⟩, .regular ⟨.polynomial 37,[25, 15, 260, 307, 3, 287, 17],⟨areaIndex (0,8,9),true,(152849/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[309, 33, 302, 16, 213, 272, 258],⟨areaIndex (1,3,8),true,(143943/1000000)⟩⟩, .regular ⟨.polynomial 38,[0, 289, 6],⟨areaIndex (1,3,4),true,(370587/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(370587/1000000)⟩, ⟨areaIndex (1,3,8),true,(143943/1000000)⟩, ⟨areaIndex (0,8,9),true,(152849/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(2131/20000)⟩, ⟨areaIndex (4,5,7),true,(17691/100000)⟩, ⟨areaIndex (1,7,9),true,(155707/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(29163/200000)⟩, ⟨areaIndex (3,4,8),true,(33411/250000)⟩, ⟨areaIndex (1,5,8),true,(24209/200000)⟩,
   ⟨areaIndex (0,4,8),true,(53769/500000)⟩, ⟨areaIndex (1,4,5),true,(119943/1000000)⟩, ⟨areaIndex (0,1,9),true,(99309/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 41,[8, 30, 266],⟨areaIndex (1,5,7),true,(16851/50000)⟩⟩, .regular ⟨.polynomial 21,[5, 269, 266],⟨areaIndex (4,5,9),true,(36291/100000)⟩⟩,
   .regular ⟨.polynomial 39,[5, 270, 265],⟨areaIndex (4,8,9),true,(5851/20000)⟩⟩, .regular ⟨.polynomial 23,[1],⟨areaIndex (2,5,9),false,(63709/100000)⟩⟩,
   .regular ⟨.polynomial 23,[16],⟨areaIndex (4,5,9),false,(684993/1000000)⟩⟩, .regular ⟨.polynomial 24,[20],⟨areaIndex (1,2,5),true,(347353/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,2, false⟩,[267, 29, 33, 310, 318, 21, 0],⟨areaIndex (1,2,8),true,(156413/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[268, 30, 34, 311, 223, 298, 6],⟨areaIndex (1,7,8),true,(7687/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,1,9, false⟩,[30, 11, 36, 17, 19, 26, 13],⟨areaIndex (1,8,9),true,(42021/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[265, 281, 14, 300, 224, 313, 11],⟨areaIndex (0,7,8),true,(50983/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[30, 13, 2, 300, 319, 312, 27],⟨areaIndex (0,5,8),true,(63219/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,2,9, false⟩,[31, 14, 3, 301, 305, 293, 288],⟨areaIndex (2,8,9),true,(64507/500000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(64507/500000)⟩, ⟨areaIndex (0,5,8),true,(63219/500000)⟩, ⟨areaIndex (0,7,8),true,(50983/500000)⟩,
   ⟨areaIndex (1,8,9),true,(42021/200000)⟩, ⟨areaIndex (1,7,8),true,(7687/62500)⟩, ⟨areaIndex (1,2,8),true,(156413/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(347353/1000000)⟩, ⟨areaIndex (4,5,9),false,(684993/1000000)⟩, ⟨areaIndex (2,5,9),false,(63709/100000)⟩,
   ⟨areaIndex (4,8,9),true,(5851/20000)⟩, ⟨areaIndex (4,5,9),true,(36291/100000)⟩, ⟨areaIndex (1,5,7),true,(16851/50000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,4), 8,1,9, true⟩,[267, 9, 3, 302, 267],⟨areaIndex (1,8,9),false,(101751/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[238, 36, 293, 297, 7, 305],⟨areaIndex (1,5,8),true,(24213/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[10, 278, 2, 294, 300, 245],⟨areaIndex (3,5,8),true,(15389/100000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,0,4, false⟩,[10, 280, 283, 19, 317, 275],⟨areaIndex (0,4,7),false,(628523/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,1,2, false⟩,[11, 281, 284, 20, 30, 10, 310],⟨areaIndex (1,2,7),true,(161389/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,1,4, false⟩,[12, 282, 285, 21, 27, 272],⟨areaIndex (1,4,7),false,(127037/200000)⟩⟩,
   .regular ⟨.polynomial 26,[8, 281],⟨areaIndex (0,4,9),true,(87727/125000)⟩⟩, .regular ⟨.polynomial 27,[11, 282],⟨areaIndex (1,4,9),true,(361421/500000)⟩⟩,
   .regular ⟨.polynomial 28,[9, 10, 286],⟨areaIndex (0,5,7),true,(80351/250000)⟩⟩, .regular ⟨.polynomial 29,[10, 23, 285],⟨areaIndex (0,5,9),true,(372287/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[5, 313, 307],⟨areaIndex (1,2,3),true,(347389/1000000)⟩⟩, .regular ⟨.polynomial 31,[16, 313, 306],⟨areaIndex (1,2,4),true,(342413/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(342413/1000000)⟩, ⟨areaIndex (1,2,3),true,(347389/1000000)⟩, ⟨areaIndex (0,5,9),true,(372287/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(80351/250000)⟩, ⟨areaIndex (1,4,9),true,(361421/500000)⟩, ⟨areaIndex (0,4,9),true,(87727/125000)⟩,
   ⟨areaIndex (1,4,7),false,(127037/200000)⟩, ⟨areaIndex (1,2,7),true,(161389/1000000)⟩, ⟨areaIndex (0,4,7),false,(628523/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(15389/100000)⟩, ⟨areaIndex (1,5,8),true,(24213/200000)⟩, ⟨areaIndex (1,8,9),false,(101751/200000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 33,[10, 15, 288],⟨areaIndex (1,5,9),true,(42417/100000)⟩⟩, .regular ⟨.polynomial 34,[305, 13, 289],⟨areaIndex (2,5,9),true,(157507/500000)⟩⟩,
   .regular ⟨.polynomial 42,[338, 6, 336, 320, 284],⟨areaIndex (0,1,9),true,(99311/1000000)⟩⟩, .regular ⟨.polynomial 3,[337, 25, 329, 7, 287],⟨areaIndex (1,4,5),true,(2999/25000)⟩⟩,
   .regular ⟨.polynomial 4,[338, 25, 9, 318, 283],⟨areaIndex (0,4,8),true,(53779/500000)⟩⟩, .regular ⟨.polynomial 40,[23, 14, 321, 309, 254],⟨areaIndex (1,5,8),true,(60539/500000)⟩⟩,
   .regular ⟨.polynomial 35,[31, 27, 320, 301, 17],⟨areaIndex (3,4,8),true,(33443/250000)⟩⟩, .regular ⟨.polynomial 7,[12, 296, 9, 299, 26],⟨areaIndex (0,7,9),true,(36457/250000)⟩⟩,
   .regular ⟨.polynomial 8,[12, 297, 7, 300, 27],⟨areaIndex (1,7,9),true,(155727/1000000)⟩⟩, .regular ⟨.polynomial 10,[298, 33, 301, 325, 31, 324, 289],⟨areaIndex (4,5,7),true,(176973/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[297, 34, 31, 325, 302, 35, 290],⟨areaIndex (4,7,8),true,(53313/500000)⟩⟩, .regular ⟨.polynomial 37,[25, 15, 298, 345, 3, 325, 17],⟨areaIndex (0,8,9),true,(4777/31250)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(4777/31250)⟩, ⟨areaIndex (4,7,8),true,(53313/500000)⟩, ⟨areaIndex (4,5,7),true,(176973/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(155727/1000000)⟩, ⟨areaIndex (0,7,9),true,(36457/250000)⟩, ⟨areaIndex (3,4,8),true,(33443/250000)⟩,
   ⟨areaIndex (1,5,8),true,(60539/500000)⟩, ⟨areaIndex (0,4,8),true,(53779/500000)⟩, ⟨areaIndex (1,4,5),true,(2999/25000)⟩,
   ⟨areaIndex (0,1,9),true,(99311/1000000)⟩, ⟨areaIndex (2,5,9),true,(157507/500000)⟩, ⟨areaIndex (1,5,9),true,(42417/100000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 12,[347, 33, 340, 16, 251, 310, 296],⟨areaIndex (1,3,8),true,(17997/125000)⟩⟩, .regular ⟨.polynomial 43,[26, 1, 301],⟨areaIndex (0,5,9),true,(186151/500000)⟩⟩,
   .regular ⟨.polynomial 38,[1, 328, 7],⟨areaIndex (1,3,4),true,(92687/250000)⟩⟩, .regular ⟨.polynomial 41,[9, 31, 305],⟨areaIndex (1,5,7),true,(33707/100000)⟩⟩,
   .regular ⟨.polynomial 21,[6, 308, 305],⟨areaIndex (4,5,9),true,(362973/1000000)⟩⟩, .regular ⟨.polynomial 39,[6, 309, 304],⟨areaIndex (4,8,9),true,(146313/500000)⟩⟩,
   .regular ⟨.polynomial 23,[1],⟨areaIndex (2,5,9),false,(637027/1000000)⟩⟩, .regular ⟨.polynomial 23,[17],⟨areaIndex (4,5,9),false,(342493/500000)⟩⟩,
   .regular ⟨.polynomial 24,[21],⟨areaIndex (1,2,5),true,(347389/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,2, false⟩,[306, 30, 34, 349, 357, 22, 0],⟨areaIndex (1,2,8),true,(19553/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[307, 31, 35, 350, 262, 337, 6],⟨areaIndex (1,7,8),true,(61499/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,9, false⟩,[31, 12, 37, 18, 20, 27, 14],⟨areaIndex (1,8,9),true,(210121/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(210121/1000000)⟩, ⟨areaIndex (1,7,8),true,(61499/500000)⟩, ⟨areaIndex (1,2,8),true,(19553/125000)⟩,
   ⟨areaIndex (1,2,5),true,(347389/1000000)⟩, ⟨areaIndex (4,5,9),false,(342493/500000)⟩, ⟨areaIndex (2,5,9),false,(637027/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(146313/500000)⟩, ⟨areaIndex (4,5,9),true,(362973/1000000)⟩, ⟨areaIndex (1,5,7),true,(33707/100000)⟩,
   ⟨areaIndex (1,3,4),true,(92687/250000)⟩, ⟨areaIndex (0,5,9),true,(186151/500000)⟩, ⟨areaIndex (1,3,8),true,(17997/125000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[304, 320, 15, 339, 263, 352, 12],⟨areaIndex (0,7,8),true,(6373/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[31, 14, 2, 339, 358, 351, 28],⟨areaIndex (0,5,8),true,(126441/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,2,9, false⟩,[32, 15, 3, 340, 344, 332, 327],⟨areaIndex (2,8,9),true,(129017/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,4, true⟩,[306, 9, 3, 341, 361, 32],⟨areaIndex (0,4,8),true,(107567/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[277, 37, 332, 336, 7, 344],⟨areaIndex (1,5,8),true,(30271/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[10, 317, 2, 333, 339, 284],⟨areaIndex (3,5,8),true,(30781/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,0,4, false⟩,[10, 319, 322, 20, 356, 314],⟨areaIndex (0,4,7),false,(15713/25000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,0,9, false⟩,[11, 320, 323, 21, 36, 17],⟨areaIndex (0,7,9),true,(18229/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,1,2, false⟩,[12, 321, 324, 22, 32, 11, 350],⟨areaIndex (1,2,7),true,(807/5000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,1,4, false⟩,[13, 322, 325, 23, 29, 312],⟨areaIndex (1,4,7),false,(31759/50000)⟩⟩,
   .regular ⟨.polynomial 26,[9, 321],⟨areaIndex (0,4,9),true,(350909/500000)⟩⟩, .regular ⟨.polynomial 27,[12, 322],⟨areaIndex (1,4,9),true,(22589/31250)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(22589/31250)⟩, ⟨areaIndex (0,4,9),true,(350909/500000)⟩, ⟨areaIndex (1,4,7),false,(31759/50000)⟩,
   ⟨areaIndex (1,2,7),true,(807/5000)⟩, ⟨areaIndex (0,7,9),true,(18229/125000)⟩, ⟨areaIndex (0,4,7),false,(15713/25000)⟩,
   ⟨areaIndex (3,5,8),true,(30781/200000)⟩, ⟨areaIndex (1,5,8),true,(30271/250000)⟩, ⟨areaIndex (0,4,8),true,(107567/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(129017/1000000)⟩, ⟨areaIndex (0,5,8),true,(126441/1000000)⟩, ⟨areaIndex (0,7,8),true,(6373/62500)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 28,[10, 11, 326],⟨areaIndex (0,5,7),true,(321409/1000000)⟩⟩, .regular ⟨.polynomial 30,[4, 352, 346],⟨areaIndex (1,2,3),true,(1737/5000)⟩⟩,
   .regular ⟨.polynomial 31,[16, 352, 345],⟨areaIndex (1,2,4),true,(42803/125000)⟩⟩, .regular ⟨.polynomial 33,[10, 15, 327],⟨areaIndex (1,5,9),true,(84841/200000)⟩⟩,
   .regular ⟨.polynomial 34,[344, 13, 328],⟨areaIndex (2,5,9),true,(315017/1000000)⟩⟩, .regular ⟨.polynomial 42,[377, 5, 375, 359, 323],⟨areaIndex (0,1,9),true,(6207/62500)⟩⟩,
   .regular ⟨.polynomial 3,[376, 25, 368, 6, 326],⟨areaIndex (1,4,5),true,(119969/1000000)⟩⟩, .regular ⟨.polynomial 40,[22, 13, 359, 347, 292],⟨areaIndex (1,5,8),true,(121089/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[8, 333, 4, 336, 24],⟨areaIndex (1,7,9),true,(77867/500000)⟩⟩, .regular ⟨.polynomial 10,[334, 30, 337, 361, 28, 360, 325],⟨areaIndex (4,5,7),true,(177003/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[333, 31, 28, 361, 338, 33, 326],⟨areaIndex (4,7,8),true,(106661/1000000)⟩⟩, .regular ⟨.polynomial 37,[22, 11, 334, 381, 15, 361, 13],⟨areaIndex (0,8,9),true,(152869/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(152869/1000000)⟩, ⟨areaIndex (4,7,8),true,(106661/1000000)⟩, ⟨areaIndex (4,5,7),true,(177003/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(77867/500000)⟩, ⟨areaIndex (1,5,8),true,(121089/1000000)⟩, ⟨areaIndex (1,4,5),true,(119969/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(6207/62500)⟩, ⟨areaIndex (2,5,9),true,(315017/1000000)⟩, ⟨areaIndex (1,5,9),true,(84841/200000)⟩,
   ⟨areaIndex (1,2,4),true,(42803/125000)⟩, ⟨areaIndex (1,2,3),true,(1737/5000)⟩, ⟨areaIndex (0,5,7),true,(321409/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 43,[22, 0, 336],⟨areaIndex (0,5,9),true,(37231/100000)⟩⟩, .regular ⟨.polynomial 41,[5, 26, 339],⟨areaIndex (1,5,7),true,(337087/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[4, 342, 339],⟨areaIndex (4,5,9),true,(363003/1000000)⟩⟩, .regular ⟨.polynomial 23,[0],⟨areaIndex (2,5,9),false,(636997/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[11],⟨areaIndex (4,5,9),false,(684983/1000000)⟩⟩, .regular ⟨.polynomial 24,[15],⟨areaIndex (1,2,5),true,(1737/5000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[339, 24, 28, 382, 294, 369, 4],⟨areaIndex (1,7,8),true,(123/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,9, false⟩,[24, 8, 30, 27, 13, 19, 10],⟨areaIndex (1,8,9),true,(210127/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[336, 352, 11, 371, 295, 384, 8],⟨areaIndex (0,7,8),true,(101969/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[23, 10, 2, 371, 390, 383, 20],⟨areaIndex (0,5,8),true,(63221/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,2,9, false⟩,[24, 11, 3, 372, 376, 364, 359],⟨areaIndex (2,8,9),true,(64509/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[308, 29, 363, 367, 5, 375],⟨areaIndex (1,5,8),true,(121091/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(121091/1000000)⟩, ⟨areaIndex (2,8,9),true,(64509/500000)⟩, ⟨areaIndex (0,5,8),true,(63221/500000)⟩,
   ⟨areaIndex (0,7,8),true,(101969/1000000)⟩, ⟨areaIndex (1,8,9),true,(210127/1000000)⟩, ⟨areaIndex (1,7,8),true,(123/1000)⟩,
   ⟨areaIndex (1,2,5),true,(1737/5000)⟩, ⟨areaIndex (4,5,9),false,(684983/1000000)⟩, ⟨areaIndex (2,5,9),false,(636997/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(363003/1000000)⟩, ⟨areaIndex (1,5,7),true,(337087/1000000)⟩, ⟨areaIndex (0,5,9),true,(37231/100000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[8, 348, 1, 364, 370, 315],⟨areaIndex (3,5,8),true,(19239/125000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,0,9, false⟩,[8, 350, 353, 15, 26, 12],⟨areaIndex (0,7,9),true,(72917/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,1,2, false⟩,[9, 351, 354, 16, 23, 8, 380],⟨areaIndex (1,2,7),true,(40351/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,1,4, false⟩,[10, 352, 355, 17, 20, 342],⟨areaIndex (1,4,7),false,(317589/500000)⟩⟩,
   .regular ⟨.polynomial 27,[9, 351],⟨areaIndex (1,4,9),true,(14457/20000)⟩⟩, .regular ⟨.polynomial 44,[393, 7, 4],⟨areaIndex (0,3,5),true,(186677/500000)⟩⟩,
   .regular ⟨.polynomial 30,[3, 381, 375],⟨areaIndex (1,2,3),true,(86851/250000)⟩⟩, .regular ⟨.polynomial 33,[7, 11, 355],⟨areaIndex (1,5,9),true,(212109/500000)⟩⟩,
   .regular ⟨.polynomial 8,[3, 357, 0, 360, 15],⟨areaIndex (1,7,9),true,(155737/1000000)⟩⟩, .regular ⟨.polynomial 37,[12, 4, 356, 403, 7, 383, 5],⟨areaIndex (0,8,9),true,(152871/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[12, 0, 358],⟨areaIndex (0,5,9),true,(372313/1000000)⟩⟩, .regular ⟨.polynomial 17,[386, 2, 367],⟨areaIndex (1,3,9),true,(341737/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(341737/1000000)⟩, ⟨areaIndex (0,5,9),true,(372313/1000000)⟩, ⟨areaIndex (0,8,9),true,(152871/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(155737/1000000)⟩, ⟨areaIndex (1,5,9),true,(212109/500000)⟩, ⟨areaIndex (1,2,3),true,(86851/250000)⟩,
   ⟨areaIndex (0,3,5),true,(186677/500000)⟩, ⟨areaIndex (1,4,9),true,(14457/20000)⟩, ⟨areaIndex (1,4,7),false,(317589/500000)⟩,
   ⟨areaIndex (1,2,7),true,(40351/250000)⟩, ⟨areaIndex (0,7,9),true,(72917/500000)⟩, ⟨areaIndex (3,5,8),true,(19239/125000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(186677/500000)⟩, ⟨areaIndex (0,5,9),true,(372313/1000000)⟩, ⟨areaIndex (0,7,9),true,(72917/500000)⟩,
   ⟨areaIndex (1,2,3),true,(86851/250000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(341737/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(14457/20000)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩]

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
  have hsub : exported.all (state28.contains) = true := by decide +kernel
  intro e he
  exact hb29 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmmmpmpmpStage0
