module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage SE_HA/rmpmmmpmpmp-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmmmpmpmpStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(313323/500000)), ((21139/200000),(201211/500000)), ((6109/12500),(881577/1000000)), ((606061/1000000),(907/1000)), ((21139/200000),(435991/500000)), ((606061/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((93563/200000),(881851/1000000)), ((26327/100000),(683183/1000000)), ((39739/200000),(645551/1000000)), ((77367/250000),(203149/250000)), ((165709/200000),(1)), ((119863/1000000),(4199/8000))]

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
  [⟨areaIndex (4,5,9),false,(204473726109/250000000000)⟩, ⟨areaIndex (3,5,9),false,(160616463/200000000)⟩, ⟨areaIndex (2,5,9),false,(76779691/100000000)⟩,
   ⟨areaIndex (1,4,9),false,(178861/200000)⟩, ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩, ⟨areaIndex (1,3,4),false,(178861/200000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(82874830239/100000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(279/1000)⟩,
   ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(279/1000)⟩,
   ⟨areaIndex (3,8,9),true,(279/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(279/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩,
   ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(279/1000)⟩, ⟨areaIndex (2,4,9),true,(279/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,8),true,(279/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,5,9),true,(306492039689/1000000000000)⟩, ⟨areaIndex (1,4,9),true,(347/500)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(606061/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(279/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩,
   ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(279/1000)⟩,
   ⟨areaIndex (0,5,7),true,(279/1000)⟩, ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,2,3),true,(2234235541/6250000000)⟩, ⟨areaIndex (0,1,9),true,(19862377867/200000000000)⟩, ⟨areaIndex (0,1,8),true,(93/1000)⟩,
   ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(21139/200000)⟩,
   ⟨areaIndex (0,1,3),true,(17125169761/100000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (204473726109/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (160616463/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (76779691/100000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,5,9) false true
      [((-1),[1, 13]), ((-1),[5, 12]), ((1),[1, 5])] (306492039689/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (2234235541/6250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true true
      [((-1),[1, 13]), ((1),[0, 1]), ((-1),[0, 12])] (19862377867/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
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

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41]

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
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[7, 50, 14],⟨areaIndex (0,8,9),false,(508137/1000000)⟩⟩, .regular ⟨.polynomial 1,[4, 40, 15],⟨areaIndex (1,8,9),false,(104461/200000)⟩⟩,
   .regular ⟨.polynomial 2,[43, 36, 42, 37, 8],⟨areaIndex (3,5,7),true,(34843/200000)⟩⟩, .regular ⟨.polynomial 3,[62, 20, 54, 41, 10],⟨areaIndex (1,4,5),true,(26709/250000)⟩⟩,
   .regular ⟨.polynomial 4,[63, 18, 53, 43, 7],⟨areaIndex (0,4,8),true,(13143/125000)⟩⟩, .regular ⟨.polynomial 5,[40, 16, 32, 25, 7],⟨areaIndex (3,5,8),true,(23571/200000)⟩⟩,
   .regular ⟨.polynomial 6,[59, 20, 1, 24, 5],⟨areaIndex (3,4,8),true,(108793/1000000)⟩⟩, .regular ⟨.polynomial 7,[56, 19, 54, 22, 7],⟨areaIndex (0,7,9),true,(27659/250000)⟩⟩,
   .regular ⟨.polynomial 8,[46, 20, 45, 23, 8],⟨areaIndex (1,7,9),true,(56881/500000)⟩⟩, .regular ⟨.polynomial 9,[36, 61, 20, 63, 35, 62, 17],⟨areaIndex (2,8,9),true,(48367/500000)⟩⟩,
   .regular ⟨.polynomial 10,[22, 52, 25, 51, 27, 50, 14],⟨areaIndex (4,5,7),true,(38447/250000)⟩⟩, .regular ⟨.polynomial 11,[64, 49, 29, 70, 63, 50, 16],⟨areaIndex (0,8,9),true,(134157/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(134157/1000000)⟩, ⟨areaIndex (4,5,7),true,(38447/250000)⟩, ⟨areaIndex (2,8,9),true,(48367/500000)⟩,
   ⟨areaIndex (1,7,9),true,(56881/500000)⟩, ⟨areaIndex (0,7,9),true,(27659/250000)⟩, ⟨areaIndex (3,4,8),true,(108793/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(23571/200000)⟩, ⟨areaIndex (0,4,8),true,(13143/125000)⟩, ⟨areaIndex (1,4,5),true,(26709/250000)⟩,
   ⟨areaIndex (3,5,7),true,(34843/200000)⟩, ⟨areaIndex (1,8,9),false,(104461/200000)⟩, ⟨areaIndex (0,8,9),false,(508137/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[72, 26, 65, 50, 68, 33, 19],⟨areaIndex (1,3,8),true,(34361/250000)⟩⟩, .regular ⟨.polynomial 13,[58, 25, 47, 50, 53, 39, 14],⟨areaIndex (1,2,7),true,(100111/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[73, 24, 52, 60, 69, 30, 21],⟨areaIndex (1,7,8),true,(94993/1000000)⟩⟩, .regular ⟨.polynomial 15,[10, 61, 31],⟨areaIndex (0,4,7),true,(36393/125000)⟩⟩,
   .regular ⟨.polynomial 16,[2, 56, 50],⟨areaIndex (1,2,3),true,(286111/1000000)⟩⟩, .regular ⟨.polynomial 17,[57, 8, 36],⟨areaIndex (1,3,9),true,(149881/500000)⟩⟩,
   .regular ⟨.polynomial 18,[57, 3, 34],⟨areaIndex (1,4,7),true,(280993/1000000)⟩⟩, .regular ⟨.polynomial 19,[46, 9, 30],⟨areaIndex (2,5,9),true,(141367/500000)⟩⟩,
   .regular ⟨.polynomial 20,[17, 39, 32],⟨areaIndex (3,5,9),true,(72043/200000)⟩⟩, .regular ⟨.polynomial 21,[10, 36, 33],⟨areaIndex (4,5,9),true,(84947/250000)⟩⟩,
   .regular ⟨.polynomial 22,[51],⟨areaIndex (2,4,5),false,(721/1000)⟩⟩, .regular ⟨.polynomial 23,[1],⟨areaIndex (2,5,9),false,(165053/250000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(165053/250000)⟩, ⟨areaIndex (2,4,5),false,(721/1000)⟩, ⟨areaIndex (4,5,9),true,(84947/250000)⟩,
   ⟨areaIndex (3,5,9),true,(72043/200000)⟩, ⟨areaIndex (2,5,9),true,(141367/500000)⟩, ⟨areaIndex (1,4,7),true,(280993/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(149881/500000)⟩, ⟨areaIndex (1,2,3),true,(286111/1000000)⟩, ⟨areaIndex (0,4,7),true,(36393/125000)⟩,
   ⟨areaIndex (1,7,8),true,(94993/1000000)⟩, ⟨areaIndex (1,2,7),true,(100111/1000000)⟩, ⟨areaIndex (1,3,8),true,(34361/250000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[4],⟨areaIndex (4,5,9),false,(358633/500000)⟩⟩, .regular ⟨.polynomial 24,[8],⟨areaIndex (1,2,5),true,(286111/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[49],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[36, 20, 22, 80, 88, 10, 71],⟨areaIndex (1,2,8),true,(34593/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[37, 21, 23, 81, 85, 68, 9],⟨areaIndex (1,7,8),true,(7131/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[38, 22, 24, 82, 84, 11, 67],⟨areaIndex (1,8,9),true,(191477/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,4, false⟩,[37, 45, 22, 14, 89, 33],⟨areaIndex (1,4,7),false,(676223/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[35, 50, 22, 71, 87, 84, 19],⟨areaIndex (0,7,8),true,(98437/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[1, 48, 3, 71, 90, 83, 80],⟨areaIndex (0,5,8),true,(5929/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,2,9, false⟩,[2, 49, 4, 72, 76, 62, 57],⟨areaIndex (2,8,9),true,(62191/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,2,5, false⟩,[37, 49, 25, 15, 8, 11, 10],⟨areaIndex (2,5,7),false,(59717/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[8, 32, 63, 69, 96, 95, 93],⟨areaIndex (0,1,7),true,(11707/100000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(11707/100000)⟩, ⟨areaIndex (2,5,7),false,(59717/100000)⟩, ⟨areaIndex (2,8,9),true,(62191/500000)⟩,
   ⟨areaIndex (0,5,8),true,(5929/50000)⟩, ⟨areaIndex (0,7,8),true,(98437/1000000)⟩, ⟨areaIndex (1,4,7),false,(676223/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(191477/1000000)⟩, ⟨areaIndex (1,7,8),true,(7131/62500)⟩, ⟨areaIndex (1,2,8),true,(34593/250000)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(286111/1000000)⟩, ⟨areaIndex (4,5,9),false,(358633/500000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[9, 30, 63, 69, 97, 96, 94],⟨areaIndex (0,1,8),true,(101023/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[10, 31, 64, 70, 11, 78],⟨areaIndex (1,5,8),true,(2483/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[3, 51, 63, 65, 74, 61, 60],⟨areaIndex (3,4,8),true,(60983/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[15, 50, 5, 66, 74, 18],⟨areaIndex (3,5,8),true,(297/2000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,0,4, false⟩,[15, 52, 55, 29, 91, 47],⟨areaIndex (0,4,7),false,(159961/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,1,2, false⟩,[16, 53, 56, 30, 85, 15, 84],⟨areaIndex (1,2,7),true,(28431/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,1,4, false⟩,[17, 54, 57, 31, 38, 45],⟨areaIndex (1,4,7),false,(20267/31250)⟩⟩, .regular ⟨.polynomial 26,[11, 53],⟨areaIndex (0,4,9),true,(698287/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[15, 54],⟨areaIndex (1,4,9),true,(356973/500000)⟩⟩, .regular ⟨.polynomial 28,[12, 13, 58],⟨areaIndex (0,5,7),true,(310017/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[13, 34, 57],⟨areaIndex (0,5,9),true,(345737/1000000)⟩⟩, .regular ⟨.polynomial 30,[5, 87, 81],⟨areaIndex (1,2,3),true,(65631/200000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(65631/200000)⟩, ⟨areaIndex (0,5,9),true,(345737/1000000)⟩, ⟨areaIndex (0,5,7),true,(310017/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(356973/500000)⟩, ⟨areaIndex (0,4,9),true,(698287/1000000)⟩, ⟨areaIndex (1,4,7),false,(20267/31250)⟩,
   ⟨areaIndex (1,2,7),true,(28431/200000)⟩, ⟨areaIndex (0,4,7),false,(159961/250000)⟩, ⟨areaIndex (3,5,8),true,(297/2000)⟩,
   ⟨areaIndex (3,4,8),true,(60983/500000)⟩, ⟨areaIndex (1,5,8),true,(2483/25000)⟩, ⟨areaIndex (0,1,8),true,(101023/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 31,[20, 87, 78],⟨areaIndex (1,2,4),true,(81093/250000)⟩⟩, .regular ⟨.polynomial 32,[36, 88, 10],⟨areaIndex (1,3,4),true,(35241/100000)⟩⟩,
   .regular ⟨.polynomial 33,[12, 20, 61],⟨areaIndex (1,5,9),true,(383797/1000000)⟩⟩, .regular ⟨.polynomial 34,[78, 17, 62],⟨areaIndex (2,5,9),true,(155191/500000)⟩⟩,
   .regular ⟨.polynomial 3,[111, 30, 103, 7, 59],⟨areaIndex (1,4,5),true,(29061/250000)⟩⟩, .regular ⟨.polynomial 4,[112, 67, 9, 92, 56],⟨areaIndex (0,4,8),true,(105589/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[41, 68, 93, 72, 52],⟨areaIndex (3,4,8),true,(15387/125000)⟩⟩, .regular ⟨.polynomial 7,[11, 67, 8, 70, 30],⟨areaIndex (0,7,9),true,(135367/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[11, 68, 5, 71, 31],⟨areaIndex (1,7,9),true,(35583/250000)⟩⟩, .regular ⟨.polynomial 10,[69, 7, 72, 98, 35, 97, 61],⟨areaIndex (4,5,7),true,(171517/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[68, 8, 72, 98, 73, 45, 62],⟨areaIndex (4,7,8),true,(4063/40000)⟩⟩, .regular ⟨.polynomial 37,[27, 14, 69, 118, 3, 98, 16],⟨areaIndex (0,8,9),true,(142931/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(142931/1000000)⟩, ⟨areaIndex (4,7,8),true,(4063/40000)⟩, ⟨areaIndex (4,5,7),true,(171517/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(35583/250000)⟩, ⟨areaIndex (0,7,9),true,(135367/1000000)⟩, ⟨areaIndex (3,4,8),true,(15387/125000)⟩,
   ⟨areaIndex (0,4,8),true,(105589/1000000)⟩, ⟨areaIndex (1,4,5),true,(29061/250000)⟩, ⟨areaIndex (2,5,9),true,(155191/500000)⟩,
   ⟨areaIndex (1,5,9),true,(383797/1000000)⟩, ⟨areaIndex (1,3,4),true,(35241/100000)⟩, ⟨areaIndex (1,2,4),true,(81093/250000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 12,[120, 74, 113, 15, 23, 81, 67],⟨areaIndex (1,3,8),true,(351/2500)⟩⟩, .regular ⟨.polynomial 38,[0, 100, 6],⟨areaIndex (1,3,4),true,(22281/62500)⟩⟩,
   .regular ⟨.polynomial 18,[101, 33, 3],⟨areaIndex (1,4,7),true,(308671/1000000)⟩⟩, .regular ⟨.polynomial 21,[5, 78, 75],⟨areaIndex (4,5,9),true,(357517/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[5, 79, 74],⟨areaIndex (4,8,9),true,(11503/40000)⟩⟩, .regular ⟨.polynomial 23,[1],⟨areaIndex (2,5,9),false,(642483/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[14],⟨areaIndex (4,5,9),false,(344809/500000)⟩⟩, .regular ⟨.polynomial 24,[19],⟨areaIndex (1,2,5),true,(65631/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[77, 13, 14, 121, 32, 108, 5],⟨areaIndex (1,7,8),true,(120777/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,2, false⟩,[77, 29, 36, 122, 130, 21, 1],⟨areaIndex (1,2,8),true,(149529/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,1,9, false⟩,[29, 11, 38, 16, 125, 25, 13],⟨areaIndex (1,8,9),true,(200969/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[75, 90, 14, 111, 34, 124, 11],⟨areaIndex (0,7,8),true,(6291/62500)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(6291/62500)⟩, ⟨areaIndex (1,8,9),true,(200969/1000000)⟩, ⟨areaIndex (1,2,8),true,(149529/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(120777/1000000)⟩, ⟨areaIndex (1,2,5),true,(65631/200000)⟩, ⟨areaIndex (4,5,9),false,(344809/500000)⟩,
   ⟨areaIndex (2,5,9),false,(642483/1000000)⟩, ⟨areaIndex (4,8,9),true,(11503/40000)⟩, ⟨areaIndex (4,5,9),true,(357517/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(308671/1000000)⟩, ⟨areaIndex (1,3,4),true,(22281/62500)⟩, ⟨areaIndex (1,3,8),true,(351/2500)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[29, 13, 3, 111, 130, 123, 26],⟨areaIndex (0,5,8),true,(124119/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,2,9, false⟩,[30, 14, 4, 112, 116, 102, 97],⟨areaIndex (2,8,9),true,(63819/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,1,9, true⟩,[77, 9, 3, 113, 77],⟨areaIndex (1,8,9),false,(51373/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,3,4, false⟩,[78, 10, 4, 114, 13, 96],⟨areaIndex (3,4,8),true,(62153/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[49, 36, 103, 109, 8, 117],⟨areaIndex (1,5,8),true,(11587/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[11, 88, 3, 104, 112, 56],⟨areaIndex (3,5,8),true,(76299/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,0,4, false⟩,[11, 90, 93, 20, 129, 85],⟨areaIndex (0,4,7),false,(63021/100000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,1,2, false⟩,[12, 91, 94, 21, 30, 11, 122],⟨areaIndex (1,2,7),true,(77957/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,1,4, false⟩,[13, 92, 95, 22, 27, 83],⟨areaIndex (1,4,7),false,(318711/500000)⟩⟩, .regular ⟨.polynomial 26,[9, 91],⟨areaIndex (0,4,9),true,(350253/500000)⟩⟩,
   .regular ⟨.polynomial 27,[13, 92],⟨areaIndex (1,4,9),true,(720627/1000000)⟩⟩, .regular ⟨.polynomial 28,[10, 11, 96],⟨areaIndex (0,5,7),true,(12711/40000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(12711/40000)⟩, ⟨areaIndex (1,4,9),true,(720627/1000000)⟩, ⟨areaIndex (0,4,9),true,(350253/500000)⟩,
   ⟨areaIndex (1,4,7),false,(318711/500000)⟩, ⟨areaIndex (1,2,7),true,(77957/500000)⟩, ⟨areaIndex (0,4,7),false,(63021/100000)⟩,
   ⟨areaIndex (3,5,8),true,(76299/500000)⟩, ⟨areaIndex (1,5,8),true,(11587/100000)⟩, ⟨areaIndex (3,4,8),true,(62153/500000)⟩,
   ⟨areaIndex (1,8,9),false,(51373/100000)⟩, ⟨areaIndex (2,8,9),true,(63819/500000)⟩, ⟨areaIndex (0,5,8),true,(124119/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 29,[11, 24, 95],⟨areaIndex (0,5,9),true,(7201/20000)⟩⟩, .regular ⟨.polynomial 30,[5, 125, 119],⟨areaIndex (1,2,3),true,(170957/500000)⟩⟩,
   .regular ⟨.polynomial 31,[16, 125, 116],⟨areaIndex (1,2,4),true,(335529/1000000)⟩⟩, .regular ⟨.polynomial 32,[26, 126, 11],⟨areaIndex (1,3,4),true,(178853/500000)⟩⟩,
   .regular ⟨.polynomial 33,[11, 17, 99],⟨areaIndex (1,5,9),true,(409839/1000000)⟩⟩, .regular ⟨.polynomial 34,[116, 15, 100],⟨areaIndex (2,5,9),true,(156819/500000)⟩⟩,
   .regular ⟨.polynomial 3,[149, 26, 141, 7, 97],⟨areaIndex (1,4,5),true,(119079/1000000)⟩⟩, .regular ⟨.polynomial 4,[150, 26, 9, 130, 94],⟨areaIndex (0,4,8),true,(53417/500000)⟩⟩,
   .regular ⟨.polynomial 40,[24, 14, 133, 119, 65],⟨areaIndex (1,5,8),true,(117353/1000000)⟩⟩, .regular ⟨.polynomial 35,[32, 28, 132, 111, 18],⟨areaIndex (3,4,8),true,(129099/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[12, 106, 9, 109, 27],⟨areaIndex (0,7,9),true,(143023/1000000)⟩⟩, .regular ⟨.polynomial 8,[12, 107, 6, 110, 28],⟨areaIndex (1,7,9),true,(152451/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(152451/1000000)⟩, ⟨areaIndex (0,7,9),true,(143023/1000000)⟩, ⟨areaIndex (3,4,8),true,(129099/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(117353/1000000)⟩, ⟨areaIndex (0,4,8),true,(53417/500000)⟩, ⟨areaIndex (1,4,5),true,(119079/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(156819/500000)⟩, ⟨areaIndex (1,5,9),true,(409839/1000000)⟩, ⟨areaIndex (1,3,4),true,(178853/500000)⟩,
   ⟨areaIndex (1,2,4),true,(335529/1000000)⟩, ⟨areaIndex (1,2,3),true,(170957/500000)⟩, ⟨areaIndex (0,5,9),true,(7201/20000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 10,[108, 8, 111, 137, 32, 136, 100],⟨areaIndex (4,5,7),true,(174559/1000000)⟩⟩, .regular ⟨.polynomial 36,[107, 9, 32, 137, 112, 36, 101],⟨areaIndex (4,7,8),true,(103799/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[26, 15, 108, 157, 3, 137, 17],⟨areaIndex (0,8,9),true,(75041/500000)⟩⟩, .regular ⟨.polynomial 12,[159, 34, 152, 16, 62, 120, 106],⟨areaIndex (1,3,8),true,(71387/500000)⟩⟩,
   .regular ⟨.polynomial 38,[0, 139, 6],⟨areaIndex (1,3,4),true,(364873/1000000)⟩⟩, .regular ⟨.polynomial 41,[8, 32, 114],⟨areaIndex (1,5,7),true,(33113/100000)⟩⟩,
   .regular ⟨.polynomial 21,[5, 117, 114],⟨areaIndex (4,5,9),true,(360559/1000000)⟩⟩, .regular ⟨.polynomial 39,[5, 118, 113],⟨areaIndex (4,8,9),true,(289799/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[1],⟨areaIndex (2,5,9),false,(639441/1000000)⟩⟩, .regular ⟨.polynomial 23,[15],⟨areaIndex (4,5,9),false,(343181/500000)⟩⟩,
   .regular ⟨.polynomial 24,[20],⟨areaIndex (1,2,5),true,(170957/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,2, false⟩,[115, 29, 34, 160, 168, 21, 0],⟨areaIndex (1,2,8),true,(38601/250000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(38601/250000)⟩, ⟨areaIndex (1,2,5),true,(170957/500000)⟩, ⟨areaIndex (4,5,9),false,(343181/500000)⟩,
   ⟨areaIndex (2,5,9),false,(639441/1000000)⟩, ⟨areaIndex (4,8,9),true,(289799/1000000)⟩, ⟨areaIndex (4,5,9),true,(360559/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(33113/100000)⟩, ⟨areaIndex (1,3,4),true,(364873/1000000)⟩, ⟨areaIndex (1,3,8),true,(71387/500000)⟩,
   ⟨areaIndex (0,8,9),true,(75041/500000)⟩, ⟨areaIndex (4,7,8),true,(103799/1000000)⟩, ⟨areaIndex (4,5,7),true,(174559/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[116, 30, 35, 161, 72, 148, 6],⟨areaIndex (1,7,8),true,(24467/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,9, false⟩,[30, 11, 37, 17, 164, 26, 13],⟨areaIndex (1,8,9),true,(41511/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[114, 129, 14, 150, 73, 163, 11],⟨areaIndex (0,7,8),true,(101601/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[30, 13, 2, 150, 169, 162, 27],⟨areaIndex (0,5,8),true,(62897/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,2,9, false⟩,[31, 14, 3, 151, 155, 141, 136],⟨areaIndex (2,8,9),true,(128697/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,1,9, true⟩,[116, 9, 3, 152, 116],⟨areaIndex (1,8,9),false,(255753/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[87, 36, 141, 147, 7, 155],⟨areaIndex (1,5,8),true,(29917/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[10, 126, 2, 142, 150, 94],⟨areaIndex (3,5,8),true,(38331/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,0,4, false⟩,[10, 128, 131, 19, 167, 123],⟨areaIndex (0,4,7),false,(19657/31250)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,1,2, false⟩,[11, 129, 132, 20, 30, 10, 160],⟨areaIndex (1,2,7),true,(159589/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,1,4, false⟩,[12, 130, 133, 21, 27, 121],⟨areaIndex (1,4,7),false,(635819/1000000)⟩⟩, .regular ⟨.polynomial 26,[8, 129],⟨areaIndex (0,4,9),true,(701451/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(701451/1000000)⟩, ⟨areaIndex (1,4,7),false,(635819/1000000)⟩, ⟨areaIndex (1,2,7),true,(159589/1000000)⟩,
   ⟨areaIndex (0,4,7),false,(19657/31250)⟩, ⟨areaIndex (3,5,8),true,(38331/250000)⟩, ⟨areaIndex (1,5,8),true,(29917/250000)⟩,
   ⟨areaIndex (1,8,9),false,(255753/500000)⟩, ⟨areaIndex (2,8,9),true,(128697/1000000)⟩, ⟨areaIndex (0,5,8),true,(62897/500000)⟩,
   ⟨areaIndex (0,7,8),true,(101601/1000000)⟩, ⟨areaIndex (1,8,9),true,(41511/200000)⟩, ⟨areaIndex (1,7,8),true,(24467/200000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 27,[11, 130],⟨areaIndex (1,4,9),true,(144437/200000)⟩⟩, .regular ⟨.polynomial 28,[9, 10, 134],⟨areaIndex (0,5,7),true,(64079/200000)⟩⟩,
   .regular ⟨.polynomial 29,[10, 23, 133],⟨areaIndex (0,5,9),true,(92219/250000)⟩⟩, .regular ⟨.polynomial 30,[5, 163, 157],⟨areaIndex (1,2,3),true,(345589/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[16, 163, 154],⟨areaIndex (1,2,4),true,(85101/250000)⟩⟩, .regular ⟨.polynomial 33,[10, 15, 136],⟨areaIndex (1,5,9),true,(420223/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[153, 13, 137],⟨areaIndex (2,5,9),true,(314697/1000000)⟩⟩, .regular ⟨.polynomial 3,[186, 24, 178, 6, 134],⟨areaIndex (1,4,5),true,(119609/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[187, 24, 8, 167, 131],⟨areaIndex (0,4,8),true,(21439/200000)⟩⟩, .regular ⟨.polynomial 40,[22, 13, 170, 156, 102],⟨areaIndex (1,5,8),true,(119941/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[30, 26, 169, 148, 16],⟨areaIndex (3,4,8),true,(4113/31250)⟩⟩, .regular ⟨.polynomial 7,[11, 143, 8, 146, 25],⟨areaIndex (0,7,9),true,(72513/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(72513/500000)⟩, ⟨areaIndex (3,4,8),true,(4113/31250)⟩, ⟨areaIndex (1,5,8),true,(119941/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(21439/200000)⟩, ⟨areaIndex (1,4,5),true,(119609/1000000)⟩, ⟨areaIndex (2,5,9),true,(314697/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(420223/1000000)⟩, ⟨areaIndex (1,2,4),true,(85101/250000)⟩, ⟨areaIndex (1,2,3),true,(345589/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(92219/250000)⟩, ⟨areaIndex (0,5,7),true,(64079/200000)⟩, ⟨areaIndex (1,4,9),true,(144437/200000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 8,[11, 144, 6, 147, 26],⟨areaIndex (1,7,9),true,(19349/125000)⟩⟩, .regular ⟨.polynomial 10,[145, 32, 148, 174, 30, 173, 137],⟨areaIndex (4,5,7),true,(43977/250000)⟩⟩,
   .regular ⟨.polynomial 36,[144, 33, 30, 174, 149, 34, 138],⟨areaIndex (4,7,8),true,(105353/1000000)⟩⟩, .regular ⟨.polynomial 37,[24, 14, 145, 194, 3, 174, 16],⟨areaIndex (0,8,9),true,(76037/500000)⟩⟩,
   .regular ⟨.polynomial 12,[196, 32, 189, 15, 99, 157, 143],⟨areaIndex (1,3,8),true,(143371/1000000)⟩⟩, .regular ⟨.polynomial 38,[0, 176, 6],⟨areaIndex (1,3,4),true,(367987/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[8, 29, 151],⟨areaIndex (1,5,7),true,(83819/250000)⟩⟩, .regular ⟨.polynomial 21,[5, 154, 151],⟨areaIndex (4,5,9),true,(90477/250000)⟩⟩,
   .regular ⟨.polynomial 39,[5, 155, 150],⟨areaIndex (4,8,9),true,(291353/1000000)⟩⟩, .regular ⟨.polynomial 23,[1],⟨areaIndex (2,5,9),false,(159523/250000)⟩⟩,
   .regular ⟨.polynomial 23,[15],⟨areaIndex (4,5,9),false,(685303/1000000)⟩⟩, .regular ⟨.polynomial 24,[19],⟨areaIndex (1,2,5),true,(345589/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(345589/1000000)⟩, ⟨areaIndex (4,5,9),false,(685303/1000000)⟩, ⟨areaIndex (2,5,9),false,(159523/250000)⟩,
   ⟨areaIndex (4,8,9),true,(291353/1000000)⟩, ⟨areaIndex (4,5,9),true,(90477/250000)⟩, ⟨areaIndex (1,5,7),true,(83819/250000)⟩,
   ⟨areaIndex (1,3,4),true,(367987/1000000)⟩, ⟨areaIndex (1,3,8),true,(143371/1000000)⟩, ⟨areaIndex (0,8,9),true,(76037/500000)⟩,
   ⟨areaIndex (4,7,8),true,(105353/1000000)⟩, ⟨areaIndex (4,5,7),true,(43977/250000)⟩, ⟨areaIndex (1,7,9),true,(19349/125000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,1,2, false⟩,[152, 28, 32, 197, 205, 20, 0],⟨areaIndex (1,2,8),true,(155791/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[153, 29, 33, 198, 109, 185, 6],⟨areaIndex (1,7,8),true,(122793/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,1,9, false⟩,[29, 11, 35, 17, 201, 25, 13],⟨areaIndex (1,8,9),true,(104687/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[151, 166, 14, 187, 110, 200, 11],⟨areaIndex (0,7,8),true,(12733/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[29, 13, 2, 187, 206, 199, 26],⟨areaIndex (0,5,8),true,(6313/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,2,9, false⟩,[30, 14, 3, 188, 192, 178, 173],⟨areaIndex (2,8,9),true,(128921/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,1,9, true⟩,[153, 9, 3, 189, 153],⟨areaIndex (1,8,9),false,(7968/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[124, 35, 178, 184, 7, 192],⟨areaIndex (1,5,8),true,(120563/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[10, 163, 2, 179, 187, 131],⟨areaIndex (3,5,8),true,(9603/62500)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,0,4, false⟩,[10, 165, 168, 19, 204, 160],⟨areaIndex (0,4,7),false,(157159/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,1,2, false⟩,[11, 166, 169, 20, 29, 10, 197],⟨areaIndex (1,2,7),true,(40213/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,1,4, false⟩,[12, 167, 170, 21, 27, 158],⟨areaIndex (1,4,7),false,(158837/250000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,4,7),false,(158837/250000)⟩, ⟨areaIndex (1,2,7),true,(40213/250000)⟩, ⟨areaIndex (0,4,7),false,(157159/250000)⟩,
   ⟨areaIndex (3,5,8),true,(9603/62500)⟩, ⟨areaIndex (1,5,8),true,(120563/1000000)⟩, ⟨areaIndex (1,8,9),false,(7968/15625)⟩,
   ⟨areaIndex (2,8,9),true,(128921/1000000)⟩, ⟨areaIndex (0,5,8),true,(6313/50000)⟩, ⟨areaIndex (0,7,8),true,(12733/125000)⟩,
   ⟨areaIndex (1,8,9),true,(104687/500000)⟩, ⟨areaIndex (1,7,8),true,(122793/1000000)⟩, ⟨areaIndex (1,2,8),true,(155791/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 26,[8, 166],⟨areaIndex (0,4,9),true,(350857/500000)⟩⟩, .regular ⟨.polynomial 27,[11, 167],⟨areaIndex (1,4,9),true,(722643/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[9, 10, 171],⟨areaIndex (0,5,7),true,(80281/250000)⟩⟩, .regular ⟨.polynomial 29,[10, 23, 170],⟨areaIndex (0,5,9),true,(185667/500000)⟩⟩,
   .regular ⟨.polynomial 30,[5, 200, 194],⟨areaIndex (1,2,3),true,(86713/250000)⟩⟩, .regular ⟨.polynomial 31,[16, 200, 191],⟨areaIndex (1,2,4),true,(341791/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[10, 15, 173],⟨areaIndex (1,5,9),true,(422937/1000000)⟩⟩, .regular ⟨.polynomial 34,[190, 13, 174],⟨areaIndex (2,5,9),true,(314921/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[223, 24, 215, 6, 171],⟨areaIndex (1,4,5),true,(119819/1000000)⟩⟩, .regular ⟨.polynomial 4,[224, 24, 8, 204, 168],⟨areaIndex (0,4,8),true,(53703/500000)⟩⟩,
   .regular ⟨.polynomial 40,[22, 13, 207, 193, 139],⟨areaIndex (1,5,8),true,(60343/500000)⟩⟩, .regular ⟨.polynomial 35,[30, 26, 206, 185, 16],⟨areaIndex (3,4,8),true,(66397/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(66397/500000)⟩, ⟨areaIndex (1,5,8),true,(60343/500000)⟩, ⟨areaIndex (0,4,8),true,(53703/500000)⟩,
   ⟨areaIndex (1,4,5),true,(119819/1000000)⟩, ⟨areaIndex (2,5,9),true,(314921/1000000)⟩, ⟨areaIndex (1,5,9),true,(422937/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(341791/1000000)⟩, ⟨areaIndex (1,2,3),true,(86713/250000)⟩, ⟨areaIndex (0,5,9),true,(185667/500000)⟩,
   ⟨areaIndex (0,5,7),true,(80281/250000)⟩, ⟨areaIndex (1,4,9),true,(722643/1000000)⟩, ⟨areaIndex (0,4,9),true,(350857/500000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 7,[11, 180, 8, 183, 25],⟨areaIndex (0,7,9),true,(145619/1000000)⟩⟩, .regular ⟨.polynomial 8,[11, 181, 6, 184, 26],⟨areaIndex (1,7,9),true,(77731/500000)⟩⟩,
   .regular ⟨.polynomial 10,[182, 32, 185, 211, 30, 210, 174],⟨areaIndex (4,5,7),true,(176497/1000000)⟩⟩, .regular ⟨.polynomial 36,[181, 33, 30, 211, 186, 34, 175],⟨areaIndex (4,7,8),true,(1657/15625)⟩⟩,
   .regular ⟨.polynomial 37,[24, 14, 182, 231, 3, 211, 16],⟨areaIndex (0,8,9),true,(76323/500000)⟩⟩, .regular ⟨.polynomial 12,[233, 32, 226, 15, 136, 194, 180],⟨areaIndex (1,3,8),true,(71861/500000)⟩⟩,
   .regular ⟨.polynomial 38,[0, 213, 6],⟨areaIndex (1,3,4),true,(92379/250000)⟩⟩, .regular ⟨.polynomial 41,[8, 29, 188],⟨areaIndex (1,5,7),true,(336479/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[5, 191, 188],⟨areaIndex (4,5,9),true,(362497/1000000)⟩⟩, .regular ⟨.polynomial 39,[5, 192, 187],⟨areaIndex (4,8,9),true,(18253/62500)⟩⟩,
   .regular ⟨.polynomial 23,[1],⟨areaIndex (2,5,9),false,(637503/1000000)⟩⟩, .regular ⟨.polynomial 23,[15],⟨areaIndex (4,5,9),false,(685079/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(685079/1000000)⟩, ⟨areaIndex (2,5,9),false,(637503/1000000)⟩, ⟨areaIndex (4,8,9),true,(18253/62500)⟩,
   ⟨areaIndex (4,5,9),true,(362497/1000000)⟩, ⟨areaIndex (1,5,7),true,(336479/1000000)⟩, ⟨areaIndex (1,3,4),true,(92379/250000)⟩,
   ⟨areaIndex (1,3,8),true,(71861/500000)⟩, ⟨areaIndex (0,8,9),true,(76323/500000)⟩, ⟨areaIndex (4,7,8),true,(1657/15625)⟩,
   ⟨areaIndex (4,5,7),true,(176497/1000000)⟩, ⟨areaIndex (1,7,9),true,(77731/500000)⟩, ⟨areaIndex (0,7,9),true,(145619/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 24,[19],⟨areaIndex (1,2,5),true,(86713/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,2, false⟩,[189, 28, 32, 234, 242, 20, 0],⟨areaIndex (1,2,8),true,(156239/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[190, 29, 33, 235, 146, 222, 6],⟨areaIndex (1,7,8),true,(122929/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,9, false⟩,[29, 11, 35, 17, 238, 25, 13],⟨areaIndex (1,8,9),true,(209909/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[188, 203, 14, 224, 147, 237, 11],⟨areaIndex (0,7,8),true,(101939/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[29, 13, 2, 224, 243, 236, 26],⟨areaIndex (0,5,8),true,(126391/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,2,9, false⟩,[30, 14, 3, 225, 229, 215, 210],⟨areaIndex (2,8,9),true,(128987/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,1,9, true⟩,[190, 9, 3, 226, 190],⟨areaIndex (1,8,9),false,(509257/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[161, 35, 215, 221, 7, 229],⟨areaIndex (1,5,8),true,(1209/10000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[10, 200, 2, 216, 224, 168],⟨areaIndex (3,5,8),true,(15379/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,0,4, false⟩,[10, 202, 205, 19, 241, 197],⟨areaIndex (0,4,7),false,(314277/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,1,2, false⟩,[11, 203, 206, 20, 29, 10, 234],⟨areaIndex (1,2,7),true,(80617/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(80617/500000)⟩, ⟨areaIndex (0,4,7),false,(314277/500000)⟩, ⟨areaIndex (3,5,8),true,(15379/100000)⟩,
   ⟨areaIndex (1,5,8),true,(1209/10000)⟩, ⟨areaIndex (1,8,9),false,(509257/1000000)⟩, ⟨areaIndex (2,8,9),true,(128987/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(126391/1000000)⟩, ⟨areaIndex (0,7,8),true,(101939/1000000)⟩, ⟨areaIndex (1,8,9),true,(209909/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(122929/1000000)⟩, ⟨areaIndex (1,2,8),true,(156239/1000000)⟩, ⟨areaIndex (1,2,5),true,(86713/250000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,9), 7,1,4, false⟩,[12, 204, 207, 21, 27, 195],⟨areaIndex (1,4,7),false,(127047/200000)⟩⟩, .regular ⟨.polynomial 26,[8, 203],⟨areaIndex (0,4,9),true,(701789/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[11, 204],⟨areaIndex (1,4,9),true,(722779/1000000)⟩⟩, .regular ⟨.polynomial 28,[9, 10, 208],⟨areaIndex (0,5,7),true,(32133/100000)⟩⟩,
   .regular ⟨.polynomial 29,[10, 23, 207],⟨areaIndex (0,5,9),true,(372037/1000000)⟩⟩, .regular ⟨.polynomial 30,[5, 237, 231],⟨areaIndex (1,2,3),true,(173617/500000)⟩⟩,
   .regular ⟨.polynomial 31,[16, 237, 228],⟨areaIndex (1,2,4),true,(342239/1000000)⟩⟩, .regular ⟨.polynomial 33,[10, 15, 210],⟨areaIndex (1,5,9),true,(423809/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[227, 13, 211],⟨areaIndex (2,5,9),true,(314987/1000000)⟩⟩, .regular ⟨.polynomial 3,[260, 24, 252, 6, 208],⟨areaIndex (1,4,5),true,(3747/31250)⟩⟩,
   .regular ⟨.polynomial 4,[261, 24, 8, 241, 205],⟨areaIndex (0,4,8),true,(13437/125000)⟩⟩, .regular ⟨.polynomial 40,[22, 13, 244, 230, 176],⟨areaIndex (1,5,8),true,(60477/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(60477/500000)⟩, ⟨areaIndex (0,4,8),true,(13437/125000)⟩, ⟨areaIndex (1,4,5),true,(3747/31250)⟩,
   ⟨areaIndex (2,5,9),true,(314987/1000000)⟩, ⟨areaIndex (1,5,9),true,(423809/1000000)⟩, ⟨areaIndex (1,2,4),true,(342239/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(173617/500000)⟩, ⟨areaIndex (0,5,9),true,(372037/1000000)⟩, ⟨areaIndex (0,5,7),true,(32133/100000)⟩,
   ⟨areaIndex (1,4,9),true,(722779/1000000)⟩, ⟨areaIndex (0,4,9),true,(701789/1000000)⟩, ⟨areaIndex (1,4,7),false,(127047/200000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 35,[30, 26, 243, 222, 16],⟨areaIndex (3,4,8),true,(33343/250000)⟩⟩, .regular ⟨.polynomial 7,[11, 217, 8, 220, 25],⟨areaIndex (0,7,9),true,(36443/250000)⟩⟩,
   .regular ⟨.polynomial 8,[11, 218, 6, 221, 26],⟨areaIndex (1,7,9),true,(3113/20000)⟩⟩, .regular ⟨.polynomial 10,[219, 32, 222, 248, 30, 247, 211],⟨areaIndex (4,5,7),true,(176777/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[218, 33, 30, 248, 223, 34, 212],⟨areaIndex (4,7,8),true,(106389/1000000)⟩⟩, .regular ⟨.polynomial 37,[24, 14, 219, 268, 3, 248, 16],⟨areaIndex (0,8,9),true,(76401/500000)⟩⟩,
   .regular ⟨.polynomial 12,[270, 32, 263, 15, 173, 231, 217],⟨areaIndex (1,3,8),true,(2248/15625)⟩⟩, .regular ⟨.polynomial 38,[0, 250, 6],⟨areaIndex (1,3,4),true,(92561/250000)⟩⟩,
   .regular ⟨.polynomial 41,[8, 29, 225],⟨areaIndex (1,5,7),true,(336883/1000000)⟩⟩, .regular ⟨.polynomial 21,[5, 228, 225],⟨areaIndex (4,5,9),true,(362777/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[5, 229, 224],⟨areaIndex (4,8,9),true,(292389/1000000)⟩⟩, .regular ⟨.polynomial 23,[1],⟨areaIndex (2,5,9),false,(637223/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(637223/1000000)⟩, ⟨areaIndex (4,8,9),true,(292389/1000000)⟩, ⟨areaIndex (4,5,9),true,(362777/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(336883/1000000)⟩, ⟨areaIndex (1,3,4),true,(92561/250000)⟩, ⟨areaIndex (1,3,8),true,(2248/15625)⟩,
   ⟨areaIndex (0,8,9),true,(76401/500000)⟩, ⟨areaIndex (4,7,8),true,(106389/1000000)⟩, ⟨areaIndex (4,5,7),true,(176777/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(3113/20000)⟩, ⟨areaIndex (0,7,9),true,(36443/250000)⟩, ⟨areaIndex (3,4,8),true,(33343/250000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 23,[15],⟨areaIndex (4,5,9),false,(685013/1000000)⟩⟩, .regular ⟨.polynomial 24,[19],⟨areaIndex (1,2,5),true,(173617/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,2, false⟩,[226, 28, 32, 271, 279, 20, 0],⟨areaIndex (1,2,8),true,(39093/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[227, 29, 33, 272, 183, 259, 6],⟨areaIndex (1,7,8),true,(4919/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,1,9, false⟩,[29, 11, 35, 17, 275, 25, 13],⟨areaIndex (1,8,9),true,(10503/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[225, 240, 14, 261, 184, 274, 11],⟨areaIndex (0,7,8),true,(2549/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[29, 13, 2, 261, 280, 273, 26],⟨areaIndex (0,5,8),true,(31607/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,2,9, false⟩,[30, 14, 3, 262, 266, 252, 247],⟨areaIndex (2,8,9),true,(129007/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,1,9, true⟩,[227, 9, 3, 263, 227],⟨areaIndex (1,8,9),false,(127229/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[198, 35, 252, 258, 7, 266],⟨areaIndex (1,5,8),true,(121019/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[10, 237, 2, 253, 261, 205],⟨areaIndex (3,5,8),true,(76929/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,0,4, false⟩,[10, 239, 242, 19, 278, 234],⟨areaIndex (0,4,7),false,(62853/100000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,4,7),false,(62853/100000)⟩, ⟨areaIndex (3,5,8),true,(76929/500000)⟩, ⟨areaIndex (1,5,8),true,(121019/1000000)⟩,
   ⟨areaIndex (1,8,9),false,(127229/250000)⟩, ⟨areaIndex (2,8,9),true,(129007/1000000)⟩, ⟨areaIndex (0,5,8),true,(31607/250000)⟩,
   ⟨areaIndex (0,7,8),true,(2549/25000)⟩, ⟨areaIndex (1,8,9),true,(10503/50000)⟩, ⟨areaIndex (1,7,8),true,(4919/40000)⟩,
   ⟨areaIndex (1,2,8),true,(39093/250000)⟩, ⟨areaIndex (1,2,5),true,(173617/500000)⟩, ⟨areaIndex (4,5,9),false,(685013/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,9), 7,1,2, false⟩,[11, 240, 243, 20, 29, 10, 271],⟨areaIndex (1,2,7),true,(161353/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,1,4, false⟩,[12, 241, 244, 21, 27, 232],⟨areaIndex (1,4,7),false,(317599/500000)⟩⟩,
   .regular ⟨.polynomial 26,[8, 240],⟨areaIndex (0,4,9),true,(70181/100000)⟩⟩, .regular ⟨.polynomial 27,[11, 241],⟨areaIndex (1,4,9),true,(28913/40000)⟩⟩,
   .regular ⟨.polynomial 28,[9, 10, 245],⟨areaIndex (0,5,7),true,(80347/250000)⟩⟩, .regular ⟨.polynomial 29,[10, 23, 244],⟨areaIndex (0,5,9),true,(37223/100000)⟩⟩,
   .regular ⟨.polynomial 30,[5, 274, 268],⟨areaIndex (1,2,3),true,(347353/1000000)⟩⟩, .regular ⟨.polynomial 31,[16, 274, 265],⟨areaIndex (1,2,4),true,(85593/250000)⟩⟩,
   .regular ⟨.polynomial 33,[10, 15, 247],⟨areaIndex (1,5,9),true,(424079/1000000)⟩⟩, .regular ⟨.polynomial 34,[264, 13, 248],⟨areaIndex (2,5,9),true,(315007/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[297, 24, 289, 6, 245],⟨areaIndex (1,4,5),true,(119943/1000000)⟩⟩, .regular ⟨.polynomial 4,[298, 24, 8, 278, 242],⟨areaIndex (0,4,8),true,(53769/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(53769/500000)⟩, ⟨areaIndex (1,4,5),true,(119943/1000000)⟩, ⟨areaIndex (2,5,9),true,(315007/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(424079/1000000)⟩, ⟨areaIndex (1,2,4),true,(85593/250000)⟩, ⟨areaIndex (1,2,3),true,(347353/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(37223/100000)⟩, ⟨areaIndex (0,5,7),true,(80347/250000)⟩, ⟨areaIndex (1,4,9),true,(28913/40000)⟩,
   ⟨areaIndex (0,4,9),true,(70181/100000)⟩, ⟨areaIndex (1,4,7),false,(317599/500000)⟩, ⟨areaIndex (1,2,7),true,(161353/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 40,[22, 13, 281, 267, 213],⟨areaIndex (1,5,8),true,(24209/200000)⟩⟩, .regular ⟨.polynomial 35,[30, 26, 280, 259, 16],⟨areaIndex (3,4,8),true,(33411/250000)⟩⟩,
   .regular ⟨.polynomial 7,[11, 254, 8, 257, 25],⟨areaIndex (0,7,9),true,(29163/200000)⟩⟩, .regular ⟨.polynomial 8,[11, 255, 6, 258, 26],⟨areaIndex (1,7,9),true,(38927/250000)⟩⟩,
   .regular ⟨.polynomial 10,[256, 32, 259, 285, 30, 284, 248],⟨areaIndex (4,5,7),true,(17691/100000)⟩⟩, .regular ⟨.polynomial 36,[255, 33, 30, 285, 260, 34, 249],⟨areaIndex (4,7,8),true,(2131/20000)⟩⟩,
   .regular ⟨.polynomial 37,[24, 14, 256, 305, 3, 285, 16],⟨areaIndex (0,8,9),true,(152849/1000000)⟩⟩, .regular ⟨.polynomial 12,[307, 32, 300, 15, 210, 268, 254],⟨areaIndex (1,3,8),true,(143943/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[0, 287, 6],⟨areaIndex (1,3,4),true,(370587/1000000)⟩⟩, .regular ⟨.polynomial 41,[8, 29, 262],⟨areaIndex (1,5,7),true,(16851/50000)⟩⟩,
   .regular ⟨.polynomial 21,[5, 265, 262],⟨areaIndex (4,5,9),true,(36291/100000)⟩⟩, .regular ⟨.polynomial 39,[5, 266, 261],⟨areaIndex (4,8,9),true,(5851/20000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(5851/20000)⟩, ⟨areaIndex (4,5,9),true,(36291/100000)⟩, ⟨areaIndex (1,5,7),true,(16851/50000)⟩,
   ⟨areaIndex (1,3,4),true,(370587/1000000)⟩, ⟨areaIndex (1,3,8),true,(143943/1000000)⟩, ⟨areaIndex (0,8,9),true,(152849/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(2131/20000)⟩, ⟨areaIndex (4,5,7),true,(17691/100000)⟩, ⟨areaIndex (1,7,9),true,(38927/250000)⟩,
   ⟨areaIndex (0,7,9),true,(29163/200000)⟩, ⟨areaIndex (3,4,8),true,(33411/250000)⟩, ⟨areaIndex (1,5,8),true,(24209/200000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 23,[1],⟨areaIndex (2,5,9),false,(63709/100000)⟩⟩, .regular ⟨.polynomial 23,[15],⟨areaIndex (4,5,9),false,(684993/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[19],⟨areaIndex (1,2,5),true,(347353/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[263, 28, 32, 308, 219, 295, 5],⟨areaIndex (1,7,8),true,(7687/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,1,9, false⟩,[28, 10, 34, 16, 311, 24, 12],⟨areaIndex (1,8,9),true,(210107/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[261, 276, 13, 297, 220, 310, 10],⟨areaIndex (0,7,8),true,(50983/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[28, 12, 2, 297, 316, 309, 25],⟨areaIndex (0,5,8),true,(63219/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,2,9, false⟩,[29, 13, 3, 298, 302, 288, 283],⟨areaIndex (2,8,9),true,(64507/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,1,9, true⟩,[263, 8, 3, 299, 263],⟨areaIndex (1,8,9),false,(101751/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[234, 34, 288, 294, 6, 302],⟨areaIndex (1,5,8),true,(24213/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[9, 273, 2, 289, 297, 241],⟨areaIndex (3,5,8),true,(15389/100000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,0,4, false⟩,[9, 275, 278, 18, 314, 270],⟨areaIndex (0,4,7),false,(628523/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,4,7),false,(628523/1000000)⟩, ⟨areaIndex (3,5,8),true,(15389/100000)⟩, ⟨areaIndex (1,5,8),true,(24213/200000)⟩,
   ⟨areaIndex (1,8,9),false,(101751/200000)⟩, ⟨areaIndex (2,8,9),true,(64507/500000)⟩, ⟨areaIndex (0,5,8),true,(63219/500000)⟩,
   ⟨areaIndex (0,7,8),true,(50983/500000)⟩, ⟨areaIndex (1,8,9),true,(210107/1000000)⟩, ⟨areaIndex (1,7,8),true,(7687/62500)⟩,
   ⟨areaIndex (1,2,5),true,(347353/1000000)⟩, ⟨areaIndex (4,5,9),false,(684993/1000000)⟩, ⟨areaIndex (2,5,9),false,(63709/100000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,9), 7,1,2, false⟩,[10, 276, 279, 19, 28, 9, 307],⟨areaIndex (1,2,7),true,(161389/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,1,4, false⟩,[11, 277, 280, 20, 26, 268],⟨areaIndex (1,4,7),false,(127037/200000)⟩⟩,
   .regular ⟨.polynomial 26,[8, 276],⟨areaIndex (0,4,9),true,(87727/125000)⟩⟩, .regular ⟨.polynomial 27,[11, 277],⟨areaIndex (1,4,9),true,(361421/500000)⟩⟩,
   .regular ⟨.polynomial 28,[9, 10, 281],⟨areaIndex (0,5,7),true,(80351/250000)⟩⟩, .regular ⟨.polynomial 30,[4, 309, 303],⟨areaIndex (1,2,3),true,(347389/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[8, 13, 281],⟨areaIndex (1,5,9),true,(106043/250000)⟩⟩, .regular ⟨.polynomial 34,[298, 11, 282],⟨areaIndex (2,5,9),true,(157507/500000)⟩⟩,
   .regular ⟨.polynomial 3,[331, 21, 323, 4, 279],⟨areaIndex (1,4,5),true,(2999/25000)⟩⟩, .regular ⟨.polynomial 4,[332, 21, 6, 312, 276],⟨areaIndex (0,4,8),true,(53779/500000)⟩⟩,
   .regular ⟨.polynomial 40,[19, 11, 315, 301, 247],⟨areaIndex (1,5,8),true,(60539/500000)⟩⟩, .regular ⟨.polynomial 35,[27, 23, 314, 293, 14],⟨areaIndex (3,4,8),true,(33443/250000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(33443/250000)⟩, ⟨areaIndex (1,5,8),true,(60539/500000)⟩, ⟨areaIndex (0,4,8),true,(53779/500000)⟩,
   ⟨areaIndex (1,4,5),true,(2999/25000)⟩, ⟨areaIndex (2,5,9),true,(157507/500000)⟩, ⟨areaIndex (1,5,9),true,(106043/250000)⟩,
   ⟨areaIndex (1,2,3),true,(347389/1000000)⟩, ⟨areaIndex (0,5,7),true,(80351/250000)⟩, ⟨areaIndex (1,4,9),true,(361421/500000)⟩,
   ⟨areaIndex (0,4,9),true,(87727/125000)⟩, ⟨areaIndex (1,4,7),false,(127037/200000)⟩, ⟨areaIndex (1,2,7),true,(161389/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 8,[8, 288, 5, 291, 22],⟨areaIndex (1,7,9),true,(155727/1000000)⟩⟩, .regular ⟨.polynomial 10,[289, 28, 292, 318, 26, 317, 281],⟨areaIndex (4,5,7),true,(176973/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[288, 29, 26, 318, 293, 30, 282],⟨areaIndex (4,7,8),true,(53313/500000)⟩⟩, .regular ⟨.polynomial 12,[339, 27, 332, 11, 242, 300, 286],⟨areaIndex (1,3,8),true,(17997/125000)⟩⟩,
   .regular ⟨.polynomial 38,[0, 319, 4],⟨areaIndex (1,3,4),true,(92687/250000)⟩⟩, .regular ⟨.polynomial 41,[6, 25, 294],⟨areaIndex (1,5,7),true,(33707/100000)⟩⟩,
   .regular ⟨.polynomial 21,[4, 297, 294],⟨areaIndex (4,5,9),true,(362973/1000000)⟩⟩, .regular ⟨.polynomial 39,[4, 298, 293],⟨areaIndex (4,8,9),true,(146313/500000)⟩⟩,
   .regular ⟨.polynomial 23,[1],⟨areaIndex (2,5,9),false,(637027/1000000)⟩⟩, .regular ⟨.polynomial 23,[13],⟨areaIndex (4,5,9),false,(342493/500000)⟩⟩,
   .regular ⟨.polynomial 24,[16],⟨areaIndex (1,2,5),true,(347389/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[295, 24, 28, 340, 251, 327, 5],⟨areaIndex (1,7,8),true,(61499/500000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(61499/500000)⟩, ⟨areaIndex (1,2,5),true,(347389/1000000)⟩, ⟨areaIndex (4,5,9),false,(342493/500000)⟩,
   ⟨areaIndex (2,5,9),false,(637027/1000000)⟩, ⟨areaIndex (4,8,9),true,(146313/500000)⟩, ⟨areaIndex (4,5,9),true,(362973/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(33707/100000)⟩, ⟨areaIndex (1,3,4),true,(92687/250000)⟩, ⟨areaIndex (1,3,8),true,(17997/125000)⟩,
   ⟨areaIndex (4,7,8),true,(53313/500000)⟩, ⟨areaIndex (4,5,7),true,(176973/1000000)⟩, ⟨areaIndex (1,7,9),true,(155727/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,4), 8,1,9, false⟩,[24, 9, 30, 14, 343, 20, 11],⟨areaIndex (1,8,9),true,(105061/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[23, 10, 1, 328, 347, 340, 20],⟨areaIndex (0,5,8),true,(126441/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,2,9, false⟩,[24, 11, 2, 329, 333, 319, 314],⟨areaIndex (2,8,9),true,(129017/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,1,9, true⟩,[294, 7, 2, 330, 294],⟨areaIndex (1,8,9),false,(508679/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[7, 303, 1, 319, 327, 271],⟨areaIndex (3,5,8),true,(30781/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,1,4, false⟩,[7, 305, 308, 15, 20, 296],⟨areaIndex (1,4,7),false,(31759/50000)⟩⟩,
   .regular ⟨.polynomial 27,[6, 304],⟨areaIndex (1,4,9),true,(22589/31250)⟩⟩, .regular ⟨.polynomial 40,[8, 2, 336, 322, 268],⟨areaIndex (1,5,8),true,(121089/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[16, 12, 335, 314, 4],⟨areaIndex (3,4,8),true,(133833/1000000)⟩⟩, .regular ⟨.polynomial 36,[307, 16, 13, 337, 312, 17, 301],⟨areaIndex (4,7,8),true,(106661/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[358, 14, 351, 3, 261, 319, 305],⟨areaIndex (1,3,8),true,(17999/125000)⟩⟩, .regular ⟨.polynomial 38,[0, 338, 2],⟨areaIndex (1,3,4),true,(14833/40000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(14833/40000)⟩, ⟨areaIndex (1,3,8),true,(17999/125000)⟩, ⟨areaIndex (4,7,8),true,(106661/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(133833/1000000)⟩, ⟨areaIndex (1,5,8),true,(121089/1000000)⟩, ⟨areaIndex (1,4,9),true,(22589/31250)⟩,
   ⟨areaIndex (1,4,7),false,(31759/50000)⟩, ⟨areaIndex (3,5,8),true,(30781/200000)⟩, ⟨areaIndex (1,8,9),false,(508679/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(129017/1000000)⟩, ⟨areaIndex (0,5,8),true,(126441/1000000)⟩, ⟨areaIndex (1,8,9),true,(105061/500000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 41,[4, 12, 313],⟨areaIndex (1,5,7),true,(337087/1000000)⟩⟩, .regular ⟨.polynomial 39,[3, 316, 311],⟨areaIndex (4,8,9),true,(292661/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[310, 9, 12, 355, 266, 342, 1],⟨areaIndex (1,7,8),true,(123/1000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,2,9, false⟩,[9, 5, 0, 342, 346, 332, 327],⟨areaIndex (2,8,9),true,(64509/500000)⟩⟩,
   .regular ⟨.polynomial 34,[331, 0, 315],⟨areaIndex (2,5,9),true,(157509/500000)⟩⟩, .regular ⟨.polynomial 36,[315, 5, 3, 345, 320, 6, 309],⟨areaIndex (4,7,8),true,(53339/500000)⟩⟩,
   .regular ⟨.polynomial 39,[0, 321, 316],⟨areaIndex (4,8,9),true,(146339/500000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(146339/500000)⟩, ⟨areaIndex (4,7,8),true,(53339/500000)⟩, ⟨areaIndex (2,5,9),true,(157509/500000)⟩,
   ⟨areaIndex (2,8,9),true,(64509/500000)⟩, ⟨areaIndex (1,7,8),true,(123/1000)⟩, ⟨areaIndex (4,8,9),true,(292661/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(337087/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(279/1000)⟩,
   ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(157509/500000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(53339/500000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩,
   ⟨areaIndex (4,8,9),true,(146339/500000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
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
  have hsub : exported.all (state25.contains) = true := by decide +kernel
  intro e he
  exact hb26 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmmmpmpmpStage1
