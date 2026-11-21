module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage AB_EF/rmppmppmp-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmppmppmpStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(316949/500000)), ((21139/200000),(569977/1000000)), ((76939/200000),(881577/1000000)), ((83193/200000),(907/1000)), ((21139/200000),(569977/1000000)), ((97193/200000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((39739/200000),(751231/1000000)), ((119863/1000000),(12627/20000)), ((390991/1000000),(907/1000)), ((41077/125000),(435321/500000)), ((822941/1000000),(1)), ((119863/1000000),(377151/500000))]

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
   Bracket.fact (1,7,8) false, Bracket.fact (2,7,8) false, Bracket.fact (7,8,9) false,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) true, Bracket.fact (5,7,8) true,
   Bracket.fact (1,3,7) true, Bracket.fact (1,3,8) true, Bracket.fact (0,4,7) false,
   Bracket.fact (0,4,8) false, Bracket.fact (1,7,9) false, Bracket.fact (1,8,9) false,
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (2,4,7) true,
   Bracket.fact (2,4,8) false, Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) true,
   Bracket.fact (1,4,7) false, Bracket.fact (4,8,9) true, Bracket.fact (0,2,8) true,
   Bracket.fact (1,5,8) false, Bracket.fact (4,7,9) true, Bracket.fact (0,2,7) true,
   Bracket.fact (5,7,9) true, Bracket.fact (3,5,7) true, Bracket.fact (1,5,7) false,
   Bracket.fact (1,4,8) false, Bracket.fact (0,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(192844673/200000000)⟩, ⟨areaIndex (1,5,9),false,(97403094989/100000000000)⟩, ⟨areaIndex (1,4,9),false,(178861/200000)⟩,
   ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,3,4),false,(178861/200000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩,
   ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,3,4),false,(84884049911/100000000000)⟩,
   ⟨areaIndex (0,2,9),false,(347/500)⟩, ⟨areaIndex (0,1,9),false,(175631377677/250000000000)⟩, ⟨areaIndex (0,1,4),false,(569977/1000000)⟩,
   ⟨areaIndex (0,1,3),false,(394779929327/500000000000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,9),true,(279/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(279/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,4,9),true,(347/500)⟩, ⟨areaIndex (1,4,8),true,(279/1000)⟩,
   ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(21139/200000)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩,
   ⟨areaIndex (1,3,8),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩,
   ⟨areaIndex (1,3,4),true,(347/500)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(93/1000)⟩,
   ⟨areaIndex (1,2,5),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(93/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩,
   ⟨areaIndex (0,2,9),true,(279/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,1,8),true,(279/1000)⟩,
   ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(21139/200000)⟩,
   ⟨areaIndex (0,1,3),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (192844673/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (97403094989/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (84884049911/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (0,2,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.acs_ceiling
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (175631377677/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (569977/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (394779929327/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (21139/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (21139/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (1,3,4) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (1,3,4) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (1,3,5) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (2,3,5) 8

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨1,2,3,4,9⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨1,3,4,8,9⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨1,4,7,8,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨3,0,1,4,8⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨4,1,3,8,9⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨5,1,2,3,7⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 1 4 0 3 5 8

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 1 4 0 3 8 9

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 1 8 2 3 5 7

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 2 5 1 3 7 8

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 3 5 0 1 4 8

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 3 7 1 4 8 9

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 4 9 0 1 3 8

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 7 9 0 1 3 5

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (0,1,7,9)

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .affine (0,2,3,7)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (0,3,5,8)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (0,4,8,9)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (1,3,5,8)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (1,4,8,9)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (1,5,7,8)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (2,5,7,9)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (3,4,7,8)

def clause26 : Clause := [(relation26.index facts true).getD []]

def terms27 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms27,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms28 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms29 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms30 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,4)]), ((1),[(1,7,8)]), ((1),[(3,7,8)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 1 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms31 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((1),[(1,7,8)]), ((1),[(3,7,8)])]

def clause31 : Clause := [(terms31.index facts).getD []]

theorem clause31_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause31).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms31 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 1 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms31,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms32 : SignedPoly := [((-10137/20000),[]), ((-1),[(1,4,9)]), ((1),[(1,7,8)]), ((1),[(7,8,9)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 1 9 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms33 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation34 : Relation := .fan (0,1,3) 7

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .fan (0,1,8) 7

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .fan (0,2,9) 7

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .fan (0,3,5) 8

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .fan (1,4,9) 8

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .fan (2,4,5) 7

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .fan (2,4,9) 8

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .fan (3,5,7) 8

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .plucker ⟨1,3,4,7,8⟩

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .plucker ⟨3,1,2,4,9⟩

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .plucker ⟨3,1,4,7,8⟩

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .plucker ⟨3,2,5,7,8⟩

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .plucker ⟨8,0,1,3,4⟩

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .six 0 7 1 3 4 5

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .six 0 7 1 3 4 9

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .six 0 8 1 3 4 9

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .six 0 9 1 4 7 8

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .six 4 8 0 1 3 5

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .affine (1,4,7,8)

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .affine (2,3,4,8)

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .affine (4,7,8,9)

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .fan (0,2,3) 7

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .plucker ⟨3,0,2,8,9⟩

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .six 0 7 1 4 5 9

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .six 2 4 3 5 7 8

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .affine (3,5,7,8)

def clause60 : Clause := [(relation60.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   clause27_holds S hs,
   clause28_holds S hs,
   clause29_holds S hs,
   clause30_holds S hs,
   clause31_holds S hs,
   clause32_holds S hs,
   clause33_holds S hs,
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[4, 43, 39],⟨areaIndex (3,4,7),false,(141661/200000)⟩⟩, .regular ⟨.polynomial 1,[5, 43, 26],⟨areaIndex (1,4,8),false,(141661/200000)⟩⟩,
   .regular ⟨.polynomial 2,[5, 44, 24],⟨areaIndex (1,5,8),false,(804171/1000000)⟩⟩, .regular ⟨.polynomial 3,[3, 37, 25],⟨areaIndex (2,5,8),false,(48639/62500)⟩⟩,
   .regular ⟨.polynomial 4,[53, 45, 50, 49, 6],⟨areaIndex (1,2,3),true,(101183/1000000)⟩⟩, .regular ⟨.polynomial 5,[47, 42, 46, 43, 9],⟨areaIndex (1,8,9),true,(101183/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[45, 0, 43, 42, 4],⟨areaIndex (1,7,9),true,(104407/1000000)⟩⟩, .regular ⟨.polynomial 7,[70, 32, 61, 52, 15],⟨areaIndex (1,3,8),true,(106603/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[53, 22, 46, 32, 10],⟨areaIndex (3,4,8),true,(101183/1000000)⟩⟩, .regular ⟨.polynomial 9,[57, 32, 53, 38, 9],⟨areaIndex (1,5,7),true,(46923/500000)⟩⟩,
   .regular ⟨.polynomial 10,[66, 48, 32, 72, 64, 50, 14],⟨areaIndex (0,5,8),true,(109023/1000000)⟩⟩, .regular ⟨.polynomial 11,[65, 48, 30, 73, 64, 49, 15],⟨areaIndex (0,8,9),true,(56087/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(56087/500000)⟩, ⟨areaIndex (0,5,8),true,(109023/1000000)⟩, ⟨areaIndex (1,5,7),true,(46923/500000)⟩,
   ⟨areaIndex (3,4,8),true,(101183/1000000)⟩, ⟨areaIndex (1,3,8),true,(106603/1000000)⟩, ⟨areaIndex (1,7,9),true,(104407/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(101183/1000000)⟩, ⟨areaIndex (1,2,3),true,(101183/1000000)⟩, ⟨areaIndex (2,5,8),false,(48639/62500)⟩,
   ⟨areaIndex (1,5,8),false,(804171/1000000)⟩, ⟨areaIndex (1,4,8),false,(141661/200000)⟩, ⟨areaIndex (3,4,7),false,(141661/200000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[47, 48, 35, 59, 41, 4, 9],⟨areaIndex (2,3,7),true,(31213/250000)⟩⟩, .regular ⟨.polynomial 13,[34, 61, 49, 48, 5, 42, 9],⟨areaIndex (1,3,7),true,(26697/250000)⟩⟩,
   .regular ⟨.polynomial 14,[76, 36, 52, 70, 73, 40, 17],⟨areaIndex (0,4,8),true,(22949/200000)⟩⟩, .regular ⟨.polynomial 15,[53, 35, 29, 1, 52, 36, 14],⟨areaIndex (1,8,9),true,(5671/40000)⟩⟩,
   .regular ⟨.polynomial 16,[79, 30, 70, 53, 75, 40, 22],⟨areaIndex (1,3,8),true,(132293/1000000)⟩⟩, .regular ⟨.polynomial 17,[61, 67, 73, 10, 78, 37, 29],⟨areaIndex (5,7,9),true,(129591/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[78, 68, 11],⟨areaIndex (0,1,9),true,(290407/1000000)⟩⟩, .regular ⟨.polynomial 19,[77, 74, 6],⟨areaIndex (0,2,3),true,(77713/250000)⟩⟩,
   .regular ⟨.polynomial 20,[74, 9, 42],⟨areaIndex (0,3,5),true,(295023/1000000)⟩⟩, .regular ⟨.polynomial 21,[6, 9, 35],⟨areaIndex (0,4,9),true,(319919/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[25, 5, 44],⟨areaIndex (1,5,8),false,(382439/500000)⟩⟩, .regular ⟨.polynomial 23,[25, 7, 37],⟨areaIndex (1,4,8),false,(65953/100000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,4,8),false,(65953/100000)⟩, ⟨areaIndex (1,5,8),false,(382439/500000)⟩, ⟨areaIndex (0,4,9),true,(319919/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(295023/1000000)⟩, ⟨areaIndex (0,2,3),true,(77713/250000)⟩, ⟨areaIndex (0,1,9),true,(290407/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(129591/1000000)⟩, ⟨areaIndex (1,3,8),true,(132293/1000000)⟩, ⟨areaIndex (1,8,9),true,(5671/40000)⟩,
   ⟨areaIndex (0,4,8),true,(22949/200000)⟩, ⟨areaIndex (1,3,7),true,(26697/250000)⟩, ⟨areaIndex (2,3,7),true,(31213/250000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[14, 60, 37],⟨areaIndex (1,5,8),true,(139923/500000)⟩⟩, .regular ⟨.polynomial 25,[54, 52, 7],⟨areaIndex (2,5,9),true,(315591/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[17, 47, 42],⟨areaIndex (3,4,7),true,(287183/1000000)⟩⟩, .regular ⟨.polynomial 27,[22],⟨areaIndex (1,2,5),true,(101183/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[54],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 28,[64],⟨areaIndex (3,4,5),false,(153/500)⟩⟩,
   .regular ⟨.polynomial 29,[62],⟨areaIndex (2,3,4),false,(721/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[43, 17, 86, 91, 88, 77, 64],⟨areaIndex (2,7,9),true,(29539/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[42, 25, 82, 92, 86, 15, 51],⟨areaIndex (3,7,8),true,(98201/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[42, 1, 83, 91, 85, 65, 50],⟨areaIndex (4,5,7),true,(4717/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[42, 25, 19, 88, 15, 75, 71],⟨areaIndex (1,8,9),true,(182377/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[43, 26, 20, 89, 85, 55, 50],⟨areaIndex (7,8,9),true,(56689/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(56689/500000)⟩, ⟨areaIndex (1,8,9),true,(182377/1000000)⟩, ⟨areaIndex (4,5,7),true,(4717/40000)⟩,
   ⟨areaIndex (3,7,8),true,(98201/1000000)⟩, ⟨areaIndex (2,7,9),true,(29539/250000)⟩, ⟨areaIndex (2,3,4),false,(721/1000)⟩,
   ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(101183/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(287183/1000000)⟩, ⟨areaIndex (2,5,9),true,(315591/1000000)⟩, ⟨areaIndex (1,5,8),true,(139923/500000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,2,3, false⟩,[43, 58, 25, 90, 16, 71],⟨areaIndex (2,3,8),true,(53089/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[44, 59, 26, 91, 94, 70, 11],⟨areaIndex (2,8,9),true,(136173/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[42, 11, 77, 24, 99, 17, 90],⟨areaIndex (0,5,7),true,(14251/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[43, 30, 77, 22, 100, 18, 91],⟨areaIndex (0,5,8),true,(6241/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[43, 62, 15, 23, 12, 11],⟨areaIndex (2,5,8),false,(86391/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,1,3, false⟩,[17, 57, 77, 80, 86, 24],⟨areaIndex (1,3,7),true,(23303/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,1,9, false⟩,[18, 58, 78, 81, 79, 7],⟨areaIndex (1,7,9),true,(123577/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,1, true⟩,[45, 57, 8, 81, 54, 53],⟨areaIndex (0,1,8),false,(602439/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,1,3, true⟩,[46, 58, 9, 82, 48, 85],⟨areaIndex (1,3,8),false,(123323/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[22, 58, 81, 35, 40, 80, 8],⟨areaIndex (2,3,7),true,(1391/8000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[23, 59, 82, 36, 92, 20, 8],⟨areaIndex (2,7,9),true,(125361/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[18, 70, 76, 1, 16, 17],⟨areaIndex (3,4,7),false,(113503/200000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(113503/200000)⟩, ⟨areaIndex (2,7,9),true,(125361/1000000)⟩, ⟨areaIndex (2,3,7),true,(1391/8000)⟩,
   ⟨areaIndex (1,3,8),false,(123323/250000)⟩, ⟨areaIndex (0,1,8),false,(602439/1000000)⟩, ⟨areaIndex (1,7,9),true,(123577/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(23303/200000)⟩, ⟨areaIndex (2,5,8),false,(86391/125000)⟩, ⟨areaIndex (0,5,8),true,(6241/40000)⟩,
   ⟨areaIndex (0,5,7),true,(14251/125000)⟩, ⟨areaIndex (2,8,9),true,(136173/1000000)⟩, ⟨areaIndex (2,3,8),true,(53089/500000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[19, 71, 77, 2, 19],⟨areaIndex (3,5,7),false,(5121/8000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[8, 62, 77, 78, 113, 110, 108],⟨areaIndex (0,1,7),true,(29507/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[2, 66, 17, 41, 95, 8],⟨areaIndex (1,3,8),true,(140861/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,9, false⟩,[3, 67, 18, 42, 92, 88, 8],⟨areaIndex (1,8,9),true,(101223/500000)⟩⟩,
   .regular ⟨.polynomial 30,[88, 19],⟨areaIndex (1,3,4),true,(698051/1000000)⟩⟩, .regular ⟨.polynomial 31,[89, 20],⟨areaIndex (1,3,5),true,(698051/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[90, 18],⟨areaIndex (1,4,9),true,(178307/250000)⟩⟩, .regular ⟨.polynomial 33,[83, 22],⟨areaIndex (2,3,5),true,(698051/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[6, 111, 14],⟨areaIndex (0,1,3),true,(327543/1000000)⟩⟩, .regular ⟨.polynomial 35,[7, 108, 93],⟨areaIndex (0,1,8),true,(76007/250000)⟩⟩,
   .regular ⟨.polynomial 36,[116, 108, 11],⟨areaIndex (0,2,9),true,(311361/1000000)⟩⟩, .regular ⟨.polynomial 37,[113, 19, 81],⟨areaIndex (0,3,5),true,(13681/40000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(13681/40000)⟩, ⟨areaIndex (0,2,9),true,(311361/1000000)⟩, ⟨areaIndex (0,1,8),true,(76007/250000)⟩,
   ⟨areaIndex (0,1,3),true,(327543/1000000)⟩, ⟨areaIndex (2,3,5),true,(698051/1000000)⟩, ⟨areaIndex (1,4,9),true,(178307/250000)⟩,
   ⟨areaIndex (1,3,5),true,(698051/1000000)⟩, ⟨areaIndex (1,3,4),true,(698051/1000000)⟩, ⟨areaIndex (1,8,9),true,(101223/500000)⟩,
   ⟨areaIndex (1,3,8),true,(140861/1000000)⟩, ⟨areaIndex (0,1,7),true,(29507/250000)⟩, ⟨areaIndex (3,5,7),false,(5121/8000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 38,[62, 8, 74],⟨areaIndex (1,4,8),false,(598859/1000000)⟩⟩, .regular ⟨.polynomial 39,[92, 90, 27],⟨areaIndex (2,4,5),true,(12157/40000)⟩⟩,
   .regular ⟨.polynomial 40,[92, 24, 76],⟨areaIndex (2,4,9),true,(322173/1000000)⟩⟩, .regular ⟨.polynomial 41,[85, 30, 76],⟨areaIndex (3,5,7),true,(284201/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[113, 105, 110, 11, 66],⟨areaIndex (1,2,3),true,(25401/250000)⟩⟩, .regular ⟨.polynomial 42,[12, 101, 14, 104, 4],⟨areaIndex (1,3,7),true,(130279/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[105, 14, 11, 102, 5],⟨areaIndex (1,7,9),true,(142199/1000000)⟩⟩, .regular ⟨.polynomial 43,[2, 91, 14, 100, 36],⟨areaIndex (1,3,9),true,(20629/200000)⟩⟩,
   .regular ⟨.polynomial 44,[15, 35, 2, 59, 20],⟨areaIndex (1,3,8),true,(9001/62500)⟩⟩, .regular ⟨.polynomial 45,[13, 93, 102, 95, 38],⟨areaIndex (3,5,9),true,(20407/200000)⟩⟩,
   .regular ⟨.polynomial 46,[14, 37, 24, 92, 21],⟨areaIndex (2,3,8),true,(33087/250000)⟩⟩, .regular ⟨.polynomial 8,[18, 85, 109, 95, 73],⟨areaIndex (3,4,8),true,(25401/250000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(25401/250000)⟩, ⟨areaIndex (2,3,8),true,(33087/250000)⟩, ⟨areaIndex (3,5,9),true,(20407/200000)⟩,
   ⟨areaIndex (1,3,8),true,(9001/62500)⟩, ⟨areaIndex (1,3,9),true,(20629/200000)⟩, ⟨areaIndex (1,7,9),true,(142199/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(130279/1000000)⟩, ⟨areaIndex (1,2,3),true,(25401/250000)⟩, ⟨areaIndex (3,5,7),true,(284201/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(322173/1000000)⟩, ⟨areaIndex (2,4,5),true,(12157/40000)⟩, ⟨areaIndex (1,4,8),false,(598859/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 9,[44, 8, 18, 101, 43],⟨areaIndex (1,5,7),true,(1291/12500)⟩⟩, .regular ⟨.polynomial 47,[15, 1, 127, 111, 28],⟨areaIndex (0,4,8),true,(5761/50000)⟩⟩,
   .regular ⟨.polynomial 48,[21, 35, 100, 24, 114, 129, 77],⟨areaIndex (0,4,7),true,(50693/500000)⟩⟩, .regular ⟨.polynomial 49,[22, 125, 99, 25, 7, 0, 77],⟨areaIndex (0,3,7),true,(48279/500000)⟩⟩,
   .regular ⟨.polynomial 50,[100, 18, 21, 130, 8, 2, 80],⟨areaIndex (0,8,9),true,(59537/500000)⟩⟩, .regular ⟨.polynomial 51,[116, 0, 113, 55, 115, 127, 87],⟨areaIndex (4,7,8),true,(95047/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[21, 96, 18, 116, 139, 6, 81],⟨areaIndex (0,4,8),true,(136679/1000000)⟩⟩, .regular ⟨.polynomial 17,[25, 129, 19, 12, 140, 99, 91],⟨areaIndex (5,7,9),true,(77387/500000)⟩⟩,
   .regular ⟨.polynomial 21,[1, 3, 94],⟨areaIndex (0,4,9),true,(348753/1000000)⟩⟩, .regular ⟨.polynomial 22,[84, 12, 103],⟨areaIndex (1,5,8),false,(150631/200000)⟩⟩,
   .regular ⟨.polynomial 53,[121, 118, 4],⟨areaIndex (1,4,8),true,(281047/1000000)⟩⟩, .regular ⟨.polynomial 24,[10, 119, 96],⟨areaIndex (1,5,8),true,(904/3125)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(904/3125)⟩, ⟨areaIndex (1,4,8),true,(281047/1000000)⟩, ⟨areaIndex (1,5,8),false,(150631/200000)⟩,
   ⟨areaIndex (0,4,9),true,(348753/1000000)⟩, ⟨areaIndex (5,7,9),true,(77387/500000)⟩, ⟨areaIndex (0,4,8),true,(136679/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(95047/1000000)⟩, ⟨areaIndex (0,8,9),true,(59537/500000)⟩, ⟨areaIndex (0,3,7),true,(48279/500000)⟩,
   ⟨areaIndex (0,4,7),true,(50693/500000)⟩, ⟨areaIndex (0,4,8),true,(5761/50000)⟩, ⟨areaIndex (1,5,7),true,(1291/12500)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 54,[13, 114, 12],⟨areaIndex (2,3,4),true,(40869/125000)⟩⟩, .regular ⟨.polynomial 25,[114, 38, 5],⟨areaIndex (2,5,9),true,(74627/200000)⟩⟩,
   .regular ⟨.polynomial 26,[14, 53, 8],⟨areaIndex (3,4,7),true,(73713/250000)⟩⟩, .regular ⟨.polynomial 55,[9, 101, 51],⟨areaIndex (4,7,9),true,(12057/40000)⟩⟩,
   .regular ⟨.polynomial 27,[23],⟨areaIndex (1,2,5),true,(25401/250000)⟩⟩, .regular ⟨.polynomial 28,[33],⟨areaIndex (3,4,5),false,(301949/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[5],⟨areaIndex (2,4,5),false,(84131/125000)⟩⟩, .regular ⟨.polynomial 29,[29],⟨areaIndex (2,3,4),false,(27843/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,2,9, false⟩,[48, 128, 143, 42, 33, 138, 54],⟨areaIndex (2,7,9),true,(135167/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,3,9, true⟩,[49, 129, 144, 43, 146, 25, 112],⟨areaIndex (3,7,9),true,(47283/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[104, 27, 144, 44, 148, 25, 113],⟨areaIndex (3,7,8),true,(99753/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[104, 2, 145, 153, 147, 33, 112],⟨areaIndex (4,5,7),true,(24253/200000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(24253/200000)⟩, ⟨areaIndex (3,7,8),true,(99753/1000000)⟩, ⟨areaIndex (3,7,9),true,(47283/500000)⟩,
   ⟨areaIndex (2,7,9),true,(135167/1000000)⟩, ⟨areaIndex (2,3,4),false,(27843/40000)⟩, ⟨areaIndex (2,4,5),false,(84131/125000)⟩,
   ⟨areaIndex (3,4,5),false,(301949/1000000)⟩, ⟨areaIndex (1,2,5),true,(25401/250000)⟩, ⟨areaIndex (4,7,9),true,(12057/40000)⟩,
   ⟨areaIndex (3,4,7),true,(73713/250000)⟩, ⟨areaIndex (2,5,9),true,(74627/200000)⟩, ⟨areaIndex (2,3,4),true,(40869/125000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[104, 24, 17, 150, 146, 2, 8],⟨areaIndex (7,8,9),true,(116087/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[104, 119, 57, 151, 38, 130, 11],⟨areaIndex (2,8,9),true,(145673/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[102, 11, 137, 32, 159, 38, 150],⟨areaIndex (0,5,7),true,(7431/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[103, 27, 16, 30, 160, 39, 151],⟨areaIndex (0,5,8),true,(171259/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[103, 122, 16, 31, 11, 71],⟨areaIndex (2,5,8),false,(13607/20000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,1,3, false⟩,[40, 23, 137, 140, 48, 32],⟨areaIndex (1,3,7),true,(130769/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,2,9, false⟩,[41, 24, 138, 141, 148, 39, 4],⟨areaIndex (2,7,9),true,(136769/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,1, true⟩,[105, 117, 51, 20, 114, 113],⟨areaIndex (0,1,8),false,(74933/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,2,3, true⟩,[106, 118, 52, 21, 109, 12, 137],⟨areaIndex (2,3,8),false,(447883/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,3,4, false⟩,[107, 119, 53, 22, 52, 129],⟨areaIndex (3,4,8),true,(101817/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[24, 119, 142, 33, 41, 50, 35],⟨areaIndex (2,3,7),true,(179469/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,3,9, true⟩,[25, 120, 143, 34, 39, 37, 126],⟨areaIndex (3,7,9),true,(11921/125000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(11921/125000)⟩, ⟨areaIndex (2,3,7),true,(179469/1000000)⟩, ⟨areaIndex (3,4,8),true,(101817/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(447883/1000000)⟩, ⟨areaIndex (0,1,8),false,(74933/125000)⟩, ⟨areaIndex (2,7,9),true,(136769/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(130769/1000000)⟩, ⟨areaIndex (2,5,8),false,(13607/20000)⟩, ⟨areaIndex (0,5,8),true,(171259/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(7431/62500)⟩, ⟨areaIndex (2,8,9),true,(145673/1000000)⟩, ⟨areaIndex (7,8,9),true,(116087/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[79, 44, 137, 1, 79],⟨areaIndex (3,5,7),false,(634531/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[18, 13, 138, 140, 17, 19],⟨areaIndex (3,4,7),false,(272717/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[9, 123, 138, 139, 174, 171, 52],⟨areaIndex (0,1,7),true,(60923/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[1, 33, 16, 5, 58, 9],⟨areaIndex (1,3,8),true,(6083/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,9, false⟩,[2, 34, 17, 6, 44, 57, 45],⟨areaIndex (1,8,9),true,(222011/1000000)⟩⟩, .regular ⟨.polynomial 30,[149, 18],⟨areaIndex (1,3,4),true,(699603/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[150, 19],⟨areaIndex (1,3,5),true,(699603/1000000)⟩⟩, .regular ⟨.polynomial 32,[151, 18],⟨areaIndex (1,4,9),true,(715937/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[144, 21],⟨areaIndex (2,3,5),true,(699603/1000000)⟩⟩, .regular ⟨.polynomial 34,[6, 41, 15],⟨areaIndex (0,1,3),true,(349173/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[7, 169, 154],⟨areaIndex (0,1,8),true,(153923/500000)⟩⟩, .regular ⟨.polynomial 56,[177, 43, 12],⟨areaIndex (0,2,3),true,(369027/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(369027/1000000)⟩, ⟨areaIndex (0,1,8),true,(153923/500000)⟩, ⟨areaIndex (0,1,3),true,(349173/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(699603/1000000)⟩, ⟨areaIndex (1,4,9),true,(715937/1000000)⟩, ⟨areaIndex (1,3,5),true,(699603/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(699603/1000000)⟩, ⟨areaIndex (1,8,9),true,(222011/1000000)⟩, ⟨areaIndex (1,3,8),true,(6083/40000)⟩,
   ⟨areaIndex (0,1,7),true,(60923/500000)⟩, ⟨areaIndex (3,4,7),false,(272717/500000)⟩, ⟨areaIndex (3,5,7),false,(634531/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 36,[178, 170, 17],⟨areaIndex (0,2,9),true,(322769/1000000)⟩⟩, .regular ⟨.polynomial 37,[175, 21, 143],⟨areaIndex (0,3,5),true,(357259/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[124, 9, 136],⟨areaIndex (1,4,8),false,(289647/500000)⟩⟩, .regular ⟨.polynomial 39,[154, 152, 27],⟨areaIndex (2,4,5),true,(61453/200000)⟩⟩,
   .regular ⟨.polynomial 40,[154, 26, 138],⟨areaIndex (2,4,9),true,(331673/1000000)⟩⟩, .regular ⟨.polynomial 41,[147, 30, 138],⟨areaIndex (3,5,7),true,(285753/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[175, 58, 172, 12, 128],⟨areaIndex (1,2,3),true,(104931/1000000)⟩⟩, .regular ⟨.polynomial 42,[13, 163, 15, 166, 4],⟨areaIndex (1,3,7),true,(17091/125000)⟩⟩,
   .regular ⟨.polynomial 6,[167, 15, 12, 164, 5],⟨areaIndex (1,7,9),true,(75289/500000)⟩⟩, .regular ⟨.polynomial 57,[9, 148, 183, 162, 24],⟨areaIndex (0,3,9),true,(1499/15625)⟩⟩,
   .regular ⟨.polynomial 43,[3, 154, 16, 163, 38],⟨areaIndex (1,3,9),true,(10749/100000)⟩⟩, .regular ⟨.polynomial 44,[17, 36, 3, 25, 21],⟨areaIndex (1,3,8),true,(153471/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(153471/1000000)⟩, ⟨areaIndex (1,3,9),true,(10749/100000)⟩, ⟨areaIndex (0,3,9),true,(1499/15625)⟩,
   ⟨areaIndex (1,7,9),true,(75289/500000)⟩, ⟨areaIndex (1,3,7),true,(17091/125000)⟩, ⟨areaIndex (1,2,3),true,(104931/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(285753/1000000)⟩, ⟨areaIndex (2,4,9),true,(331673/1000000)⟩, ⟨areaIndex (2,4,5),true,(61453/200000)⟩,
   ⟨areaIndex (1,4,8),false,(289647/500000)⟩, ⟨areaIndex (0,3,5),true,(357259/1000000)⟩, ⟨areaIndex (0,2,9),true,(322769/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 45,[15, 156, 165, 158, 40],⟨areaIndex (3,5,9),true,(13237/125000)⟩⟩, .regular ⟨.polynomial 46,[16, 38, 26, 155, 24],⟨areaIndex (2,3,8),true,(68143/500000)⟩⟩,
   .regular ⟨.polynomial 8,[20, 148, 51, 158, 136],⟨areaIndex (3,4,8),true,(101979/1000000)⟩⟩, .regular ⟨.polynomial 9,[46, 9, 20, 164, 106],⟨areaIndex (1,5,7),true,(20749/200000)⟩⟩,
   .regular ⟨.polynomial 48,[22, 37, 162, 25, 176, 60, 139],⟨areaIndex (0,4,7),true,(26439/250000)⟩⟩, .regular ⟨.polynomial 49,[23, 187, 161, 26, 6, 0, 139],⟨areaIndex (0,3,7),true,(49067/500000)⟩⟩,
   .regular ⟨.polynomial 58,[178, 188, 155, 27, 22, 39, 139],⟨areaIndex (0,4,7),true,(109117/1000000)⟩⟩, .regular ⟨.polynomial 50,[163, 20, 23, 193, 8, 60, 143],⟨areaIndex (0,8,9),true,(30723/250000)⟩⟩,
   .regular ⟨.polynomial 51,[179, 0, 176, 59, 57, 190, 150],⟨areaIndex (4,7,8),true,(99641/1000000)⟩⟩, .regular ⟨.polynomial 59,[15, 171, 46, 17, 163, 172, 49],⟨areaIndex (5,7,8),true,(94637/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[24, 160, 20, 59, 203, 7, 145],⟨areaIndex (0,4,8),true,(4493/31250)⟩⟩, .regular ⟨.polynomial 17,[28, 193, 21, 14, 204, 35, 155],⟨areaIndex (5,7,9),true,(16177/100000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(16177/100000)⟩, ⟨areaIndex (0,4,8),true,(4493/31250)⟩, ⟨areaIndex (5,7,8),true,(94637/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(99641/1000000)⟩, ⟨areaIndex (0,8,9),true,(30723/250000)⟩, ⟨areaIndex (0,4,7),true,(109117/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(49067/500000)⟩, ⟨areaIndex (0,4,7),true,(26439/250000)⟩, ⟨areaIndex (1,5,7),true,(20749/200000)⟩,
   ⟨areaIndex (3,4,8),true,(101979/1000000)⟩, ⟨areaIndex (2,3,8),true,(68143/500000)⟩, ⟨areaIndex (3,5,9),true,(13237/125000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 21,[1, 4, 158],⟨areaIndex (0,4,9),true,(89917/250000)⟩⟩, .regular ⟨.polynomial 22,[148, 13, 167],⟨areaIndex (1,5,8),false,(7437/10000)⟩⟩,
   .regular ⟨.polynomial 53,[185, 182, 5],⟨areaIndex (1,4,8),true,(285641/1000000)⟩⟩, .regular ⟨.polynomial 24,[11, 183, 5],⟨areaIndex (1,5,8),true,(145691/500000)⟩⟩,
   .regular ⟨.polynomial 54,[14, 178, 13],⟨areaIndex (2,3,4),true,(66253/200000)⟩⟩, .regular ⟨.polynomial 25,[178, 46, 5],⟨areaIndex (2,5,9),true,(391539/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[15, 55, 9],⟨areaIndex (3,4,7),true,(301373/1000000)⟩⟩, .regular ⟨.polynomial 60,[173, 56, 9],⟨areaIndex (3,5,7),true,(28739/100000)⟩⟩,
   .regular ⟨.polynomial 55,[11, 166, 55],⟨areaIndex (4,7,9),true,(38591/125000)⟩⟩, .regular ⟨.polynomial 27,[26],⟨areaIndex (1,2,5),true,(104931/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[37],⟨areaIndex (3,4,5),false,(300397/1000000)⟩⟩, .regular ⟨.polynomial 29,[6],⟨areaIndex (2,4,5),false,(133747/200000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(133747/200000)⟩, ⟨areaIndex (3,4,5),false,(300397/1000000)⟩, ⟨areaIndex (1,2,5),true,(104931/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(38591/125000)⟩, ⟨areaIndex (3,5,7),true,(28739/100000)⟩, ⟨areaIndex (3,4,7),true,(301373/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(391539/1000000)⟩, ⟨areaIndex (2,3,4),true,(66253/200000)⟩, ⟨areaIndex (1,5,8),true,(145691/500000)⟩,
   ⟨areaIndex (1,4,8),true,(285641/1000000)⟩, ⟨areaIndex (1,5,8),false,(7437/10000)⟩, ⟨areaIndex (0,4,9),true,(89917/250000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 29,[32],⟨areaIndex (2,3,4),false,(138547/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,2,9, false⟩,[53, 193, 208, 46, 36, 203, 59],⟨areaIndex (2,7,9),true,(17419/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,3,9, true⟩,[54, 194, 209, 47, 28, 27, 177],⟨areaIndex (3,7,9),true,(95703/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[169, 30, 209, 48, 213, 27, 178],⟨areaIndex (3,7,8),true,(20201/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[169, 2, 210, 218, 212, 36, 177],⟨areaIndex (4,5,7),true,(7607/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[169, 26, 18, 215, 211, 2, 8],⟨areaIndex (7,8,9),true,(117093/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[169, 184, 62, 216, 41, 195, 12],⟨areaIndex (2,8,9),true,(148823/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[167, 12, 202, 35, 224, 41, 215],⟨areaIndex (0,5,7),true,(753/6250)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[168, 29, 17, 32, 225, 42, 216],⟨areaIndex (0,5,8),true,(44351/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[168, 187, 17, 33, 11, 136],⟨areaIndex (2,5,8),false,(671377/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,1,3, false⟩,[43, 25, 202, 205, 52, 34],⟨areaIndex (1,3,7),true,(17119/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,2,9, false⟩,[44, 26, 203, 206, 213, 42, 4],⟨areaIndex (2,7,9),true,(70139/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(70139/500000)⟩, ⟨areaIndex (1,3,7),true,(17119/125000)⟩, ⟨areaIndex (2,5,8),false,(671377/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(44351/250000)⟩, ⟨areaIndex (0,5,7),true,(753/6250)⟩, ⟨areaIndex (2,8,9),true,(148823/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(117093/1000000)⟩, ⟨areaIndex (4,5,7),true,(7607/62500)⟩, ⟨areaIndex (3,7,8),true,(20201/200000)⟩,
   ⟨areaIndex (3,7,9),true,(95703/1000000)⟩, ⟨areaIndex (2,7,9),true,(17419/125000)⟩, ⟨areaIndex (2,3,4),false,(138547/200000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,4), 8,0,1, true⟩,[170, 182, 55, 21, 179, 178],⟨areaIndex (0,1,8),false,(149141/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,3,4, false⟩,[171, 183, 56, 22, 55, 193],⟨areaIndex (3,4,8),true,(12807/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[24, 28, 206, 34, 43, 53, 36],⟨areaIndex (2,3,7),true,(45917/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,3,9, true⟩,[25, 29, 207, 35, 40, 38, 190],⟨areaIndex (3,7,9),true,(12057/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[143, 20, 201, 1, 143],⟨areaIndex (3,5,7),false,(157583/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[17, 12, 202, 204, 16, 18],⟨areaIndex (3,4,7),false,(135459/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[8, 32, 202, 203, 238, 235, 55],⟨areaIndex (0,1,7),true,(3069/25000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[1, 34, 15, 5, 61, 8],⟨areaIndex (1,3,8),true,(156311/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,9, false⟩,[2, 35, 16, 6, 45, 60, 47],⟨areaIndex (1,8,9),true,(229059/1000000)⟩⟩, .regular ⟨.polynomial 30,[213, 17],⟨areaIndex (1,3,4),true,(140171/200000)⟩⟩,
   .regular ⟨.polynomial 31,[214, 18],⟨areaIndex (1,3,5),true,(140171/200000)⟩⟩, .regular ⟨.polynomial 32,[215, 17],⟨areaIndex (1,4,9),true,(716943/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(716943/1000000)⟩, ⟨areaIndex (1,3,5),true,(140171/200000)⟩, ⟨areaIndex (1,3,4),true,(140171/200000)⟩,
   ⟨areaIndex (1,8,9),true,(229059/1000000)⟩, ⟨areaIndex (1,3,8),true,(156311/1000000)⟩, ⟨areaIndex (0,1,7),true,(3069/25000)⟩,
   ⟨areaIndex (3,4,7),false,(135459/250000)⟩, ⟨areaIndex (3,5,7),false,(157583/250000)⟩, ⟨areaIndex (3,7,9),true,(12057/125000)⟩,
   ⟨areaIndex (2,3,7),true,(45917/250000)⟩, ⟨areaIndex (3,4,8),true,(12807/125000)⟩, ⟨areaIndex (0,1,8),false,(149141/250000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 33,[208, 20],⟨areaIndex (2,3,5),true,(140171/200000)⟩⟩, .regular ⟨.polynomial 34,[6, 43, 14],⟨areaIndex (0,1,3),true,(178923/500000)⟩⟩,
   .regular ⟨.polynomial 35,[7, 233, 218],⟨areaIndex (0,1,8),true,(7719/25000)⟩⟩, .regular ⟨.polynomial 36,[241, 233, 15],⟨areaIndex (0,2,9),true,(163139/500000)⟩⟩,
   .regular ⟨.polynomial 37,[238, 19, 206],⟨areaIndex (0,3,5),true,(90851/250000)⟩⟩, .regular ⟨.polynomial 38,[187, 8, 199],⟨areaIndex (1,4,8),false,(286123/500000)⟩⟩,
   .regular ⟨.polynomial 39,[217, 215, 25],⟨areaIndex (2,4,5),true,(4808/15625)⟩⟩, .regular ⟨.polynomial 40,[217, 24, 201],⟨areaIndex (2,4,9),true,(334823/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[210, 28, 46],⟨areaIndex (3,5,7),true,(144321/500000)⟩⟩, .regular ⟨.polynomial 4,[238, 58, 235, 11, 191],⟨areaIndex (1,2,3),true,(6651/62500)⟩⟩,
   .regular ⟨.polynomial 42,[12, 226, 14, 229, 4],⟨areaIndex (1,3,7),true,(17413/125000)⟩⟩, .regular ⟨.polynomial 6,[230, 14, 11, 227, 5],⟨areaIndex (1,7,9),true,(153741/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(153741/1000000)⟩, ⟨areaIndex (1,3,7),true,(17413/125000)⟩, ⟨areaIndex (1,2,3),true,(6651/62500)⟩,
   ⟨areaIndex (3,5,7),true,(144321/500000)⟩, ⟨areaIndex (2,4,9),true,(334823/1000000)⟩, ⟨areaIndex (2,4,5),true,(4808/15625)⟩,
   ⟨areaIndex (1,4,8),false,(286123/500000)⟩, ⟨areaIndex (0,3,5),true,(90851/250000)⟩, ⟨areaIndex (0,2,9),true,(163139/500000)⟩,
   ⟨areaIndex (0,1,8),true,(7719/25000)⟩, ⟨areaIndex (0,1,3),true,(178923/500000)⟩, ⟨areaIndex (2,3,5),true,(140171/200000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 43,[2, 216, 14, 225, 35],⟨areaIndex (1,3,9),true,(13547/125000)⟩⟩, .regular ⟨.polynomial 44,[15, 33, 2, 23, 19],⟨areaIndex (1,3,8),true,(156989/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[13, 218, 227, 220, 37],⟨areaIndex (3,5,9),true,(4263/40000)⟩⟩, .regular ⟨.polynomial 46,[14, 35, 24, 217, 22],⟨areaIndex (2,3,8),true,(34851/250000)⟩⟩,
   .regular ⟨.polynomial 8,[18, 210, 49, 220, 198],⟨areaIndex (3,4,8),true,(102587/1000000)⟩⟩, .regular ⟨.polynomial 9,[43, 8, 18, 226, 168],⟨areaIndex (1,5,7),true,(21051/200000)⟩⟩,
   .regular ⟨.polynomial 49,[20, 248, 222, 23, 5, 59, 200],⟨areaIndex (0,3,7),true,(12359/125000)⟩⟩, .regular ⟨.polynomial 58,[239, 249, 216, 24, 19, 35, 200],⟨areaIndex (0,4,7),true,(110493/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[224, 17, 20, 254, 7, 57, 204],⟨areaIndex (0,8,9),true,(124087/1000000)⟩⟩, .regular ⟨.polynomial 51,[240, 0, 237, 56, 54, 251, 211],⟨areaIndex (4,7,8),true,(25463/250000)⟩⟩,
   .regular ⟨.polynomial 59,[13, 232, 42, 15, 224, 233, 45],⟨areaIndex (5,7,8),true,(96101/1000000)⟩⟩, .regular ⟨.polynomial 52,[21, 221, 18, 56, 264, 6, 206],⟨areaIndex (0,4,8),true,(74039/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(74039/500000)⟩, ⟨areaIndex (5,7,8),true,(96101/1000000)⟩, ⟨areaIndex (4,7,8),true,(25463/250000)⟩,
   ⟨areaIndex (0,8,9),true,(124087/1000000)⟩, ⟨areaIndex (0,4,7),true,(110493/1000000)⟩, ⟨areaIndex (0,3,7),true,(12359/125000)⟩,
   ⟨areaIndex (1,5,7),true,(21051/200000)⟩, ⟨areaIndex (3,4,8),true,(102587/1000000)⟩, ⟨areaIndex (2,3,8),true,(34851/250000)⟩,
   ⟨areaIndex (3,5,9),true,(4263/40000)⟩, ⟨areaIndex (1,3,8),true,(156989/1000000)⟩, ⟨areaIndex (1,3,9),true,(13547/125000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 17,[25, 254, 19, 12, 265, 32, 216],⟨areaIndex (5,7,9),true,(82337/500000)⟩⟩, .regular ⟨.polynomial 21,[1, 4, 219],⟨areaIndex (0,4,9),true,(73033/200000)⟩⟩,
   .regular ⟨.polynomial 22,[209, 12, 228],⟨areaIndex (1,5,8),false,(370091/500000)⟩⟩, .regular ⟨.polynomial 53,[246, 243, 5],⟨areaIndex (1,4,8),true,(71963/250000)⟩⟩,
   .regular ⟨.polynomial 24,[10, 244, 5],⟨areaIndex (1,5,8),true,(73589/250000)⟩⟩, .regular ⟨.polynomial 54,[13, 239, 12],⟨areaIndex (2,3,4),true,(334991/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[239, 42, 5],⟨areaIndex (2,5,9),true,(6218/15625)⟩⟩, .regular ⟨.polynomial 26,[14, 51, 9],⟨areaIndex (3,4,7),true,(76361/250000)⟩⟩,
   .regular ⟨.polynomial 60,[234, 52, 9],⟨areaIndex (3,5,7),true,(145053/500000)⟩⟩, .regular ⟨.polynomial 55,[11, 227, 51],⟨areaIndex (4,7,9),true,(62389/200000)⟩⟩,
   .regular ⟨.polynomial 27,[24],⟨areaIndex (1,2,5),true,(6651/62500)⟩⟩, .regular ⟨.polynomial 28,[34],⟨areaIndex (3,4,5),false,(59829/200000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(59829/200000)⟩, ⟨areaIndex (1,2,5),true,(6651/62500)⟩, ⟨areaIndex (4,7,9),true,(62389/200000)⟩,
   ⟨areaIndex (3,5,7),true,(145053/500000)⟩, ⟨areaIndex (3,4,7),true,(76361/250000)⟩, ⟨areaIndex (2,5,9),true,(6218/15625)⟩,
   ⟨areaIndex (2,3,4),true,(334991/1000000)⟩, ⟨areaIndex (1,5,8),true,(73589/250000)⟩, ⟨areaIndex (1,4,8),true,(71963/250000)⟩,
   ⟨areaIndex (1,5,8),false,(370091/500000)⟩, ⟨areaIndex (0,4,9),true,(73033/200000)⟩, ⟨areaIndex (5,7,9),true,(82337/500000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 29,[6],⟨areaIndex (2,4,5),false,(665009/1000000)⟩⟩, .regular ⟨.polynomial 29,[30],⟨areaIndex (2,3,4),false,(10817/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,2,9, false⟩,[49, 254, 269, 43, 34, 264, 55],⟨areaIndex (2,7,9),true,(140853/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[229, 27, 269, 44, 273, 25, 238],⟨areaIndex (3,7,8),true,(10147/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[229, 1, 270, 278, 272, 33, 237],⟨areaIndex (4,5,7),true,(30443/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[229, 24, 17, 275, 271, 49, 7],⟨areaIndex (7,8,9),true,(11759/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[229, 244, 57, 276, 38, 255, 11],⟨areaIndex (2,8,9),true,(9367/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[227, 11, 262, 32, 284, 38, 275],⟨areaIndex (0,5,7),true,(121119/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[228, 27, 16, 30, 285, 39, 276],⟨areaIndex (0,5,8),true,(36007/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[228, 247, 16, 31, 10, 196],⟨areaIndex (2,5,8),false,(133603/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,1,3, false⟩,[40, 24, 262, 265, 48, 32],⟨areaIndex (1,3,7),true,(69707/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,2,9, false⟩,[41, 25, 263, 266, 273, 39, 4],⟨areaIndex (2,7,9),true,(141543/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(141543/1000000)⟩, ⟨areaIndex (1,3,7),true,(69707/500000)⟩, ⟨areaIndex (2,5,8),false,(133603/200000)⟩,
   ⟨areaIndex (0,5,8),true,(36007/200000)⟩, ⟨areaIndex (0,5,7),true,(121119/1000000)⟩, ⟨areaIndex (2,8,9),true,(9367/62500)⟩,
   ⟨areaIndex (7,8,9),true,(11759/100000)⟩, ⟨areaIndex (4,5,7),true,(30443/250000)⟩, ⟨areaIndex (3,7,8),true,(10147/100000)⟩,
   ⟨areaIndex (2,7,9),true,(140853/1000000)⟩, ⟨areaIndex (2,3,4),false,(10817/15625)⟩, ⟨areaIndex (2,4,5),false,(665009/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,4), 8,3,4, false⟩,[230, 242, 51, 20, 50, 252],⟨areaIndex (3,4,8),true,(3213/31250)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[22, 26, 265, 31, 39, 48, 33],⟨areaIndex (2,3,7),true,(37159/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,3,9, true⟩,[23, 27, 266, 32, 37, 35, 249],⟨areaIndex (3,7,9),true,(96701/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[202, 18, 260, 1, 202],⟨areaIndex (3,5,7),false,(125641/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[15, 11, 261, 263, 14, 16],⟨areaIndex (3,4,7),false,(540493/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[7, 30, 261, 262, 297, 294, 50],⟨areaIndex (0,1,7),true,(123037/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[1, 32, 14, 5, 56, 7],⟨areaIndex (1,3,8),true,(31619/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,9, false⟩,[2, 33, 15, 6, 42, 55, 43],⟨areaIndex (1,8,9),true,(46251/200000)⟩⟩,
   .regular ⟨.polynomial 30,[272, 16],⟨areaIndex (1,3,4),true,(17533/25000)⟩⟩, .regular ⟨.polynomial 31,[273, 17],⟨areaIndex (1,3,5),true,(17533/25000)⟩⟩,
   .regular ⟨.polynomial 32,[274, 16],⟨areaIndex (1,4,9),true,(2242/3125)⟩⟩, .regular ⟨.polynomial 33,[267, 19],⟨areaIndex (2,3,5),true,(17533/25000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(17533/25000)⟩, ⟨areaIndex (1,4,9),true,(2242/3125)⟩, ⟨areaIndex (1,3,5),true,(17533/25000)⟩,
   ⟨areaIndex (1,3,4),true,(17533/25000)⟩, ⟨areaIndex (1,8,9),true,(46251/200000)⟩, ⟨areaIndex (1,3,8),true,(31619/200000)⟩,
   ⟨areaIndex (0,1,7),true,(123037/1000000)⟩, ⟨areaIndex (3,4,7),false,(540493/1000000)⟩, ⟨areaIndex (3,5,7),false,(125641/200000)⟩,
   ⟨areaIndex (3,7,9),true,(96701/1000000)⟩, ⟨areaIndex (2,3,7),true,(37159/200000)⟩, ⟨areaIndex (3,4,8),true,(3213/31250)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 34,[6, 41, 13],⟨areaIndex (0,1,3),true,(361323/1000000)⟩⟩, .regular ⟨.polynomial 35,[7, 292, 277],⟨areaIndex (0,1,8),true,(309037/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[300, 292, 14],⟨areaIndex (0,2,9),true,(327543/1000000)⟩⟩, .regular ⟨.polynomial 37,[297, 18, 265],⟨areaIndex (0,3,5),true,(73207/200000)⟩⟩,
   .regular ⟨.polynomial 38,[246, 8, 258],⟨areaIndex (1,4,8),false,(11401/20000)⟩⟩, .regular ⟨.polynomial 39,[276, 274, 24],⟨areaIndex (2,4,5),true,(76943/250000)⟩⟩,
   .regular ⟨.polynomial 40,[276, 23, 260],⟨areaIndex (2,4,9),true,(5248/15625)⟩⟩, .regular ⟨.polynomial 41,[269, 27, 44],⟨areaIndex (3,5,7),true,(290571/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[297, 55, 294, 11, 250],⟨areaIndex (1,2,3),true,(106741/1000000)⟩⟩, .regular ⟨.polynomial 42,[12, 285, 14, 288, 4],⟨areaIndex (1,3,7),true,(8763/62500)⟩⟩,
   .regular ⟨.polynomial 6,[289, 14, 11, 286, 5],⟨areaIndex (1,7,9),true,(154773/1000000)⟩⟩, .regular ⟨.polynomial 43,[2, 275, 14, 284, 33],⟨areaIndex (1,3,9),true,(13569/125000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(13569/125000)⟩, ⟨areaIndex (1,7,9),true,(154773/1000000)⟩, ⟨areaIndex (1,3,7),true,(8763/62500)⟩,
   ⟨areaIndex (1,2,3),true,(106741/1000000)⟩, ⟨areaIndex (3,5,7),true,(290571/1000000)⟩, ⟨areaIndex (2,4,9),true,(5248/15625)⟩,
   ⟨areaIndex (2,4,5),true,(76943/250000)⟩, ⟨areaIndex (1,4,8),false,(11401/20000)⟩, ⟨areaIndex (0,3,5),true,(73207/200000)⟩,
   ⟨areaIndex (0,2,9),true,(327543/1000000)⟩, ⟨areaIndex (0,1,8),true,(309037/1000000)⟩, ⟨areaIndex (0,1,3),true,(361323/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 44,[15, 32, 2, 23, 19],⟨areaIndex (1,3,8),true,(79167/500000)⟩⟩, .regular ⟨.polynomial 45,[13, 277, 286, 279, 35],⟨areaIndex (3,5,9),true,(53353/500000)⟩⟩,
   .regular ⟨.polynomial 46,[14, 34, 24, 276, 22],⟨areaIndex (2,3,8),true,(28157/200000)⟩⟩, .regular ⟨.polynomial 8,[18, 269, 47, 279, 257],⟨areaIndex (3,4,8),true,(20573/200000)⟩⟩,
   .regular ⟨.polynomial 9,[41, 8, 18, 285, 227],⟨areaIndex (1,5,7),true,(53001/500000)⟩⟩, .regular ⟨.polynomial 49,[20, 307, 281, 23, 5, 57, 259],⟨areaIndex (0,3,7),true,(99137/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[298, 308, 275, 24, 19, 34, 259],⟨areaIndex (0,4,7),true,(111051/1000000)⟩⟩, .regular ⟨.polynomial 50,[283, 17, 20, 313, 7, 55, 263],⟨areaIndex (0,8,9),true,(62359/500000)⟩⟩,
   .regular ⟨.polynomial 51,[299, 0, 296, 54, 52, 310, 270],⟨areaIndex (4,7,8),true,(25739/250000)⟩⟩, .regular ⟨.polynomial 59,[13, 291, 41, 15, 283, 292, 43],⟨areaIndex (5,7,8),true,(48319/500000)⟩⟩,
   .regular ⟨.polynomial 52,[21, 280, 18, 54, 323, 6, 265],⟨areaIndex (0,4,8),true,(150007/1000000)⟩⟩, .regular ⟨.polynomial 17,[25, 313, 19, 12, 324, 32, 275],⟨areaIndex (5,7,9),true,(41437/250000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(41437/250000)⟩, ⟨areaIndex (0,4,8),true,(150007/1000000)⟩, ⟨areaIndex (5,7,8),true,(48319/500000)⟩,
   ⟨areaIndex (4,7,8),true,(25739/250000)⟩, ⟨areaIndex (0,8,9),true,(62359/500000)⟩, ⟨areaIndex (0,4,7),true,(111051/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(99137/1000000)⟩, ⟨areaIndex (1,5,7),true,(53001/500000)⟩, ⟨areaIndex (3,4,8),true,(20573/200000)⟩,
   ⟨areaIndex (2,3,8),true,(28157/200000)⟩, ⟨areaIndex (3,5,9),true,(53353/500000)⟩, ⟨areaIndex (1,3,8),true,(79167/500000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 21,[1, 4, 278],⟨areaIndex (0,4,9),true,(14709/40000)⟩⟩, .regular ⟨.polynomial 22,[268, 12, 287],⟨areaIndex (1,5,8),false,(738837/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[305, 302, 5],⟨areaIndex (1,4,8),true,(72239/250000)⟩⟩, .regular ⟨.polynomial 24,[10, 303, 5],⟨areaIndex (1,5,8),true,(7391/25000)⟩⟩,
   .regular ⟨.polynomial 54,[13, 298, 12],⟨areaIndex (2,3,4),true,(6733/20000)⟩⟩, .regular ⟨.polynomial 25,[298, 41, 5],⟨areaIndex (2,5,9),true,(400291/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[14, 50, 9],⟨areaIndex (3,4,7),true,(307291/1000000)⟩⟩, .regular ⟨.polynomial 60,[293, 51, 9],⟨areaIndex (3,5,7),true,(72777/250000)⟩⟩,
   .regular ⟨.polynomial 55,[11, 286, 50],⟨areaIndex (4,7,9),true,(156773/500000)⟩⟩, .regular ⟨.polynomial 27,[24],⟨areaIndex (1,2,5),true,(106741/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[34],⟨areaIndex (3,4,5),false,(7467/25000)⟩⟩, .regular ⟨.polynomial 29,[6],⟨areaIndex (2,4,5),false,(13267/20000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(13267/20000)⟩, ⟨areaIndex (3,4,5),false,(7467/25000)⟩, ⟨areaIndex (1,2,5),true,(106741/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(156773/500000)⟩, ⟨areaIndex (3,5,7),true,(72777/250000)⟩, ⟨areaIndex (3,4,7),true,(307291/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(400291/1000000)⟩, ⟨areaIndex (2,3,4),true,(6733/20000)⟩, ⟨areaIndex (1,5,8),true,(7391/25000)⟩,
   ⟨areaIndex (1,4,8),true,(72239/250000)⟩, ⟨areaIndex (1,5,8),false,(738837/1000000)⟩, ⟨areaIndex (0,4,9),true,(14709/40000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 29,[30],⟨areaIndex (2,3,4),false,(173057/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[287, 26, 327, 43, 331, 24, 296],⟨areaIndex (3,7,8),true,(6353/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[287, 50, 328, 336, 330, 32, 295],⟨areaIndex (4,5,7),true,(6089/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[287, 23, 16, 333, 329, 48, 6],⟨areaIndex (7,8,9),true,(117817/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[287, 302, 55, 334, 37, 313, 10],⟨areaIndex (2,8,9),true,(150253/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[285, 10, 320, 31, 342, 37, 333],⟨areaIndex (0,5,7),true,(121393/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[286, 26, 15, 29, 343, 38, 334],⟨areaIndex (0,5,8),true,(181219/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[286, 305, 15, 30, 9, 254],⟨areaIndex (2,5,8),false,(10418/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,1,3, false⟩,[39, 23, 320, 323, 47, 31],⟨areaIndex (1,3,7),true,(140247/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,2,9, false⟩,[40, 24, 321, 324, 331, 38, 4],⟨areaIndex (2,7,9),true,(141963/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,3,4, false⟩,[288, 300, 50, 19, 49, 310],⟨areaIndex (3,4,8),true,(5149/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[21, 25, 323, 30, 38, 47, 32],⟨areaIndex (2,3,7),true,(186467/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(186467/1000000)⟩, ⟨areaIndex (3,4,8),true,(5149/50000)⟩, ⟨areaIndex (2,7,9),true,(141963/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(140247/1000000)⟩, ⟨areaIndex (2,5,8),false,(10418/15625)⟩, ⟨areaIndex (0,5,8),true,(181219/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(121393/1000000)⟩, ⟨areaIndex (2,8,9),true,(150253/1000000)⟩, ⟨areaIndex (7,8,9),true,(117817/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(6089/50000)⟩, ⟨areaIndex (3,7,8),true,(6353/62500)⟩, ⟨areaIndex (2,3,4),false,(173057/250000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(1,8,5), 7,3,9, true⟩,[22, 26, 324, 31, 36, 34, 307],⟨areaIndex (3,7,9),true,(96759/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[260, 17, 318, 1, 260],⟨areaIndex (3,5,7),false,(627533/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[14, 11, 319, 321, 13, 15],⟨areaIndex (3,4,7),false,(108001/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[7, 29, 319, 320, 355, 352, 49],⟨areaIndex (0,1,7),true,(123133/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[1, 31, 14, 5, 55, 7],⟨areaIndex (1,3,8),true,(79379/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,9, false⟩,[2, 32, 15, 6, 41, 54, 42],⟨areaIndex (1,8,9),true,(11599/50000)⟩⟩,
   .regular ⟨.polynomial 30,[330, 16],⟨areaIndex (1,3,4),true,(350749/500000)⟩⟩, .regular ⟨.polynomial 31,[331, 17],⟨areaIndex (1,3,5),true,(350749/500000)⟩⟩,
   .regular ⟨.polynomial 32,[332, 16],⟨areaIndex (1,4,9),true,(717667/1000000)⟩⟩, .regular ⟨.polynomial 33,[325, 19],⟨areaIndex (2,3,5),true,(350749/500000)⟩⟩,
   .regular ⟨.polynomial 34,[6, 40, 13],⟨areaIndex (0,1,3),true,(362517/1000000)⟩⟩, .regular ⟨.polynomial 35,[7, 350, 335],⟨areaIndex (0,1,8),true,(309133/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(309133/1000000)⟩, ⟨areaIndex (0,1,3),true,(362517/1000000)⟩, ⟨areaIndex (2,3,5),true,(350749/500000)⟩,
   ⟨areaIndex (1,4,9),true,(717667/1000000)⟩, ⟨areaIndex (1,3,5),true,(350749/500000)⟩, ⟨areaIndex (1,3,4),true,(350749/500000)⟩,
   ⟨areaIndex (1,8,9),true,(11599/50000)⟩, ⟨areaIndex (1,3,8),true,(79379/500000)⟩, ⟨areaIndex (0,1,7),true,(123133/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(108001/200000)⟩, ⟨areaIndex (3,5,7),false,(627533/1000000)⟩, ⟨areaIndex (3,7,9),true,(96759/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 37,[354, 17, 322],⟨areaIndex (0,3,5),true,(367219/1000000)⟩⟩, .regular ⟨.polynomial 38,[303, 7, 315],⟨areaIndex (1,4,8),false,(22773/40000)⟩⟩,
   .regular ⟨.polynomial 39,[333, 331, 23],⟨areaIndex (2,4,5),true,(15389/50000)⟩⟩, .regular ⟨.polynomial 41,[325, 25, 41],⟨areaIndex (3,5,7),true,(145643/500000)⟩⟩,
   .regular ⟨.polynomial 4,[353, 52, 350, 9, 306],⟨areaIndex (1,2,3),true,(21363/200000)⟩⟩, .regular ⟨.polynomial 42,[10, 341, 12, 344, 3],⟨areaIndex (1,3,7),true,(140523/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[345, 12, 9, 342, 4],⟨areaIndex (1,7,9),true,(77563/500000)⟩⟩, .regular ⟨.polynomial 43,[2, 331, 12, 340, 30],⟨areaIndex (1,3,9),true,(21719/200000)⟩⟩,
   .regular ⟨.polynomial 44,[13, 30, 2, 21, 17],⟨areaIndex (1,3,8),true,(39711/250000)⟩⟩, .regular ⟨.polynomial 45,[11, 333, 342, 335, 32],⟨areaIndex (3,5,9),true,(106739/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[12, 32, 22, 332, 20],⟨areaIndex (2,3,8),true,(141263/1000000)⟩⟩, .regular ⟨.polynomial 8,[16, 325, 44, 335, 313],⟨areaIndex (3,4,8),true,(51499/500000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(51499/500000)⟩, ⟨areaIndex (2,3,8),true,(141263/1000000)⟩, ⟨areaIndex (3,5,9),true,(106739/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(39711/250000)⟩, ⟨areaIndex (1,3,9),true,(21719/200000)⟩, ⟨areaIndex (1,7,9),true,(77563/500000)⟩,
   ⟨areaIndex (1,3,7),true,(140523/1000000)⟩, ⟨areaIndex (1,2,3),true,(21363/200000)⟩, ⟨areaIndex (3,5,7),true,(145643/500000)⟩,
   ⟨areaIndex (2,4,5),true,(15389/50000)⟩, ⟨areaIndex (1,4,8),false,(22773/40000)⟩, ⟨areaIndex (0,3,5),true,(367219/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 9,[38, 8, 16, 341, 283],⟨areaIndex (1,5,7),true,(3319/31250)⟩⟩, .regular ⟨.polynomial 49,[18, 363, 337, 21, 5, 54, 315],⟨areaIndex (0,3,7),true,(99239/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[354, 364, 331, 22, 17, 32, 315],⟨areaIndex (0,4,7),true,(11129/100000)⟩⟩, .regular ⟨.polynomial 50,[339, 15, 18, 369, 7, 52, 319],⟨areaIndex (0,8,9),true,(124993/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[355, 0, 352, 51, 49, 366, 326],⟨areaIndex (4,7,8),true,(103477/1000000)⟩⟩, .regular ⟨.polynomial 59,[13, 347, 39, 14, 339, 348, 40],⟨areaIndex (5,7,8),true,(96823/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[19, 336, 17, 51, 379, 6, 321],⟨areaIndex (0,4,8),true,(75443/500000)⟩⟩, .regular ⟨.polynomial 21,[0, 3, 333],⟨areaIndex (0,4,9),true,(368879/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[323, 11, 342],⟨areaIndex (1,5,8),false,(738327/1000000)⟩⟩, .regular ⟨.polynomial 53,[360, 357, 4],⟨areaIndex (1,4,8),true,(289477/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[9, 358, 4],⟨areaIndex (1,5,8),true,(296031/1000000)⟩⟩, .regular ⟨.polynomial 54,[12, 353, 11],⟨areaIndex (2,3,4),true,(337261/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(337261/1000000)⟩, ⟨areaIndex (1,5,8),true,(296031/1000000)⟩, ⟨areaIndex (1,4,8),true,(289477/1000000)⟩,
   ⟨areaIndex (1,5,8),false,(738327/1000000)⟩, ⟨areaIndex (0,4,9),true,(368879/1000000)⟩, ⟨areaIndex (0,4,8),true,(75443/500000)⟩,
   ⟨areaIndex (5,7,8),true,(96823/1000000)⟩, ⟨areaIndex (4,7,8),true,(103477/1000000)⟩, ⟨areaIndex (0,8,9),true,(124993/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(11129/100000)⟩, ⟨areaIndex (0,3,7),true,(99239/1000000)⟩, ⟨areaIndex (1,5,7),true,(3319/31250)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 26,[12, 46, 7],⟨areaIndex (3,4,7),true,(308123/1000000)⟩⟩, .regular ⟨.polynomial 60,[347, 47, 7],⟨areaIndex (3,5,7),true,(291471/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[9, 340, 46],⟨areaIndex (4,7,9),true,(157147/500000)⟩⟩, .regular ⟨.polynomial 27,[22],⟨areaIndex (1,2,5),true,(21363/200000)⟩⟩,
   .regular ⟨.polynomial 28,[30],⟨areaIndex (3,4,5),false,(149251/500000)⟩⟩, .regular ⟨.polynomial 29,[5],⟨areaIndex (2,4,5),false,(662739/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[27],⟨areaIndex (2,3,4),false,(34611/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[341, 24, 381, 39, 385, 22, 350],⟨areaIndex (3,7,8),true,(25429/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[341, 46, 382, 390, 384, 29, 349],⟨areaIndex (4,5,7),true,(121781/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[341, 21, 14, 387, 383, 44, 6],⟨areaIndex (7,8,9),true,(117913/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[338, 9, 373, 28, 395, 33, 386],⟨areaIndex (0,5,7),true,(30379/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[339, 23, 13, 26, 396, 34, 387],⟨areaIndex (0,5,8),true,(181761/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(181761/1000000)⟩, ⟨areaIndex (0,5,7),true,(30379/250000)⟩, ⟨areaIndex (7,8,9),true,(117913/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(121781/1000000)⟩, ⟨areaIndex (3,7,8),true,(25429/250000)⟩, ⟨areaIndex (2,3,4),false,(34611/50000)⟩,
   ⟨areaIndex (2,4,5),false,(662739/1000000)⟩, ⟨areaIndex (3,4,5),false,(149251/500000)⟩, ⟨areaIndex (1,2,5),true,(21363/200000)⟩,
   ⟨areaIndex (4,7,9),true,(157147/500000)⟩, ⟨areaIndex (3,5,7),true,(291471/1000000)⟩, ⟨areaIndex (3,4,7),true,(308123/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[339, 358, 13, 27, 8, 307],⟨areaIndex (2,5,8),false,(333139/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,1,3, false⟩,[35, 20, 373, 376, 42, 28],⟨areaIndex (1,3,7),true,(70269/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,3,4, false⟩,[340, 352, 44, 16, 43, 362],⟨areaIndex (3,4,8),true,(25763/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[18, 21, 375, 26, 34, 41, 28],⟨areaIndex (2,3,7),true,(46669/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,3,9, true⟩,[19, 22, 376, 27, 32, 30, 359],⟨areaIndex (3,7,9),true,(3871/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[312, 15, 370, 1, 312],⟨areaIndex (3,5,7),false,(156831/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[12, 9, 371, 373, 11, 13],⟨areaIndex (3,4,7),false,(269917/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[6, 25, 371, 372, 407, 404, 43],⟨areaIndex (0,1,7),true,(3849/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[1, 27, 12, 5, 49, 6],⟨areaIndex (1,3,8),true,(39751/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,9, false⟩,[2, 28, 13, 6, 37, 48, 38],⟨areaIndex (1,8,9),true,(232239/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[382, 14],⟨areaIndex (1,3,4),true,(350783/500000)⟩⟩, .regular ⟨.polynomial 31,[383, 15],⟨areaIndex (1,3,5),true,(350783/500000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (1,3,5),true,(350783/500000)⟩, ⟨areaIndex (1,3,4),true,(350783/500000)⟩, ⟨areaIndex (1,8,9),true,(232239/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(39751/250000)⟩, ⟨areaIndex (0,1,7),true,(3849/31250)⟩, ⟨areaIndex (3,4,7),false,(269917/500000)⟩,
   ⟨areaIndex (3,5,7),false,(156831/250000)⟩, ⟨areaIndex (3,7,9),true,(3871/40000)⟩, ⟨areaIndex (2,3,7),true,(46669/250000)⟩,
   ⟨areaIndex (3,4,8),true,(25763/250000)⟩, ⟨areaIndex (1,3,7),true,(70269/500000)⟩, ⟨areaIndex (2,5,8),false,(333139/500000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 32,[384, 14],⟨areaIndex (1,4,9),true,(717763/1000000)⟩⟩, .regular ⟨.polynomial 33,[377, 17],⟨areaIndex (2,3,5),true,(350783/500000)⟩⟩,
   .regular ⟨.polynomial 34,[6, 36, 12],⟨areaIndex (0,1,3),true,(72589/200000)⟩⟩, .regular ⟨.polynomial 35,[7, 402, 387],⟨areaIndex (0,1,8),true,(19323/62500)⟩⟩,
   .regular ⟨.polynomial 37,[406, 16, 374],⟨areaIndex (0,3,5),true,(367761/1000000)⟩⟩, .regular ⟨.polynomial 38,[355, 7, 367],⟨areaIndex (1,4,8),false,(284533/500000)⟩⟩,
   .regular ⟨.polynomial 39,[385, 383, 21],⟨areaIndex (2,4,5),true,(307781/1000000)⟩⟩, .regular ⟨.polynomial 41,[377, 23, 37],⟨areaIndex (3,5,7),true,(291539/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[405, 48, 402, 9, 358],⟨areaIndex (1,2,3),true,(21367/200000)⟩⟩, .regular ⟨.polynomial 42,[10, 393, 12, 396, 3],⟨areaIndex (1,3,7),true,(140639/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[397, 12, 9, 394, 4],⟨areaIndex (1,7,9),true,(77627/500000)⟩⟩, .regular ⟨.polynomial 43,[2, 383, 12, 392, 28],⟨areaIndex (1,3,9),true,(1697/15625)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(1697/15625)⟩, ⟨areaIndex (1,7,9),true,(77627/500000)⟩, ⟨areaIndex (1,3,7),true,(140639/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(21367/200000)⟩, ⟨areaIndex (3,5,7),true,(291539/1000000)⟩, ⟨areaIndex (2,4,5),true,(307781/1000000)⟩,
   ⟨areaIndex (1,4,8),false,(284533/500000)⟩, ⟨areaIndex (0,3,5),true,(367761/1000000)⟩, ⟨areaIndex (0,1,8),true,(19323/62500)⟩,
   ⟨areaIndex (0,1,3),true,(72589/200000)⟩, ⟨areaIndex (2,3,5),true,(350783/500000)⟩, ⟨areaIndex (1,4,9),true,(717763/1000000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 44,[13, 28, 2, 21, 17],⟨areaIndex (1,3,8),true,(159037/1000000)⟩⟩, .regular ⟨.polynomial 45,[11, 385, 394, 387, 30],⟨areaIndex (3,5,9),true,(427/4000)⟩⟩,
   .regular ⟨.polynomial 46,[12, 30, 22, 384, 20],⟨areaIndex (2,3,8),true,(35357/250000)⟩⟩, .regular ⟨.polynomial 8,[16, 377, 41, 387, 365],⟨areaIndex (3,4,8),true,(103059/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[36, 8, 16, 393, 335],⟨areaIndex (1,5,7),true,(106269/1000000)⟩⟩, .regular ⟨.polynomial 49,[18, 415, 389, 21, 5, 50, 367],⟨areaIndex (0,3,7),true,(1241/12500)⟩⟩,
   .regular ⟨.polynomial 58,[406, 416, 383, 22, 17, 31, 367],⟨areaIndex (0,4,7),true,(27849/250000)⟩⟩, .regular ⟨.polynomial 50,[391, 15, 18, 421, 7, 48, 371],⟨areaIndex (0,8,9),true,(31279/250000)⟩⟩,
   .regular ⟨.polynomial 51,[407, 0, 404, 48, 46, 418, 378],⟨areaIndex (4,7,8),true,(20743/200000)⟩⟩, .regular ⟨.polynomial 59,[13, 399, 37, 14, 391, 400, 38],⟨areaIndex (5,7,8),true,(12111/125000)⟩⟩,
   .regular ⟨.polynomial 52,[19, 388, 17, 48, 431, 6, 373],⟨areaIndex (0,4,8),true,(151283/1000000)⟩⟩, .regular ⟨.polynomial 21,[0, 3, 385],⟨areaIndex (0,4,9),true,(369399/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(369399/1000000)⟩, ⟨areaIndex (0,4,8),true,(151283/1000000)⟩, ⟨areaIndex (5,7,8),true,(12111/125000)⟩,
   ⟨areaIndex (4,7,8),true,(20743/200000)⟩, ⟨areaIndex (0,8,9),true,(31279/250000)⟩, ⟨areaIndex (0,4,7),true,(27849/250000)⟩,
   ⟨areaIndex (0,3,7),true,(1241/12500)⟩, ⟨areaIndex (1,5,7),true,(106269/1000000)⟩, ⟨areaIndex (3,4,8),true,(103059/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(35357/250000)⟩, ⟨areaIndex (3,5,9),true,(427/4000)⟩, ⟨areaIndex (1,3,8),true,(159037/1000000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 22,[375, 11, 394],⟨areaIndex (1,5,8),false,(369067/500000)⟩⟩, .regular ⟨.polynomial 53,[412, 409, 4],⟨areaIndex (1,4,8),true,(57943/200000)⟩⟩,
   .regular ⟨.polynomial 24,[9, 410, 4],⟨areaIndex (1,5,8),true,(296157/1000000)⟩⟩, .regular ⟨.polynomial 54,[12, 405, 11],⟨areaIndex (2,3,4),true,(337487/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[398, 44, 6],⟨areaIndex (3,5,7),true,(72901/250000)⟩⟩, .regular ⟨.polynomial 55,[8, 391, 43],⟨areaIndex (4,7,9),true,(78657/250000)⟩⟩,
   .regular ⟨.polynomial 27,[21],⟨areaIndex (1,2,5),true,(21367/200000)⟩⟩, .regular ⟨.polynomial 28,[29],⟨areaIndex (3,4,5),false,(149217/500000)⟩⟩,
   .regular ⟨.polynomial 29,[4],⟨areaIndex (2,4,5),false,(662513/1000000)⟩⟩, .regular ⟨.polynomial 29,[26],⟨areaIndex (2,3,4),false,(692219/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[392, 23, 432, 38, 436, 21, 401],⟨areaIndex (3,7,8),true,(101741/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[391, 19, 12, 437, 433, 42, 5],⟨areaIndex (7,8,9),true,(58977/500000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(58977/500000)⟩, ⟨areaIndex (3,7,8),true,(101741/1000000)⟩, ⟨areaIndex (2,3,4),false,(692219/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(662513/1000000)⟩, ⟨areaIndex (3,4,5),false,(149217/500000)⟩, ⟨areaIndex (1,2,5),true,(21367/200000)⟩,
   ⟨areaIndex (4,7,9),true,(78657/250000)⟩, ⟨areaIndex (3,5,7),true,(72901/250000)⟩, ⟨areaIndex (2,3,4),true,(337487/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(296157/1000000)⟩, ⟨areaIndex (1,4,8),true,(57943/200000)⟩, ⟨areaIndex (1,5,8),false,(369067/500000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[388, 20, 10, 23, 445, 31, 436],⟨areaIndex (0,5,8),true,(18201/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[388, 407, 10, 24, 6, 356],⟨areaIndex (2,5,8),false,(666099/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,1,3, false⟩,[32, 17, 422, 425, 39, 25],⟨areaIndex (1,3,7),true,(35161/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,3,4, false⟩,[389, 401, 41, 13, 40, 411],⟨areaIndex (3,4,8),true,(25771/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[15, 18, 424, 23, 31, 38, 25],⟨areaIndex (2,3,7),true,(186747/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,3,9, true⟩,[16, 19, 425, 24, 29, 27, 408],⟨areaIndex (3,7,9),true,(96781/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[361, 13, 419, 1, 361],⟨areaIndex (3,5,7),false,(627253/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[10, 58, 420, 422, 9, 11],⟨areaIndex (3,4,7),false,(134943/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[6, 22, 420, 421, 456, 453, 40],⟨areaIndex (0,1,7),true,(123181/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[1, 24, 10, 5, 46, 6],⟨areaIndex (1,3,8),true,(159097/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,9, false⟩,[2, 25, 11, 6, 34, 45, 35],⟨areaIndex (1,8,9),true,(46467/200000)⟩⟩, .regular ⟨.polynomial 30,[431, 12],⟨areaIndex (1,3,4),true,(701591/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(701591/1000000)⟩, ⟨areaIndex (1,8,9),true,(46467/200000)⟩, ⟨areaIndex (1,3,8),true,(159097/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(123181/1000000)⟩, ⟨areaIndex (3,4,7),false,(134943/250000)⟩, ⟨areaIndex (3,5,7),false,(627253/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(96781/1000000)⟩, ⟨areaIndex (2,3,7),true,(186747/1000000)⟩, ⟨areaIndex (3,4,8),true,(25771/250000)⟩,
   ⟨areaIndex (1,3,7),true,(35161/250000)⟩, ⟨areaIndex (2,5,8),false,(666099/1000000)⟩, ⟨areaIndex (0,5,8),true,(18201/100000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 31,[432, 13],⟨areaIndex (1,3,5),true,(701591/1000000)⟩⟩, .regular ⟨.polynomial 32,[433, 13],⟨areaIndex (1,4,9),true,(179451/250000)⟩⟩,
   .regular ⟨.polynomial 33,[426, 15],⟨areaIndex (2,3,5),true,(701591/1000000)⟩⟩, .regular ⟨.polynomial 34,[6, 33, 12],⟨areaIndex (0,1,3),true,(72621/200000)⟩⟩,
   .regular ⟨.polynomial 35,[7, 451, 436],⟨areaIndex (0,1,8),true,(309181/1000000)⟩⟩, .regular ⟨.polynomial 37,[455, 16, 423],⟨areaIndex (0,3,5),true,(36801/100000)⟩⟩,
   .regular ⟨.polynomial 38,[404, 7, 416],⟨areaIndex (1,4,8),false,(56897/100000)⟩⟩, .regular ⟨.polynomial 41,[425, 20, 33],⟨areaIndex (3,5,7),true,(291629/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[453, 44, 450, 8, 406],⟨areaIndex (1,2,3),true,(53421/500000)⟩⟩, .regular ⟨.polynomial 42,[9, 441, 11, 444, 2],⟨areaIndex (1,3,7),true,(70341/500000)⟩⟩,
   .regular ⟨.polynomial 6,[445, 11, 8, 442, 3],⟨areaIndex (1,7,9),true,(155303/1000000)⟩⟩, .regular ⟨.polynomial 43,[2, 431, 11, 440, 25],⟨areaIndex (1,3,9),true,(108613/1000000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(108613/1000000)⟩, ⟨areaIndex (1,7,9),true,(155303/1000000)⟩, ⟨areaIndex (1,3,7),true,(70341/500000)⟩,
   ⟨areaIndex (1,2,3),true,(53421/500000)⟩, ⟨areaIndex (3,5,7),true,(291629/1000000)⟩, ⟨areaIndex (1,4,8),false,(56897/100000)⟩,
   ⟨areaIndex (0,3,5),true,(36801/100000)⟩, ⟨areaIndex (0,1,8),true,(309181/1000000)⟩, ⟨areaIndex (0,1,3),true,(72621/200000)⟩,
   ⟨areaIndex (2,3,5),true,(701591/1000000)⟩, ⟨areaIndex (1,4,9),true,(179451/250000)⟩, ⟨areaIndex (1,3,5),true,(701591/1000000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 44,[12, 25, 2, 20, 16],⟨areaIndex (1,3,8),true,(159109/1000000)⟩⟩, .regular ⟨.polynomial 45,[10, 433, 442, 435, 27],⟨areaIndex (3,5,9),true,(106753/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[11, 27, 21, 432, 19],⟨areaIndex (2,3,8),true,(70743/500000)⟩⟩, .regular ⟨.polynomial 8,[15, 425, 37, 435, 413],⟨areaIndex (3,4,8),true,(103087/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[33, 8, 15, 441, 383],⟨areaIndex (1,5,7),true,(106289/1000000)⟩⟩, .regular ⟨.polynomial 49,[17, 463, 437, 20, 5, 46, 415],⟨areaIndex (0,3,7),true,(49649/500000)⟩⟩,
   .regular ⟨.polynomial 50,[438, 13, 16, 468, 6, 43, 418],⟨areaIndex (0,8,9),true,(12517/100000)⟩⟩, .regular ⟨.polynomial 51,[454, 0, 451, 43, 41, 465, 425],⟨areaIndex (4,7,8),true,(103823/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[12, 446, 33, 61, 438, 447, 34],⟨areaIndex (5,7,8),true,(6057/62500)⟩⟩, .regular ⟨.polynomial 52,[17, 435, 15, 43, 478, 5, 420],⟨areaIndex (0,4,8),true,(75731/500000)⟩⟩,
   .regular ⟨.polynomial 21,[0, 3, 432],⟨areaIndex (0,4,9),true,(11551/31250)⟩⟩, .regular ⟨.polynomial 22,[422, 10, 441],⟨areaIndex (1,5,8),false,(369031/500000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (1,5,8),false,(369031/500000)⟩, ⟨areaIndex (0,4,9),true,(11551/31250)⟩, ⟨areaIndex (0,4,8),true,(75731/500000)⟩,
   ⟨areaIndex (5,7,8),true,(6057/62500)⟩, ⟨areaIndex (4,7,8),true,(103823/1000000)⟩, ⟨areaIndex (0,8,9),true,(12517/100000)⟩,
   ⟨areaIndex (0,3,7),true,(49649/500000)⟩, ⟨areaIndex (1,5,7),true,(106289/1000000)⟩, ⟨areaIndex (3,4,8),true,(103087/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(70743/500000)⟩, ⟨areaIndex (3,5,9),true,(106753/1000000)⟩, ⟨areaIndex (1,3,8),true,(159109/1000000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 53,[459, 456, 4],⟨areaIndex (1,4,8),true,(289823/1000000)⟩⟩, .regular ⟨.polynomial 24,[8, 457, 4],⟨areaIndex (1,5,8),true,(296201/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[11, 452, 10],⟨areaIndex (2,3,4),true,(337573/1000000)⟩⟩, .regular ⟨.polynomial 55,[7, 437, 39],⟨areaIndex (4,7,9),true,(314777/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[19],⟨areaIndex (1,2,5),true,(53421/500000)⟩⟩, .regular ⟨.polynomial 28,[26],⟨areaIndex (3,4,5),false,(298409/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[3],⟨areaIndex (2,4,5),false,(662427/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[437, 20, 477, 34, 481, 18, 446],⟨areaIndex (3,7,8),true,(101751/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[436, 16, 10, 482, 478, 38, 4],⟨areaIndex (7,8,9),true,(29493/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[433, 17, 8, 20, 490, 27, 481],⟨areaIndex (0,5,8),true,(45531/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[433, 452, 8, 21, 5, 401],⟨areaIndex (2,5,8),false,(666033/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,1,3, false⟩,[28, 15, 467, 470, 35, 22],⟨areaIndex (1,3,7),true,(35171/250000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(35171/250000)⟩, ⟨areaIndex (2,5,8),false,(666033/1000000)⟩, ⟨areaIndex (0,5,8),true,(45531/250000)⟩,
   ⟨areaIndex (7,8,9),true,(29493/250000)⟩, ⟨areaIndex (3,7,8),true,(101751/1000000)⟩, ⟨areaIndex (2,4,5),false,(662427/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(298409/1000000)⟩, ⟨areaIndex (1,2,5),true,(53421/500000)⟩, ⟨areaIndex (4,7,9),true,(314777/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(337573/1000000)⟩, ⟨areaIndex (1,5,8),true,(296201/1000000)⟩, ⟨areaIndex (1,4,8),true,(289823/1000000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,4), 8,3,4, false⟩,[434, 446, 37, 11, 36, 456],⟨areaIndex (3,4,8),true,(51549/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,3,9, true⟩,[13, 16, 469, 20, 25, 23, 452],⟨areaIndex (3,7,9),true,(96783/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[7, 101, 463, 465, 52, 8],⟨areaIndex (3,4,7),false,(539749/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[4, 18, 463, 464, 499, 496, 34],⟨areaIndex (0,1,7),true,(24637/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[1, 20, 8, 3, 40, 4],⟨areaIndex (1,3,8),true,(39783/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,9, false⟩,[2, 21, 9, 4, 29, 39, 30],⟨areaIndex (1,8,9),true,(232373/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[474, 10],⟨areaIndex (1,3,4),true,(701601/1000000)⟩⟩, .regular ⟨.polynomial 31,[475, 11],⟨areaIndex (1,3,5),true,(701601/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[476, 11],⟨areaIndex (1,4,9),true,(358911/500000)⟩⟩, .regular ⟨.polynomial 34,[5, 27, 9],⟨areaIndex (0,1,3),true,(363167/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[6, 493, 478],⟨areaIndex (0,1,8),true,(61837/200000)⟩⟩, .regular ⟨.polynomial 37,[497, 13, 465],⟨areaIndex (0,3,5),true,(92031/250000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(92031/250000)⟩, ⟨areaIndex (0,1,8),true,(61837/200000)⟩, ⟨areaIndex (0,1,3),true,(363167/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(358911/500000)⟩, ⟨areaIndex (1,3,5),true,(701601/1000000)⟩, ⟨areaIndex (1,3,4),true,(701601/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(232373/1000000)⟩, ⟨areaIndex (1,3,8),true,(39783/250000)⟩, ⟨areaIndex (0,1,7),true,(24637/200000)⟩,
   ⟨areaIndex (3,4,7),false,(539749/1000000)⟩, ⟨areaIndex (3,7,9),true,(96783/1000000)⟩, ⟨areaIndex (3,4,8),true,(51549/500000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 38,[446, 6, 458],⟨areaIndex (1,4,8),false,(142233/250000)⟩⟩, .regular ⟨.polynomial 41,[467, 17, 28],⟨areaIndex (3,5,7),true,(291663/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[495, 38, 492, 7, 448],⟨areaIndex (1,2,3),true,(26711/250000)⟩⟩, .regular ⟨.polynomial 42,[8, 483, 10, 486, 2],⟨areaIndex (1,3,7),true,(140699/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[487, 10, 7, 484, 3],⟨areaIndex (1,7,9),true,(77661/500000)⟩⟩, .regular ⟨.polynomial 43,[2, 473, 10, 482, 67],⟨areaIndex (1,3,9),true,(21723/200000)⟩⟩,
   .regular ⟨.polynomial 44,[11, 22, 2, 17, 15],⟨areaIndex (1,3,8),true,(159137/1000000)⟩⟩, .regular ⟨.polynomial 8,[12, 465, 30, 475, 453],⟨areaIndex (3,4,8),true,(103099/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[27, 6, 12, 481, 423],⟨areaIndex (1,5,7),true,(13287/125000)⟩⟩, .regular ⟨.polynomial 50,[477, 10, 12, 507, 3, 35, 457],⟨areaIndex (0,8,9),true,(25039/200000)⟩⟩,
   .regular ⟨.polynomial 51,[493, 0, 490, 35, 33, 504, 464],⟨areaIndex (4,7,8),true,(103871/1000000)⟩⟩, .regular ⟨.polynomial 59,[9, 485, 27, 100, 477, 486, 73],⟨areaIndex (5,7,8),true,(96921/1000000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(96921/1000000)⟩, ⟨areaIndex (4,7,8),true,(103871/1000000)⟩, ⟨areaIndex (0,8,9),true,(25039/200000)⟩,
   ⟨areaIndex (1,5,7),true,(13287/125000)⟩, ⟨areaIndex (3,4,8),true,(103099/1000000)⟩, ⟨areaIndex (1,3,8),true,(159137/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(21723/200000)⟩, ⟨areaIndex (1,7,9),true,(77661/500000)⟩, ⟨areaIndex (1,3,7),true,(140699/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(26711/250000)⟩, ⟨areaIndex (3,5,7),true,(291663/1000000)⟩, ⟨areaIndex (1,4,8),false,(142233/250000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 52,[14, 474, 12, 35, 517, 4, 459],⟨areaIndex (0,4,8),true,(151543/1000000)⟩⟩, .regular ⟨.polynomial 21,[0, 3, 471],⟨areaIndex (0,4,9),true,(184869/500000)⟩⟩,
   .regular ⟨.polynomial 53,[497, 494, 3],⟨areaIndex (1,4,8),true,(289871/1000000)⟩⟩, .regular ⟨.polynomial 24,[6, 495, 3],⟨areaIndex (1,5,8),true,(296217/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[5, 474, 31],⟨areaIndex (4,7,9),true,(314843/1000000)⟩⟩, .regular ⟨.polynomial 27,[14],⟨areaIndex (1,2,5),true,(26711/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[472, 13, 512, 26, 516, 11, 481],⟨areaIndex (3,7,8),true,(20351/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[471, 11, 6, 517, 513, 29, 2],⟨areaIndex (7,8,9),true,(5899/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[468, 12, 5, 13, 525, 20, 516],⟨areaIndex (0,5,8),true,(7287/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[468, 487, 5, 14, 3, 436],⟨areaIndex (2,5,8),false,(666007/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[0, 10, 494, 495, 530, 527, 23],⟨areaIndex (0,1,7),true,(123187/1000000)⟩⟩, .regular ⟨.polynomial 30,[503, 4],⟨areaIndex (1,3,4),true,(140321/200000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(140321/200000)⟩, ⟨areaIndex (0,1,7),true,(123187/1000000)⟩, ⟨areaIndex (2,5,8),false,(666007/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(7287/40000)⟩, ⟨areaIndex (7,8,9),true,(5899/50000)⟩, ⟨areaIndex (3,7,8),true,(20351/200000)⟩,
   ⟨areaIndex (1,2,5),true,(26711/250000)⟩, ⟨areaIndex (4,7,9),true,(314843/1000000)⟩, ⟨areaIndex (1,5,8),true,(296217/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(289871/1000000)⟩, ⟨areaIndex (0,4,9),true,(184869/500000)⟩, ⟨areaIndex (0,4,8),true,(151543/1000000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 32,[504, 4],⟨areaIndex (1,4,9),true,(71783/100000)⟩⟩, .regular ⟨.polynomial 35,[2, 520, 505],⟨areaIndex (0,1,8),true,(309187/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[524, 5, 492],⟨areaIndex (0,3,5),true,(14727/40000)⟩⟩, .regular ⟨.polynomial 50,[495, 1, 2, 525, 21, 14, 475],⟨areaIndex (0,8,9),true,(62603/500000)⟩⟩,
   .regular ⟨.polynomial 51,[511, 0, 508, 14, 13, 522, 482],⟨areaIndex (4,7,8),true,(103893/1000000)⟩⟩, .regular ⟨.polynomial 53,[512, 509, 0],⟨areaIndex (1,4,8),true,(289893/1000000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(289893/1000000)⟩, ⟨areaIndex (4,7,8),true,(103893/1000000)⟩, ⟨areaIndex (0,8,9),true,(62603/500000)⟩,
   ⟨areaIndex (0,3,5),true,(14727/40000)⟩, ⟨areaIndex (0,1,8),true,(309187/1000000)⟩, ⟨areaIndex (1,4,9),true,(71783/100000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(14727/40000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,3,4),true,(140321/200000)⟩, ⟨areaIndex (1,4,8),true,(289893/1000000)⟩, ⟨areaIndex (1,4,9),true,(71783/100000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩]

theorem exported_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : ∀ e ∈ exported, e.Holds (areaVars W) := by
  have hx := S.domain.area_vars
  have hr := clauses_hold S hs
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
  have hsub : exported.all (state39.contains) = true := by decide +kernel
  intro e he
  exact hb40 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmppmppmpStage1
