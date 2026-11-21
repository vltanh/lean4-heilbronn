module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_EF/rpmpmp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RpmpmpStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119811/1000000),(838053/1000000)), ((105659/1000000),(28713/50000)), ((206633/500000),(881867/1000000)), ((415943/1000000),(907/1000)), ((105659/1000000),(881867/1000000)), ((415943/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((198659/1000000),(907/1000)), ((119811/1000000),(333687/500000)), ((198659/1000000),(907/1000)), ((179717/500000),(907/1000)), ((148327/250000),(1)), ((119813/1000000),(748499/1000000))]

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
   Bracket.fact (0,3,7) true, Bracket.fact (2,4,7) false, Bracket.fact (3,5,8) true,
   Bracket.fact (4,8,9) false, Bracket.fact (5,7,9) true, Bracket.fact (1,7,9) false,
   Bracket.fact (1,3,7) true, Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true,
   Bracket.fact (0,2,7) true, Bracket.fact (0,8,9) false, Bracket.fact (0,2,8) true,
   Bracket.fact (2,4,8) false, Bracket.fact (0,7,9) false, Bracket.fact (3,5,7) true,
   Bracket.fact (4,7,9) true, Bracket.fact (5,8,9) false, Bracket.fact (0,3,8) true]

def seeds : List Endpoint :=
  [⟨areaIndex (3,4,9),false,(347/500)⟩, ⟨areaIndex (2,5,9),false,(448031593867/500000000000)⟩, ⟨areaIndex (2,3,5),false,(480783131/500000000)⟩,
   ⟨areaIndex (2,3,4),false,(865733549/1000000000)⟩, ⟨areaIndex (1,4,9),false,(894341/1000000)⟩, ⟨areaIndex (1,3,9),false,(704013608767/1000000000000)⟩,
   ⟨areaIndex (1,3,5),false,(990173713/1000000000)⟩, ⟨areaIndex (1,3,4),false,(894341/1000000)⟩, ⟨areaIndex (1,2,8),false,(44001291/62500000)⟩,
   ⟨areaIndex (0,5,9),false,(880189/1000000)⟩, ⟨areaIndex (0,3,5),false,(880189/1000000)⟩, ⟨areaIndex (0,3,4),false,(212224997253/250000000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,7),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(279/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(279/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,9),true,(279/1000)⟩, ⟨areaIndex (2,4,8),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(105659/1000000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,4),true,(347/500)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(105659/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,3,4),true,(347/500)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,8),true,(279/1000)⟩, ⟨areaIndex (1,2,5),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),true,(93/1000)⟩, ⟨areaIndex (0,8,9),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(279/1000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(347/500)⟩, ⟨areaIndex (0,3,4),true,(347/500)⟩,
   ⟨areaIndex (0,2,4),true,(155475030829/1000000000000)⟩, ⟨areaIndex (0,2,3),true,(30274035889/125000000000)⟩, ⟨areaIndex (0,1,9),true,(93/1000)⟩,
   ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(105659/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(37775002747/250000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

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
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (448031593867/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (480783131/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (865733549/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (894341/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,9) false false
      [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3])] (704013608767/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (990173713/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (894341/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,8) true false
      [((1),[2, 11]), ((-1),[1, 11])] (44001291/62500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (880189/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (880189/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (212224997253/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (105659/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (105659/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (155475030829/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (30274035889/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (105659/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (37775002747/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,3,4) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (2,3,4) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨3,0,1,4,7⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨3,0,2,4,7⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨3,0,2,4,8⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨3,0,2,4,9⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨3,0,4,5,8⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨3,1,2,4,8⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨3,1,2,4,9⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨4,0,2,3,8⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨8,0,3,4,9⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 0 3 1 2 7 8

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 0 3 2 4 5 7

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 0 3 2 4 5 8

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 0 3 4 5 7 9

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 0 3 4 5 8 9

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 0 4 1 3 7 8

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 0 7 1 2 3 4

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 0 7 2 3 4 8

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 0 7 2 3 5 8

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 1 5 0 2 3 4

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 1 7 2 3 4 8

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .six 1 7 2 3 4 9

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .six 2 4 0 3 5 8

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .six 2 7 0 1 3 4

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .six 2 7 0 3 4 8

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .six 2 8 0 1 3 4

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .six 3 5 0 2 4 8

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .six 3 5 1 2 4 8

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .six 7 8 0 1 3 4

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .six 7 8 0 3 4 5

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .affine (0,2,7,8)

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .affine (0,3,4,8)

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .affine (0,3,7,8)

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .affine (1,2,7,8)

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .affine (1,3,4,8)

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .affine (1,4,7,9)

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .affine (2,3,4,8)

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .affine (2,4,7,9)

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .affine (3,4,7,8)

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .affine (3,4,8,9)

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .affine (3,5,7,8)

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .affine (3,5,8,9)

def clause42 : Clause := [(relation42.index facts false).getD []]

def terms43 : SignedPoly := [((-1),[(1,2,8),(2,4,8)]), ((-1023/1000),[(1,2,8)]), ((1023/1000),[(1,2,4)])]

def clause43 : Clause := [(terms43.index facts).getD []]

theorem clause43_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause43).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms43 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 2) (b := 1) (c := 0) (d := 4) (e := 8) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms43,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms44 : SignedPoly := [((-1),[(0,2,8),(2,4,8)]), ((-1023/1000),[(0,2,8)]), ((1023/1000),[(0,2,4)])]

def clause44 : Clause := [(terms44.index facts).getD []]

theorem clause44_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause44).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms44 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 2) (b := 0) (c := 5) (d := 4) (e := 8) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms44,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms45 : SignedPoly := [((1),[(1,2,8),(1,3,8)]), ((-1023/1000),[(1,2,8)]), ((1023/1000),[(1,2,3)])]

def clause45 : Clause := [(terms45.index facts).getD []]

theorem clause45_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause45).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms45 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 2) (c := 9) (d := 3) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms45,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms46 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause46 : Clause := [(terms46.index facts).getD []]

theorem clause46_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause46).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms46 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms46,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms47 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause47 : Clause := [(terms47.index facts).getD []]

theorem clause47_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause47).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms47 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms47,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms48 : SignedPoly := [((-10137/20000),[]), ((1),[(0,3,4)]), ((-1),[(0,7,8)]), ((-1),[(4,7,8)])]

def clause48 : Clause := [(terms48.index facts).getD []]

theorem clause48_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause48).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms48 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 4 0 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms48,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms49 : SignedPoly := [((-10137/20000),[]), ((1),[(0,3,5)]), ((-1),[(0,7,8)]), ((-1),[(5,7,8)])]

def clause49 : Clause := [(terms49.index facts).getD []]

theorem clause49_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause49).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms49 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 0 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms49,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms50 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,4)]), ((-1),[(1,7,8)]), ((-1),[(4,7,8)])]

def clause50 : Clause := [(terms50.index facts).getD []]

theorem clause50_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause50).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms50 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 4 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms50,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms51 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((-1),[(1,7,8)]), ((-1),[(5,7,8)])]

def clause51 : Clause := [(terms51.index facts).getD []]

theorem clause51_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause51).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms51 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms51,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation52 : Relation := .fan (1,2,8) 7

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .fan (1,3,8) 7

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .fan (1,4,9) 7

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .fan (1,8,9) 7

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .fan (2,4,8) 7

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .fan (3,4,7) 8

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .fan (3,4,9) 8

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .fan (3,5,7) 8

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .plucker ⟨4,0,1,2,3⟩

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .plucker ⟨4,1,5,8,9⟩

def clause61 : Clause := [(relation61.index facts false).getD []]

def relation62 : Relation := .plucker ⟨8,1,2,3,4⟩

def clause62 : Clause := [(relation62.index facts false).getD []]

def relation63 : Relation := .plucker ⟨8,1,3,4,7⟩

def clause63 : Clause := [(relation63.index facts false).getD []]

def relation64 : Relation := .plucker ⟨8,1,3,4,9⟩

def clause64 : Clause := [(relation64.index facts false).getD []]

def relation65 : Relation := .six 0 3 1 7 8 9

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .six 1 8 0 3 4 7

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .six 1 8 0 3 7 9

def clause67 : Clause := [(relation67.index facts true).getD []]

def relation68 : Relation := .six 2 3 4 5 7 9

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .six 2 7 0 3 4 5

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .six 3 7 0 1 2 4

def clause70 : Clause := [(relation70.index facts true).getD []]

def relation71 : Relation := .six 3 7 0 1 2 5

def clause71 : Clause := [(relation71.index facts true).getD []]

def relation72 : Relation := .six 7 8 0 1 2 4

def clause72 : Clause := [(relation72.index facts false).getD []]

def relation73 : Relation := .six 7 8 0 1 2 5

def clause73 : Clause := [(relation73.index facts false).getD []]

def relation74 : Relation := .affine (1,3,7,8)

def clause74 : Clause := [(relation74.index facts false).getD []]

def relation75 : Relation := .affine (1,7,8,9)

def clause75 : Clause := [(relation75.index facts false).getD []]

def terms76 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,4)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause76 : Clause := [(terms76.index facts).getD []]

theorem clause76_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause76).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms76 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms76,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation77 : Relation := .fan (0,4,9) 7

def clause77 : Clause := [(relation77.index facts false).getD []]

def relation78 : Relation := .fan (1,3,4) 8

def clause78 : Clause := [(relation78.index facts true).getD []]

def relation79 : Relation := .fan (1,3,5) 8

def clause79 : Clause := [(relation79.index facts true).getD []]

def relation80 : Relation := .fan (3,5,9) 8

def clause80 : Clause := [(relation80.index facts true).getD []]

def relation81 : Relation := .plucker ⟨3,0,1,2,4⟩

def clause81 : Clause := [(relation81.index facts true).getD []]

def relation82 : Relation := .plucker ⟨3,0,2,5,9⟩

def clause82 : Clause := [(relation82.index facts false).getD []]

def relation83 : Relation := .plucker ⟨3,1,2,5,9⟩

def clause83 : Clause := [(relation83.index facts false).getD []]

def relation84 : Relation := .plucker ⟨4,0,5,8,9⟩

def clause84 : Clause := [(relation84.index facts false).getD []]

def relation85 : Relation := .plucker ⟨7,1,3,4,8⟩

def clause85 : Clause := [(relation85.index facts true).getD []]

def relation86 : Relation := .plucker ⟨8,0,3,4,5⟩

def clause86 : Clause := [(relation86.index facts false).getD []]

def relation87 : Relation := .plucker ⟨8,2,3,4,5⟩

def clause87 : Clause := [(relation87.index facts false).getD []]

def relation88 : Relation := .six 1 8 0 2 3 7

def clause88 : Clause := [(relation88.index facts true).getD []]

def relation89 : Relation := .six 1 8 0 3 5 7

def clause89 : Clause := [(relation89.index facts true).getD []]

def relation90 : Relation := .six 2 8 4 5 7 9

def clause90 : Clause := [(relation90.index facts true).getD []]

def relation91 : Relation := .affine (1,3,5,8)

def clause91 : Clause := [(relation91.index facts true).getD []]

def relation92 : Relation := .plucker ⟨4,0,2,5,8⟩

def clause92 : Clause := [(relation92.index facts false).getD []]

def relation93 : Relation := .plucker ⟨7,0,1,3,4⟩

def clause93 : Clause := [(relation93.index facts false).getD []]

def relation94 : Relation := .plucker ⟨7,1,2,3,8⟩

def clause94 : Clause := [(relation94.index facts true).getD []]

def relation95 : Relation := .six 1 5 2 3 4 8

def clause95 : Clause := [(relation95.index facts false).getD []]

def relation96 : Relation := .six 2 4 1 3 5 8

def clause96 : Clause := [(relation96.index facts true).getD []]

def relation97 : Relation := .six 4 8 0 2 3 5

def clause97 : Clause := [(relation97.index facts true).getD []]

def relation98 : Relation := .affine (0,2,3,8)

def clause98 : Clause := [(relation98.index facts true).getD []]

def relation99 : Relation := .affine (1,2,3,8)

def clause99 : Clause := [(relation99.index facts true).getD []]

def relation100 : Relation := .fan (0,3,4) 7

def clause100 : Clause := [(relation100.index facts true).getD []]

def relation101 : Relation := .fan (0,3,5) 8

def clause101 : Clause := [(relation101.index facts true).getD []]

def relation102 : Relation := .fan (1,3,4) 7

def clause102 : Clause := [(relation102.index facts true).getD []]

def relation103 : Relation := .plucker ⟨1,3,4,7,8⟩

def clause103 : Clause := [(relation103.index facts false).getD []]

def relation104 : Relation := .plucker ⟨2,3,4,7,8⟩

def clause104 : Clause := [(relation104.index facts true).getD []]

def relation105 : Relation := .plucker ⟨7,0,1,4,8⟩

def clause105 : Clause := [(relation105.index facts true).getD []]

def relation106 : Relation := .plucker ⟨8,0,2,3,4⟩

def clause106 : Clause := [(relation106.index facts false).getD []]

def relation107 : Relation := .plucker ⟨8,0,2,3,7⟩

def clause107 : Clause := [(relation107.index facts false).getD []]

def relation108 : Relation := .plucker ⟨8,0,2,4,5⟩

def clause108 : Clause := [(relation108.index facts false).getD []]

def relation109 : Relation := .plucker ⟨8,1,2,3,7⟩

def clause109 : Clause := [(relation109.index facts false).getD []]

def relation110 : Relation := .plucker ⟨8,1,2,4,5⟩

def clause110 : Clause := [(relation110.index facts false).getD []]

def relation111 : Relation := .plucker ⟨8,2,3,4,7⟩

def clause111 : Clause := [(relation111.index facts true).getD []]

def relation112 : Relation := .plucker ⟨8,3,4,5,7⟩

def clause112 : Clause := [(relation112.index facts true).getD []]

def relation113 : Relation := .six 0 3 1 4 5 8

def clause113 : Clause := [(relation113.index facts false).getD []]

def relation114 : Relation := .six 0 3 1 4 7 8

def clause114 : Clause := [(relation114.index facts false).getD []]

def relation115 : Relation := .six 0 3 1 5 7 8

def clause115 : Clause := [(relation115.index facts false).getD []]

def relation116 : Relation := .six 1 5 3 4 7 8

def clause116 : Clause := [(relation116.index facts false).getD []]

def relation117 : Relation := .six 2 7 1 3 4 8

def clause117 : Clause := [(relation117.index facts true).getD []]

def relation118 : Relation := .six 3 5 1 4 7 8

def clause118 : Clause := [(relation118.index facts true).getD []]

def relation119 : Relation := .six 3 7 2 4 5 8

def clause119 : Clause := [(relation119.index facts true).getD []]

def relation120 : Relation := .six 3 8 0 1 4 7

def clause120 : Clause := [(relation120.index facts false).getD []]

def relation121 : Relation := .six 4 7 0 1 2 3

def clause121 : Clause := [(relation121.index facts false).getD []]

def relation122 : Relation := .affine (0,2,3,5)

def clause122 : Clause := [(relation122.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90, clause91, clause92, clause93, clause94, clause95, clause96, clause97, clause98, clause99, clause100, clause101, clause102, clause103, clause104, clause105, clause106, clause107, clause108, clause109, clause110, clause111, clause112, clause113, clause114, clause115, clause116, clause117, clause118, clause119, clause120, clause121, clause122]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   clause43_holds S hs,
   clause44_holds S hs,
   clause45_holds S hs,
   clause46_holds S hs,
   clause47_holds S hs,
   clause48_holds S hs,
   clause49_holds S hs,
   clause50_holds S hs,
   clause51_holds S hs,
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 false (by decide) (by decide +kernel),
   clause76_holds S hs,
   UpperPairSidePair.equation_clause hs relation77 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation86 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation87 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation88 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation89 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation90 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation91 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation92 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation93 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation94 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation95 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation96 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation97 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation98 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation99 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation100 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation101 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation102 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation103 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation104 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation105 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation106 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation107 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation108 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation109 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation110 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation111 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation112 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation113 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation114 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation115 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation116 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation117 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation118 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation119 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation120 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation121 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation122 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[11, 47, 22],⟨areaIndex (0,4,8),false,(4769/10000)⟩⟩, .regular ⟨.polynomial 1,[4, 29, 23],⟨areaIndex (2,3,8),false,(246867/500000)⟩⟩,
   .regular ⟨.polynomial 2,[59, 25, 50, 39, 13],⟨areaIndex (1,3,7),true,(12569/100000)⟩⟩, .regular ⟨.polynomial 3,[55, 26, 51, 36, 14],⟨areaIndex (2,3,7),true,(155629/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[56, 26, 51, 37, 15],⟨areaIndex (2,3,8),true,(254623/1000000)⟩⟩, .regular ⟨.polynomial 4,[16, 3, 57, 27, 38],⟨areaIndex (0,3,8),false,(14287/25000)⟩⟩,
   .regular ⟨.polynomial 5,[58, 27, 56, 37, 9],⟨areaIndex (0,3,9),true,(152603/1000000)⟩⟩, .regular ⟨.polynomial 6,[57, 27, 54, 31, 17],⟨areaIndex (3,4,8),true,(51403/500000)⟩⟩,
   .regular ⟨.polynomial 7,[15, 6, 50, 0, 41],⟨areaIndex (1,3,8),false,(622487/1000000)⟩⟩, .regular ⟨.polynomial 8,[51, 30, 46, 40, 12],⟨areaIndex (1,3,9),true,(52261/500000)⟩⟩,
   .regular ⟨.polynomial 9,[61, 2, 60, 38, 13],⟨areaIndex (0,4,8),true,(121059/500000)⟩⟩, .regular ⟨.polynomial 10,[58, 25, 54, 3, 10],⟨areaIndex (3,8,9),true,(14319/125000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(14319/125000)⟩, ⟨areaIndex (0,4,8),true,(121059/500000)⟩, ⟨areaIndex (1,3,9),true,(52261/500000)⟩,
   ⟨areaIndex (1,3,8),false,(622487/1000000)⟩, ⟨areaIndex (3,4,8),true,(51403/500000)⟩, ⟨areaIndex (0,3,9),true,(152603/1000000)⟩,
   ⟨areaIndex (0,3,8),false,(14287/25000)⟩, ⟨areaIndex (2,3,8),true,(254623/1000000)⟩, ⟨areaIndex (2,3,7),true,(155629/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(12569/100000)⟩, ⟨areaIndex (2,3,8),false,(246867/500000)⟩, ⟨areaIndex (0,4,8),false,(4769/10000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[38, 69, 46, 64, 51, 60, 6],⟨areaIndex (1,2,7),true,(21881/200000)⟩⟩, .regular ⟨.polynomial 12,[43, 61, 31, 65, 42, 62, 24],⟨areaIndex (2,5,7),true,(57069/500000)⟩⟩,
   .regular ⟨.polynomial 13,[44, 61, 31, 66, 42, 63, 25],⟨areaIndex (2,5,8),true,(289349/1000000)⟩⟩, .regular ⟨.polynomial 14,[33, 8, 28, 65, 31, 63, 25],⟨areaIndex (4,7,9),true,(99277/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[33, 9, 30, 65, 32, 63, 27],⟨areaIndex (5,8,9),true,(123313/1000000)⟩⟩, .regular ⟨.polynomial 16,[14, 6, 36, 73, 51, 67, 8],⟨areaIndex (0,4,7),true,(168357/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[60, 0, 51, 72, 59, 66, 25],⟨areaIndex (0,2,7),true,(6209/62500)⟩⟩, .regular ⟨.polynomial 18,[52, 64, 11, 0, 47, 67, 17],⟨areaIndex (0,4,7),true,(5099/25000)⟩⟩,
   .regular ⟨.polynomial 19,[52, 65, 40, 1, 5, 68, 18],⟨areaIndex (0,5,7),true,(6373/31250)⟩⟩, .regular ⟨.polynomial 20,[73, 56, 54, 76, 71, 61, 27],⟨areaIndex (0,2,4),true,(9763/62500)⟩⟩,
   .regular ⟨.polynomial 21,[55, 56, 14, 9, 50, 19, 20],⟨areaIndex (1,4,7),true,(224527/1000000)⟩⟩, .regular ⟨.polynomial 22,[44, 10, 50, 20, 54, 0, 26],⟨areaIndex (1,7,9),true,(99883/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(99883/1000000)⟩, ⟨areaIndex (1,4,7),true,(224527/1000000)⟩, ⟨areaIndex (0,2,4),true,(9763/62500)⟩,
   ⟨areaIndex (0,5,7),true,(6373/31250)⟩, ⟨areaIndex (0,4,7),true,(5099/25000)⟩, ⟨areaIndex (0,2,7),true,(6209/62500)⟩,
   ⟨areaIndex (0,4,7),true,(168357/1000000)⟩, ⟨areaIndex (5,8,9),true,(123313/1000000)⟩, ⟨areaIndex (4,7,9),true,(99277/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(289349/1000000)⟩, ⟨areaIndex (2,5,7),true,(57069/500000)⟩, ⟨areaIndex (1,2,7),true,(21881/200000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[73, 52, 44, 2, 71, 54, 27],⟨areaIndex (0,5,8),true,(137243/500000)⟩⟩, .regular ⟨.polynomial 24,[82, 54, 75, 12, 81, 21, 32],⟨areaIndex (0,2,7),true,(23799/200000)⟩⟩,
   .regular ⟨.polynomial 25,[76, 52, 18, 0, 73, 55, 25],⟨areaIndex (2,3,7),true,(53849/250000)⟩⟩, .regular ⟨.polynomial 26,[84, 55, 77, 66, 83, 22, 34],⟨areaIndex (0,2,8),true,(7343/25000)⟩⟩,
   .regular ⟨.polynomial 27,[6, 48, 56, 77, 0, 52, 30],⟨areaIndex (0,4,8),true,(3061/12500)⟩⟩, .regular ⟨.polynomial 28,[70, 49, 57, 65, 68, 53, 31],⟨areaIndex (1,4,8),true,(7417/31250)⟩⟩,
   .regular ⟨.polynomial 29,[87, 45, 80, 64, 86, 49, 37],⟨areaIndex (0,7,8),true,(49433/500000)⟩⟩, .regular ⟨.polynomial 30,[55, 0, 77, 50, 80, 46, 42],⟨areaIndex (5,7,8),true,(97049/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[6, 1, 58],⟨areaIndex (0,2,8),true,(310861/1000000)⟩⟩, .regular ⟨.polynomial 32,[44, 4, 25],⟨areaIndex (0,3,8),false,(250607/500000)⟩⟩,
   .regular ⟨.polynomial 33,[82, 3, 53],⟨areaIndex (0,3,8),true,(142433/500000)⟩⟩, .regular ⟨.polynomial 34,[22, 69, 61],⟨areaIndex (1,2,8),true,(59081/200000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(59081/200000)⟩, ⟨areaIndex (0,3,8),true,(142433/500000)⟩, ⟨areaIndex (0,3,8),false,(250607/500000)⟩,
   ⟨areaIndex (0,2,8),true,(310861/1000000)⟩, ⟨areaIndex (5,7,8),true,(97049/1000000)⟩, ⟨areaIndex (0,7,8),true,(49433/500000)⟩,
   ⟨areaIndex (1,4,8),true,(7417/31250)⟩, ⟨areaIndex (0,4,8),true,(3061/12500)⟩, ⟨areaIndex (0,2,8),true,(7343/25000)⟩,
   ⟨areaIndex (2,3,7),true,(53849/250000)⟩, ⟨areaIndex (0,2,7),true,(23799/200000)⟩, ⟨areaIndex (0,5,8),true,(137243/500000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 35,[43, 6, 28],⟨areaIndex (1,3,8),false,(554191/1000000)⟩⟩, .regular ⟨.polynomial 36,[14, 13, 21],⟨areaIndex (1,4,9),true,(423687/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[41, 33, 30],⟨areaIndex (2,4,8),false,(101661/200000)⟩⟩, .regular ⟨.polynomial 38,[68, 64, 23],⟨areaIndex (2,4,9),true,(285277/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[32, 59, 55],⟨areaIndex (3,4,7),true,(144403/500000)⟩⟩, .regular ⟨.polynomial 40,[33, 29, 55],⟨areaIndex (3,4,9),true,(155179/500000)⟩⟩,
   .regular ⟨.polynomial 41,[62, 61, 10],⟨areaIndex (3,5,7),true,(283049/1000000)⟩⟩, .regular ⟨.polynomial 42,[63, 31, 26],⟨areaIndex (3,5,9),true,(66173/200000)⟩⟩,
   .support 43 ⟨areaIndex (1,2,8), areaIndex (2,4,8), areaIndex (1,2,4), (1023/1000)⟩ [8, 5] ⟨areaIndex (1,2,4),true,(1189/8000)⟩, .support 44 ⟨areaIndex (0,2,8), areaIndex (2,4,8), areaIndex (0,2,4), (1023/1000)⟩ [12, 6] ⟨areaIndex (0,2,4),true,(156401/1000000)⟩,
   .support 45 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [10, 9] ⟨areaIndex (1,2,3),true,(67687/500000)⟩, .regular ⟨.polynomial 46,[0],⟨areaIndex (1,2,5),true,(67687/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(67687/500000)⟩, ⟨areaIndex (1,2,3),true,(67687/500000)⟩, ⟨areaIndex (0,2,4),true,(156401/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(1189/8000)⟩, ⟨areaIndex (3,5,9),true,(66173/200000)⟩, ⟨areaIndex (3,5,7),true,(283049/1000000)⟩,
   ⟨areaIndex (3,4,9),true,(155179/500000)⟩, ⟨areaIndex (3,4,7),true,(144403/500000)⟩, ⟨areaIndex (2,4,9),true,(285277/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(101661/200000)⟩, ⟨areaIndex (1,4,9),true,(423687/1000000)⟩, ⟨areaIndex (1,3,8),false,(554191/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 47,[72],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,0,4, false⟩,[60, 8, 29, 97, 60],⟨areaIndex (0,4,7),false,(233547/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,1,3, false⟩,[61, 9, 30, 98, 107, 87],⟨areaIndex (1,3,7),true,(31859/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,9, false⟩,[62, 10, 31, 99, 104, 41, 13],⟨areaIndex (1,7,9),true,(32999/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,2,3, false⟩,[63, 44, 23, 17, 104, 85],⟨areaIndex (2,3,8),true,(32777/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,0,4, false⟩,[63, 73, 28, 18, 64, 99],⟨areaIndex (0,4,8),false,(14199/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,4, false⟩,[64, 74, 29, 19, 110, 61, 89],⟨areaIndex (1,4,8),false,(465041/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,4, false⟩,[65, 75, 30, 20, 9, 58, 85],⟨areaIndex (2,4,8),false,(443353/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,3,4, false⟩,[66, 76, 31, 21, 106, 80],⟨areaIndex (3,4,8),true,(51713/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,3,9, true⟩,[67, 77, 32, 22, 50, 13],⟨areaIndex (3,8,9),true,(24641/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,1,2, false⟩,[24, 77, 27, 106, 116, 11, 22],⟨areaIndex (1,2,7),true,(69457/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,4,8, true⟩,[68, 72, 103, 38, 30, 76, 73],⟨areaIndex (4,7,8),true,(109047/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(109047/1000000)⟩, ⟨areaIndex (1,2,7),true,(69457/500000)⟩, ⟨areaIndex (3,8,9),true,(24641/200000)⟩,
   ⟨areaIndex (3,4,8),true,(51713/500000)⟩, ⟨areaIndex (2,4,8),false,(443353/1000000)⟩, ⟨areaIndex (1,4,8),false,(465041/1000000)⟩,
   ⟨areaIndex (0,4,8),false,(14199/31250)⟩, ⟨areaIndex (2,3,8),true,(32777/125000)⟩, ⟨areaIndex (1,7,9),true,(32999/250000)⟩,
   ⟨areaIndex (1,3,7),true,(31859/250000)⟩, ⟨areaIndex (0,4,7),false,(233547/500000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[68, 86, 94, 1, 95, 90, 77],⟨areaIndex (4,5,7),true,(12043/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[68, 20, 38, 10, 99, 92, 21],⟨areaIndex (2,7,9),true,(120397/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[65, 5, 90, 9, 120, 119, 118],⟨areaIndex (0,1,8),true,(57779/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,3, true⟩,[66, 6, 91, 10, 115, 74],⟨areaIndex (0,3,8),false,(444977/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,7, true⟩,[67, 7, 92, 11, 38, 112, 14],⟨areaIndex (0,7,8),false,(8663/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[68, 8, 93, 12, 18, 72],⟨areaIndex (1,3,8),false,(241553/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,9, true⟩,[69, 9, 94, 13, 104, 71, 70],⟨areaIndex (1,8,9),false,(715051/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[70, 10, 95, 14, 70],⟨areaIndex (2,3,8),false,(120827/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,3,9, true⟩,[12, 8, 94, 97, 99, 26, 10],⟨areaIndex (3,7,9),true,(14493/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,4,8, true⟩,[70, 82, 7, 55, 97, 86, 83],⟨areaIndex (4,7,8),true,(7019/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[70, 84, 12, 13, 27, 9, 83],⟨areaIndex (5,7,8),true,(119061/1000000)⟩⟩, .regular ⟨.polynomial 48,[40, 1],⟨areaIndex (0,3,4),true,(35901/50000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(35901/50000)⟩, ⟨areaIndex (5,7,8),true,(119061/1000000)⟩, ⟨areaIndex (4,7,8),true,(7019/62500)⟩,
   ⟨areaIndex (3,7,9),true,(14493/100000)⟩, ⟨areaIndex (2,3,8),false,(120827/250000)⟩, ⟨areaIndex (1,8,9),false,(715051/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(241553/500000)⟩, ⟨areaIndex (0,7,8),false,(8663/40000)⟩, ⟨areaIndex (0,3,8),false,(444977/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(57779/500000)⟩, ⟨areaIndex (2,7,9),true,(120397/1000000)⟩, ⟨areaIndex (4,5,7),true,(12043/125000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 49,[41, 1],⟨areaIndex (0,3,5),true,(724777/1000000)⟩⟩, .regular ⟨.polynomial 50,[107, 3],⟨areaIndex (1,3,4),true,(356077/500000)⟩⟩,
   .regular ⟨.polynomial 51,[108, 3],⟨areaIndex (1,3,5),true,(718911/1000000)⟩⟩, .regular ⟨.polynomial 52,[16, 109, 101],⟨areaIndex (1,2,8),true,(162457/500000)⟩⟩,
   .regular ⟨.polynomial 53,[25, 110, 95],⟨areaIndex (1,3,8),true,(78359/250000)⟩⟩, .regular ⟨.polynomial 53,[11, 111, 96],⟨areaIndex (1,3,7),false,(148553/500000)⟩⟩,
   .regular ⟨.polynomial 54,[55, 26, 62],⟨areaIndex (1,4,9),true,(2279/5000)⟩⟩, .regular ⟨.polynomial 55,[113, 27, 91],⟨areaIndex (1,8,9),true,(79499/250000)⟩⟩,
   .regular ⟨.polynomial 56,[109, 106, 10],⟨areaIndex (2,4,8),true,(4661/15625)⟩⟩, .regular ⟨.polynomial 57,[24, 100, 11],⟨areaIndex (3,4,7),true,(30873/100000)⟩⟩,
   .regular ⟨.polynomial 58,[25, 24, 96],⟨areaIndex (3,4,9),true,(319631/1000000)⟩⟩, .regular ⟨.polynomial 59,[103, 102, 12],⟨areaIndex (3,5,7),true,(305061/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(305061/1000000)⟩, ⟨areaIndex (3,4,9),true,(319631/1000000)⟩, ⟨areaIndex (3,4,7),true,(30873/100000)⟩,
   ⟨areaIndex (2,4,8),true,(4661/15625)⟩, ⟨areaIndex (1,8,9),true,(79499/250000)⟩, ⟨areaIndex (1,4,9),true,(2279/5000)⟩,
   ⟨areaIndex (1,3,7),false,(148553/500000)⟩, ⟨areaIndex (1,3,8),true,(78359/250000)⟩, ⟨areaIndex (1,2,8),true,(162457/500000)⟩,
   ⟨areaIndex (1,3,5),true,(718911/1000000)⟩, ⟨areaIndex (1,3,4),true,(356077/500000)⟩, ⟨areaIndex (0,3,5),true,(724777/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 2,[141, 2, 132, 10, 95],⟨areaIndex (1,3,7),true,(132971/1000000)⟩⟩, .regular ⟨.polynomial 5,[137, 2, 13, 116, 88],⟨areaIndex (0,3,9),true,(3331/20000)⟩⟩,
   .regular ⟨.polynomial 6,[14, 106, 51, 110, 96],⟨areaIndex (3,4,8),true,(26491/250000)⟩⟩, .regular ⟨.polynomial 8,[40, 4, 13, 118, 90],⟨areaIndex (1,3,9),true,(63241/500000)⟩⟩,
   .regular ⟨.polynomial 60,[144, 121, 16, 43, 95],⟨areaIndex (0,2,4),true,(201313/1000000)⟩⟩, .regular ⟨.polynomial 61,[124, 103, 10, 106, 34],⟨areaIndex (4,5,9),true,(112281/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[14, 3, 13, 9, 22],⟨areaIndex (1,4,8),true,(264693/1000000)⟩⟩, .regular ⟨.polynomial 62,[15, 4, 14, 10, 36],⟨areaIndex (2,3,8),true,(27509/100000)⟩⟩,
   .regular ⟨.polynomial 63,[15, 22, 126, 5, 37],⟨areaIndex (3,7,8),true,(96883/1000000)⟩⟩, .regular ⟨.polynomial 64,[16, 107, 13, 6, 38],⟨areaIndex (3,8,9),true,(6757/50000)⟩⟩,
   .regular ⟨.polynomial 11,[120, 151, 128, 146, 18, 142, 30],⟨areaIndex (1,2,7),true,(18763/125000)⟩⟩, .regular ⟨.polynomial 65,[129, 9, 107, 152, 15, 143, 31],⟨areaIndex (1,7,9),true,(132849/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(132849/1000000)⟩, ⟨areaIndex (1,2,7),true,(18763/125000)⟩, ⟨areaIndex (3,8,9),true,(6757/50000)⟩,
   ⟨areaIndex (3,7,8),true,(96883/1000000)⟩, ⟨areaIndex (2,3,8),true,(27509/100000)⟩, ⟨areaIndex (1,4,8),true,(264693/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(112281/1000000)⟩, ⟨areaIndex (0,2,4),true,(201313/1000000)⟩, ⟨areaIndex (1,3,9),true,(63241/500000)⟩,
   ⟨areaIndex (3,4,8),true,(26491/250000)⟩, ⟨areaIndex (0,3,9),true,(3331/20000)⟩, ⟨areaIndex (1,3,7),true,(132971/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 15,[113, 10, 110, 23, 6, 61, 107],⟨areaIndex (5,8,9),true,(67663/500000)⟩⟩, .regular ⟨.polynomial 21,[130, 131, 10, 2, 16, 12, 29],⟨areaIndex (1,4,7),true,(248523/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[26, 132, 16, 35, 146, 7, 32],⟨areaIndex (0,4,7),true,(16439/62500)⟩⟩, .regular ⟨.polynomial 67,[147, 19, 30, 36, 13, 133, 33],⟨areaIndex (0,7,9),true,(15993/125000)⟩⟩,
   .regular ⟨.polynomial 68,[39, 131, 113, 133, 10, 73, 51],⟨areaIndex (4,7,9),true,(107703/1000000)⟩⟩, .regular ⟨.polynomial 23,[28, 20, 121, 12, 66, 131, 104],⟨areaIndex (0,5,8),true,(306127/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[159, 131, 30, 7, 158, 75, 109],⟨areaIndex (0,2,7),true,(16167/100000)⟩⟩, .regular ⟨.polynomial 69,[127, 0, 149, 76, 30, 132, 114],⟨areaIndex (2,5,7),true,(12071/100000)⟩⟩,
   .regular ⟨.polynomial 25,[32, 130, 17, 1, 69, 133, 50],⟨areaIndex (2,3,7),true,(242973/1000000)⟩⟩, .regular ⟨.polynomial 26,[162, 24, 33, 29, 161, 13, 112],⟨areaIndex (0,2,8),true,(68751/200000)⟩⟩,
   .regular ⟨.polynomial 27,[17, 126, 25, 33, 0, 130, 57],⟨areaIndex (0,4,8),true,(294261/1000000)⟩⟩, .regular ⟨.polynomial 28,[62, 127, 26, 32, 31, 131, 58],⟨areaIndex (1,4,8),true,(284997/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(284997/1000000)⟩, ⟨areaIndex (0,4,8),true,(294261/1000000)⟩, ⟨areaIndex (0,2,8),true,(68751/200000)⟩,
   ⟨areaIndex (2,3,7),true,(242973/1000000)⟩, ⟨areaIndex (2,5,7),true,(12071/100000)⟩, ⟨areaIndex (0,2,7),true,(16167/100000)⟩,
   ⟨areaIndex (0,5,8),true,(306127/1000000)⟩, ⟨areaIndex (4,7,9),true,(107703/1000000)⟩, ⟨areaIndex (0,7,9),true,(15993/125000)⟩,
   ⟨areaIndex (0,4,7),true,(16439/62500)⟩, ⟨areaIndex (1,4,7),true,(248523/1000000)⟩, ⟨areaIndex (5,8,9),true,(67663/500000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 70,[166, 26, 63, 156, 164, 3, 30],⟨areaIndex (0,2,4),true,(3587/15625)⟩⟩, .regular ⟨.polynomial 71,[167, 25, 61, 157, 164, 4, 31],⟨areaIndex (0,2,5),true,(1337/6250)⟩⟩,
   .regular ⟨.polynomial 72,[168, 40, 1, 144, 166, 136, 45],⟨areaIndex (1,2,4),true,(7687/40000)⟩⟩, .regular ⟨.polynomial 73,[169, 40, 1, 145, 166, 137, 46],⟨areaIndex (1,2,5),true,(182921/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[169, 42, 40, 146, 168, 19, 119],⟨areaIndex (0,7,8),true,(26271/250000)⟩⟩, .regular ⟨.polynomial 33,[161, 0, 20],⟨areaIndex (0,3,8),true,(294967/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[19, 148, 140],⟨areaIndex (1,2,8),true,(42013/125000)⟩⟩, .regular ⟨.polynomial 74,[30, 149, 22],⟨areaIndex (1,3,8),true,(161427/500000)⟩⟩,
   .regular ⟨.polynomial 75,[150, 20, 128],⟨areaIndex (1,8,9),true,(318849/1000000)⟩⟩, .regular ⟨.polynomial 38,[146, 55, 16],⟨areaIndex (2,4,9),true,(3211/10000)⟩⟩,
   .regular ⟨.polynomial 39,[31, 25, 48],⟨areaIndex (3,4,7),true,(315151/1000000)⟩⟩, .regular ⟨.polynomial 41,[139, 26, 48],⟨areaIndex (3,5,7),true,(19309/62500)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(19309/62500)⟩, ⟨areaIndex (3,4,7),true,(315151/1000000)⟩, ⟨areaIndex (2,4,9),true,(3211/10000)⟩,
   ⟨areaIndex (1,8,9),true,(318849/1000000)⟩, ⟨areaIndex (1,3,8),true,(161427/500000)⟩, ⟨areaIndex (1,2,8),true,(42013/125000)⟩,
   ⟨areaIndex (0,3,8),true,(294967/1000000)⟩, ⟨areaIndex (0,7,8),true,(26271/250000)⟩, ⟨areaIndex (1,2,5),true,(182921/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(7687/40000)⟩, ⟨areaIndex (0,2,5),true,(1337/6250)⟩, ⟨areaIndex (0,2,4),true,(3587/15625)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 42,[140, 26, 23],⟨areaIndex (3,5,9),true,(181733/500000)⟩⟩, .support 45 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [6, 55] ⟨areaIndex (1,2,3),true,(8869/50000)⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,0,4, false⟩,[133, 3, 23, 170, 133],⟨areaIndex (0,4,7),false,(440749/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,3, false⟩,[134, 4, 24, 171, 180, 49],⟨areaIndex (1,3,7),true,(67057/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,1,4, false⟩,[135, 5, 25, 172, 180, 131],⟨areaIndex (1,4,7),false,(425117/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,0,4, false⟩,[135, 145, 23, 11, 136, 171],⟨areaIndex (0,4,8),false,(443559/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,0,5, false⟩,[136, 146, 24, 12, 136],⟨areaIndex (0,5,8),false,(246111/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,4, false⟩,[137, 147, 25, 13, 183, 134, 162],⟨areaIndex (1,4,8),false,(90713/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,5, false⟩,[138, 148, 26, 14, 18, 79],⟨areaIndex (2,5,8),false,(484613/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,3,4, false⟩,[139, 149, 27, 15, 57, 153],⟨areaIndex (3,4,8),true,(107031/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,3,9, true⟩,[140, 150, 28, 16, 44, 9],⟨areaIndex (3,8,9),true,(139401/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,1,2, false⟩,[67, 38, 18, 179, 189, 9, 16],⟨areaIndex (1,2,7),true,(32747/200000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(32747/200000)⟩, ⟨areaIndex (3,8,9),true,(139401/1000000)⟩, ⟨areaIndex (3,4,8),true,(107031/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(484613/1000000)⟩, ⟨areaIndex (1,4,8),false,(90713/200000)⟩, ⟨areaIndex (0,5,8),false,(246111/500000)⟩,
   ⟨areaIndex (0,4,8),false,(443559/1000000)⟩, ⟨areaIndex (1,4,7),false,(425117/1000000)⟩, ⟨areaIndex (1,3,7),true,(67057/500000)⟩,
   ⟨areaIndex (0,4,7),false,(440749/1000000)⟩, ⟨areaIndex (1,2,3),true,(8869/50000)⟩, ⟨areaIndex (3,5,9),true,(181733/500000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,8), 7,1,9, false⟩,[68, 39, 19, 180, 185, 44, 15],⟨areaIndex (1,7,9),true,(148109/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[140, 14, 35, 9, 171, 164, 15],⟨areaIndex (2,7,9),true,(25441/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[141, 4, 26, 18, 172, 165, 16],⟨areaIndex (2,8,9),true,(175343/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,4, true⟩,[69, 42, 169, 11, 191, 63, 28],⟨areaIndex (0,4,7),true,(137949/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,4,5, false⟩,[69, 148, 3, 170, 171, 153, 46],⟨areaIndex (4,5,7),true,(48577/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[140, 7, 56, 45, 195, 194, 193],⟨areaIndex (0,1,8),true,(117041/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,3, true⟩,[141, 8, 57, 46, 190, 149],⟨areaIndex (0,3,8),false,(84301/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[142, 9, 58, 47, 29, 66, 185],⟨areaIndex (0,5,8),true,(325639/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,7, true⟩,[143, 10, 59, 48, 37, 188, 17],⟨areaIndex (0,7,8),false,(182359/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[144, 11, 60, 49, 19, 148],⟨areaIndex (1,3,8),false,(453683/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[145, 12, 61, 50, 30, 67, 177],⟨areaIndex (1,5,8),true,(326517/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,9, true⟩,[146, 13, 62, 51, 181, 148, 147],⟨areaIndex (1,8,9),false,(141339/200000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,8,9),false,(141339/200000)⟩, ⟨areaIndex (1,5,8),true,(326517/1000000)⟩, ⟨areaIndex (1,3,8),false,(453683/1000000)⟩,
   ⟨areaIndex (0,7,8),false,(182359/1000000)⟩, ⟨areaIndex (0,5,8),true,(325639/1000000)⟩, ⟨areaIndex (0,3,8),false,(84301/200000)⟩,
   ⟨areaIndex (0,1,8),true,(117041/1000000)⟩, ⟨areaIndex (4,5,7),true,(48577/500000)⟩, ⟨areaIndex (0,4,7),true,(137949/500000)⟩,
   ⟨areaIndex (2,8,9),true,(175343/1000000)⟩, ⟨areaIndex (2,7,9),true,(25441/200000)⟩, ⟨areaIndex (1,7,9),true,(148109/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[147, 14, 63, 52, 147],⟨areaIndex (2,3,8),false,(460399/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[16, 74, 171, 41, 176, 24, 14],⟨areaIndex (3,7,9),true,(156461/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,4,8, true⟩,[147, 159, 12, 42, 65, 163, 160],⟨areaIndex (4,7,8),true,(114307/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[147, 161, 16, 17, 27, 10, 160],⟨areaIndex (5,7,8),true,(30693/250000)⟩⟩,
   .regular ⟨.polynomial 48,[35, 1],⟨areaIndex (0,3,4),true,(726241/1000000)⟩⟩, .regular ⟨.polynomial 49,[36, 1],⟨areaIndex (0,3,5),true,(367353/500000)⟩⟩,
   .regular ⟨.polynomial 76,[176, 57],⟨areaIndex (2,3,4),true,(696733/1000000)⟩⟩, .regular ⟨.polynomial 77,[15, 51, 50],⟨areaIndex (0,4,9),true,(102309/200000)⟩⟩,
   .regular ⟨.polynomial 52,[20, 186, 178],⟨areaIndex (1,2,8),true,(69947/200000)⟩⟩, .regular ⟨.polynomial 78,[37, 45, 23],⟨areaIndex (1,3,4),true,(357441/500000)⟩⟩,
   .regular ⟨.polynomial 79,[38, 11, 174],⟨areaIndex (1,3,5),true,(742371/1000000)⟩⟩, .regular ⟨.polynomial 53,[31, 189, 62],⟨areaIndex (1,3,8),true,(323997/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(323997/1000000)⟩, ⟨areaIndex (1,3,5),true,(742371/1000000)⟩, ⟨areaIndex (1,3,4),true,(357441/500000)⟩,
   ⟨areaIndex (1,2,8),true,(69947/200000)⟩, ⟨areaIndex (0,4,9),true,(102309/200000)⟩, ⟨areaIndex (2,3,4),true,(696733/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(367353/500000)⟩, ⟨areaIndex (0,3,4),true,(726241/1000000)⟩, ⟨areaIndex (5,7,8),true,(30693/250000)⟩,
   ⟨areaIndex (4,7,8),true,(114307/1000000)⟩, ⟨areaIndex (3,7,9),true,(156461/1000000)⟩, ⟨areaIndex (2,3,8),false,(460399/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 53,[14, 190, 63],⟨areaIndex (1,3,7),false,(1319/5000)⟩⟩, .regular ⟨.polynomial 55,[191, 24, 169],⟨areaIndex (1,8,9),true,(334109/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[187, 184, 11],⟨areaIndex (2,4,8),true,(300307/1000000)⟩⟩, .regular ⟨.polynomial 57,[29, 66, 12],⟨areaIndex (3,4,7),true,(318221/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[180, 67, 12],⟨areaIndex (3,5,7),true,(62531/200000)⟩⟩, .regular ⟨.polynomial 80,[181, 30, 64],⟨areaIndex (3,5,9),true,(367727/1000000)⟩⟩,
   .regular ⟨.polynomial 81,[219, 11, 13, 40, 169],⟨areaIndex (0,2,3),true,(261753/1000000)⟩⟩, .regular ⟨.polynomial 2,[220, 3, 211, 9, 174],⟨areaIndex (1,3,7),true,(134959/1000000)⟩⟩,
   .regular ⟨.polynomial 82,[1, 2, 14, 195, 115],⟨areaIndex (0,3,9),true,(11341/62500)⟩⟩, .regular ⟨.polynomial 83,[43, 3, 10, 196, 116],⟨areaIndex (1,3,9),true,(29607/200000)⟩⟩,
   .regular ⟨.polynomial 60,[222, 15, 17, 55, 173],⟨areaIndex (0,2,4),true,(238367/1000000)⟩⟩, .regular ⟨.polynomial 84,[213, 181, 15, 184, 41],⟨areaIndex (4,5,9),true,(126753/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(126753/1000000)⟩, ⟨areaIndex (0,2,4),true,(238367/1000000)⟩, ⟨areaIndex (1,3,9),true,(29607/200000)⟩,
   ⟨areaIndex (0,3,9),true,(11341/62500)⟩, ⟨areaIndex (1,3,7),true,(134959/1000000)⟩, ⟨areaIndex (0,2,3),true,(261753/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(367727/1000000)⟩, ⟨areaIndex (3,5,7),true,(62531/200000)⟩, ⟨areaIndex (3,4,7),true,(318221/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(300307/1000000)⟩, ⟨areaIndex (1,8,9),true,(334109/1000000)⟩, ⟨areaIndex (1,3,7),false,(1319/5000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 85,[4, 21, 202, 8, 43],⟨areaIndex (3,7,8),true,(105903/1000000)⟩⟩, .regular ⟨.polynomial 86,[55, 186, 62, 189, 42],⟨areaIndex (3,4,8),true,(3479/31250)⟩⟩,
   .regular ⟨.polynomial 62,[17, 0, 14, 11, 25],⟨areaIndex (1,4,8),true,(295903/1000000)⟩⟩, .regular ⟨.polynomial 62,[18, 1, 15, 12, 43],⟨areaIndex (2,3,8),true,(150181/500000)⟩⟩,
   .regular ⟨.polynomial 64,[16, 186, 14, 2, 44],⟨areaIndex (3,8,9),true,(3711/25000)⟩⟩, .regular ⟨.polynomial 87,[1, 190, 14, 193, 44],⟨areaIndex (3,4,8),true,(115271/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[200, 231, 208, 11, 21, 222, 35],⟨areaIndex (1,2,7),true,(33651/200000)⟩⟩, .regular ⟨.polynomial 15,[192, 10, 189, 25, 7, 61, 186],⟨areaIndex (5,8,9),true,(144411/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[25, 210, 2, 1, 17, 12, 31],⟨areaIndex (1,4,7),true,(54179/200000)⟩⟩, .regular ⟨.polynomial 88,[14, 211, 72, 39, 225, 24, 35],⟨areaIndex (0,2,7),true,(18803/100000)⟩⟩,
   .regular ⟨.polynomial 66,[29, 212, 18, 40, 226, 7, 36],⟨areaIndex (0,4,7),true,(145811/500000)⟩⟩, .regular ⟨.polynomial 89,[29, 213, 18, 41, 227, 36, 37],⟨areaIndex (0,5,7),true,(298197/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(298197/1000000)⟩, ⟨areaIndex (0,4,7),true,(145811/500000)⟩, ⟨areaIndex (0,2,7),true,(18803/100000)⟩,
   ⟨areaIndex (1,4,7),true,(54179/200000)⟩, ⟨areaIndex (5,8,9),true,(144411/1000000)⟩, ⟨areaIndex (1,2,7),true,(33651/200000)⟩,
   ⟨areaIndex (3,4,8),true,(115271/1000000)⟩, ⟨areaIndex (3,8,9),true,(3711/25000)⟩, ⟨areaIndex (2,3,8),true,(150181/500000)⟩,
   ⟨areaIndex (1,4,8),true,(295903/1000000)⟩, ⟨areaIndex (3,4,8),true,(3479/31250)⟩, ⟨areaIndex (3,7,8),true,(105903/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 67,[228, 22, 34, 42, 15, 214, 38],⟨areaIndex (0,7,9),true,(2282/15625)⟩⟩, .regular ⟨.polynomial 25,[32, 207, 7, 3, 67, 210, 55],⟨areaIndex (2,3,7),true,(262979/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[239, 23, 33, 29, 238, 10, 189],⟨areaIndex (0,2,8),true,(370221/1000000)⟩⟩, .regular ⟨.polynomial 90,[46, 48, 196, 24, 15, 209, 54],⟨areaIndex (4,7,9),true,(117107/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[17, 204, 25, 34, 1, 208, 135],⟨areaIndex (0,4,8),true,(152831/500000)⟩⟩, .regular ⟨.polynomial 28,[74, 205, 26, 30, 32, 209, 136],⟨areaIndex (1,4,8),true,(301363/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[244, 26, 75, 234, 242, 4, 29],⟨areaIndex (0,2,4),true,(57053/200000)⟩⟩, .regular ⟨.polynomial 71,[245, 26, 75, 235, 242, 5, 30],⟨areaIndex (0,2,5),true,(13371/50000)⟩⟩,
   .regular ⟨.polynomial 72,[246, 41, 1, 222, 244, 214, 47],⟨areaIndex (1,2,4),true,(257659/1000000)⟩⟩, .regular ⟨.polynomial 73,[247, 41, 1, 223, 244, 215, 48],⟨areaIndex (1,2,5),true,(246419/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[247, 43, 41, 224, 246, 21, 197],⟨areaIndex (0,7,8),true,(107343/1000000)⟩⟩, .regular ⟨.polynomial 31,[13, 0, 217],⟨areaIndex (0,2,8),true,(388373/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(388373/1000000)⟩, ⟨areaIndex (0,7,8),true,(107343/1000000)⟩, ⟨areaIndex (1,2,5),true,(246419/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(257659/1000000)⟩, ⟨areaIndex (0,2,5),true,(13371/50000)⟩, ⟨areaIndex (0,2,4),true,(57053/200000)⟩,
   ⟨areaIndex (1,4,8),true,(301363/1000000)⟩, ⟨areaIndex (0,4,8),true,(152831/500000)⟩, ⟨areaIndex (4,7,9),true,(117107/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(370221/1000000)⟩, ⟨areaIndex (2,3,7),true,(262979/1000000)⟩, ⟨areaIndex (0,7,9),true,(2282/15625)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 33,[240, 1, 23],⟨areaIndex (0,3,8),true,(153123/500000)⟩⟩, .regular ⟨.polynomial 34,[18, 227, 219],⟨areaIndex (1,2,8),true,(70851/200000)⟩⟩,
   .regular ⟨.polynomial 35,[38, 8, 20],⟨areaIndex (1,3,4),true,(740631/1000000)⟩⟩, .regular ⟨.polynomial 91,[39, 52, 215],⟨areaIndex (1,3,5),true,(371757/500000)⟩⟩,
   .regular ⟨.polynomial 74,[32, 230, 27],⟨areaIndex (1,3,8),true,(166931/500000)⟩⟩, .regular ⟨.polynomial 36,[20, 64, 13],⟨areaIndex (1,4,9),true,(536111/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[26, 39, 24],⟨areaIndex (2,3,4),true,(35797/50000)⟩⟩, .regular ⟨.polynomial 37,[202, 40, 25],⟨areaIndex (2,3,8),false,(112539/250000)⟩⟩,
   .regular ⟨.polynomial 39,[26, 31, 53],⟨areaIndex (3,4,7),true,(335481/1000000)⟩⟩, .regular ⟨.polynomial 40,[27, 28, 215],⟨areaIndex (3,4,9),true,(356711/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[222, 33, 54],⟨areaIndex (3,5,7),true,(12867/40000)⟩⟩, .regular ⟨.polynomial 42,[223, 30, 27],⟨areaIndex (3,5,9),true,(385851/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(385851/1000000)⟩, ⟨areaIndex (3,5,7),true,(12867/40000)⟩, ⟨areaIndex (3,4,9),true,(356711/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(335481/1000000)⟩, ⟨areaIndex (2,3,8),false,(112539/250000)⟩, ⟨areaIndex (2,3,4),true,(35797/50000)⟩,
   ⟨areaIndex (1,4,9),true,(536111/1000000)⟩, ⟨areaIndex (1,3,8),true,(166931/500000)⟩, ⟨areaIndex (1,3,5),true,(371757/500000)⟩,
   ⟨areaIndex (1,3,4),true,(740631/1000000)⟩, ⟨areaIndex (1,2,8),true,(70851/200000)⟩, ⟨areaIndex (0,3,8),true,(153123/500000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.support 45 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [10, 62] ⟨areaIndex (1,2,3),true,(49287/250000)⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,0,4, false⟩,[216, 4, 26, 253, 216],⟨areaIndex (0,4,7),false,(420419/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,1,3, false⟩,[217, 5, 27, 254, 263, 11],⟨areaIndex (1,3,7),true,(35213/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,4, false⟩,[218, 6, 28, 255, 263, 214],⟨areaIndex (1,4,7),false,(25073/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,1,9, false⟩,[219, 7, 29, 256, 261, 42, 10],⟨areaIndex (1,7,9),true,(3209/20000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,0,4, false⟩,[220, 35, 24, 16, 220],⟨areaIndex (0,4,8),false,(427383/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,4, false⟩,[221, 36, 25, 17, 266, 217],⟨areaIndex (1,4,8),false,(217957/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,4, false⟩,[222, 37, 26, 18, 24, 214],⟨areaIndex (2,4,8),false,(397123/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,0,5, false⟩,[222, 232, 72, 19, 222],⟨areaIndex (0,5,8),false,(480943/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,5, false⟩,[223, 233, 73, 20, 25, 164],⟨areaIndex (2,5,8),false,(233669/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,3,9, true⟩,[224, 234, 74, 21, 49, 10],⟨areaIndex (3,8,9),true,(76711/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,1,2, false⟩,[76, 46, 24, 263, 273, 10, 21],⟨areaIndex (1,2,7),true,(35433/200000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(35433/200000)⟩, ⟨areaIndex (3,8,9),true,(76711/500000)⟩, ⟨areaIndex (2,5,8),false,(233669/500000)⟩,
   ⟨areaIndex (0,5,8),false,(480943/1000000)⟩, ⟨areaIndex (2,4,8),false,(397123/1000000)⟩, ⟨areaIndex (1,4,8),false,(217957/500000)⟩,
   ⟨areaIndex (0,4,8),false,(427383/1000000)⟩, ⟨areaIndex (1,7,9),true,(3209/20000)⟩, ⟨areaIndex (1,4,7),false,(25073/62500)⟩,
   ⟨areaIndex (1,3,7),true,(35213/250000)⟩, ⟨areaIndex (0,4,7),false,(420419/1000000)⟩, ⟨areaIndex (1,2,3),true,(49287/250000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,5), 7,4,8, true⟩,[225, 229, 35, 36, 31, 233, 230],⟨areaIndex (4,7,8),true,(115469/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,4,5, false⟩,[73, 229, 8, 251, 252, 234, 49],⟨areaIndex (4,5,7),true,(99107/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[221, 17, 247, 36, 276, 275, 274],⟨areaIndex (0,1,7),true,(51543/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[222, 45, 60, 47, 277, 276, 275],⟨areaIndex (0,1,8),true,(23509/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,3, true⟩,[223, 46, 61, 48, 57, 231],⟨areaIndex (0,3,8),false,(406551/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[224, 47, 62, 49, 33, 71, 267],⟨areaIndex (0,5,8),true,(338819/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,7, true⟩,[225, 48, 63, 50, 44, 270, 16],⟨areaIndex (0,7,8),false,(16131/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[226, 49, 64, 51, 18, 230],⟨areaIndex (1,3,8),false,(438781/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[227, 50, 65, 52, 34, 28, 259],⟨areaIndex (1,5,8),true,(345661/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,3,9, true⟩,[13, 8, 251, 254, 256, 23, 10],⟨areaIndex (3,7,9),true,(84453/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[226, 240, 11, 52, 23, 8, 239],⟨areaIndex (5,7,8),true,(124993/1000000)⟩⟩, .regular ⟨.polynomial 48,[36, 10],⟨areaIndex (0,3,4),true,(364831/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(364831/500000)⟩, ⟨areaIndex (5,7,8),true,(124993/1000000)⟩, ⟨areaIndex (3,7,9),true,(84453/500000)⟩,
   ⟨areaIndex (1,5,8),true,(345661/1000000)⟩, ⟨areaIndex (1,3,8),false,(438781/1000000)⟩, ⟨areaIndex (0,7,8),false,(16131/100000)⟩,
   ⟨areaIndex (0,5,8),true,(338819/1000000)⟩, ⟨areaIndex (0,3,8),false,(406551/1000000)⟩, ⟨areaIndex (0,1,8),true,(23509/200000)⟩,
   ⟨areaIndex (0,1,7),true,(51543/500000)⟩, ⟨areaIndex (4,5,7),true,(99107/1000000)⟩, ⟨areaIndex (4,7,8),true,(115469/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 49,[37, 1],⟨areaIndex (0,3,5),true,(369593/500000)⟩⟩, .regular ⟨.polynomial 52,[13, 263, 255],⟨areaIndex (1,2,8),true,(72633/200000)⟩⟩,
   .regular ⟨.polynomial 79,[33, 5, 250],⟨areaIndex (1,3,5),true,(772523/1000000)⟩⟩, .regular ⟨.polynomial 53,[24, 265, 62],⟨areaIndex (1,3,8),true,(67951/200000)⟩⟩,
   .regular ⟨.polynomial 53,[8, 266, 63],⟨areaIndex (1,3,7),false,(119939/500000)⟩⟩, .regular ⟨.polynomial 53,[9, 26, 267],⟨areaIndex (3,7,8),false,(204929/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[268, 25, 246],⟨areaIndex (1,8,9),true,(6929/20000)⟩⟩, .regular ⟨.polynomial 56,[264, 261, 18],⟨areaIndex (2,4,8),true,(301469/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[62, 67, 19],⟨areaIndex (3,4,7),true,(336643/1000000)⟩⟩, .regular ⟨.polynomial 59,[257, 68, 10],⟨areaIndex (3,5,7),true,(40487/125000)⟩⟩,
   .regular ⟨.polynomial 80,[258, 23, 62],⟨areaIndex (3,5,9),true,(390833/1000000)⟩⟩, .regular ⟨.polynomial 81,[296, 40, 11, 34, 246],⟨areaIndex (0,2,3),true,(56361/200000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(56361/200000)⟩, ⟨areaIndex (3,5,9),true,(390833/1000000)⟩, ⟨areaIndex (3,5,7),true,(40487/125000)⟩,
   ⟨areaIndex (3,4,7),true,(336643/1000000)⟩, ⟨areaIndex (2,4,8),true,(301469/1000000)⟩, ⟨areaIndex (1,8,9),true,(6929/20000)⟩,
   ⟨areaIndex (3,7,8),false,(204929/1000000)⟩, ⟨areaIndex (1,3,7),false,(119939/500000)⟩, ⟨areaIndex (1,3,8),true,(67951/200000)⟩,
   ⟨areaIndex (1,3,5),true,(772523/1000000)⟩, ⟨areaIndex (1,2,8),true,(72633/200000)⟩, ⟨areaIndex (0,3,5),true,(369593/500000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 82,[0, 1, 11, 271, 191],⟨areaIndex (0,3,9),true,(24653/125000)⟩⟩, .regular ⟨.polynomial 60,[297, 42, 13, 52, 248],⟨areaIndex (0,2,4),true,(294797/1000000)⟩⟩,
   .regular ⟨.polynomial 92,[0, 259, 288, 6, 32],⟨areaIndex (2,4,5),true,(129749/1000000)⟩⟩, .regular ⟨.polynomial 93,[24, 6, 291, 66, 37],⟨areaIndex (1,3,7),true,(35617/250000)⟩⟩,
   .regular ⟨.polynomial 94,[0, 270, 278, 62, 10],⟨areaIndex (1,2,7),true,(91999/500000)⟩⟩, .regular ⟨.polynomial 85,[1, 28, 279, 8, 37],⟨areaIndex (3,7,8),true,(14881/125000)⟩⟩,
   .regular ⟨.polynomial 86,[53, 263, 61, 266, 33],⟨areaIndex (3,4,8),true,(29581/250000)⟩⟩, .regular ⟨.polynomial 62,[17, 0, 15, 11, 47],⟨areaIndex (1,4,8),true,(322991/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[18, 1, 16, 12, 37],⟨areaIndex (2,3,8),true,(41693/125000)⟩⟩, .regular ⟨.polynomial 87,[0, 266, 13, 269, 35],⟨areaIndex (3,4,8),true,(126367/1000000)⟩⟩,
   .regular ⟨.polynomial 95,[0, 60, 14, 19, 1, 285, 253],⟨areaIndex (1,5,8),true,(345687/1000000)⟩⟩, .regular ⟨.polynomial 21,[52, 285, 1, 6, 15, 7, 51],⟨areaIndex (1,4,7),true,(294971/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(294971/1000000)⟩, ⟨areaIndex (1,5,8),true,(345687/1000000)⟩, ⟨areaIndex (3,4,8),true,(126367/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(41693/125000)⟩, ⟨areaIndex (1,4,8),true,(322991/1000000)⟩, ⟨areaIndex (3,4,8),true,(29581/250000)⟩,
   ⟨areaIndex (3,7,8),true,(14881/125000)⟩, ⟨areaIndex (1,2,7),true,(91999/500000)⟩, ⟨areaIndex (1,3,7),true,(35617/250000)⟩,
   ⟨areaIndex (2,4,5),true,(129749/1000000)⟩, ⟨areaIndex (0,2,4),true,(294797/1000000)⟩, ⟨areaIndex (0,3,9),true,(24653/125000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 88,[12, 286, 70, 32, 300, 22, 28],⟨areaIndex (0,2,7),true,(207151/1000000)⟩⟩, .regular ⟨.polynomial 66,[25, 287, 16, 33, 301, 5, 29],⟨areaIndex (0,4,7),true,(313293/1000000)⟩⟩,
   .regular ⟨.polynomial 89,[25, 288, 16, 34, 302, 3, 30],⟨areaIndex (0,5,7),true,(79177/250000)⟩⟩, .regular ⟨.polynomial 67,[303, 20, 29, 35, 14, 289, 31],⟨areaIndex (0,7,9),true,(1003/6250)⟩⟩,
   .regular ⟨.polynomial 96,[25, 20, 276, 67, 24, 13, 259],⟨areaIndex (1,5,8),true,(347609/1000000)⟩⟩, .regular ⟨.polynomial 25,[29, 283, 7, 4, 64, 286, 47],⟨areaIndex (2,3,7),true,(143333/500000)⟩⟩,
   .regular ⟨.polynomial 70,[316, 21, 69, 306, 314, 0, 25],⟨areaIndex (0,2,4),true,(89169/250000)⟩⟩, .regular ⟨.polynomial 71,[317, 21, 69, 307, 314, 1, 26],⟨areaIndex (0,2,5),true,(332249/1000000)⟩⟩,
   .regular ⟨.polynomial 97,[20, 277, 31, 24, 0, 10, 211],⟨areaIndex (0,4,8),true,(80219/250000)⟩⟩, .regular ⟨.polynomial 72,[319, 44, 2, 295, 317, 287, 38],⟨areaIndex (1,2,4),true,(333121/1000000)⟩⟩,
   .regular ⟨.polynomial 73,[320, 35, 2, 296, 317, 288, 39],⟨areaIndex (1,2,5),true,(31723/100000)⟩⟩, .regular ⟨.polynomial 29,[320, 46, 35, 297, 319, 17, 270],⟨areaIndex (0,7,8),true,(13681/125000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(13681/125000)⟩, ⟨areaIndex (1,2,5),true,(31723/100000)⟩, ⟨areaIndex (1,2,4),true,(333121/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(80219/250000)⟩, ⟨areaIndex (0,2,5),true,(332249/1000000)⟩, ⟨areaIndex (0,2,4),true,(89169/250000)⟩,
   ⟨areaIndex (2,3,7),true,(143333/500000)⟩, ⟨areaIndex (1,5,8),true,(347609/1000000)⟩, ⟨areaIndex (0,7,9),true,(1003/6250)⟩,
   ⟨areaIndex (0,5,7),true,(79177/250000)⟩, ⟨areaIndex (0,4,7),true,(313293/1000000)⟩, ⟨areaIndex (0,2,7),true,(207151/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 98,[72, 43, 15],⟨areaIndex (0,2,3),true,(157683/500000)⟩⟩, .regular ⟨.polynomial 31,[12, 1, 291],⟨areaIndex (0,2,8),true,(409599/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[73, 5, 16],⟨areaIndex (0,3,4),true,(753489/1000000)⟩⟩, .regular ⟨.polynomial 32,[278, 6, 17],⟨areaIndex (0,3,8),false,(401657/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[316, 4, 22],⟨areaIndex (0,3,8),true,(40187/125000)⟩⟩, .regular ⟨.polynomial 99,[39, 45, 20],⟨areaIndex (1,2,3),true,(32241/125000)⟩⟩,
   .regular ⟨.polynomial 34,[25, 304, 296],⟨areaIndex (1,2,8),true,(184999/500000)⟩⟩, .regular ⟨.polynomial 35,[39, 23, 21],⟨areaIndex (1,3,4),true,(789113/1000000)⟩⟩,
   .regular ⟨.polynomial 91,[40, 15, 292],⟨areaIndex (1,3,5),true,(195091/250000)⟩⟩, .regular ⟨.polynomial 74,[29, 307, 27],⟨areaIndex (1,3,8),true,(88629/250000)⟩⟩,
   .regular ⟨.polynomial 37,[25, 38, 24],⟨areaIndex (2,3,4),true,(38069/50000)⟩⟩, .regular ⟨.polynomial 37,[278, 39, 25],⟨areaIndex (2,3,8),false,(218949/500000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(218949/500000)⟩, ⟨areaIndex (2,3,4),true,(38069/50000)⟩, ⟨areaIndex (1,3,8),true,(88629/250000)⟩,
   ⟨areaIndex (1,3,5),true,(195091/250000)⟩, ⟨areaIndex (1,3,4),true,(789113/1000000)⟩, ⟨areaIndex (1,2,8),true,(184999/500000)⟩,
   ⟨areaIndex (1,2,3),true,(32241/125000)⟩, ⟨areaIndex (0,3,8),true,(40187/125000)⟩, ⟨areaIndex (0,3,8),false,(401657/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(753489/1000000)⟩, ⟨areaIndex (0,2,8),true,(409599/1000000)⟩, ⟨areaIndex (0,2,3),true,(157683/500000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 39,[26, 30, 59],⟨areaIndex (3,4,7),true,(90221/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,0,4, false⟩,[288, 0, 23, 325, 288],⟨areaIndex (0,4,7),false,(49377/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,1,3, false⟩,[289, 1, 24, 326, 335, 6],⟨areaIndex (1,3,7),true,(30137/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,4, false⟩,[290, 2, 25, 327, 335, 286],⟨areaIndex (1,4,7),false,(92811/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,0,4, false⟩,[291, 30, 19, 11, 291],⟨areaIndex (0,4,8),false,(401037/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,4, false⟩,[292, 31, 20, 12, 337, 288],⟨areaIndex (1,4,8),false,(50847/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,5, false⟩,[292, 302, 60, 13, 22, 233],⟨areaIndex (2,5,8),false,(222387/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,1,2, false⟩,[15, 37, 19, 331, 341, 13, 12],⟨areaIndex (1,2,7),true,(202077/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,4,8, true⟩,[293, 297, 28, 29, 23, 301, 298],⟨areaIndex (4,7,8),true,(117077/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,3, false⟩,[292, 35, 37, 11, 15, 10],⟨areaIndex (2,3,8),true,(169127/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,2,4, false⟩,[293, 36, 38, 12, 24, 289],⟨areaIndex (2,4,8),false,(88291/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,4, true⟩,[63, 41, 321, 8, 343, 20, 26],⟨areaIndex (0,4,7),true,(79219/250000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(79219/250000)⟩, ⟨areaIndex (2,4,8),false,(88291/250000)⟩, ⟨areaIndex (2,3,8),true,(169127/500000)⟩,
   ⟨areaIndex (4,7,8),true,(117077/1000000)⟩, ⟨areaIndex (1,2,7),true,(202077/1000000)⟩, ⟨areaIndex (2,5,8),false,(222387/500000)⟩,
   ⟨areaIndex (1,4,8),false,(50847/125000)⟩, ⟨areaIndex (0,4,8),false,(401037/1000000)⟩, ⟨areaIndex (1,4,7),false,(92811/250000)⟩,
   ⟨areaIndex (1,3,7),true,(30137/200000)⟩, ⟨areaIndex (0,4,7),false,(49377/125000)⟩, ⟨areaIndex (3,4,7),true,(90221/250000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[291, 11, 317, 30, 346, 345, 344],⟨areaIndex (0,1,7),true,(103433/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[292, 39, 53, 3, 347, 346, 345],⟨areaIndex (0,1,8),true,(118177/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,3, true⟩,[293, 40, 54, 4, 25, 301],⟨areaIndex (0,3,8),false,(383351/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[294, 41, 55, 5, 31, 62, 337],⟨areaIndex (0,5,8),true,(352939/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[295, 42, 56, 6, 22, 299],⟨areaIndex (1,3,8),false,(414719/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,4, true⟩,[296, 43, 57, 7, 31, 21],⟨areaIndex (1,4,8),true,(323411/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[297, 44, 58, 8, 31, 21, 329],⟨areaIndex (1,5,8),true,(371489/1000000)⟩⟩, .regular ⟨.polynomial 100,[343, 7, 18],⟨areaIndex (0,3,4),true,(19269/25000)⟩⟩,
   .regular ⟨.polynomial 101,[27, 4, 316],⟨areaIndex (0,3,5),true,(153487/200000)⟩⟩, .regular ⟨.polynomial 52,[13, 331, 323],⟨areaIndex (1,2,8),true,(388077/1000000)⟩⟩,
   .regular ⟨.polynomial 102,[19, 46, 21],⟨areaIndex (1,3,4),true,(40327/50000)⟩⟩, .regular ⟨.polynomial 79,[25, 4, 319],⟨areaIndex (1,3,5),true,(163801/200000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (1,3,5),true,(163801/200000)⟩, ⟨areaIndex (1,3,4),true,(40327/50000)⟩, ⟨areaIndex (1,2,8),true,(388077/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(153487/200000)⟩, ⟨areaIndex (0,3,4),true,(19269/25000)⟩, ⟨areaIndex (1,5,8),true,(371489/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(323411/1000000)⟩, ⟨areaIndex (1,3,8),false,(414719/1000000)⟩, ⟨areaIndex (0,5,8),true,(352939/1000000)⟩,
   ⟨areaIndex (0,3,8),false,(383351/1000000)⟩, ⟨areaIndex (0,1,8),true,(118177/1000000)⟩, ⟨areaIndex (0,1,7),true,(103433/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 53,[21, 334, 54],⟨areaIndex (1,3,8),true,(362733/1000000)⟩⟩, .regular ⟨.polynomial 53,[8, 335, 55],⟨areaIndex (1,3,7),false,(202671/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[9, 23, 336],⟨areaIndex (3,7,8),false,(85517/500000)⟩⟩, .regular ⟨.polynomial 1,[17, 67, 53],⟨areaIndex (2,3,4),true,(76609/100000)⟩⟩,
   .regular ⟨.polynomial 56,[333, 330, 19],⟨areaIndex (2,4,8),true,(303077/1000000)⟩⟩, .regular ⟨.polynomial 57,[55, 59, 20],⟨areaIndex (3,4,7),true,(90623/250000)⟩⟩,
   .regular ⟨.polynomial 103,[7, 340, 27, 12, 13],⟨areaIndex (1,4,7),true,(149187/500000)⟩⟩, .regular ⟨.polynomial 104,[3, 333, 21, 336, 20],⟨areaIndex (2,3,7),true,(290811/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[364, 4, 12, 46, 315],⟨areaIndex (0,2,4),true,(377597/1000000)⟩⟩, .regular ⟨.polynomial 92,[0, 326, 355, 4, 28],⟨areaIndex (2,4,5),true,(157847/1000000)⟩⟩,
   .regular ⟨.polynomial 93,[21, 4, 358, 3, 8],⟨areaIndex (0,4,7),true,(40239/125000)⟩⟩, .regular ⟨.polynomial 93,[22, 5, 359, 4, 33],⟨areaIndex (1,3,7),true,(165163/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(165163/1000000)⟩, ⟨areaIndex (0,4,7),true,(40239/125000)⟩, ⟨areaIndex (2,4,5),true,(157847/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(377597/1000000)⟩, ⟨areaIndex (2,3,7),true,(290811/1000000)⟩, ⟨areaIndex (1,4,7),true,(149187/500000)⟩,
   ⟨areaIndex (3,4,7),true,(90623/250000)⟩, ⟨areaIndex (2,4,8),true,(303077/1000000)⟩, ⟨areaIndex (2,3,4),true,(76609/100000)⟩,
   ⟨areaIndex (3,7,8),false,(85517/500000)⟩, ⟨areaIndex (1,3,7),false,(202671/1000000)⟩, ⟨areaIndex (1,3,8),true,(362733/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 105,[23, 27, 1, 346, 32],⟨areaIndex (0,7,8),true,(5663/50000)⟩⟩, .regular ⟨.polynomial 94,[1, 339, 347, 5, 10],⟨areaIndex (1,2,7),true,(3874/15625)⟩⟩,
   .regular ⟨.polynomial 85,[2, 29, 348, 8, 34],⟨areaIndex (3,7,8),true,(71447/500000)⟩⟩, .regular ⟨.polynomial 106,[49, 65, 46, 10, 39],⟨areaIndex (0,4,8),true,(340713/1000000)⟩⟩,
   .regular ⟨.polynomial 106,[50, 66, 47, 11, 35],⟨areaIndex (2,3,8),true,(37203/100000)⟩⟩, .regular ⟨.polynomial 107,[48, 343, 4, 0, 14],⟨areaIndex (0,2,8),true,(16847/40000)⟩⟩,
   .regular ⟨.polynomial 108,[37, 35, 0, 335, 13],⟨areaIndex (0,5,8),false,(91859/200000)⟩⟩, .regular ⟨.polynomial 86,[50, 336, 3, 339, 0],⟨areaIndex (3,4,8),true,(67043/500000)⟩⟩,
   .regular ⟨.polynomial 62,[22, 0, 19, 15, 44],⟨areaIndex (1,4,8),true,(92471/250000)⟩⟩, .regular ⟨.polynomial 62,[23, 1, 20, 16, 39],⟨areaIndex (2,3,8),true,(49773/125000)⟩⟩,
   .regular ⟨.polynomial 62,[40, 46, 21, 17, 24],⟨areaIndex (3,4,8),false,(87857/500000)⟩⟩, .regular ⟨.polynomial 109,[22, 349, 357, 1, 20],⟨areaIndex (1,2,8),true,(413749/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(413749/1000000)⟩, ⟨areaIndex (3,4,8),false,(87857/500000)⟩, ⟨areaIndex (2,3,8),true,(49773/125000)⟩,
   ⟨areaIndex (1,4,8),true,(92471/250000)⟩, ⟨areaIndex (3,4,8),true,(67043/500000)⟩, ⟨areaIndex (0,5,8),false,(91859/200000)⟩,
   ⟨areaIndex (0,2,8),true,(16847/40000)⟩, ⟨areaIndex (2,3,8),true,(37203/100000)⟩, ⟨areaIndex (0,4,8),true,(340713/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(71447/500000)⟩, ⟨areaIndex (1,2,7),true,(3874/15625)⟩, ⟨areaIndex (0,7,8),true,(5663/50000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 110,[42, 41, 0, 341, 19],⟨areaIndex (1,5,8),false,(117499/250000)⟩⟩, .regular ⟨.polynomial 87,[3, 342, 20, 345, 42],⟨areaIndex (3,4,8),true,(14663/100000)⟩⟩,
   .regular ⟨.polynomial 111,[21, 11, 352, 0, 50],⟨areaIndex (4,7,8),true,(3251/25000)⟩⟩, .regular ⟨.polynomial 112,[347, 0, 12, 344, 4],⟨areaIndex (5,7,8),true,(28891/200000)⟩⟩,
   .regular ⟨.polynomial 113,[363, 59, 345, 385, 7, 31, 339],⟨areaIndex (1,5,8),true,(97739/250000)⟩⟩, .regular ⟨.polynomial 114,[2, 386, 363, 33, 8, 377, 49],⟨areaIndex (0,3,8),true,(338669/1000000)⟩⟩,
   .regular ⟨.polynomial 115,[2, 387, 364, 33, 1, 378, 39],⟨areaIndex (1,5,7),true,(8449/25000)⟩⟩, .regular ⟨.polynomial 116,[4, 31, 16, 366, 5, 0, 6],⟨areaIndex (3,4,7),true,(72833/200000)⟩⟩,
   .regular ⟨.polynomial 21,[56, 52, 28, 366, 6, 18, 27],⟨areaIndex (1,3,7),false,(2267/12500)⟩⟩, .regular ⟨.polynomial 21,[29, 367, 7, 19, 28, 21, 57],⟨areaIndex (1,4,7),true,(180017/500000)⟩⟩,
   .regular ⟨.polynomial 66,[38, 368, 2, 44, 382, 13, 56],⟨areaIndex (1,3,8),true,(377493/1000000)⟩⟩, .regular ⟨.polynomial 117,[36, 361, 9, 21, 0, 364, 53],⟨areaIndex (2,3,7),true,(14403/40000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(14403/40000)⟩, ⟨areaIndex (1,3,8),true,(377493/1000000)⟩, ⟨areaIndex (1,4,7),true,(180017/500000)⟩,
   ⟨areaIndex (1,3,7),false,(2267/12500)⟩, ⟨areaIndex (3,4,7),true,(72833/200000)⟩, ⟨areaIndex (1,5,7),true,(8449/25000)⟩,
   ⟨areaIndex (0,3,8),true,(338669/1000000)⟩, ⟨areaIndex (1,5,8),true,(97739/250000)⟩, ⟨areaIndex (5,7,8),true,(28891/200000)⟩,
   ⟨areaIndex (4,7,8),true,(3251/25000)⟩, ⟨areaIndex (3,4,8),true,(14663/100000)⟩, ⟨areaIndex (1,5,8),false,(117499/250000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 118,[2, 356, 9, 36, 370, 360, 54],⟨areaIndex (3,5,7),true,(365399/1000000)⟩⟩, .regular ⟨.polynomial 71,[395, 0, 74, 385, 392, 1, 4],⟨areaIndex (0,2,5),true,(53469/100000)⟩⟩,
   .regular ⟨.polynomial 119,[28, 23, 355, 2, 33, 1, 55],⟨areaIndex (3,4,7),true,(374991/1000000)⟩⟩, .regular ⟨.polynomial 120,[395, 24, 5, 9, 50, 13, 46],⟨areaIndex (0,4,7),true,(366987/1000000)⟩⟩,
   .regular ⟨.polynomial 121,[398, 1, 70, 0, 397, 369, 60],⟨areaIndex (0,2,3),true,(9669/25000)⟩⟩, .regular ⟨.polynomial 97,[292, 60, 44, 36, 3, 15, 358],⟨areaIndex (0,2,3),false,(567173/1000000)⟩⟩,
   .regular ⟨.polynomial 97,[1, 359, 45, 37, 4, 16, 61],⟨areaIndex (2,3,5),true,(432581/500000)⟩⟩, .regular ⟨.polynomial 97,[294, 62, 2, 360, 5, 17, 38],⟨areaIndex (0,3,5),false,(205699/250000)⟩⟩,
   .regular ⟨.polynomial 122,[6, 0, 1],⟨areaIndex (0,2,3),true,(18033/31250)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(18033/31250)⟩, ⟨areaIndex (0,3,5),false,(205699/250000)⟩, ⟨areaIndex (2,3,5),true,(432581/500000)⟩,
   ⟨areaIndex (0,2,3),false,(567173/1000000)⟩, ⟨areaIndex (0,2,3),true,(9669/25000)⟩, ⟨areaIndex (0,4,7),true,(366987/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(374991/1000000)⟩, ⟨areaIndex (0,2,5),true,(53469/100000)⟩, ⟨areaIndex (3,5,7),true,(365399/1000000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

theorem excluded (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : False := by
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
  exact false_of_endpoints (l := 0) (u := 3)
    (index := areaIndex (0,2,3)) (low := (18033/31250))
    (high := (567173/1000000)) hb29
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RpmpmpStage0
