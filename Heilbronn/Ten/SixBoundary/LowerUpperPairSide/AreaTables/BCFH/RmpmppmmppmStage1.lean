module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage BC_FH/rmpmppmmppm-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmpmppmmppmStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(137601/200000)), ((21139/200000),(104299/200000)), ((29897/62500),(881577/1000000)), ((83193/200000),(907/1000)), ((29897/62500),(881577/1000000)), ((58149/125000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((4344/15625),(184993/250000)), ((212863/1000000),(656661/1000000)), ((1783/15625),(46153/62500)), ((45259/100000),(224097/250000)), ((71/100),(1)), ((119863/1000000),(507011/1000000))]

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
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true,
   Bracket.fact (2,4,7) true, Bracket.fact (2,4,8) true, Bracket.fact (1,5,7) false,
   Bracket.fact (1,5,8) false, Bracket.fact (4,7,9) true, Bracket.fact (4,8,9) true,
   Bracket.fact (0,2,7) true, Bracket.fact (0,2,8) true, Bracket.fact (0,3,7) false,
   Bracket.fact (0,3,8) true, Bracket.fact (0,4,8) false, Bracket.fact (1,3,7) true,
   Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) false, Bracket.fact (1,4,7) false,
   Bracket.fact (1,4,8) true, Bracket.fact (5,7,9) true, Bracket.fact (5,8,9) false,
   Bracket.fact (0,4,7) false, Bracket.fact (1,7,9) false, Bracket.fact (1,8,9) false,
   Bracket.fact (1,3,8) true, Bracket.fact (3,5,7) true, Bracket.fact (0,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(47761107867/62500000000)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (2,3,5),false,(59719579/62500000)⟩,
   ⟨areaIndex (1,5,9),false,(189578705529/200000000000)⟩, ⟨areaIndex (1,4,5),false,(881577/1000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩,
   ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (0,1,4),false,(76923321641/100000000000)⟩, ⟨areaIndex (0,1,2),false,(53381069541/100000000000)⟩,
   ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(279/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,5,8),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,9),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(118423/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩,
   ⟨areaIndex (1,3,4),true,(279/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(279/1000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,7),true,(279/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(279/1000)⟩,
   ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(347/500)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(279/1000)⟩, ⟨areaIndex (0,1,3),true,(279/1000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (47761107867/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (59719579/62500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (189578705529/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (387941/500000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (787137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (76923321641/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,2) true false
      [((-1),[0, 1]), ((1),[0, 2])] (53381069541/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (118423/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,2,4) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,4,9) 8

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .fan (2,3,5) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨0,1,2,4,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨0,2,4,7,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨2,0,1,4,5⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨2,0,1,4,9⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨4,0,1,2,8⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨5,1,2,3,8⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨5,2,3,4,8⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 0 1 2 4 5 8

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 0 9 2 4 7 8

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 1 7 2 3 5 8

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 2 8 0 4 7 9

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 7 8 0 2 4 9

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 7 8 2 3 4 5

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .affine (0,1,4,8)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (0,2,7,8)

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .affine (1,2,4,7)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (1,3,7,8)

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .affine (1,4,7,9)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (3,5,7,8)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (4,5,7,8)

def clause25 : Clause := [(relation25.index facts true).getD []]

def terms26 : SignedPoly := [((1),[]), ((-1),[(0,1,3)]), ((-1),[(0,3,4)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms27 : SignedPoly := [((1),[]), ((-1),[(0,1,4)]), ((-1),[(1,3,4)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms27,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms28 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms29 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms30 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms31 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause31 : Clause := [(terms31.index facts).getD []]

theorem clause31_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause31).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms31 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms31,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation32 : Relation := .fan (0,1,4) 8

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .fan (0,2,8) 7

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .fan (0,3,9) 7

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .fan (1,2,4) 7

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .fan (1,2,8) 7

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .fan (1,3,4) 7

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .fan (1,4,5) 8

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .fan (1,4,9) 7

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .fan (2,5,9) 7

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .fan (3,5,9) 8

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .fan (4,5,7) 8

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .plucker ⟨2,1,3,4,9⟩

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .plucker ⟨7,1,3,4,5⟩

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .plucker ⟨7,1,3,4,9⟩

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .plucker ⟨8,0,1,3,4⟩

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .plucker ⟨8,0,2,3,5⟩

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .plucker ⟨9,1,2,3,4⟩

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .six 1 4 2 5 7 8

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .affine (0,3,5,8)

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .affine (2,5,7,8)

def clause51 : Clause := [(relation51.index facts true).getD []]

def terms52 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause52 : Clause := [(terms52.index facts).getD []]

theorem clause52_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause52).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms52 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms52,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms53 : SignedPoly := [((-10137/20000),[]), ((-1),[(0,4,9)]), ((1),[(4,7,8)]), ((1),[(7,8,9)])]

def clause53 : Clause := [(terms53.index facts).getD []]

theorem clause53_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause53).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms53 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 0 9 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms53,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms54 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((-1),[(1,7,8)]), ((-1),[(5,7,8)])]

def clause54 : Clause := [(terms54.index facts).getD []]

theorem clause54_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause54).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms54 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms54,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation55 : Relation := .fan (0,5,9) 7

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .plucker ⟨4,0,1,8,9⟩

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .affine (4,5,8,9)

def clause57 : Clause := [(relation57.index facts false).getD []]

def terms58 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause58 : Clause := [(terms58.index facts).getD []]

theorem clause58_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause58).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms58 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms58,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms59 : SignedPoly := [((1),[(0,5,9),(2,5,9)]), ((1023/1000),[(0,5,9)]), ((1023/1000),[(0,2,5)])]

def clause59 : Clause := [(terms59.index facts).getD []]

theorem clause59_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause59).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms59 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 0) (c := 1) (d := 2) (e := 9) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms59,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation60 : Relation := .fan (0,3,5) 8

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .plucker ⟨5,0,2,3,8⟩

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .six 1 4 2 3 5 8

def clause62 : Clause := [(relation62.index facts false).getD []]

def relation63 : Relation := .fan (4,5,9) 8

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .affine (0,2,4,9)

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .fan (0,4,7) 8

def clause65 : Clause := [(relation65.index facts false).getD []]

def relation66 : Relation := .six 2 7 1 3 5 8

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .affine (0,2,3,7)

def clause67 : Clause := [(relation67.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   clause26_holds S hbox hs,
   clause27_holds S hbox hs,
   clause28_holds S hbox hs,
   clause29_holds S hs,
   clause30_holds S hs,
   clause31_holds S hs,
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   clause52_holds S hs,
   clause53_holds S hs,
   clause54_holds S hs,
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   clause58_holds S hbox hs,
   clause59_holds S hs,
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[9, 47, 28],⟨areaIndex (0,2,8),false,(695577/1000000)⟩⟩, .regular ⟨.polynomial 1,[8, 48, 16],⟨areaIndex (0,8,9),false,(694137/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[4, 27, 20],⟨areaIndex (2,3,8),false,(291757/500000)⟩⟩, .regular ⟨.polynomial 3,[63, 52, 60, 58, 13],⟨areaIndex (0,2,5),true,(95147/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[64, 50, 62, 58, 13],⟨areaIndex (0,1,9),true,(25661/250000)⟩⟩, .regular ⟨.polynomial 5,[60, 49, 59, 53, 12],⟨areaIndex (0,2,7),true,(25703/250000)⟩⟩,
   .regular ⟨.polynomial 6,[66, 35, 2, 49, 15],⟨areaIndex (1,2,5),true,(103323/1000000)⟩⟩, .regular ⟨.polynomial 7,[67, 34, 62, 47, 13],⟨areaIndex (0,2,9),true,(23583/250000)⟩⟩,
   .regular ⟨.polynomial 8,[1, 38, 48, 39, 8],⟨areaIndex (1,2,3),true,(97033/1000000)⟩⟩, .regular ⟨.polynomial 9,[41, 33, 39, 38, 11],⟨areaIndex (2,4,9),true,(817/8000)⟩⟩,
   .regular ⟨.polynomial 10,[65, 45, 57, 53, 20],⟨areaIndex (2,4,8),true,(23527/200000)⟩⟩, .regular ⟨.polynomial 11,[4, 29, 49, 36, 13],⟨areaIndex (1,5,8),true,(212697/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(212697/1000000)⟩, ⟨areaIndex (2,4,8),true,(23527/200000)⟩, ⟨areaIndex (2,4,9),true,(817/8000)⟩,
   ⟨areaIndex (1,2,3),true,(97033/1000000)⟩, ⟨areaIndex (0,2,9),true,(23583/250000)⟩, ⟨areaIndex (1,2,5),true,(103323/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(25703/250000)⟩, ⟨areaIndex (0,1,9),true,(25661/250000)⟩, ⟨areaIndex (0,2,5),true,(95147/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(291757/500000)⟩, ⟨areaIndex (0,8,9),false,(694137/1000000)⟩, ⟨areaIndex (0,2,8),false,(695577/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[41, 30, 37, 33, 14],⟨areaIndex (4,5,8),true,(94701/1000000)⟩⟩, .regular ⟨.polynomial 13,[0, 73, 38, 71, 2, 70, 14],⟨areaIndex (0,1,8),true,(110697/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[30, 6, 37, 60, 3, 58, 12],⟨areaIndex (2,4,7),true,(6069/50000)⟩⟩, .regular ⟨.polynomial 15,[46, 49, 33, 57, 40, 52, 12],⟨areaIndex (1,5,7),true,(84949/500000)⟩⟩,
   .regular ⟨.polynomial 16,[64, 38, 60, 5, 62, 39, 15],⟨areaIndex (4,7,9),true,(7291/50000)⟩⟩, .regular ⟨.polynomial 17,[7, 62, 63, 40, 9, 33, 26],⟨areaIndex (7,8,9),true,(5871/62500)⟩⟩,
   .regular ⟨.polynomial 18,[50, 32, 39, 41, 49, 34, 19],⟨areaIndex (3,7,8),true,(19103/200000)⟩⟩, .regular ⟨.polynomial 19,[5, 66, 54],⟨areaIndex (0,1,4),true,(296697/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[14, 65, 43],⟨areaIndex (0,2,8),true,(72203/250000)⟩⟩, .regular ⟨.polynomial 21,[63, 57, 6],⟨areaIndex (1,2,4),true,(15369/50000)⟩⟩,
   .regular ⟨.polynomial 22,[59, 56, 3],⟨areaIndex (1,3,8),true,(56303/200000)⟩⟩, .regular ⟨.polynomial 23,[59, 56, 6],⟨areaIndex (1,4,9),true,(16591/50000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(16591/50000)⟩, ⟨areaIndex (1,3,8),true,(56303/200000)⟩, ⟨areaIndex (1,2,4),true,(15369/50000)⟩,
   ⟨areaIndex (0,2,8),true,(72203/250000)⟩, ⟨areaIndex (0,1,4),true,(296697/1000000)⟩, ⟨areaIndex (3,7,8),true,(19103/200000)⟩,
   ⟨areaIndex (7,8,9),true,(5871/62500)⟩, ⟨areaIndex (4,7,9),true,(7291/50000)⟩, ⟨areaIndex (1,5,7),true,(84949/500000)⟩,
   ⟨areaIndex (2,4,7),true,(6069/50000)⟩, ⟨areaIndex (0,1,8),true,(110697/1000000)⟩, ⟨areaIndex (4,5,8),true,(94701/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[42, 5, 38],⟨areaIndex (3,5,7),true,(56303/200000)⟩⟩, .regular ⟨.polynomial 25,[12, 41, 39],⟨areaIndex (4,5,7),true,(280701/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[79],⟨areaIndex (0,1,3),false,(721/1000)⟩⟩, .regular ⟨.polynomial 26,[86],⟨areaIndex (0,3,4),false,(721/1000)⟩⟩,
   .regular ⟨.polynomial 27,[67],⟨areaIndex (0,1,4),false,(721/1000)⟩⟩, .regular ⟨.polynomial 28,[58],⟨areaIndex (2,4,9),false,(153/500)⟩⟩,
   .regular ⟨.polynomial 29,[51],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 29,[62],⟨areaIndex (3,4,5),false,(153/500)⟩⟩,
   .regular ⟨.polynomial 30,[61],⟨areaIndex (2,3,4),false,(153/500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,4, false⟩,[6, 70, 85, 89, 4, 5],⟨areaIndex (0,4,7),false,(157/250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,0,2, true⟩,[5, 69, 81, 20, 94, 43],⟨areaIndex (0,2,8),false,(642157/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[6, 70, 82, 21, 30, 42],⟨areaIndex (0,8,9),false,(159961/250000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,8,9),false,(159961/250000)⟩, ⟨areaIndex (0,2,8),false,(642157/1000000)⟩, ⟨areaIndex (0,4,7),false,(157/250)⟩,
   ⟨areaIndex (2,3,4),false,(153/500)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (2,4,9),false,(153/500)⟩, ⟨areaIndex (0,1,4),false,(721/1000)⟩, ⟨areaIndex (0,3,4),false,(721/1000)⟩,
   ⟨areaIndex (0,1,3),false,(721/1000)⟩, ⟨areaIndex (4,5,7),true,(280701/1000000)⟩, ⟨areaIndex (3,5,7),true,(56303/200000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[7, 71, 83, 22, 91, 14],⟨areaIndex (2,4,8),true,(25833/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[8, 72, 84, 23, 83, 13],⟨areaIndex (4,8,9),true,(132317/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,3,9, true⟩,[47, 1, 85, 17, 88, 68, 57],⟨areaIndex (3,8,9),true,(120251/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[4, 62, 84, 33, 92, 71, 59],⟨areaIndex (3,4,7),true,(123619/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[5, 63, 85, 34, 90, 70, 1],⟨areaIndex (3,7,9),true,(1243/10000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,4,9, true⟩,[6, 64, 86, 35, 87, 31, 3],⟨areaIndex (4,7,9),true,(48169/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[8, 58, 87, 89, 92, 61, 1],⟨areaIndex (3,8,9),true,(125179/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,0,2, false⟩,[50, 1, 87, 91, 98, 35],⟨areaIndex (0,2,7),true,(51617/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,0,4, false⟩,[51, 2, 88, 92, 51],⟨areaIndex (0,4,7),false,(594461/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[9, 27, 89, 90, 105, 86, 85],⟨areaIndex (1,2,7),true,(60017/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[51, 21, 30, 83, 86, 76, 70],⟨areaIndex (2,7,9),true,(110469/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[52, 65, 35, 24, 38, 78],⟨areaIndex (2,3,8),true,(25803/125000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(25803/125000)⟩, ⟨areaIndex (2,7,9),true,(110469/1000000)⟩, ⟨areaIndex (1,2,7),true,(60017/500000)⟩,
   ⟨areaIndex (0,4,7),false,(594461/1000000)⟩, ⟨areaIndex (0,2,7),true,(51617/500000)⟩, ⟨areaIndex (3,8,9),true,(125179/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(48169/250000)⟩, ⟨areaIndex (3,7,9),true,(1243/10000)⟩, ⟨areaIndex (3,4,7),true,(123619/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(120251/1000000)⟩, ⟨areaIndex (4,8,9),true,(132317/1000000)⟩, ⟨areaIndex (2,4,8),true,(25833/200000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[53, 66, 36, 25, 41, 17],⟨areaIndex (2,5,8),false,(554239/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[18, 67, 74, 1, 40, 54],⟨areaIndex (1,3,8),false,(57411/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[19, 68, 75, 2, 43, 88],⟨areaIndex (1,5,8),true,(224073/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[20, 69, 76, 3, 20],⟨areaIndex (2,3,8),false,(107/200)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[21, 70, 77, 4, 81, 73],⟨areaIndex (4,5,8),true,(99767/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[54, 27, 79, 38, 20, 21],⟨areaIndex (3,4,7),false,(6843/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[55, 1, 79, 17, 114, 34, 111],⟨areaIndex (0,1,8),true,(31493/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[56, 2, 80, 18, 22, 23],⟨areaIndex (3,4,8),false,(104579/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[7, 70, 79, 82, 85, 19],⟨areaIndex (2,4,7),true,(221/1600)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[8, 71, 80, 83, 87, 74, 14],⟨areaIndex (3,7,9),true,(129609/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[81, 39],⟨areaIndex (2,3,5),true,(139073/200000)⟩⟩, .regular ⟨.polynomial 32,[4, 106, 94],⟨areaIndex (0,1,4),true,(68693/200000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(68693/200000)⟩, ⟨areaIndex (2,3,5),true,(139073/200000)⟩, ⟨areaIndex (3,7,9),true,(129609/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(221/1600)⟩, ⟨areaIndex (3,4,8),false,(104579/500000)⟩, ⟨areaIndex (0,1,8),true,(31493/200000)⟩,
   ⟨areaIndex (3,4,7),false,(6843/25000)⟩, ⟨areaIndex (4,5,8),true,(99767/1000000)⟩, ⟨areaIndex (2,3,8),false,(107/200)⟩,
   ⟨areaIndex (1,5,8),true,(224073/1000000)⟩, ⟨areaIndex (1,3,8),false,(57411/100000)⟩, ⟨areaIndex (2,5,8),false,(554239/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 33,[16, 105, 83],⟨areaIndex (0,2,8),true,(144617/500000)⟩⟩, .regular ⟨.polynomial 34,[113, 105, 3],⟨areaIndex (0,3,9),true,(315609/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[16, 98, 5],⟨areaIndex (1,2,4),true,(351159/1000000)⟩⟩, .regular ⟨.polynomial 36,[17, 97, 86],⟨areaIndex (1,2,8),true,(153017/500000)⟩⟩,
   .regular ⟨.polynomial 37,[101, 100, 24],⟨areaIndex (1,3,4),true,(309619/1000000)⟩⟩, .regular ⟨.polynomial 38,[100, 14, 12],⟨areaIndex (1,4,5),true,(10421/25000)⟩⟩,
   .regular ⟨.polynomial 39,[102, 99, 24],⟨areaIndex (1,4,9),true,(94669/250000)⟩⟩, .regular ⟨.polynomial 40,[93, 20, 80],⟨areaIndex (2,5,9),true,(296469/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[86, 25, 80],⟨areaIndex (3,5,9),true,(311179/1000000)⟩⟩, .regular ⟨.polynomial 42,[16, 85, 83],⟨areaIndex (4,5,7),true,(285767/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[130, 119, 127, 125, 41],⟨areaIndex (0,2,5),true,(101513/1000000)⟩⟩, .regular ⟨.polynomial 4,[131, 117, 11, 63, 80],⟨areaIndex (0,1,9),true,(27491/250000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(27491/250000)⟩, ⟨areaIndex (0,2,5),true,(101513/1000000)⟩, ⟨areaIndex (4,5,7),true,(285767/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(311179/1000000)⟩, ⟨areaIndex (2,5,9),true,(296469/1000000)⟩, ⟨areaIndex (1,4,9),true,(94669/250000)⟩,
   ⟨areaIndex (1,4,5),true,(10421/25000)⟩, ⟨areaIndex (1,3,4),true,(309619/1000000)⟩, ⟨areaIndex (1,2,8),true,(153017/500000)⟩,
   ⟨areaIndex (1,2,4),true,(351159/1000000)⟩, ⟨areaIndex (0,3,9),true,(315609/1000000)⟩, ⟨areaIndex (0,2,8),true,(144617/500000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 6,[132, 101, 1, 9, 81],⟨areaIndex (1,2,5),true,(113647/1000000)⟩⟩, .regular ⟨.polynomial 7,[133, 63, 128, 113, 79],⟨areaIndex (0,2,9),true,(47713/500000)⟩⟩,
   .regular ⟨.polynomial 43,[11, 104, 114, 106, 44],⟨areaIndex (1,2,3),true,(35679/250000)⟩⟩, .regular ⟨.polynomial 9,[107, 7, 105, 104, 44],⟨areaIndex (2,4,9),true,(27467/250000)⟩⟩,
   .regular ⟨.polynomial 11,[3, 94, 114, 101, 45],⟨areaIndex (1,5,8),true,(56283/250000)⟩⟩, .regular ⟨.polynomial 44,[114, 7, 113, 52, 23],⟨areaIndex (1,5,7),true,(192741/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[115, 36, 114, 20, 24],⟨areaIndex (1,7,9),true,(219/2000)⟩⟩, .regular ⟨.polynomial 46,[130, 114, 126, 56, 23],⟨areaIndex (0,1,8),true,(41631/250000)⟩⟩,
   .regular ⟨.polynomial 47,[19, 98, 131, 105, 28],⟨areaIndex (0,5,8),true,(98777/1000000)⟩⟩, .regular ⟨.polynomial 48,[121, 100, 14, 111, 51],⟨areaIndex (1,3,9),true,(17919/125000)⟩⟩,
   .regular ⟨.polynomial 49,[108, 117, 105, 16, 107, 118, 88],⟨areaIndex (5,7,8),true,(94553/1000000)⟩⟩, .regular ⟨.polynomial 17,[7, 128, 129, 106, 9, 99, 92],⟨areaIndex (7,8,9),true,(94869/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(94869/1000000)⟩, ⟨areaIndex (5,7,8),true,(94553/1000000)⟩, ⟨areaIndex (1,3,9),true,(17919/125000)⟩,
   ⟨areaIndex (0,5,8),true,(98777/1000000)⟩, ⟨areaIndex (0,1,8),true,(41631/250000)⟩, ⟨areaIndex (1,7,9),true,(219/2000)⟩,
   ⟨areaIndex (1,5,7),true,(192741/1000000)⟩, ⟨areaIndex (1,5,8),true,(56283/250000)⟩, ⟨areaIndex (2,4,9),true,(27467/250000)⟩,
   ⟨areaIndex (1,2,3),true,(35679/250000)⟩, ⟨areaIndex (0,2,9),true,(47713/500000)⟩, ⟨areaIndex (1,2,5),true,(113647/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 18,[116, 1, 105, 107, 25, 100, 85],⟨areaIndex (3,7,8),true,(23967/250000)⟩⟩, .regular ⟨.polynomial 19,[5, 132, 120],⟨areaIndex (0,1,4),true,(88131/250000)⟩⟩,
   .regular ⟨.polynomial 50,[137, 5, 104],⟨areaIndex (0,3,5),true,(284777/1000000)⟩⟩, .regular ⟨.polynomial 22,[124, 121, 2],⟨areaIndex (1,3,8),true,(70467/250000)⟩⟩,
   .regular ⟨.polynomial 23,[124, 9, 46],⟨areaIndex (1,4,9),true,(49397/125000)⟩⟩, .regular ⟨.polynomial 51,[115, 112, 6],⟨areaIndex (2,5,8),true,(280553/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[108, 5, 7],⟨areaIndex (3,5,7),true,(283421/1000000)⟩⟩, .regular ⟨.polynomial 25,[38, 107, 8],⟨areaIndex (4,5,7),true,(7183/25000)⟩⟩,
   .regular ⟨.polynomial 27,[27],⟨areaIndex (0,1,4),false,(690381/1000000)⟩⟩, .regular ⟨.polynomial 52,[18],⟨areaIndex (1,2,5),true,(35679/250000)⟩⟩,
   .regular ⟨.polynomial 29,[35],⟨areaIndex (3,4,5),false,(60927/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,2, true⟩,[2, 130, 142, 15, 155, 104],⟨areaIndex (0,2,8),false,(315769/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,2,8),false,(315769/500000)⟩, ⟨areaIndex (3,4,5),false,(60927/200000)⟩, ⟨areaIndex (1,2,5),true,(35679/250000)⟩,
   ⟨areaIndex (0,1,4),false,(690381/1000000)⟩, ⟨areaIndex (4,5,7),true,(7183/25000)⟩, ⟨areaIndex (3,5,7),true,(283421/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(280553/1000000)⟩, ⟨areaIndex (1,4,9),true,(49397/125000)⟩, ⟨areaIndex (1,3,8),true,(70467/250000)⟩,
   ⟨areaIndex (0,3,5),true,(284777/1000000)⟩, ⟨areaIndex (0,1,4),true,(88131/250000)⟩, ⟨areaIndex (3,7,8),true,(23967/250000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[3, 131, 143, 16, 24, 103],⟨areaIndex (0,8,9),false,(628201/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,1,2, true⟩,[4, 132, 144, 17, 108, 103],⟨areaIndex (1,2,8),false,(159689/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[5, 133, 145, 18, 153, 35],⟨areaIndex (2,4,8),true,(140791/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[6, 134, 146, 19, 37, 17, 118],⟨areaIndex (3,8,9),true,(12977/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[7, 135, 147, 20, 146, 11],⟨areaIndex (4,8,9),true,(917/6250)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[5, 124, 146, 57, 39, 131, 1],⟨areaIndex (3,7,9),true,(131791/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,4,9, true⟩,[6, 125, 147, 58, 148, 26, 1],⟨areaIndex (4,7,9),true,(201911/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[58, 119, 148, 150, 41, 122, 1],⟨areaIndex (3,8,9),true,(66947/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,0,2, false⟩,[111, 1, 148, 152, 159, 30],⟨areaIndex (0,2,7),true,(103581/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,0,4, false⟩,[112, 2, 149, 153, 112],⟨areaIndex (0,4,7),false,(292613/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[9, 22, 150, 151, 166, 42, 146],⟨areaIndex (1,2,7),true,(124537/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,4, false⟩,[9, 130, 141, 0, 42, 139, 127],⟨areaIndex (3,4,7),true,(1603/12500)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(1603/12500)⟩, ⟨areaIndex (1,2,7),true,(124537/1000000)⟩, ⟨areaIndex (0,4,7),false,(292613/500000)⟩,
   ⟨areaIndex (0,2,7),true,(103581/1000000)⟩, ⟨areaIndex (3,8,9),true,(66947/500000)⟩, ⟨areaIndex (4,7,9),true,(201911/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(131791/1000000)⟩, ⟨areaIndex (4,8,9),true,(917/6250)⟩, ⟨areaIndex (3,8,9),true,(12977/100000)⟩,
   ⟨areaIndex (2,4,8),true,(140791/1000000)⟩, ⟨areaIndex (1,2,8),false,(159689/250000)⟩, ⟨areaIndex (0,8,9),false,(628201/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[113, 17, 30, 145, 148, 138, 40],⟨areaIndex (2,7,9),true,(11211/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[114, 127, 32, 21, 34, 50],⟨areaIndex (2,3,8),true,(211351/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[115, 128, 33, 22, 16, 79],⟨areaIndex (2,5,8),false,(68777/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[61, 26, 145, 148, 168, 24, 30],⟨areaIndex (0,5,7),true,(125001/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[81, 130, 22, 2, 37, 117],⟨areaIndex (1,3,8),false,(56773/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[82, 131, 23, 3, 19, 151],⟨areaIndex (1,5,8),true,(229301/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[83, 132, 24, 4, 83],⟨areaIndex (2,3,8),false,(533447/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[84, 133, 25, 5, 144, 136],⟨areaIndex (4,5,8),true,(49963/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[117, 24, 142, 59, 83, 21],⟨areaIndex (3,4,7),false,(136753/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[118, 1, 27, 18, 177, 31, 174],⟨areaIndex (0,1,8),true,(17559/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[7, 35, 141, 144, 147, 19],⟨areaIndex (2,4,7),true,(1411/10000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[8, 36, 142, 145, 149, 50, 15],⟨areaIndex (3,7,9),true,(136789/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(136789/1000000)⟩, ⟨areaIndex (2,4,7),true,(1411/10000)⟩, ⟨areaIndex (0,1,8),true,(17559/100000)⟩,
   ⟨areaIndex (3,4,7),false,(136753/500000)⟩, ⟨areaIndex (4,5,8),true,(49963/500000)⟩, ⟨areaIndex (2,3,8),false,(533447/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(229301/1000000)⟩, ⟨areaIndex (1,3,8),false,(56773/100000)⟩, ⟨areaIndex (0,5,7),true,(125001/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(68777/125000)⟩, ⟨areaIndex (2,3,8),true,(211351/1000000)⟩, ⟨areaIndex (2,7,9),true,(11211/100000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 53,[136, 36],⟨areaIndex (0,4,9),true,(694719/1000000)⟩⟩, .regular ⟨.polynomial 54,[155, 38],⟨areaIndex (1,3,5),true,(694403/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[145, 37],⟨areaIndex (2,3,5),true,(347859/500000)⟩⟩, .regular ⟨.polynomial 32,[5, 170, 158],⟨areaIndex (0,1,4),true,(36159/100000)⟩⟩,
   .regular ⟨.polynomial 33,[19, 169, 147],⟨areaIndex (0,2,8),true,(289581/1000000)⟩⟩, .regular ⟨.polynomial 34,[177, 169, 5],⟨areaIndex (0,3,9),true,(322789/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[14, 170, 139],⟨areaIndex (0,5,9),true,(311001/1000000)⟩⟩, .regular ⟨.polynomial 35,[20, 163, 8],⟨areaIndex (1,2,4),true,(358637/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[21, 162, 151],⟨areaIndex (1,2,8),true,(310537/1000000)⟩⟩, .regular ⟨.polynomial 37,[166, 165, 21],⟨areaIndex (1,3,4),true,(982/3125)⟩⟩,
   .regular ⟨.polynomial 38,[165, 16, 14],⟨areaIndex (1,4,5),true,(422227/1000000)⟩⟩, .regular ⟨.polynomial 39,[167, 52, 28],⟨areaIndex (1,4,9),true,(404411/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(404411/1000000)⟩, ⟨areaIndex (1,4,5),true,(422227/1000000)⟩, ⟨areaIndex (1,3,4),true,(982/3125)⟩,
   ⟨areaIndex (1,2,8),true,(310537/1000000)⟩, ⟨areaIndex (1,2,4),true,(358637/1000000)⟩, ⟨areaIndex (0,5,9),true,(311001/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(322789/1000000)⟩, ⟨areaIndex (0,2,8),true,(289581/1000000)⟩, ⟨areaIndex (0,1,4),true,(36159/100000)⟩,
   ⟨areaIndex (2,3,5),true,(347859/500000)⟩, ⟨areaIndex (1,3,5),true,(694403/1000000)⟩, ⟨areaIndex (0,4,9),true,(694719/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 40,[158, 23, 145],⟨areaIndex (2,5,9),true,(29811/100000)⟩⟩, .regular ⟨.polynomial 41,[151, 29, 145],⟨areaIndex (3,5,9),true,(159947/500000)⟩⟩,
   .regular ⟨.polynomial 42,[18, 150, 51],⟨areaIndex (4,5,7),true,(287479/1000000)⟩⟩, .regular ⟨.polynomial 4,[195, 14, 11, 61, 144],⟨areaIndex (0,1,9),true,(28107/250000)⟩⟩,
   .regular ⟨.polynomial 7,[196, 60, 191, 176, 142],⟨areaIndex (0,2,9),true,(48177/500000)⟩⟩, .regular ⟨.polynomial 43,[9, 167, 177, 169, 107],⟨areaIndex (1,2,3),true,(36247/250000)⟩⟩,
   .regular ⟨.polynomial 9,[170, 5, 168, 167, 107],⟨areaIndex (2,4,9),true,(55041/500000)⟩⟩, .regular ⟨.polynomial 56,[186, 7, 18, 174, 46],⟨areaIndex (4,8,9),true,(148061/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[46, 158, 18, 50, 109],⟨areaIndex (1,5,8),true,(114713/500000)⟩⟩, .regular ⟨.polynomial 44,[178, 6, 177, 50, 24],⟨areaIndex (1,5,7),true,(97061/500000)⟩⟩,
   .regular ⟨.polynomial 45,[179, 39, 178, 22, 25],⟨areaIndex (1,7,9),true,(115167/1000000)⟩⟩, .regular ⟨.polynomial 47,[18, 161, 194, 53, 28],⟨areaIndex (0,5,8),true,(19879/200000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(19879/200000)⟩, ⟨areaIndex (1,7,9),true,(115167/1000000)⟩, ⟨areaIndex (1,5,7),true,(97061/500000)⟩,
   ⟨areaIndex (1,5,8),true,(114713/500000)⟩, ⟨areaIndex (4,8,9),true,(148061/1000000)⟩, ⟨areaIndex (2,4,9),true,(55041/500000)⟩,
   ⟨areaIndex (1,2,3),true,(36247/250000)⟩, ⟨areaIndex (0,2,9),true,(48177/500000)⟩, ⟨areaIndex (0,1,9),true,(28107/250000)⟩,
   ⟨areaIndex (4,5,7),true,(287479/1000000)⟩, ⟨areaIndex (3,5,9),true,(159947/500000)⟩, ⟨areaIndex (2,5,9),true,(29811/100000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 49,[170, 179, 167, 13, 54, 180, 150],⟨areaIndex (5,7,8),true,(19077/200000)⟩⟩, .regular ⟨.polynomial 17,[6, 190, 24, 168, 8, 161, 154],⟨areaIndex (7,8,9),true,(19013/200000)⟩⟩,
   .regular ⟨.polynomial 18,[178, 1, 167, 169, 23, 162, 147],⟨areaIndex (3,7,8),true,(96017/1000000)⟩⟩, .regular ⟨.polynomial 50,[198, 3, 165],⟨areaIndex (0,3,5),true,(57079/200000)⟩⟩,
   .regular ⟨.polynomial 22,[185, 182, 1],⟨areaIndex (1,3,8),true,(282017/1000000)⟩⟩, .regular ⟨.polynomial 23,[185, 6, 46],⟨areaIndex (1,4,9),true,(205039/500000)⟩⟩,
   .regular ⟨.polynomial 51,[176, 173, 5],⟨areaIndex (2,5,8),true,(56277/200000)⟩⟩, .regular ⟨.polynomial 24,[169, 4, 6],⟨areaIndex (3,5,7),true,(142201/500000)⟩⟩,
   .regular ⟨.polynomial 25,[36, 168, 7],⟨areaIndex (4,5,7),true,(288311/1000000)⟩⟩, .regular ⟨.polynomial 57,[37, 13, 165],⟨areaIndex (4,5,9),true,(340987/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[24],⟨areaIndex (0,1,4),false,(2143/3125)⟩⟩, .regular ⟨.polynomial 58,[1],⟨areaIndex (2,5,9),false,(659013/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(659013/1000000)⟩, ⟨areaIndex (0,1,4),false,(2143/3125)⟩, ⟨areaIndex (4,5,9),true,(340987/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(288311/1000000)⟩, ⟨areaIndex (3,5,7),true,(142201/500000)⟩, ⟨areaIndex (2,5,8),true,(56277/200000)⟩,
   ⟨areaIndex (1,4,9),true,(205039/500000)⟩, ⟨areaIndex (1,3,8),true,(282017/1000000)⟩, ⟨areaIndex (0,3,5),true,(57079/200000)⟩,
   ⟨areaIndex (3,7,8),true,(96017/1000000)⟩, ⟨areaIndex (7,8,9),true,(19013/200000)⟩, ⟨areaIndex (5,7,8),true,(19077/200000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.support 59 ⟨areaIndex (0,5,9), areaIndex (2,5,9), areaIndex (0,2,5), (1023/1000)⟩ [29, 0] ⟨areaIndex (0,2,5),true,(22131/200000)⟩, .regular ⟨.polynomial 52,[19],⟨areaIndex (1,2,5),true,(36247/250000)⟩⟩,
   .regular ⟨.polynomial 29,[35],⟨areaIndex (3,4,5),false,(152141/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,2, true⟩,[4, 194, 206, 41, 219, 168],⟨areaIndex (0,2,8),false,(629853/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[5, 195, 207, 42, 24, 167],⟨areaIndex (0,8,9),false,(626169/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,1,2, true⟩,[6, 196, 208, 43, 172, 167],⟨areaIndex (1,2,8),false,(79729/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[7, 197, 209, 44, 217, 34],⟨areaIndex (2,4,8),true,(71377/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[8, 198, 210, 45, 42, 13],⟨areaIndex (4,8,9),true,(37457/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,4,9, true⟩,[4, 187, 209, 59, 43, 25, 0],⟨areaIndex (4,7,9),true,(101471/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[59, 181, 210, 212, 39, 184, 45],⟨areaIndex (3,8,9),true,(5459/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,0,2, false⟩,[173, 1, 210, 214, 221, 29],⟨areaIndex (0,2,7),true,(831/8000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,0,4, false⟩,[174, 2, 211, 215, 174],⟨areaIndex (0,4,7),false,(116839/200000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,4,7),false,(116839/200000)⟩, ⟨areaIndex (0,2,7),true,(831/8000)⟩, ⟨areaIndex (3,8,9),true,(5459/40000)⟩,
   ⟨areaIndex (4,7,9),true,(101471/500000)⟩, ⟨areaIndex (4,8,9),true,(37457/250000)⟩, ⟨areaIndex (2,4,8),true,(71377/500000)⟩,
   ⟨areaIndex (1,2,8),false,(79729/125000)⟩, ⟨areaIndex (0,8,9),false,(626169/1000000)⟩, ⟨areaIndex (0,2,8),false,(629853/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(152141/500000)⟩, ⟨areaIndex (1,2,5),true,(36247/250000)⟩, ⟨areaIndex (0,2,5),true,(22131/200000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[7, 22, 212, 213, 228, 39, 208],⟨areaIndex (1,2,7),true,(125309/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,4, false⟩,[7, 192, 203, 0, 39, 201, 189],⟨areaIndex (3,4,7),true,(25793/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[175, 18, 28, 207, 210, 200, 37],⟨areaIndex (2,7,9),true,(14033/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[176, 189, 30, 22, 33, 48],⟨areaIndex (2,3,8),true,(211769/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[177, 190, 31, 23, 14, 141],⟨areaIndex (2,5,8),false,(274933/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[60, 26, 207, 210, 230, 25, 29],⟨areaIndex (0,5,7),true,(125563/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[143, 192, 23, 2, 17, 26],⟨areaIndex (0,5,8),true,(49943/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[144, 193, 24, 3, 37, 180],⟨areaIndex (1,3,8),false,(566589/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[145, 194, 25, 4, 18, 54],⟨areaIndex (1,5,8),true,(28787/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[146, 195, 26, 5, 206, 198],⟨areaIndex (4,5,8),true,(100011/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[179, 25, 204, 59, 145, 19],⟨areaIndex (3,4,7),false,(54689/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[180, 1, 28, 16, 239, 55, 236],⟨areaIndex (0,1,8),true,(178729/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(178729/1000000)⟩, ⟨areaIndex (3,4,7),false,(54689/200000)⟩, ⟨areaIndex (4,5,8),true,(100011/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(28787/125000)⟩, ⟨areaIndex (1,3,8),false,(566589/1000000)⟩, ⟨areaIndex (0,5,8),true,(49943/500000)⟩,
   ⟨areaIndex (0,5,7),true,(125563/1000000)⟩, ⟨areaIndex (2,5,8),false,(274933/500000)⟩, ⟨areaIndex (2,3,8),true,(211769/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(14033/125000)⟩, ⟨areaIndex (3,4,7),true,(25793/200000)⟩, ⟨areaIndex (1,2,7),true,(125309/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[7, 35, 203, 206, 209, 17],⟨areaIndex (2,4,7),true,(141521/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[8, 36, 204, 207, 211, 47, 15],⟨areaIndex (3,7,9),true,(17341/125000)⟩⟩,
   .regular ⟨.polynomial 53,[198, 36],⟨areaIndex (0,4,9),true,(138983/200000)⟩⟩, .regular ⟨.polynomial 54,[217, 38],⟨areaIndex (1,3,5),true,(139047/200000)⟩⟩,
   .regular ⟨.polynomial 31,[207, 37],⟨areaIndex (2,3,5),true,(695867/1000000)⟩⟩, .regular ⟨.polynomial 32,[5, 232, 220],⟨areaIndex (0,1,4),true,(364729/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[237, 11, 204],⟨areaIndex (0,3,5),true,(142943/500000)⟩⟩, .regular ⟨.polynomial 34,[239, 231, 5],⟨areaIndex (0,3,9),true,(40591/125000)⟩⟩,
   .regular ⟨.polynomial 55,[14, 232, 201],⟨areaIndex (0,5,9),true,(311563/1000000)⟩⟩, .regular ⟨.polynomial 35,[20, 225, 8],⟨areaIndex (1,2,4),true,(35983/100000)⟩⟩,
   .regular ⟨.polynomial 36,[21, 224, 213],⟨areaIndex (1,2,8),true,(311309/1000000)⟩⟩, .regular ⟨.polynomial 37,[228, 227, 21],⟨areaIndex (1,3,4),true,(62993/200000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(62993/200000)⟩, ⟨areaIndex (1,2,8),true,(311309/1000000)⟩, ⟨areaIndex (1,2,4),true,(35983/100000)⟩,
   ⟨areaIndex (0,5,9),true,(311563/1000000)⟩, ⟨areaIndex (0,3,9),true,(40591/125000)⟩, ⟨areaIndex (0,3,5),true,(142943/500000)⟩,
   ⟨areaIndex (0,1,4),true,(364729/1000000)⟩, ⟨areaIndex (2,3,5),true,(695867/1000000)⟩, ⟨areaIndex (1,3,5),true,(139047/200000)⟩,
   ⟨areaIndex (0,4,9),true,(138983/200000)⟩, ⟨areaIndex (3,7,9),true,(17341/125000)⟩, ⟨areaIndex (2,4,7),true,(141521/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 38,[227, 15, 14],⟨areaIndex (1,4,5),true,(423307/1000000)⟩⟩, .regular ⟨.polynomial 39,[229, 50, 28],⟨areaIndex (1,4,9),true,(411109/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[220, 23, 207],⟨areaIndex (2,5,9),true,(37283/125000)⟩⟩, .regular ⟨.polynomial 41,[213, 29, 207],⟨areaIndex (3,5,9),true,(12899/40000)⟩⟩,
   .regular ⟨.polynomial 42,[18, 212, 51],⟨areaIndex (4,5,7),true,(72099/250000)⟩⟩, .regular ⟨.polynomial 4,[257, 14, 11, 60, 206],⟨areaIndex (0,1,9),true,(28293/250000)⟩⟩,
   .regular ⟨.polynomial 7,[258, 59, 253, 238, 204],⟨areaIndex (0,2,9),true,(4819/50000)⟩⟩, .regular ⟨.polynomial 43,[9, 229, 239, 231, 169],⟨areaIndex (1,2,3),true,(145351/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[232, 5, 230, 229, 169],⟨areaIndex (2,4,9),true,(55051/500000)⟩⟩, .regular ⟨.polynomial 56,[248, 7, 18, 236, 46],⟨areaIndex (4,8,9),true,(74997/500000)⟩⟩,
   .regular ⟨.polynomial 61,[45, 220, 15, 51, 171],⟨areaIndex (0,5,8),true,(50019/500000)⟩⟩, .regular ⟨.polynomial 11,[45, 221, 19, 52, 172],⟨areaIndex (1,5,8),true,(115277/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(115277/500000)⟩, ⟨areaIndex (0,5,8),true,(50019/500000)⟩, ⟨areaIndex (4,8,9),true,(74997/500000)⟩,
   ⟨areaIndex (2,4,9),true,(55051/500000)⟩, ⟨areaIndex (1,2,3),true,(145351/1000000)⟩, ⟨areaIndex (0,2,9),true,(4819/50000)⟩,
   ⟨areaIndex (0,1,9),true,(28293/250000)⟩, ⟨areaIndex (4,5,7),true,(72099/250000)⟩, ⟨areaIndex (3,5,9),true,(12899/40000)⟩,
   ⟨areaIndex (2,5,9),true,(37283/125000)⟩, ⟨areaIndex (1,4,9),true,(411109/1000000)⟩, ⟨areaIndex (1,4,5),true,(423307/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 44,[241, 7, 240, 52, 25],⟨areaIndex (1,5,7),true,(194811/1000000)⟩⟩, .regular ⟨.polynomial 45,[242, 40, 241, 23, 26],⟨areaIndex (1,7,9),true,(116203/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[21, 241, 224, 16, 55, 14, 210],⟨areaIndex (2,3,8),true,(2119/10000)⟩⟩, .regular ⟨.polynomial 49,[233, 242, 230, 14, 56, 243, 213],⟨areaIndex (5,7,8),true,(47807/500000)⟩⟩,
   .regular ⟨.polynomial 17,[7, 253, 25, 231, 9, 224, 217],⟨areaIndex (7,8,9),true,(9509/100000)⟩⟩, .regular ⟨.polynomial 18,[241, 1, 230, 232, 24, 225, 210],⟨areaIndex (3,7,8),true,(96063/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[261, 7, 228],⟨areaIndex (0,3,5),true,(143019/500000)⟩⟩, .regular ⟨.polynomial 22,[248, 245, 1],⟨areaIndex (1,3,8),true,(282063/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[248, 6, 47],⟨areaIndex (1,4,9),true,(82429/200000)⟩⟩, .regular ⟨.polynomial 51,[239, 236, 5],⟨areaIndex (2,5,8),true,(140807/500000)⟩⟩,
   .regular ⟨.polynomial 24,[232, 4, 6],⟨areaIndex (3,5,7),true,(284677/1000000)⟩⟩, .regular ⟨.polynomial 25,[37, 231, 7],⟨areaIndex (4,5,7),true,(2309/8000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(2309/8000)⟩, ⟨areaIndex (3,5,7),true,(284677/1000000)⟩, ⟨areaIndex (2,5,8),true,(140807/500000)⟩,
   ⟨areaIndex (1,4,9),true,(82429/200000)⟩, ⟨areaIndex (1,3,8),true,(282063/1000000)⟩, ⟨areaIndex (0,3,5),true,(143019/500000)⟩,
   ⟨areaIndex (3,7,8),true,(96063/1000000)⟩, ⟨areaIndex (7,8,9),true,(9509/100000)⟩, ⟨areaIndex (5,7,8),true,(47807/500000)⟩,
   ⟨areaIndex (2,3,8),true,(2119/10000)⟩, ⟨areaIndex (1,7,9),true,(116203/1000000)⟩, ⟨areaIndex (1,5,7),true,(194811/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 57,[38, 14, 228],⟨areaIndex (4,5,9),true,(68601/200000)⟩⟩, .regular ⟨.polynomial 27,[25],⟨areaIndex (0,1,4),false,(137007/200000)⟩⟩,
   .regular ⟨.polynomial 58,[1],⟨areaIndex (2,5,9),false,(131399/200000)⟩⟩, .support 59 ⟨areaIndex (0,5,9), areaIndex (2,5,9), areaIndex (0,2,5), (1023/1000)⟩ [30, 0] ⟨areaIndex (0,2,5),true,(111469/1000000)⟩,
   .regular ⟨.polynomial 52,[20],⟨areaIndex (1,2,5),true,(145351/1000000)⟩⟩, .regular ⟨.polynomial 29,[36],⟨areaIndex (3,4,5),false,(304133/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,0,2, true⟩,[4, 257, 269, 42, 282, 231],⟨areaIndex (0,2,8),false,(629587/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[5, 258, 270, 43, 25, 230],⟨areaIndex (0,8,9),false,(625799/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,1,2, true⟩,[6, 259, 271, 44, 235, 230],⟨areaIndex (1,2,8),false,(318843/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[7, 260, 272, 45, 280, 35],⟨areaIndex (2,4,8),true,(143067/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[8, 261, 273, 46, 43, 13],⟨areaIndex (4,8,9),true,(150293/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,4,9, true⟩,[4, 250, 272, 60, 44, 26, 0],⟨areaIndex (4,7,9),true,(203119/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(203119/1000000)⟩, ⟨areaIndex (4,8,9),true,(150293/1000000)⟩, ⟨areaIndex (2,4,8),true,(143067/1000000)⟩,
   ⟨areaIndex (1,2,8),false,(318843/500000)⟩, ⟨areaIndex (0,8,9),false,(625799/1000000)⟩, ⟨areaIndex (0,2,8),false,(629587/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(304133/1000000)⟩, ⟨areaIndex (1,2,5),true,(145351/1000000)⟩, ⟨areaIndex (0,2,5),true,(111469/1000000)⟩,
   ⟨areaIndex (2,5,9),false,(131399/200000)⟩, ⟨areaIndex (0,1,4),false,(137007/200000)⟩, ⟨areaIndex (4,5,9),true,(68601/200000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[60, 244, 273, 275, 40, 247, 46],⟨areaIndex (3,8,9),true,(137169/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,0,2, false⟩,[236, 1, 273, 277, 284, 30],⟨areaIndex (0,2,7),true,(103883/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,0,4, false⟩,[237, 2, 274, 278, 237],⟨areaIndex (0,4,7),false,(292009/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[7, 22, 275, 276, 291, 40, 271],⟨areaIndex (1,2,7),true,(62721/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,3,4, false⟩,[7, 255, 266, 0, 40, 264, 252],⟨areaIndex (3,4,7),true,(129079/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[238, 18, 28, 270, 273, 263, 38],⟨areaIndex (2,7,9),true,(112279/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[239, 252, 30, 22, 13, 203],⟨areaIndex (2,5,8),false,(549789/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[59, 25, 269, 272, 292, 24, 32],⟨areaIndex (0,5,7),true,(1573/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[205, 254, 22, 29, 16, 25],⟨areaIndex (0,5,8),true,(100241/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[206, 255, 23, 30, 37, 242],⟨areaIndex (1,3,8),false,(283151/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[207, 256, 24, 31, 17, 54],⟨areaIndex (1,5,8),true,(115383/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[208, 257, 25, 32, 268, 260],⟨areaIndex (4,5,8),true,(20007/200000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(20007/200000)⟩, ⟨areaIndex (1,5,8),true,(115383/500000)⟩, ⟨areaIndex (1,3,8),false,(283151/500000)⟩,
   ⟨areaIndex (0,5,8),true,(100241/1000000)⟩, ⟨areaIndex (0,5,7),true,(1573/12500)⟩, ⟨areaIndex (2,5,8),false,(549789/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(112279/1000000)⟩, ⟨areaIndex (3,4,7),true,(129079/1000000)⟩, ⟨areaIndex (1,2,7),true,(62721/500000)⟩,
   ⟨areaIndex (0,4,7),false,(292009/500000)⟩, ⟨areaIndex (0,2,7),true,(103883/1000000)⟩, ⟨areaIndex (3,8,9),true,(137169/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[241, 24, 266, 59, 207, 18],⟨areaIndex (3,4,7),false,(13671/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[242, 1, 27, 15, 301, 55, 298],⟨areaIndex (0,1,8),true,(89901/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[7, 34, 265, 268, 271, 16],⟨areaIndex (2,4,7),true,(70797/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[8, 35, 266, 269, 273, 47, 14],⟨areaIndex (3,7,9),true,(17411/125000)⟩⟩,
   .regular ⟨.polynomial 53,[260, 35],⟨areaIndex (0,4,9),true,(34747/50000)⟩⟩, .regular ⟨.polynomial 54,[279, 37],⟨areaIndex (1,3,5),true,(86933/125000)⟩⟩,
   .regular ⟨.polynomial 31,[269, 36],⟨areaIndex (2,3,5),true,(695913/1000000)⟩⟩, .regular ⟨.polynomial 32,[5, 294, 282],⟨areaIndex (0,1,4),true,(182901/500000)⟩⟩,
   .regular ⟨.polynomial 60,[299, 11, 266],⟨areaIndex (0,3,5),true,(286241/1000000)⟩⟩, .regular ⟨.polynomial 34,[301, 293, 5],⟨areaIndex (0,3,9),true,(40661/125000)⟩⟩,
   .regular ⟨.polynomial 55,[14, 294, 263],⟨areaIndex (0,5,9),true,(1949/6250)⟩⟩, .regular ⟨.polynomial 35,[19, 287, 8],⟨areaIndex (1,2,4),true,(90009/250000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(90009/250000)⟩, ⟨areaIndex (0,5,9),true,(1949/6250)⟩, ⟨areaIndex (0,3,9),true,(40661/125000)⟩,
   ⟨areaIndex (0,3,5),true,(286241/1000000)⟩, ⟨areaIndex (0,1,4),true,(182901/500000)⟩, ⟨areaIndex (2,3,5),true,(695913/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(86933/125000)⟩, ⟨areaIndex (0,4,9),true,(34747/50000)⟩, ⟨areaIndex (3,7,9),true,(17411/125000)⟩,
   ⟨areaIndex (2,4,7),true,(70797/500000)⟩, ⟨areaIndex (0,1,8),true,(89901/500000)⟩, ⟨areaIndex (3,4,7),false,(13671/50000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 36,[20, 286, 275],⟨areaIndex (1,2,8),true,(155721/500000)⟩⟩, .regular ⟨.polynomial 37,[290, 289, 20],⟨areaIndex (1,3,4),true,(315079/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[289, 15, 14],⟨areaIndex (1,4,5),true,(423801/1000000)⟩⟩, .regular ⟨.polynomial 39,[291, 49, 27],⟨areaIndex (1,4,9),true,(206161/500000)⟩⟩,
   .regular ⟨.polynomial 40,[282, 22, 269],⟨areaIndex (2,5,9),true,(298279/1000000)⟩⟩, .regular ⟨.polynomial 41,[275, 28, 269],⟨areaIndex (3,5,9),true,(323169/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[18, 274, 50],⟨areaIndex (4,5,7),true,(288649/1000000)⟩⟩, .regular ⟨.polynomial 4,[319, 14, 11, 60, 268],⟨areaIndex (0,1,9),true,(113303/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[320, 59, 315, 300, 266],⟨areaIndex (0,2,9),true,(48191/500000)⟩⟩, .regular ⟨.polynomial 43,[9, 291, 301, 293, 231],⟨areaIndex (1,2,3),true,(72707/500000)⟩⟩,
   .regular ⟨.polynomial 9,[294, 5, 292, 291, 231],⟨areaIndex (2,4,9),true,(13763/125000)⟩⟩, .regular ⟨.polynomial 56,[310, 7, 18, 298, 45],⟨areaIndex (4,8,9),true,(150321/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(150321/1000000)⟩, ⟨areaIndex (2,4,9),true,(13763/125000)⟩, ⟨areaIndex (1,2,3),true,(72707/500000)⟩,
   ⟨areaIndex (0,2,9),true,(48191/500000)⟩, ⟨areaIndex (0,1,9),true,(113303/1000000)⟩, ⟨areaIndex (4,5,7),true,(288649/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(323169/1000000)⟩, ⟨areaIndex (2,5,9),true,(298279/1000000)⟩, ⟨areaIndex (1,4,9),true,(206161/500000)⟩,
   ⟨areaIndex (1,4,5),true,(423801/1000000)⟩, ⟨areaIndex (1,3,4),true,(315079/1000000)⟩, ⟨areaIndex (1,2,8),true,(155721/500000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 61,[44, 282, 15, 50, 233],⟨areaIndex (0,5,8),true,(6269/62500)⟩⟩, .regular ⟨.polynomial 11,[44, 283, 19, 51, 234],⟨areaIndex (1,5,8),true,(230837/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[303, 7, 302, 51, 25],⟨areaIndex (1,5,7),true,(3047/15625)⟩⟩, .regular ⟨.polynomial 45,[304, 39, 303, 23, 26],⟨areaIndex (1,7,9),true,(7279/62500)⟩⟩,
   .regular ⟨.polynomial 62,[21, 303, 286, 16, 54, 14, 272],⟨areaIndex (2,3,8),true,(53011/250000)⟩⟩, .regular ⟨.polynomial 49,[295, 304, 292, 14, 55, 305, 275],⟨areaIndex (5,7,8),true,(957/10000)⟩⟩,
   .regular ⟨.polynomial 17,[7, 315, 25, 293, 9, 286, 279],⟨areaIndex (7,8,9),true,(95093/1000000)⟩⟩, .regular ⟨.polynomial 18,[303, 1, 292, 294, 24, 287, 272],⟨areaIndex (3,7,8),true,(1201/12500)⟩⟩,
   .regular ⟨.polynomial 50,[323, 7, 290],⟨areaIndex (0,3,5),true,(8947/31250)⟩⟩, .regular ⟨.polynomial 22,[310, 307, 1],⟨areaIndex (1,3,8),true,(1763/6250)⟩⟩,
   .regular ⟨.polynomial 23,[310, 6, 46],⟨areaIndex (1,4,9),true,(412583/1000000)⟩⟩, .regular ⟨.polynomial 51,[301, 298, 5],⟨areaIndex (2,5,8),true,(2817/10000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(2817/10000)⟩, ⟨areaIndex (1,4,9),true,(412583/1000000)⟩, ⟨areaIndex (1,3,8),true,(1763/6250)⟩,
   ⟨areaIndex (0,3,5),true,(8947/31250)⟩, ⟨areaIndex (3,7,8),true,(1201/12500)⟩, ⟨areaIndex (7,8,9),true,(95093/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(957/10000)⟩, ⟨areaIndex (2,3,8),true,(53011/250000)⟩, ⟨areaIndex (1,7,9),true,(7279/62500)⟩,
   ⟨areaIndex (1,5,7),true,(3047/15625)⟩, ⟨areaIndex (1,5,8),true,(230837/1000000)⟩, ⟨areaIndex (0,5,8),true,(6269/62500)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 24,[294, 4, 6],⟨areaIndex (3,5,7),true,(14239/50000)⟩⟩, .regular ⟨.polynomial 25,[37, 293, 7],⟨areaIndex (4,5,7),true,(57747/200000)⟩⟩,
   .regular ⟨.polynomial 57,[38, 14, 290],⟨areaIndex (4,5,9),true,(85839/250000)⟩⟩, .regular ⟨.polynomial 27,[25],⟨areaIndex (0,1,4),false,(684921/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[1],⟨areaIndex (2,5,9),false,(164161/250000)⟩⟩, .support 59 ⟨areaIndex (0,5,9), areaIndex (2,5,9), areaIndex (0,2,5), (1023/1000)⟩ [30, 0] ⟨areaIndex (0,2,5),true,(4467/40000)⟩,
   .regular ⟨.polynomial 52,[20],⟨areaIndex (1,2,5),true,(72707/500000)⟩⟩, .regular ⟨.polynomial 29,[36],⟨areaIndex (3,4,5),false,(304087/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,0,2, true⟩,[4, 319, 331, 42, 344, 293],⟨areaIndex (0,2,8),false,(125909/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[5, 320, 332, 43, 25, 292],⟨areaIndex (0,8,9),false,(625739/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,1,2, true⟩,[6, 321, 333, 44, 297, 292],⟨areaIndex (1,2,8),false,(637663/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[7, 322, 334, 45, 342, 35],⟨areaIndex (2,4,8),true,(143119/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(143119/1000000)⟩, ⟨areaIndex (1,2,8),false,(637663/1000000)⟩, ⟨areaIndex (0,8,9),false,(625739/1000000)⟩,
   ⟨areaIndex (0,2,8),false,(125909/200000)⟩, ⟨areaIndex (3,4,5),false,(304087/1000000)⟩, ⟨areaIndex (1,2,5),true,(72707/500000)⟩,
   ⟨areaIndex (0,2,5),true,(4467/40000)⟩, ⟨areaIndex (2,5,9),false,(164161/250000)⟩, ⟨areaIndex (0,1,4),false,(684921/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(85839/250000)⟩, ⟨areaIndex (4,5,7),true,(57747/200000)⟩, ⟨areaIndex (3,5,7),true,(14239/50000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[8, 323, 335, 46, 43, 13],⟨areaIndex (4,8,9),true,(150381/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,4,9, true⟩,[4, 312, 334, 59, 44, 26, 0],⟨areaIndex (4,7,9),true,(40629/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[59, 306, 335, 337, 40, 309, 46],⟨areaIndex (3,8,9),true,(1717/12500)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,0,2, false⟩,[298, 1, 335, 339, 346, 30],⟨areaIndex (0,2,7),true,(25971/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,0,4, false⟩,[299, 2, 336, 340, 299],⟨areaIndex (0,4,7),false,(72999/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[7, 22, 337, 338, 353, 40, 333],⟨areaIndex (1,2,7),true,(25093/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,3,4, false⟩,[7, 317, 328, 0, 40, 326, 314],⟨areaIndex (3,4,7),true,(16137/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[300, 18, 28, 332, 335, 325, 38],⟨areaIndex (2,7,9),true,(2807/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[301, 314, 30, 22, 13, 265],⟨areaIndex (2,5,8),false,(68721/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[59, 25, 331, 334, 354, 24, 32],⟨areaIndex (0,5,7),true,(15743/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[267, 316, 22, 29, 16, 25],⟨areaIndex (0,5,8),true,(25093/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[268, 317, 23, 30, 37, 304],⟨areaIndex (1,3,8),false,(566201/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (1,3,8),false,(566201/1000000)⟩, ⟨areaIndex (0,5,8),true,(25093/250000)⟩, ⟨areaIndex (0,5,7),true,(15743/125000)⟩,
   ⟨areaIndex (2,5,8),false,(68721/125000)⟩, ⟨areaIndex (2,7,9),true,(2807/25000)⟩, ⟨areaIndex (3,4,7),true,(16137/125000)⟩,
   ⟨areaIndex (1,2,7),true,(25093/200000)⟩, ⟨areaIndex (0,4,7),false,(72999/125000)⟩, ⟨areaIndex (0,2,7),true,(25971/250000)⟩,
   ⟨areaIndex (3,8,9),true,(1717/12500)⟩, ⟨areaIndex (4,7,9),true,(40629/200000)⟩, ⟨areaIndex (4,8,9),true,(150381/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[269, 318, 24, 31, 17, 54],⟨areaIndex (1,5,8),true,(23091/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[270, 319, 25, 32, 330, 322],⟨areaIndex (4,5,8),true,(25011/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[303, 24, 328, 59, 269, 18],⟨areaIndex (3,4,7),false,(68353/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[304, 1, 27, 15, 363, 55, 360],⟨areaIndex (0,1,8),true,(180171/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[7, 34, 327, 330, 333, 16],⟨areaIndex (2,4,7),true,(17701/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[8, 35, 328, 331, 335, 47, 14],⟨areaIndex (3,7,9),true,(139439/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[322, 35],⟨areaIndex (0,4,9),true,(694943/1000000)⟩⟩, .regular ⟨.polynomial 54,[341, 37],⟨areaIndex (1,3,5),true,(13911/20000)⟩⟩,
   .regular ⟨.polynomial 31,[331, 36],⟨areaIndex (2,3,5),true,(69593/100000)⟩⟩, .regular ⟨.polynomial 32,[5, 356, 344],⟨areaIndex (0,1,4),true,(366171/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[18, 355, 333],⟨areaIndex (0,2,8),true,(72471/250000)⟩⟩, .regular ⟨.polynomial 60,[362, 12, 329],⟨areaIndex (0,3,5),true,(71593/250000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(71593/250000)⟩, ⟨areaIndex (0,2,8),true,(72471/250000)⟩, ⟨areaIndex (0,1,4),true,(366171/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(69593/100000)⟩, ⟨areaIndex (1,3,5),true,(13911/20000)⟩, ⟨areaIndex (0,4,9),true,(694943/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(139439/1000000)⟩, ⟨areaIndex (2,4,7),true,(17701/125000)⟩, ⟨areaIndex (0,1,8),true,(180171/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(68353/250000)⟩, ⟨areaIndex (4,5,8),true,(25011/250000)⟩, ⟨areaIndex (1,5,8),true,(23091/100000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 34,[364, 356, 6],⟨areaIndex (0,3,9),true,(325439/1000000)⟩⟩, .regular ⟨.polynomial 55,[15, 357, 326],⟨areaIndex (0,5,9),true,(38993/125000)⟩⟩,
   .regular ⟨.polynomial 35,[20, 350, 9],⟨areaIndex (1,2,4),true,(360073/1000000)⟩⟩, .regular ⟨.polynomial 36,[21, 349, 338],⟨areaIndex (1,2,8),true,(62293/200000)⟩⟩,
   .regular ⟨.polynomial 37,[353, 352, 21],⟨areaIndex (1,3,4),true,(39387/125000)⟩⟩, .regular ⟨.polynomial 38,[352, 16, 15],⟨areaIndex (1,4,5),true,(211977/500000)⟩⟩,
   .regular ⟨.polynomial 39,[354, 50, 28],⟨areaIndex (1,4,9),true,(412609/1000000)⟩⟩, .regular ⟨.polynomial 40,[345, 23, 332],⟨areaIndex (2,5,9),true,(7457/25000)⟩⟩,
   .regular ⟨.polynomial 41,[338, 29, 332],⟨areaIndex (3,5,9),true,(2021/6250)⟩⟩, .regular ⟨.polynomial 4,[381, 14, 11, 60, 330],⟨areaIndex (0,1,9),true,(1771/15625)⟩⟩,
   .regular ⟨.polynomial 43,[7, 352, 362, 354, 292],⟨areaIndex (1,2,3),true,(5817/40000)⟩⟩, .regular ⟨.polynomial 56,[370, 4, 16, 358, 43],⟨areaIndex (4,8,9),true,(30077/200000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(30077/200000)⟩, ⟨areaIndex (1,2,3),true,(5817/40000)⟩, ⟨areaIndex (0,1,9),true,(1771/15625)⟩,
   ⟨areaIndex (3,5,9),true,(2021/6250)⟩, ⟨areaIndex (2,5,9),true,(7457/25000)⟩, ⟨areaIndex (1,4,9),true,(412609/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(211977/500000)⟩, ⟨areaIndex (1,3,4),true,(39387/125000)⟩, ⟨areaIndex (1,2,8),true,(62293/200000)⟩,
   ⟨areaIndex (1,2,4),true,(360073/1000000)⟩, ⟨areaIndex (0,5,9),true,(38993/125000)⟩, ⟨areaIndex (0,3,9),true,(325439/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 61,[42, 342, 12, 48, 293],⟨areaIndex (0,5,8),true,(100393/1000000)⟩⟩, .regular ⟨.polynomial 11,[42, 343, 17, 49, 294],⟨areaIndex (1,5,8),true,(230937/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[363, 36, 362, 20, 23],⟨areaIndex (1,7,9),true,(7283/62500)⟩⟩, .regular ⟨.polynomial 62,[18, 362, 345, 12, 51, 10, 331],⟨areaIndex (2,3,8),true,(106043/500000)⟩⟩,
   .regular ⟨.polynomial 49,[354, 363, 351, 10, 52, 364, 334],⟨areaIndex (5,7,8),true,(95729/1000000)⟩⟩, .regular ⟨.polynomial 17,[66, 374, 22, 352, 68, 345, 338],⟨areaIndex (7,8,9),true,(47547/500000)⟩⟩,
   .regular ⟨.polynomial 18,[362, 1, 351, 353, 21, 346, 331],⟨areaIndex (3,7,8),true,(19217/200000)⟩⟩, .regular ⟨.polynomial 50,[382, 6, 349],⟨areaIndex (0,3,5),true,(286393/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[369, 366, 1],⟨areaIndex (1,3,8),true,(56417/200000)⟩⟩, .regular ⟨.polynomial 23,[369, 6, 43],⟨areaIndex (1,4,9),true,(412673/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[360, 357, 5],⟨areaIndex (2,5,8),true,(281729/1000000)⟩⟩, .regular ⟨.polynomial 25,[33, 351, 6],⟨areaIndex (4,5,7),true,(288773/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(288773/1000000)⟩, ⟨areaIndex (2,5,8),true,(281729/1000000)⟩, ⟨areaIndex (1,4,9),true,(412673/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(56417/200000)⟩, ⟨areaIndex (0,3,5),true,(286393/1000000)⟩, ⟨areaIndex (3,7,8),true,(19217/200000)⟩,
   ⟨areaIndex (7,8,9),true,(47547/500000)⟩, ⟨areaIndex (5,7,8),true,(95729/1000000)⟩, ⟨areaIndex (2,3,8),true,(106043/500000)⟩,
   ⟨areaIndex (1,7,9),true,(7283/62500)⟩, ⟨areaIndex (1,5,8),true,(230937/1000000)⟩, ⟨areaIndex (0,5,8),true,(100393/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 57,[34, 12, 348],⟨areaIndex (4,5,9),true,(343429/1000000)⟩⟩, .regular ⟨.polynomial 27,[20],⟨areaIndex (0,1,4),false,(85613/125000)⟩⟩,
   .regular ⟨.polynomial 58,[1],⟨areaIndex (2,5,9),false,(656571/1000000)⟩⟩, .regular ⟨.polynomial 58,[19],⟨areaIndex (4,5,9),false,(17543/25000)⟩⟩,
   .support 59 ⟨areaIndex (0,5,9), areaIndex (2,5,9), areaIndex (0,2,5), (1023/1000)⟩ [26, 1] ⟨areaIndex (0,2,5),true,(22347/200000)⟩, .regular ⟨.polynomial 52,[18],⟨areaIndex (1,2,5),true,(5817/40000)⟩⟩,
   .regular ⟨.polynomial 29,[33],⟨areaIndex (3,4,5),false,(30407/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,2, true⟩,[5, 378, 390, 39, 403, 352],⟨areaIndex (0,2,8),false,(629539/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[6, 379, 391, 40, 22, 351],⟨areaIndex (0,8,9),false,(625727/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,1,2, true⟩,[7, 380, 392, 41, 356, 351],⟨areaIndex (1,2,8),false,(637659/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[8, 381, 393, 42, 401, 31],⟨areaIndex (2,4,8),true,(143127/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[9, 382, 394, 43, 40, 13],⟨areaIndex (4,8,9),true,(75199/500000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(75199/500000)⟩, ⟨areaIndex (2,4,8),true,(143127/1000000)⟩, ⟨areaIndex (1,2,8),false,(637659/1000000)⟩,
   ⟨areaIndex (0,8,9),false,(625727/1000000)⟩, ⟨areaIndex (0,2,8),false,(629539/1000000)⟩, ⟨areaIndex (3,4,5),false,(30407/100000)⟩,
   ⟨areaIndex (1,2,5),true,(5817/40000)⟩, ⟨areaIndex (0,2,5),true,(22347/200000)⟩, ⟨areaIndex (4,5,9),false,(17543/25000)⟩,
   ⟨areaIndex (2,5,9),false,(656571/1000000)⟩, ⟨areaIndex (0,1,4),false,(85613/125000)⟩, ⟨areaIndex (4,5,9),true,(343429/1000000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,8), 7,4,9, true⟩,[4, 371, 393, 56, 41, 85, 0],⟨areaIndex (4,7,9),true,(203149/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[56, 365, 394, 396, 36, 368, 43],⟨areaIndex (3,8,9),true,(13741/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,0,4, false⟩,[357, 1, 394, 398, 357],⟨areaIndex (0,4,7),false,(145997/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[6, 21, 395, 396, 411, 35, 391],⟨areaIndex (1,2,7),true,(125469/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,3,4, false⟩,[6, 375, 386, 0, 35, 384, 372],⟨areaIndex (3,4,7),true,(129099/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[358, 371, 27, 20, 11, 322],⟨areaIndex (2,5,8),false,(274881/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[54, 23, 388, 391, 411, 22, 29],⟨areaIndex (0,5,7),true,(125979/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[324, 373, 20, 27, 14, 23],⟨areaIndex (0,5,8),true,(20083/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[325, 374, 21, 28, 33, 361],⟨areaIndex (1,3,8),false,(566169/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[326, 375, 22, 29, 15, 49],⟨areaIndex (1,5,8),true,(2887/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[327, 376, 23, 30, 387, 379],⟨areaIndex (4,5,8),true,(100047/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[360, 23, 385, 54, 326, 16],⟨areaIndex (3,4,7),false,(27341/100000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(27341/100000)⟩, ⟨areaIndex (4,5,8),true,(100047/1000000)⟩, ⟨areaIndex (1,5,8),true,(2887/12500)⟩,
   ⟨areaIndex (1,3,8),false,(566169/1000000)⟩, ⟨areaIndex (0,5,8),true,(20083/200000)⟩, ⟨areaIndex (0,5,7),true,(125979/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(274881/500000)⟩, ⟨areaIndex (3,4,7),true,(129099/1000000)⟩, ⟨areaIndex (1,2,7),true,(125469/1000000)⟩,
   ⟨areaIndex (0,4,7),false,(145997/250000)⟩, ⟨areaIndex (3,8,9),true,(13741/100000)⟩, ⟨areaIndex (4,7,9),true,(203149/1000000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[361, 1, 25, 13, 420, 50, 417],⟨areaIndex (0,1,8),true,(90149/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[7, 32, 384, 387, 390, 14],⟨areaIndex (2,4,7),true,(141611/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[8, 33, 385, 388, 392, 41, 12],⟨areaIndex (3,7,9),true,(139481/1000000)⟩⟩, .regular ⟨.polynomial 53,[379, 33],⟨areaIndex (0,4,9),true,(21717/31250)⟩⟩,
   .regular ⟨.polynomial 54,[398, 35],⟨areaIndex (1,3,5),true,(695579/1000000)⟩⟩, .regular ⟨.polynomial 31,[388, 34],⟨areaIndex (2,3,5),true,(139187/200000)⟩⟩,
   .regular ⟨.polynomial 32,[5, 413, 401],⟨areaIndex (0,1,4),true,(183149/500000)⟩⟩, .regular ⟨.polynomial 60,[418, 11, 385],⟨areaIndex (0,3,5),true,(57283/200000)⟩⟩,
   .regular ⟨.polynomial 34,[420, 412, 5],⟨areaIndex (0,3,9),true,(325481/1000000)⟩⟩, .regular ⟨.polynomial 55,[14, 413, 382],⟨areaIndex (0,5,9),true,(311979/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[18, 406, 8],⟨areaIndex (1,2,4),true,(4501/12500)⟩⟩, .regular ⟨.polynomial 36,[19, 405, 394],⟨areaIndex (1,2,8),true,(311469/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(311469/1000000)⟩, ⟨areaIndex (1,2,4),true,(4501/12500)⟩, ⟨areaIndex (0,5,9),true,(311979/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(325481/1000000)⟩, ⟨areaIndex (0,3,5),true,(57283/200000)⟩, ⟨areaIndex (0,1,4),true,(183149/500000)⟩,
   ⟨areaIndex (2,3,5),true,(139187/200000)⟩, ⟨areaIndex (1,3,5),true,(695579/1000000)⟩, ⟨areaIndex (0,4,9),true,(21717/31250)⟩,
   ⟨areaIndex (3,7,9),true,(139481/1000000)⟩, ⟨areaIndex (2,4,7),true,(141611/1000000)⟩, ⟨areaIndex (0,1,8),true,(90149/500000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 37,[409, 408, 19],⟨areaIndex (1,3,4),true,(315099/1000000)⟩⟩, .regular ⟨.polynomial 38,[408, 15, 14],⟨areaIndex (1,4,5),true,(424007/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[392, 24, 386],⟨areaIndex (3,5,9),true,(32341/100000)⟩⟩, .regular ⟨.polynomial 63,[16, 27, 387],⟨areaIndex (4,5,9),true,(68689/200000)⟩⟩,
   .regular ⟨.polynomial 4,[436, 12, 9, 115, 385],⟨areaIndex (0,1,9),true,(56679/500000)⟩⟩, .regular ⟨.polynomial 43,[6, 407, 417, 409, 347],⟨areaIndex (1,2,3),true,(145427/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[37, 396, 10, 43, 347],⟨areaIndex (0,5,8),true,(50211/500000)⟩⟩, .regular ⟨.polynomial 11,[37, 397, 14, 44, 348],⟨areaIndex (1,5,8),true,(230969/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[417, 31, 416, 17, 20],⟨areaIndex (1,7,9),true,(23309/200000)⟩⟩, .regular ⟨.polynomial 62,[15, 416, 399, 10, 46, 8, 385],⟨areaIndex (2,3,8),true,(212099/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[408, 417, 405, 8, 47, 418, 388],⟨areaIndex (5,7,8),true,(95739/1000000)⟩⟩, .regular ⟨.polynomial 18,[415, 0, 404, 406, 17, 399, 384],⟨areaIndex (3,7,8),true,(96087/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(96087/1000000)⟩, ⟨areaIndex (5,7,8),true,(95739/1000000)⟩, ⟨areaIndex (2,3,8),true,(212099/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(23309/200000)⟩, ⟨areaIndex (1,5,8),true,(230969/1000000)⟩, ⟨areaIndex (0,5,8),true,(50211/500000)⟩,
   ⟨areaIndex (1,2,3),true,(145427/1000000)⟩, ⟨areaIndex (0,1,9),true,(56679/500000)⟩, ⟨areaIndex (4,5,9),true,(68689/200000)⟩,
   ⟨areaIndex (3,5,9),true,(32341/100000)⟩, ⟨areaIndex (1,4,5),true,(424007/1000000)⟩, ⟨areaIndex (1,3,4),true,(315099/1000000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 64,[393, 20, 354],⟨areaIndex (0,2,9),false,(492633/1000000)⟩⟩, .regular ⟨.polynomial 50,[436, 6, 403],⟨areaIndex (0,3,5),true,(143211/500000)⟩⟩,
   .regular ⟨.polynomial 22,[423, 420, 2],⟨areaIndex (1,3,8),true,(282087/1000000)⟩⟩, .regular ⟨.polynomial 23,[423, 6, 38],⟨areaIndex (1,4,9),true,(206347/500000)⟩⟩,
   .regular ⟨.polynomial 51,[414, 411, 5],⟨areaIndex (2,5,8),true,(281739/1000000)⟩⟩, .regular ⟨.polynomial 25,[30, 405, 6],⟨areaIndex (4,5,7),true,(144393/500000)⟩⟩,
   .regular ⟨.polynomial 27,[17],⟨areaIndex (0,1,4),false,(684901/1000000)⟩⟩, .regular ⟨.polynomial 58,[15],⟨areaIndex (2,5,9),false,(131311/200000)⟩⟩,
   .support 59 ⟨areaIndex (0,5,9), areaIndex (2,5,9), areaIndex (0,2,5), (1023/1000)⟩ [22, 0] ⟨areaIndex (0,2,5),true,(13969/125000)⟩, .regular ⟨.polynomial 52,[15],⟨areaIndex (1,2,5),true,(145427/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[28],⟨areaIndex (3,4,5),false,(60813/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,1, true⟩,[4, 430, 442, 34, 4],⟨areaIndex (0,1,8),false,(498901/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (0,1,8),false,(498901/1000000)⟩, ⟨areaIndex (3,4,5),false,(60813/200000)⟩, ⟨areaIndex (1,2,5),true,(145427/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(13969/125000)⟩, ⟨areaIndex (2,5,9),false,(131311/200000)⟩, ⟨areaIndex (0,1,4),false,(684901/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(144393/500000)⟩, ⟨areaIndex (2,5,8),true,(281739/1000000)⟩, ⟨areaIndex (1,4,9),true,(206347/500000)⟩,
   ⟨areaIndex (1,3,8),true,(282087/1000000)⟩, ⟨areaIndex (0,3,5),true,(143211/500000)⟩, ⟨areaIndex (0,2,9),false,(492633/1000000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 8,0,2, true⟩,[5, 431, 443, 35, 456, 405],⟨areaIndex (0,2,8),false,(314769/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[6, 432, 444, 36, 20, 404],⟨areaIndex (0,8,9),false,(156431/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[7, 433, 445, 37, 453, 27],⟨areaIndex (2,4,8),true,(143129/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[8, 434, 446, 38, 35, 11],⟨areaIndex (4,8,9),true,(150401/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,4,9, true⟩,[3, 423, 445, 108, 36, 137, 0],⟨areaIndex (4,7,9),true,(4063/20000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[50, 417, 446, 448, 32, 420, 38],⟨areaIndex (3,8,9),true,(8589/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,0,4, false⟩,[409, 1, 446, 450, 409],⟨areaIndex (0,4,7),false,(583987/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[5, 73, 447, 448, 463, 31, 443],⟨areaIndex (1,2,7),true,(12547/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,0,1, true⟩,[58, 427, 438, 0, 415, 8],⟨areaIndex (0,1,7),false,(7017/15625)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,4, false⟩,[59, 428, 439, 1, 32, 437, 425],⟨areaIndex (3,4,7),true,(1291/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[411, 424, 26, 19, 12, 375],⟨areaIndex (2,5,8),false,(1718/3125)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[50, 23, 441, 444, 464, 21, 28],⟨areaIndex (0,5,7),true,(125991/1000000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(125991/1000000)⟩, ⟨areaIndex (2,5,8),false,(1718/3125)⟩, ⟨areaIndex (3,4,7),true,(1291/10000)⟩,
   ⟨areaIndex (0,1,7),false,(7017/15625)⟩, ⟨areaIndex (1,2,7),true,(12547/100000)⟩, ⟨areaIndex (0,4,7),false,(583987/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(8589/62500)⟩, ⟨areaIndex (4,7,9),true,(4063/20000)⟩, ⟨areaIndex (4,8,9),true,(150401/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(143129/1000000)⟩, ⟨areaIndex (0,8,9),false,(156431/250000)⟩, ⟨areaIndex (0,2,8),false,(314769/500000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[377, 426, 19, 26, 15, 22],⟨areaIndex (0,5,8),true,(100429/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[378, 427, 20, 27, 15, 44],⟨areaIndex (1,5,8),true,(230977/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[379, 428, 21, 28, 439, 431],⟨areaIndex (4,5,8),true,(6253/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[412, 21, 437, 49, 378, 16],⟨areaIndex (3,4,7),false,(273409/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[413, 1, 23, 13, 472, 45, 469],⟨areaIndex (0,1,8),true,(90171/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[6, 30, 436, 439, 442, 14],⟨areaIndex (2,4,7),true,(35403/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[7, 31, 437, 440, 444, 39, 12],⟨areaIndex (3,7,9),true,(34873/250000)⟩⟩, .regular ⟨.polynomial 54,[449, 32],⟨areaIndex (1,3,5),true,(695589/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[439, 32],⟨areaIndex (2,3,5),true,(695937/1000000)⟩⟩, .regular ⟨.polynomial 32,[4, 464, 452],⟨areaIndex (0,1,4),true,(183171/500000)⟩⟩,
   .regular ⟨.polynomial 60,[469, 9, 436],⟨areaIndex (0,3,5),true,(286429/1000000)⟩⟩, .regular ⟨.polynomial 34,[471, 463, 4],⟨areaIndex (0,3,9),true,(81373/250000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(81373/250000)⟩, ⟨areaIndex (0,3,5),true,(286429/1000000)⟩, ⟨areaIndex (0,1,4),true,(183171/500000)⟩,
   ⟨areaIndex (2,3,5),true,(695937/1000000)⟩, ⟨areaIndex (1,3,5),true,(695589/1000000)⟩, ⟨areaIndex (3,7,9),true,(34873/250000)⟩,
   ⟨areaIndex (2,4,7),true,(35403/250000)⟩, ⟨areaIndex (0,1,8),true,(90171/500000)⟩, ⟨areaIndex (3,4,7),false,(273409/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(6253/62500)⟩, ⟨areaIndex (1,5,8),true,(230977/1000000)⟩, ⟨areaIndex (0,5,8),true,(100429/1000000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 65,[17, 467, 436],⟨areaIndex (0,7,8),false,(397987/1000000)⟩⟩, .regular ⟨.polynomial 55,[13, 465, 434],⟨areaIndex (0,5,9),true,(311991/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[18, 458, 8],⟨areaIndex (1,2,4),true,(180041/500000)⟩⟩, .regular ⟨.polynomial 37,[460, 459, 17],⟨areaIndex (1,3,4),true,(3151/10000)⟩⟩,
   .regular ⟨.polynomial 38,[459, 14, 13],⟨areaIndex (1,4,5),true,(16961/40000)⟩⟩, .regular ⟨.polynomial 41,[443, 23, 437],⟨areaIndex (3,5,9),true,(10107/31250)⟩⟩,
   .regular ⟨.polynomial 63,[15, 26, 438],⟨areaIndex (4,5,9),true,(343449/1000000)⟩⟩, .regular ⟨.polynomial 61,[34, 445, 8, 38, 396],⟨areaIndex (0,5,8),true,(100431/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[34, 446, 12, 39, 397],⟨areaIndex (1,5,8),true,(11549/50000)⟩⟩, .regular ⟨.polynomial 45,[466, 28, 465, 14, 17],⟨areaIndex (1,7,9),true,(116549/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[13, 465, 448, 7, 41, 6, 434],⟨areaIndex (2,3,8),true,(212103/1000000)⟩⟩, .regular ⟨.polynomial 49,[457, 466, 454, 6, 42, 467, 437],⟨areaIndex (5,7,8),true,(47871/500000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(47871/500000)⟩, ⟨areaIndex (2,3,8),true,(212103/1000000)⟩, ⟨areaIndex (1,7,9),true,(116549/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(11549/50000)⟩, ⟨areaIndex (0,5,8),true,(100431/1000000)⟩, ⟨areaIndex (4,5,9),true,(343449/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(10107/31250)⟩, ⟨areaIndex (1,4,5),true,(16961/40000)⟩, ⟨areaIndex (1,3,4),true,(3151/10000)⟩,
   ⟨areaIndex (1,2,4),true,(180041/500000)⟩, ⟨areaIndex (0,5,9),true,(311991/1000000)⟩, ⟨areaIndex (0,7,8),false,(397987/1000000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 18,[464, 0, 453, 455, 15, 448, 433],⟨areaIndex (3,7,8),true,(12011/125000)⟩⟩, .regular ⟨.polynomial 50,[484, 5, 451],⟨areaIndex (0,3,5),true,(286431/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[471, 468, 1],⟨areaIndex (1,3,8),true,(35261/125000)⟩⟩, .regular ⟨.polynomial 23,[471, 5, 34],⟨areaIndex (1,4,9),true,(412699/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[462, 459, 4],⟨areaIndex (2,5,8),true,(140871/500000)⟩⟩, .regular ⟨.polynomial 27,[13],⟨areaIndex (0,1,4),false,(6849/10000)⟩⟩,
   .regular ⟨.polynomial 58,[11],⟨areaIndex (2,5,9),false,(656551/1000000)⟩⟩, .support 59 ⟨areaIndex (0,5,9), areaIndex (2,5,9), areaIndex (0,2,5), (1023/1000)⟩ [17, 0] ⟨areaIndex (0,2,5),true,(55879/500000)⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[2, 475, 487, 27, 76, 4],⟨areaIndex (4,8,9),true,(75201/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[38, 457, 486, 488, 21, 460, 26],⟨areaIndex (3,8,9),true,(34357/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,1,5, false⟩,[447, 460, 13, 7, 447],⟨areaIndex (1,5,8),false,(615083/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[448, 461, 14, 8, 49, 412],⟨areaIndex (2,5,8),false,(549759/1000000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(549759/1000000)⟩, ⟨areaIndex (1,5,8),false,(615083/1000000)⟩, ⟨areaIndex (3,8,9),true,(34357/250000)⟩,
   ⟨areaIndex (4,8,9),true,(75201/500000)⟩, ⟨areaIndex (0,2,5),true,(55879/500000)⟩, ⟨areaIndex (2,5,9),false,(656551/1000000)⟩,
   ⟨areaIndex (0,1,4),false,(6849/10000)⟩, ⟨areaIndex (2,5,8),true,(140871/500000)⟩, ⟨areaIndex (1,4,9),true,(412699/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(35261/125000)⟩, ⟨areaIndex (0,3,5),true,(286431/1000000)⟩, ⟨areaIndex (3,7,8),true,(12011/125000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[413, 462, 7, 13, 4, 10],⟨areaIndex (0,5,8),true,(100433/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[414, 463, 8, 14, 67, 450],⟨areaIndex (1,3,8),false,(283077/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[415, 464, 9, 15, 52, 30],⟨areaIndex (1,5,8),true,(115491/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[448, 36, 10, 48, 507, 29, 504],⟨areaIndex (0,1,8),true,(45089/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[4, 16, 471, 474, 478, 22, 6],⟨areaIndex (3,7,9),true,(27899/200000)⟩⟩, .regular ⟨.polynomial 54,[483, 17],⟨areaIndex (1,3,5),true,(86949/125000)⟩⟩,
   .regular ⟨.polynomial 31,[473, 17],⟨areaIndex (2,3,5),true,(347969/500000)⟩⟩, .regular ⟨.polynomial 32,[3, 498, 486],⟨areaIndex (0,1,4),true,(91589/250000)⟩⟩,
   .regular ⟨.polynomial 60,[503, 7, 470],⟨areaIndex (0,3,5),true,(286433/1000000)⟩⟩, .regular ⟨.polynomial 34,[505, 497, 4],⟨areaIndex (0,3,9),true,(65099/200000)⟩⟩,
   .regular ⟨.polynomial 38,[489, 7, 43],⟨areaIndex (1,4,5),true,(42403/100000)⟩⟩, .regular ⟨.polynomial 63,[44, 14, 467],⟨areaIndex (4,5,9),true,(6869/20000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(6869/20000)⟩, ⟨areaIndex (1,4,5),true,(42403/100000)⟩, ⟨areaIndex (0,3,9),true,(65099/200000)⟩,
   ⟨areaIndex (0,3,5),true,(286433/1000000)⟩, ⟨areaIndex (0,1,4),true,(91589/250000)⟩, ⟨areaIndex (2,3,5),true,(347969/500000)⟩,
   ⟨areaIndex (1,3,5),true,(86949/125000)⟩, ⟨areaIndex (3,7,9),true,(27899/200000)⟩, ⟨areaIndex (0,1,8),true,(45089/250000)⟩,
   ⟨areaIndex (1,5,8),true,(115491/500000)⟩, ⟨areaIndex (1,3,8),false,(283077/500000)⟩, ⟨areaIndex (0,5,8),true,(100433/1000000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 61,[16, 474, 3, 19, 425],⟨areaIndex (0,5,8),true,(50217/500000)⟩⟩, .regular ⟨.polynomial 62,[6, 492, 475, 34, 20, 33, 461],⟨areaIndex (2,3,8),true,(26513/125000)⟩⟩,
   .regular ⟨.polynomial 49,[484, 493, 481, 3, 21, 494, 464],⟨areaIndex (5,7,8),true,(95743/1000000)⟩⟩, .regular ⟨.polynomial 66,[9, 482, 477, 55, 24, 485, 16],⟨areaIndex (2,3,7),true,(33359/200000)⟩⟩,
   .regular ⟨.polynomial 67,[168, 512, 0],⟨areaIndex (0,2,3),true,(363679/1000000)⟩⟩, .regular ⟨.polynomial 50,[512, 4, 479],⟨areaIndex (0,3,5),true,(143217/500000)⟩⟩,
   .regular ⟨.polynomial 51,[488, 485, 3],⟨areaIndex (2,5,8),true,(281743/1000000)⟩⟩, .regular ⟨.polynomial 58,[7],⟨areaIndex (2,5,9),false,(13131/20000)⟩⟩,
   .regular ⟨.polynomial 29,[13],⟨areaIndex (3,4,5),false,(152031/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[62, 481, 510, 512, 11, 484, 16],⟨areaIndex (3,8,9),true,(137429/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[20, 33, 500, 503, 523, 4, 9],⟨areaIndex (0,5,7),true,(25199/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[436, 485, 4, 9, 73, 17],⟨areaIndex (1,5,8),true,(28873/125000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(28873/125000)⟩, ⟨areaIndex (0,5,7),true,(25199/200000)⟩, ⟨areaIndex (3,8,9),true,(137429/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(152031/500000)⟩, ⟨areaIndex (2,5,9),false,(13131/20000)⟩, ⟨areaIndex (2,5,8),true,(281743/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(143217/500000)⟩, ⟨areaIndex (0,2,3),true,(363679/1000000)⟩, ⟨areaIndex (2,3,7),true,(33359/200000)⟩,
   ⟨areaIndex (5,7,8),true,(95743/1000000)⟩, ⟨areaIndex (2,3,8),true,(26513/125000)⟩, ⟨areaIndex (0,5,8),true,(50217/500000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[469, 57, 5, 69, 528, 16, 525],⟨areaIndex (0,1,8),true,(180361/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[470, 58, 6, 70, 436, 4],⟨areaIndex (3,4,8),false,(207891/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[504, 11],⟨areaIndex (1,3,5),true,(695593/1000000)⟩⟩, .regular ⟨.polynomial 32,[2, 518, 506],⟨areaIndex (0,1,4),true,(366361/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[5, 516, 485],⟨areaIndex (0,5,9),true,(62399/200000)⟩⟩, .regular ⟨.polynomial 38,[508, 5, 62],⟨areaIndex (1,4,5),true,(13251/31250)⟩⟩,
   .regular ⟨.polynomial 41,[492, 8, 486],⟨areaIndex (3,5,9),true,(323429/1000000)⟩⟩, .regular ⟨.polynomial 62,[24, 510, 493, 52, 12, 51, 479],⟨areaIndex (2,3,8),true,(42421/200000)⟩⟩,
   .regular ⟨.polynomial 49,[502, 511, 499, 2, 13, 512, 482],⟨areaIndex (5,7,8),true,(1496/15625)⟩⟩, .regular ⟨.polynomial 51,[33, 500, 0],⟨areaIndex (2,5,7),false,(72203/200000)⟩⟩,
   .regular ⟨.polynomial 51,[504, 501, 1],⟨areaIndex (2,5,8),true,(17609/62500)⟩⟩, .regular ⟨.polynomial 27,[7],⟨areaIndex (1,3,4),false,(633639/1000000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (1,3,4),false,(633639/1000000)⟩, ⟨areaIndex (2,5,8),true,(17609/62500)⟩, ⟨areaIndex (2,5,7),false,(72203/200000)⟩,
   ⟨areaIndex (5,7,8),true,(1496/15625)⟩, ⟨areaIndex (2,3,8),true,(42421/200000)⟩, ⟨areaIndex (3,5,9),true,(323429/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(13251/31250)⟩, ⟨areaIndex (0,5,9),true,(62399/200000)⟩, ⟨areaIndex (0,1,4),true,(366361/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(695593/1000000)⟩, ⟨areaIndex (3,4,8),false,(207891/1000000)⟩, ⟨areaIndex (0,1,8),true,(180361/1000000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.support 59 ⟨areaIndex (0,5,9), areaIndex (2,5,9), areaIndex (0,2,5), (1023/1000)⟩ [7, 16] ⟨areaIndex (0,2,5),true,(1397/12500)⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(1397/12500)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,3),false,(721/1000)⟩, ⟨areaIndex (0,1,4),true,(366361/1000000)⟩,
   ⟨areaIndex (0,1,4),false,(6849/10000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,7),false,(7017/15625)⟩,
   ⟨areaIndex (0,2,3),true,(363679/1000000)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (0,2,5),true,(1397/12500)⟩,
   ⟨areaIndex (0,2,7),true,(25971/250000)⟩, ⟨areaIndex (0,2,8),true,(72471/250000)⟩, ⟨areaIndex (0,2,9),false,(492633/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(279/1000)⟩, ⟨areaIndex (0,3,5),true,(143217/500000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(279/1000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,5,9),true,(62399/200000)⟩,
   ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,7,8),false,(397987/1000000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),true,(180041/500000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,2,5),true,(145427/1000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,3,4),true,(3151/10000)⟩, ⟨areaIndex (1,3,4),false,(633639/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(695593/1000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,8),true,(35261/125000)⟩, ⟨areaIndex (1,4,5),true,(13251/31250)⟩, ⟨areaIndex (1,4,5),false,(881577/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,5,9),false,(189578705529/200000000000)⟩,
   ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (2,3,4),false,(153/500)⟩, ⟨areaIndex (2,3,5),true,(347969/500000)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (2,3,8),true,(42421/200000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
   ⟨areaIndex (2,5,7),false,(72203/200000)⟩, ⟨areaIndex (2,5,8),true,(17609/62500)⟩, ⟨areaIndex (2,5,9),true,(7457/25000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(2807/25000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),false,(152031/500000)⟩, ⟨areaIndex (3,4,7),true,(1291/10000)⟩, ⟨areaIndex (3,4,8),false,(207891/1000000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(323429/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(12011/125000)⟩, ⟨areaIndex (4,5,8),true,(6253/62500)⟩, ⟨areaIndex (4,5,9),true,(6869/20000)⟩,
   ⟨areaIndex (4,5,9),false,(17543/25000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(1496/15625)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩]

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


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmpmppmmppmStage1
