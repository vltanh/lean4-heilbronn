module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage BC_EF/rmpppmpmpp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpppmpmppStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(285409/500000)), ((21139/200000),(525817/1000000)), ((92291/200000),(881577/1000000)), ((83193/200000),(907/1000)), ((21139/200000),(293619/500000)), ((18313/40000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((3853/15625),(181481/250000)), ((212863/1000000),(321847/500000)), ((253543/1000000),(907/1000)), ((45259/100000),(883421/1000000)), ((159939/200000),(1)), ((119863/1000000),(599847/1000000))]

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
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (1,3,7) true,
   Bracket.fact (2,4,7) true, Bracket.fact (2,4,8) false, Bracket.fact (3,5,8) true,
   Bracket.fact (0,7,9) false, Bracket.fact (4,8,9) true, Bracket.fact (5,7,9) true,
   Bracket.fact (1,7,9) false, Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true,
   Bracket.fact (0,2,8) true, Bracket.fact (0,2,7) true, Bracket.fact (3,5,7) true,
   Bracket.fact (4,7,9) true, Bracket.fact (0,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,4,9),false,(9399332109/12500000000)⟩, ⟨areaIndex (2,3,5),false,(191416937/200000000)⟩, ⟨areaIndex (1,4,9),false,(178861/200000)⟩,
   ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,3,4),false,(178861/200000)⟩, ⟨areaIndex (1,2,9),false,(232705245027/500000000000)⟩,
   ⟨areaIndex (1,2,8),false,(342715226161/500000000000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩,
   ⟨areaIndex (0,2,9),false,(596409298733/1000000000000)⟩, ⟨areaIndex (0,2,8),false,(793315540931/1000000000000)⟩, ⟨areaIndex (0,2,4),false,(846296644443/1000000000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(279/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(279/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(279/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(279/1000)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(279/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,4,9),true,(347/500)⟩,
   ⟨areaIndex (1,4,5),true,(21139/200000)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩, ⟨areaIndex (1,3,8),true,(279/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,3,4),true,(347/500)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(279/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(347/500)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(279/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(21139/200000)⟩, ⟨areaIndex (0,1,3),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (9399332109/12500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (191416937/200000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,2,9) true false
      [((1),[2, 13]), ((-1),[1, 13])] (232705245027/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,8) true false
      [((1),[2, 11]), ((-1),[1, 11])] (342715226161/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (596409298733/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,8) true false
      [((1),[2, 11]), ((-1),[0, 2]), ((1),[0, 10])] (793315540931/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (846296644443/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (21139/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (21139/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,4,9) 7

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .fan (0,4,9) 8

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .fan (1,3,5) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨1,0,2,4,9⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨1,2,3,4,9⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨3,1,2,5,8⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨4,0,2,8,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨4,1,2,8,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨7,0,3,4,9⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨9,0,1,2,4⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨9,0,1,4,7⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨9,1,2,3,4⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 0 9 1 4 7 8

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 2 7 1 3 5 8

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 2 9 1 3 4 8

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 3 5 1 2 4 8

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 7 8 0 1 4 9

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (0,3,7,9)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (0,4,8,9)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (1,4,8,9)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (2,3,4,8)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (2,4,8,9)

def clause21 : Clause := [(relation21.index facts true).getD []]

def terms22 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms23 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms24 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation25 : Relation := .fan (0,1,3) 7

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .fan (0,2,4) 7

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .fan (0,3,9) 7

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .fan (1,2,4) 7

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .fan (1,2,8) 7

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .fan (2,4,5) 7

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .fan (2,4,9) 8

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .plucker ⟨1,3,4,7,8⟩

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .plucker ⟨4,1,3,7,8⟩

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .six 0 7 1 2 4 9

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .six 2 4 1 3 5 8

def clause35 : Clause := [(relation35.index facts true).getD []]

def terms36 : SignedPoly := [((1),[]), ((-1),[(0,1,3)]), ((-1),[(0,3,4)])]

def clause36 : Clause := [(terms36.index facts).getD []]

theorem clause36_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause36).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms36 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms36,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms37 : SignedPoly := [((1),[(1,2,8),(1,3,8)]), ((-1023/1000),[(1,2,8)]), ((1023/1000),[(1,2,3)])]

def clause37 : Clause := [(terms37.index facts).getD []]

theorem clause37_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause37).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms37 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 2) (c := 9) (d := 3) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms37,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation38 : Relation := .fan (2,3,4) 8

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .plucker ⟨4,0,1,3,5⟩

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .six 1 7 2 3 5 8

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .six 2 4 1 5 7 8

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .affine (2,5,7,8)

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .affine (3,5,7,8)

def clause44 : Clause := [(relation44.index facts true).getD []]

def terms45 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((-1),[(1,7,8)]), ((-1),[(5,7,8)])]

def clause45 : Clause := [(terms45.index facts).getD []]

theorem clause45_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause45).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms45 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms45,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   clause22_holds S hbox hs,
   clause23_holds S hs,
   clause24_holds S hs,
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   clause36_holds S hbox hs,
   clause37_holds S hs,
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   clause45_holds S hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[8, 46, 14],⟨areaIndex (0,4,7),false,(508137/1000000)⟩⟩, .regular ⟨.polynomial 1,[9, 49, 14],⟨areaIndex (0,8,9),false,(694137/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[5, 40, 21],⟨areaIndex (1,5,8),false,(618171/1000000)⟩⟩, .regular ⟨.polynomial 3,[59, 38, 57, 45, 10],⟨areaIndex (0,1,9),true,(47927/500000)⟩⟩,
   .regular ⟨.polynomial 4,[49, 41, 46, 45, 6],⟨areaIndex (1,2,3),true,(101183/1000000)⟩⟩, .regular ⟨.polynomial 5,[0, 24, 43, 38, 8],⟨areaIndex (2,3,8),true,(205051/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[58, 19, 53, 35, 6],⟨areaIndex (0,4,8),true,(120339/1000000)⟩⟩, .regular ⟨.polynomial 7,[52, 20, 42, 36, 7],⟨areaIndex (1,4,8),true,(120339/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[58, 22, 54, 31, 7],⟨areaIndex (3,7,9),true,(51063/500000)⟩⟩, .regular ⟨.polynomial 9,[5, 37, 56, 51, 11],⟨areaIndex (0,2,9),true,(102073/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[6, 24, 56, 45, 18],⟨areaIndex (1,7,9),true,(103717/1000000)⟩⟩, .regular ⟨.polynomial 11,[53, 32, 46, 43, 11],⟨areaIndex (1,3,9),true,(19467/200000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(19467/200000)⟩, ⟨areaIndex (1,7,9),true,(103717/1000000)⟩, ⟨areaIndex (0,2,9),true,(102073/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(51063/500000)⟩, ⟨areaIndex (1,4,8),true,(120339/1000000)⟩, ⟨areaIndex (0,4,8),true,(120339/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(205051/1000000)⟩, ⟨areaIndex (1,2,3),true,(101183/1000000)⟩, ⟨areaIndex (0,1,9),true,(47927/500000)⟩,
   ⟨areaIndex (1,5,8),false,(618171/1000000)⟩, ⟨areaIndex (0,8,9),false,(694137/1000000)⟩, ⟨areaIndex (0,4,7),false,(508137/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[27, 8, 46, 59, 4, 58, 10],⟨areaIndex (1,4,7),true,(121947/1000000)⟩⟩, .regular ⟨.polynomial 13,[53, 38, 32, 57, 51, 40, 10],⟨areaIndex (2,3,7),true,(160373/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[36, 56, 6, 46, 52, 42, 18],⟨areaIndex (2,8,9),true,(54613/500000)⟩⟩, .regular ⟨.polynomial 15,[60, 34, 44, 55, 58, 39, 16],⟨areaIndex (1,4,8),true,(15207/125000)⟩⟩,
   .regular ⟨.polynomial 16,[70, 28, 63, 50, 12, 31, 18],⟨areaIndex (0,7,8),true,(93129/1000000)⟩⟩, .regular ⟨.polynomial 17,[67, 63, 8],⟨areaIndex (0,3,9),true,(144063/500000)⟩⟩,
   .regular ⟨.polynomial 18,[11, 26, 31],⟨areaIndex (0,8,9),false,(333399/500000)⟩⟩, .regular ⟨.polynomial 19,[3, 21, 32],⟨areaIndex (1,8,9),false,(679649/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[14, 49, 42],⟨areaIndex (2,3,4),true,(391051/1000000)⟩⟩, .regular ⟨.polynomial 21,[50, 6, 34],⟨areaIndex (2,4,9),true,(147613/500000)⟩⟩,
   .regular ⟨.polynomial 22,[53],⟨areaIndex (2,4,9),false,(721/1000)⟩⟩, .regular ⟨.polynomial 23,[47],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (2,4,9),false,(721/1000)⟩, ⟨areaIndex (2,4,9),true,(147613/500000)⟩,
   ⟨areaIndex (2,3,4),true,(391051/1000000)⟩, ⟨areaIndex (1,8,9),false,(679649/1000000)⟩, ⟨areaIndex (0,8,9),false,(333399/500000)⟩,
   ⟨areaIndex (0,3,9),true,(144063/500000)⟩, ⟨areaIndex (0,7,8),true,(93129/1000000)⟩, ⟨areaIndex (1,4,8),true,(15207/125000)⟩,
   ⟨areaIndex (2,8,9),true,(54613/500000)⟩, ⟨areaIndex (2,3,7),true,(160373/1000000)⟩, ⟨areaIndex (1,4,7),true,(121947/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[57],⟨areaIndex (3,4,5),false,(153/500)⟩⟩, .regular ⟨.polynomial 24,[4],⟨areaIndex (2,4,5),false,(608949/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[57],⟨areaIndex (2,3,4),false,(721/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[37, 52, 10, 78, 9, 59, 44],⟨areaIndex (3,7,9),true,(57937/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[9, 40, 74, 11, 84, 71, 70],⟨areaIndex (1,2,7),true,(118941/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[35, 54, 63, 0, 65, 60, 45],⟨areaIndex (4,5,7),true,(119959/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[34, 52, 14, 68, 72, 62, 8],⟨areaIndex (2,8,9),true,(156089/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,0,4, true⟩,[11, 43, 20, 65, 85, 24, 78],⟨areaIndex (0,4,7),true,(18843/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[8, 52, 59, 18, 88, 87, 85],⟨areaIndex (0,1,7),true,(112071/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[9, 52, 59, 27, 28, 36],⟨areaIndex (1,3,8),false,(143421/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[8, 4, 61, 64, 13, 67],⟨areaIndex (2,3,7),true,(165711/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[9, 5, 62, 65, 8, 10],⟨areaIndex (3,4,7),false,(136877/250000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(136877/250000)⟩, ⟨areaIndex (2,3,7),true,(165711/1000000)⟩, ⟨areaIndex (1,3,8),false,(143421/250000)⟩,
   ⟨areaIndex (0,1,7),true,(112071/1000000)⟩, ⟨areaIndex (0,4,7),true,(18843/100000)⟩, ⟨areaIndex (2,8,9),true,(156089/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(119959/1000000)⟩, ⟨areaIndex (1,2,7),true,(118941/1000000)⟩, ⟨areaIndex (3,7,9),true,(57937/500000)⟩,
   ⟨areaIndex (2,3,4),false,(721/1000)⟩, ⟨areaIndex (2,4,5),false,(608949/1000000)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,4), 8,0,2, true⟩,[13, 49, 5, 65, 47, 45],⟨areaIndex (0,2,8),false,(704903/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,0,9, true⟩,[14, 50, 6, 66, 27, 45],⟨areaIndex (0,8,9),false,(319959/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,1,2, true⟩,[15, 51, 7, 67, 45, 43],⟨areaIndex (1,2,8),false,(158939/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,1,9, true⟩,[16, 52, 8, 68, 81, 41],⟨areaIndex (1,8,9),false,(651601/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,4, true⟩,[4, 55, 58, 62, 81, 27],⟨areaIndex (1,4,8),true,(138597/1000000)⟩⟩, .regular ⟨.polynomial 25,[8, 91, 80],⟨areaIndex (0,1,3),true,(298071/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[93, 10, 72],⟨areaIndex (0,2,4),true,(37443/100000)⟩⟩, .regular ⟨.polynomial 27,[93, 89, 15],⟨areaIndex (0,3,9),true,(150937/500000)⟩⟩,
   .regular ⟨.polynomial 28,[15, 31, 74],⟨areaIndex (1,2,4),true,(5217/15625)⟩⟩, .regular ⟨.polynomial 29,[16, 79, 70],⟨areaIndex (1,2,8),true,(304941/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[76, 73, 16],⟨areaIndex (2,4,5),true,(305959/1000000)⟩⟩, .regular ⟨.polynomial 31,[76, 16, 60],⟨areaIndex (2,4,9),true,(342089/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(342089/1000000)⟩, ⟨areaIndex (2,4,5),true,(305959/1000000)⟩, ⟨areaIndex (1,2,8),true,(304941/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(5217/15625)⟩, ⟨areaIndex (0,3,9),true,(150937/500000)⟩, ⟨areaIndex (0,2,4),true,(37443/100000)⟩,
   ⟨areaIndex (0,1,3),true,(298071/1000000)⟩, ⟨areaIndex (1,4,8),true,(138597/1000000)⟩, ⟨areaIndex (1,8,9),false,(651601/1000000)⟩,
   ⟨areaIndex (1,2,8),false,(158939/250000)⟩, ⟨areaIndex (0,8,9),false,(319959/500000)⟩, ⟨areaIndex (0,2,8),false,(704903/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 4,[3, 36, 90, 89, 50],⟨areaIndex (1,2,3),true,(108509/1000000)⟩⟩, .regular ⟨.polynomial 32,[90, 83, 88, 8, 15],⟨areaIndex (1,4,7),true,(33743/250000)⟩⟩,
   .regular ⟨.polynomial 5,[1, 69, 88, 83, 53],⟨areaIndex (2,3,8),true,(205739/1000000)⟩⟩, .regular ⟨.polynomial 6,[8, 64, 98, 80, 28],⟨areaIndex (0,4,8),true,(68907/500000)⟩⟩,
   .regular ⟨.polynomial 33,[93, 67, 2, 74, 16],⟨areaIndex (1,4,8),true,(140809/1000000)⟩⟩, .regular ⟨.polynomial 9,[49, 5, 100, 95, 55],⟨areaIndex (0,2,9),true,(27209/250000)⟩⟩,
   .regular ⟨.polynomial 34,[9, 100, 6, 21, 96, 22, 56],⟨areaIndex (0,2,7),true,(19437/200000)⟩⟩, .regular ⟨.polynomial 35,[95, 84, 74, 10, 93, 8, 28],⟨areaIndex (1,5,8),true,(250979/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[5, 85, 78],⟨areaIndex (2,3,4),true,(391739/1000000)⟩⟩, .regular ⟨.polynomial 36,[15],⟨areaIndex (0,3,4),false,(701929/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[11],⟨areaIndex (2,4,9),false,(694041/1000000)⟩⟩, .support 37 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [13, 25] ⟨areaIndex (1,2,3),true,(66967/500000)⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(66967/500000)⟩, ⟨areaIndex (2,4,9),false,(694041/1000000)⟩, ⟨areaIndex (0,3,4),false,(701929/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(391739/1000000)⟩, ⟨areaIndex (1,5,8),true,(250979/1000000)⟩, ⟨areaIndex (0,2,7),true,(19437/200000)⟩,
   ⟨areaIndex (0,2,9),true,(27209/250000)⟩, ⟨areaIndex (1,4,8),true,(140809/1000000)⟩, ⟨areaIndex (0,4,8),true,(68907/500000)⟩,
   ⟨areaIndex (2,3,8),true,(205739/1000000)⟩, ⟨areaIndex (1,4,7),true,(33743/250000)⟩, ⟨areaIndex (1,2,3),true,(108509/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 24,[3],⟨areaIndex (2,4,5),false,(608261/1000000)⟩⟩, .regular ⟨.polynomial 24,[14],⟨areaIndex (2,3,4),false,(694041/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[25, 87, 45, 7, 18, 94, 79],⟨areaIndex (3,7,9),true,(120557/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[25, 75, 109, 46, 119, 17, 105],⟨areaIndex (1,2,7),true,(123801/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[25, 89, 98, 0, 100, 17, 80],⟨areaIndex (4,5,7),true,(126009/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[69, 87, 12, 103, 107, 97, 17],⟨areaIndex (2,8,9),true,(170709/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[69, 85, 10, 104, 6, 99],⟨areaIndex (2,3,8),true,(208127/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,1,4, true⟩,[33, 85, 101, 106, 108, 14],⟨areaIndex (1,4,7),true,(135331/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,0,4, true⟩,[28, 80, 57, 102, 122, 16, 115],⟨areaIndex (0,4,7),true,(194773/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[45, 89, 96, 34, 125, 27, 122],⟨areaIndex (0,1,7),true,(114027/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[46, 89, 96, 3, 10, 73],⟨areaIndex (1,3,8),false,(285163/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[10, 6, 98, 101, 9, 46],⟨areaIndex (3,4,7),false,(528597/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(528597/1000000)⟩, ⟨areaIndex (1,3,8),false,(285163/500000)⟩, ⟨areaIndex (0,1,7),true,(114027/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(194773/1000000)⟩, ⟨areaIndex (1,4,7),true,(135331/1000000)⟩, ⟨areaIndex (2,3,8),true,(208127/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(170709/1000000)⟩, ⟨areaIndex (4,5,7),true,(126009/1000000)⟩, ⟨areaIndex (1,2,7),true,(123801/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(120557/1000000)⟩, ⟨areaIndex (2,3,4),false,(694041/1000000)⟩, ⟨areaIndex (2,4,5),false,(608261/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,4), 8,0,2, true⟩,[13, 85, 6, 101, 83, 81],⟨areaIndex (0,2,8),false,(699411/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,0,9, true⟩,[14, 86, 7, 102, 19, 81],⟨areaIndex (0,8,9),false,(629681/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,1,2, true⟩,[15, 87, 8, 103, 81, 79],⟨areaIndex (1,2,8),false,(630313/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,1,9, true⟩,[16, 88, 9, 104, 117, 77],⟨areaIndex (1,8,9),false,(321087/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,2,3, true⟩,[17, 89, 10, 105, 14, 108],⟨areaIndex (2,3,8),false,(24779/50000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,4, true⟩,[5, 92, 95, 99, 118, 9],⟨areaIndex (1,4,8),true,(14591/100000)⟩⟩,
   .regular ⟨.polynomial 25,[8, 128, 117],⟨areaIndex (0,1,3),true,(300027/1000000)⟩⟩, .regular ⟨.polynomial 26,[24, 10, 109],⟨areaIndex (0,2,4),true,(192479/500000)⟩⟩,
   .regular ⟨.polynomial 27,[130, 126, 17],⟨areaIndex (0,3,9),true,(306557/1000000)⟩⟩, .regular ⟨.polynomial 28,[17, 13, 111],⟨areaIndex (1,2,4),true,(88033/250000)⟩⟩,
   .regular ⟨.polynomial 29,[18, 116, 107],⟨areaIndex (1,2,8),true,(309801/1000000)⟩⟩, .regular ⟨.polynomial 38,[16, 112, 105],⟨areaIndex (2,3,4),true,(394127/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(394127/1000000)⟩, ⟨areaIndex (1,2,8),true,(309801/1000000)⟩, ⟨areaIndex (1,2,4),true,(88033/250000)⟩,
   ⟨areaIndex (0,3,9),true,(306557/1000000)⟩, ⟨areaIndex (0,2,4),true,(192479/500000)⟩, ⟨areaIndex (0,1,3),true,(300027/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(14591/100000)⟩, ⟨areaIndex (2,3,8),false,(24779/50000)⟩, ⟨areaIndex (1,8,9),false,(321087/500000)⟩,
   ⟨areaIndex (1,2,8),false,(630313/1000000)⟩, ⟨areaIndex (0,8,9),false,(629681/1000000)⟩, ⟨areaIndex (0,2,8),false,(699411/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 30,[114, 111, 19],⟨areaIndex (2,4,5),true,(312009/1000000)⟩⟩, .regular ⟨.polynomial 31,[114, 19, 98],⟨areaIndex (2,4,9),true,(356709/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[127, 120, 125, 8, 15],⟨areaIndex (1,4,7),true,(136959/1000000)⟩⟩, .regular ⟨.polynomial 39,[3, 114, 120, 117, 26],⟨areaIndex (2,3,7),true,(166369/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[142, 112, 137, 129, 30],⟨areaIndex (1,4,5),true,(105953/1000000)⟩⟩, .regular ⟨.polynomial 6,[9, 102, 136, 118, 30],⟨areaIndex (0,4,8),true,(72289/500000)⟩⟩,
   .regular ⟨.polynomial 33,[131, 105, 3, 112, 18],⟨areaIndex (1,4,8),true,(36549/250000)⟩⟩, .regular ⟨.polynomial 9,[87, 5, 138, 133, 93],⟨areaIndex (0,2,9),true,(110403/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[10, 138, 6, 22, 134, 23, 94],⟨areaIndex (0,2,7),true,(20471/200000)⟩⟩, .regular ⟨.polynomial 12,[108, 89, 127, 140, 2, 139, 19],⟨areaIndex (1,4,7),true,(17281/125000)⟩⟩,
   .regular ⟨.polynomial 41,[127, 128, 113, 30, 120, 133, 17],⟨areaIndex (1,5,7),true,(3216/15625)⟩⟩, .regular ⟨.polynomial 35,[135, 124, 114, 13, 133, 10, 33],⟨areaIndex (1,5,8),true,(53121/200000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(53121/200000)⟩, ⟨areaIndex (1,5,7),true,(3216/15625)⟩, ⟨areaIndex (1,4,7),true,(17281/125000)⟩,
   ⟨areaIndex (0,2,7),true,(20471/200000)⟩, ⟨areaIndex (0,2,9),true,(110403/1000000)⟩, ⟨areaIndex (1,4,8),true,(36549/250000)⟩,
   ⟨areaIndex (0,4,8),true,(72289/500000)⟩, ⟨areaIndex (1,4,5),true,(105953/1000000)⟩, ⟨areaIndex (2,3,7),true,(166369/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(136959/1000000)⟩, ⟨areaIndex (2,4,9),true,(356709/1000000)⟩, ⟨areaIndex (2,4,5),true,(312009/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 42,[1, 125, 130, 11, 0, 126, 103],⟨areaIndex (5,7,8),true,(18781/200000)⟩⟩, .regular ⟨.polynomial 43,[124, 122, 0],⟨areaIndex (2,5,8),true,(55981/200000)⟩⟩,
   .regular ⟨.polynomial 44,[117, 116, 1],⟨areaIndex (3,5,7),true,(55981/200000)⟩⟩, .regular ⟨.polynomial 36,[20],⟨areaIndex (0,3,4),false,(699973/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[15],⟨areaIndex (2,4,9),false,(687991/1000000)⟩⟩, .support 37 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [18, 30] ⟨areaIndex (1,2,3),true,(27417/200000)⟩,
   .regular ⟨.polynomial 24,[18],⟨areaIndex (2,4,5),false,(605873/1000000)⟩⟩, .regular ⟨.polynomial 24,[18],⟨areaIndex (2,3,4),false,(687991/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[31, 129, 87, 11, 23, 136, 121],⟨areaIndex (3,7,9),true,(30349/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[31, 117, 151, 88, 161, 22, 147],⟨areaIndex (1,2,7),true,(6251/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[31, 131, 140, 0, 17, 21, 122],⟨areaIndex (4,5,7),true,(5089/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[111, 129, 16, 145, 149, 139, 21],⟨areaIndex (2,8,9),true,(17527/100000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(17527/100000)⟩, ⟨areaIndex (4,5,7),true,(5089/40000)⟩, ⟨areaIndex (1,2,7),true,(6251/50000)⟩,
   ⟨areaIndex (3,7,9),true,(30349/250000)⟩, ⟨areaIndex (2,3,4),false,(687991/1000000)⟩, ⟨areaIndex (2,4,5),false,(605873/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(27417/200000)⟩, ⟨areaIndex (2,4,9),false,(687991/1000000)⟩, ⟨areaIndex (0,3,4),false,(699973/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(55981/200000)⟩, ⟨areaIndex (2,5,8),true,(55981/200000)⟩, ⟨areaIndex (5,7,8),true,(18781/200000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[111, 127, 12, 146, 6, 141],⟨areaIndex (2,3,8),true,(208423/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,0,4, true⟩,[33, 121, 98, 143, 163, 19, 156],⟨areaIndex (0,4,7),true,(197173/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[86, 11, 137, 22, 166, 31, 163],⟨areaIndex (0,1,7),true,(114227/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[87, 130, 13, 2, 9, 114],⟨areaIndex (1,3,8),false,(113803/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[9, 5, 139, 142, 8, 87],⟨areaIndex (3,4,7),false,(65469/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,0,2, true⟩,[12, 126, 5, 142, 124, 122],⟨areaIndex (0,2,8),false,(698119/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,0,9, true⟩,[13, 127, 6, 143, 22, 122],⟨areaIndex (0,8,9),false,(627267/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,1,2, true⟩,[14, 128, 7, 144, 122, 120],⟨areaIndex (1,2,8),false,(629033/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,1,9, true⟩,[15, 129, 8, 145, 158, 118],⟨areaIndex (1,8,9),false,(639957/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,2,3, true⟩,[16, 130, 9, 146, 13, 149],⟨areaIndex (2,3,8),false,(24471/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,4, true⟩,[5, 133, 136, 140, 159, 24],⟨areaIndex (1,4,8),true,(73889/500000)⟩⟩, .regular ⟨.polynomial 25,[8, 169, 158],⟨areaIndex (0,1,3),true,(300227/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(300227/1000000)⟩, ⟨areaIndex (1,4,8),true,(73889/500000)⟩, ⟨areaIndex (2,3,8),false,(24471/50000)⟩,
   ⟨areaIndex (1,8,9),false,(639957/1000000)⟩, ⟨areaIndex (1,2,8),false,(629033/1000000)⟩, ⟨areaIndex (0,8,9),false,(627267/1000000)⟩,
   ⟨areaIndex (0,2,8),false,(698119/1000000)⟩, ⟨areaIndex (3,4,7),false,(65469/125000)⟩, ⟨areaIndex (1,3,8),false,(113803/200000)⟩,
   ⟨areaIndex (0,1,7),true,(114227/1000000)⟩, ⟨areaIndex (0,4,7),true,(197173/1000000)⟩, ⟨areaIndex (2,3,8),true,(208423/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 26,[27, 10, 150],⟨areaIndex (0,2,4),true,(24533/62500)⟩⟩, .regular ⟨.polynomial 27,[171, 167, 16],⟨areaIndex (0,3,9),true,(76849/250000)⟩⟩,
   .regular ⟨.polynomial 28,[16, 28, 152],⟨areaIndex (1,2,4),true,(89067/250000)⟩⟩, .regular ⟨.polynomial 29,[17, 157, 148],⟨areaIndex (1,2,8),true,(15551/50000)⟩⟩,
   .regular ⟨.polynomial 38,[15, 153, 146],⟨areaIndex (2,3,4),true,(394423/1000000)⟩⟩, .regular ⟨.polynomial 30,[155, 152, 18],⟨areaIndex (2,4,5),true,(12529/40000)⟩⟩,
   .regular ⟨.polynomial 31,[155, 18, 139],⟨areaIndex (2,4,9),true,(36127/100000)⟩⟩, .regular ⟨.polynomial 39,[2, 154, 160, 157, 24],⟨areaIndex (2,3,7),true,(16707/100000)⟩⟩,
   .regular ⟨.polynomial 40,[182, 152, 177, 169, 28],⟨areaIndex (1,4,5),true,(106249/1000000)⟩⟩, .regular ⟨.polynomial 6,[8, 142, 176, 158, 28],⟨areaIndex (0,4,8),true,(18359/125000)⟩⟩,
   .regular ⟨.polynomial 9,[126, 3, 177, 172, 132],⟨areaIndex (0,2,9),true,(110891/1000000)⟩⟩, .regular ⟨.polynomial 34,[8, 177, 4, 20, 173, 21, 133],⟨areaIndex (0,2,7),true,(103697/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(103697/1000000)⟩, ⟨areaIndex (0,2,9),true,(110891/1000000)⟩, ⟨areaIndex (0,4,8),true,(18359/125000)⟩,
   ⟨areaIndex (1,4,5),true,(106249/1000000)⟩, ⟨areaIndex (2,3,7),true,(16707/100000)⟩, ⟨areaIndex (2,4,9),true,(36127/100000)⟩,
   ⟨areaIndex (2,4,5),true,(12529/40000)⟩, ⟨areaIndex (2,3,4),true,(394423/1000000)⟩, ⟨areaIndex (1,2,8),true,(15551/50000)⟩,
   ⟨areaIndex (1,2,4),true,(89067/250000)⟩, ⟨areaIndex (0,3,9),true,(76849/250000)⟩, ⟨areaIndex (0,2,4),true,(24533/62500)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 12,[147, 128, 166, 179, 13, 178, 17],⟨areaIndex (1,4,7),true,(27803/200000)⟩⟩, .regular ⟨.polynomial 41,[166, 167, 152, 27, 35, 172, 15],⟨areaIndex (1,5,7),true,(104409/500000)⟩⟩,
   .regular ⟨.polynomial 35,[174, 163, 153, 11, 172, 8, 30],⟨areaIndex (1,5,8),true,(4203/15625)⟩⟩, .regular ⟨.polynomial 42,[1, 164, 169, 9, 0, 165, 142],⟨areaIndex (5,7,8),true,(2963/31250)⟩⟩,
   .regular ⟨.polynomial 43,[163, 161, 0],⟨areaIndex (2,5,8),true,(17551/62500)⟩⟩, .regular ⟨.polynomial 44,[156, 155, 1],⟨areaIndex (3,5,7),true,(17551/62500)⟩⟩,
   .regular ⟨.polynomial 36,[18],⟨areaIndex (0,3,4),false,(699773/1000000)⟩⟩, .regular ⟨.polynomial 22,[13],⟨areaIndex (2,4,9),false,(27471/40000)⟩⟩,
   .support 37 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [16, 28] ⟨areaIndex (1,2,3),true,(138023/1000000)⟩, .regular ⟨.polynomial 24,[16],⟨areaIndex (2,4,5),false,(605577/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[16],⟨areaIndex (2,3,4),false,(27471/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[29, 168, 126, 11, 21, 175, 160],⟨areaIndex (3,7,9),true,(3039/25000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(3039/25000)⟩, ⟨areaIndex (2,3,4),false,(27471/40000)⟩, ⟨areaIndex (2,4,5),false,(605577/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(138023/1000000)⟩, ⟨areaIndex (2,4,9),false,(27471/40000)⟩, ⟨areaIndex (0,3,4),false,(699773/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(17551/62500)⟩, ⟨areaIndex (2,5,8),true,(17551/62500)⟩, ⟨areaIndex (5,7,8),true,(2963/31250)⟩,
   ⟨areaIndex (1,5,8),true,(4203/15625)⟩, ⟨areaIndex (1,5,7),true,(104409/500000)⟩, ⟨areaIndex (1,4,7),true,(27803/200000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[29, 156, 190, 127, 200, 20, 186],⟨areaIndex (1,2,7),true,(31331/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[29, 170, 179, 0, 16, 19, 161],⟨areaIndex (4,5,7),true,(63759/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[150, 168, 27, 184, 188, 178, 19],⟨areaIndex (2,8,9),true,(176693/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[150, 166, 12, 185, 6, 180],⟨areaIndex (2,3,8),true,(208511/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,0,4, true⟩,[31, 160, 137, 182, 202, 18, 195],⟨areaIndex (0,4,7),true,(98931/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[125, 11, 176, 21, 205, 29, 202],⟨areaIndex (0,1,7),true,(14281/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[126, 169, 13, 2, 9, 153],⟨areaIndex (1,3,8),false,(141981/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[9, 5, 178, 181, 8, 126],⟨areaIndex (3,4,7),false,(522829/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,0,2, true⟩,[12, 165, 5, 181, 163, 161],⟨areaIndex (0,2,8),false,(697857/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,0,9, true⟩,[13, 166, 6, 182, 22, 161],⟨areaIndex (0,8,9),false,(626753/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,1,2, true⟩,[14, 167, 7, 183, 161, 159],⟨areaIndex (1,2,8),false,(628773/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,1,9, true⟩,[15, 168, 8, 184, 197, 157],⟨areaIndex (1,8,9),false,(319753/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,8,9),false,(319753/500000)⟩, ⟨areaIndex (1,2,8),false,(628773/1000000)⟩, ⟨areaIndex (0,8,9),false,(626753/1000000)⟩,
   ⟨areaIndex (0,2,8),false,(697857/1000000)⟩, ⟨areaIndex (3,4,7),false,(522829/1000000)⟩, ⟨areaIndex (1,3,8),false,(141981/250000)⟩,
   ⟨areaIndex (0,1,7),true,(14281/125000)⟩, ⟨areaIndex (0,4,7),true,(98931/500000)⟩, ⟨areaIndex (2,3,8),true,(208511/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(176693/1000000)⟩, ⟨areaIndex (4,5,7),true,(63759/500000)⟩, ⟨areaIndex (1,2,7),true,(31331/250000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,4), 8,2,3, true⟩,[16, 169, 9, 185, 13, 188],⟨areaIndex (2,3,8),false,(244091/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,4, true⟩,[5, 172, 175, 179, 198, 24],⟨areaIndex (1,4,8),true,(5927/40000)⟩⟩,
   .regular ⟨.polynomial 45,[192, 22],⟨areaIndex (1,3,5),true,(347333/500000)⟩⟩, .regular ⟨.polynomial 25,[9, 209, 198],⟨areaIndex (0,1,3),true,(37531/125000)⟩⟩,
   .regular ⟨.polynomial 26,[28, 11, 190],⟨areaIndex (0,2,4),true,(394559/1000000)⟩⟩, .regular ⟨.polynomial 27,[211, 207, 17],⟨areaIndex (0,3,9),true,(7689/25000)⟩⟩,
   .regular ⟨.polynomial 28,[17, 29, 192],⟨areaIndex (1,2,4),true,(357339/1000000)⟩⟩, .regular ⟨.polynomial 29,[18, 197, 188],⟨areaIndex (1,2,8),true,(77831/250000)⟩⟩,
   .regular ⟨.polynomial 38,[16, 193, 186],⟨areaIndex (2,3,4),true,(394511/1000000)⟩⟩, .regular ⟨.polynomial 30,[195, 192, 19],⟨areaIndex (2,4,5),true,(156759/500000)⟩⟩,
   .regular ⟨.polynomial 31,[195, 19, 179],⟨areaIndex (2,4,9),true,(362693/1000000)⟩⟩, .regular ⟨.polynomial 39,[2, 194, 200, 197, 25],⟨areaIndex (2,3,7),true,(33433/200000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(33433/200000)⟩, ⟨areaIndex (2,4,9),true,(362693/1000000)⟩, ⟨areaIndex (2,4,5),true,(156759/500000)⟩,
   ⟨areaIndex (2,3,4),true,(394511/1000000)⟩, ⟨areaIndex (1,2,8),true,(77831/250000)⟩, ⟨areaIndex (1,2,4),true,(357339/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(7689/25000)⟩, ⟨areaIndex (0,2,4),true,(394559/1000000)⟩, ⟨areaIndex (0,1,3),true,(37531/125000)⟩,
   ⟨areaIndex (1,3,5),true,(347333/500000)⟩, ⟨areaIndex (1,4,8),true,(5927/40000)⟩, ⟨areaIndex (2,3,8),false,(244091/500000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 40,[222, 192, 217, 209, 29],⟨areaIndex (1,4,5),true,(106279/1000000)⟩⟩, .regular ⟨.polynomial 6,[8, 182, 216, 198, 29],⟨areaIndex (0,4,8),true,(147407/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[166, 3, 217, 212, 172],⟨areaIndex (0,2,9),true,(27761/250000)⟩⟩, .regular ⟨.polynomial 34,[8, 217, 4, 21, 213, 22, 173],⟨areaIndex (0,2,7),true,(10407/100000)⟩⟩,
   .regular ⟨.polynomial 12,[187, 168, 206, 219, 14, 218, 18],⟨areaIndex (1,4,7),true,(34797/250000)⟩⟩, .regular ⟨.polynomial 41,[206, 207, 192, 28, 36, 212, 16],⟨areaIndex (1,5,7),true,(209579/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[15, 203, 193, 11, 212, 8, 31],⟨areaIndex (1,5,8),true,(269823/1000000)⟩⟩, .regular ⟨.polynomial 42,[1, 204, 209, 9, 0, 205, 182],⟨areaIndex (5,7,8),true,(47521/500000)⟩⟩,
   .regular ⟨.polynomial 43,[203, 201, 0],⟨areaIndex (2,5,8),true,(140521/500000)⟩⟩, .regular ⟨.polynomial 44,[196, 195, 1],⟨areaIndex (3,5,7),true,(140521/500000)⟩⟩,
   .regular ⟨.polynomial 36,[18],⟨areaIndex (0,3,4),false,(87469/125000)⟩⟩, .regular ⟨.polynomial 22,[13],⟨areaIndex (2,4,9),false,(343241/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,4,9),false,(343241/500000)⟩, ⟨areaIndex (0,3,4),false,(87469/125000)⟩, ⟨areaIndex (3,5,7),true,(140521/500000)⟩,
   ⟨areaIndex (2,5,8),true,(140521/500000)⟩, ⟨areaIndex (5,7,8),true,(47521/500000)⟩, ⟨areaIndex (1,5,8),true,(269823/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(209579/1000000)⟩, ⟨areaIndex (1,4,7),true,(34797/250000)⟩, ⟨areaIndex (0,2,7),true,(10407/100000)⟩,
   ⟨areaIndex (0,2,9),true,(27761/250000)⟩, ⟨areaIndex (0,4,8),true,(147407/1000000)⟩, ⟨areaIndex (1,4,5),true,(106279/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.support 37 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [16, 29] ⟨areaIndex (1,2,3),true,(13849/100000)⟩, .regular ⟨.polynomial 24,[16],⟨areaIndex (2,4,5),false,(605489/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[16],⟨areaIndex (2,3,4),false,(343241/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[30, 208, 166, 11, 21, 215, 200],⟨areaIndex (3,7,9),true,(121593/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[30, 196, 230, 167, 240, 20, 226],⟨areaIndex (1,2,7),true,(25079/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[30, 210, 219, 0, 16, 19, 201],⟨areaIndex (4,5,7),true,(6379/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[190, 208, 28, 224, 228, 218, 19],⟨areaIndex (2,8,9),true,(177137/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[190, 206, 12, 225, 6, 220],⟨areaIndex (2,3,8),true,(41711/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,0,4, true⟩,[32, 200, 177, 222, 242, 18, 235],⟨areaIndex (0,4,7),true,(99007/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[165, 11, 216, 21, 245, 29, 242],⟨areaIndex (0,1,7),true,(457/4000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[166, 209, 13, 2, 9, 193],⟨areaIndex (1,3,8),false,(56763/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[9, 5, 218, 221, 8, 166],⟨areaIndex (3,4,7),false,(261301/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(261301/500000)⟩, ⟨areaIndex (1,3,8),false,(56763/100000)⟩, ⟨areaIndex (0,1,7),true,(457/4000)⟩,
   ⟨areaIndex (0,4,7),true,(99007/500000)⟩, ⟨areaIndex (2,3,8),true,(41711/200000)⟩, ⟨areaIndex (2,8,9),true,(177137/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(6379/50000)⟩, ⟨areaIndex (1,2,7),true,(25079/200000)⟩, ⟨areaIndex (3,7,9),true,(121593/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(343241/500000)⟩, ⟨areaIndex (2,4,5),false,(605489/1000000)⟩, ⟨areaIndex (1,2,3),true,(13849/100000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,4), 8,0,2, true⟩,[12, 205, 5, 221, 203, 201],⟨areaIndex (0,2,8),false,(697793/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,0,9, true⟩,[13, 206, 6, 222, 22, 201],⟨areaIndex (0,8,9),false,(9791/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,1,2, true⟩,[14, 207, 7, 223, 201, 199],⟨areaIndex (1,2,8),false,(628711/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,1,9, true⟩,[15, 208, 8, 224, 237, 197],⟨areaIndex (1,8,9),false,(319699/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,2,3, true⟩,[16, 209, 9, 225, 13, 228],⟨areaIndex (2,3,8),false,(487883/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,4, true⟩,[5, 212, 215, 219, 238, 24],⟨areaIndex (1,4,8),true,(14827/100000)⟩⟩,
   .regular ⟨.polynomial 45,[232, 22],⟨areaIndex (1,3,5),true,(173723/250000)⟩⟩, .regular ⟨.polynomial 25,[9, 249, 238],⟨areaIndex (0,1,3),true,(1201/4000)⟩⟩,
   .regular ⟨.polynomial 26,[28, 11, 230],⟨areaIndex (0,2,4),true,(98771/250000)⟩⟩, .regular ⟨.polynomial 27,[251, 247, 17],⟨areaIndex (0,3,9),true,(307593/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[17, 29, 232],⟨areaIndex (1,2,4),true,(357583/1000000)⟩⟩, .regular ⟨.polynomial 29,[18, 237, 228],⟨areaIndex (1,2,8),true,(62279/200000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(62279/200000)⟩, ⟨areaIndex (1,2,4),true,(357583/1000000)⟩, ⟨areaIndex (0,3,9),true,(307593/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(98771/250000)⟩, ⟨areaIndex (0,1,3),true,(1201/4000)⟩, ⟨areaIndex (1,3,5),true,(173723/250000)⟩,
   ⟨areaIndex (1,4,8),true,(14827/100000)⟩, ⟨areaIndex (2,3,8),false,(487883/1000000)⟩, ⟨areaIndex (1,8,9),false,(319699/500000)⟩,
   ⟨areaIndex (1,2,8),false,(628711/1000000)⟩, ⟨areaIndex (0,8,9),false,(9791/15625)⟩, ⟨areaIndex (0,2,8),false,(697793/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 38,[16, 233, 226],⟨areaIndex (2,3,4),true,(78911/200000)⟩⟩, .regular ⟨.polynomial 30,[235, 232, 19],⟨areaIndex (2,4,5),true,(15679/50000)⟩⟩,
   .regular ⟨.polynomial 31,[235, 19, 219],⟨areaIndex (2,4,9),true,(363137/1000000)⟩⟩, .regular ⟨.polynomial 40,[261, 231, 256, 248, 28],⟨areaIndex (1,4,5),true,(53141/500000)⟩⟩,
   .regular ⟨.polynomial 6,[7, 221, 255, 237, 28],⟨areaIndex (0,4,8),true,(147541/1000000)⟩⟩, .regular ⟨.polynomial 9,[205, 2, 256, 251, 211],⟨areaIndex (0,2,9),true,(27773/250000)⟩⟩,
   .regular ⟨.polynomial 34,[7, 256, 3, 20, 252, 21, 212],⟨areaIndex (0,2,7),true,(104169/1000000)⟩⟩, .regular ⟨.polynomial 12,[226, 207, 245, 258, 13, 257, 17],⟨areaIndex (1,4,7),true,(139231/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[245, 246, 231, 27, 35, 251, 15],⟨areaIndex (1,5,7),true,(52441/250000)⟩⟩, .regular ⟨.polynomial 35,[14, 242, 232, 10, 251, 7, 30],⟨areaIndex (1,5,8),true,(270027/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[1, 243, 248, 8, 0, 244, 221],⟨areaIndex (5,7,8),true,(11887/125000)⟩⟩, .regular ⟨.polynomial 43,[242, 240, 0],⟨areaIndex (2,5,8),true,(35137/125000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(35137/125000)⟩, ⟨areaIndex (5,7,8),true,(11887/125000)⟩, ⟨areaIndex (1,5,8),true,(270027/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(52441/250000)⟩, ⟨areaIndex (1,4,7),true,(139231/1000000)⟩, ⟨areaIndex (0,2,7),true,(104169/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(27773/250000)⟩, ⟨areaIndex (0,4,8),true,(147541/1000000)⟩, ⟨areaIndex (1,4,5),true,(53141/500000)⟩,
   ⟨areaIndex (2,4,9),true,(363137/1000000)⟩, ⟨areaIndex (2,4,5),true,(15679/50000)⟩, ⟨areaIndex (2,3,4),true,(78911/200000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 36,[16],⟨areaIndex (0,3,4),false,(2799/4000)⟩⟩, .regular ⟨.polynomial 22,[11],⟨areaIndex (2,4,9),false,(34321/50000)⟩⟩,
   .support 37 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [14, 27] ⟨areaIndex (1,2,3),true,(138611/1000000)⟩, .regular ⟨.polynomial 24,[14],⟨areaIndex (2,4,5),false,(121089/200000)⟩⟩,
   .regular ⟨.polynomial 24,[14],⟨areaIndex (2,3,4),false,(34321/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[28, 246, 204, 10, 19, 253, 238],⟨areaIndex (3,7,9),true,(76/625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[28, 234, 268, 205, 278, 18, 264],⟨areaIndex (1,2,7),true,(31353/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[28, 248, 257, 0, 15, 17, 239],⟨areaIndex (4,5,7),true,(127593/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[228, 246, 26, 262, 266, 256, 17],⟨areaIndex (2,8,9),true,(7091/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[228, 244, 11, 263, 6, 258],⟨areaIndex (2,3,8),true,(104283/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,0,4, true⟩,[30, 238, 215, 260, 280, 17, 273],⟨areaIndex (0,4,7),true,(198051/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[203, 246, 11, 1, 8, 230],⟨areaIndex (1,3,8),false,(283779/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,3,8),false,(283779/500000)⟩, ⟨areaIndex (0,4,7),true,(198051/1000000)⟩, ⟨areaIndex (2,3,8),true,(104283/500000)⟩,
   ⟨areaIndex (2,8,9),true,(7091/40000)⟩, ⟨areaIndex (4,5,7),true,(127593/1000000)⟩, ⟨areaIndex (1,2,7),true,(31353/250000)⟩,
   ⟨areaIndex (3,7,9),true,(76/625)⟩, ⟨areaIndex (2,3,4),false,(34321/50000)⟩, ⟨areaIndex (2,4,5),false,(121089/200000)⟩,
   ⟨areaIndex (1,2,3),true,(138611/1000000)⟩, ⟨areaIndex (2,4,9),false,(34321/50000)⟩, ⟨areaIndex (0,3,4),false,(2799/4000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[8, 4, 255, 258, 7, 203],⟨areaIndex (3,4,7),false,(522547/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,0,2, true⟩,[11, 242, 4, 258, 240, 238],⟨areaIndex (0,2,8),false,(34889/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,0,9, true⟩,[12, 243, 5, 259, 20, 238],⟨areaIndex (0,8,9),false,(313297/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,1,2, true⟩,[13, 244, 6, 260, 238, 236],⟨areaIndex (1,2,8),false,(628697/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,1,9, true⟩,[14, 245, 7, 261, 274, 234],⟨areaIndex (1,8,9),false,(1023/1600)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,2,3, true⟩,[15, 246, 8, 262, 12, 265],⟨areaIndex (2,3,8),false,(24391/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,4, true⟩,[5, 249, 252, 256, 275, 22],⟨areaIndex (1,4,8),true,(148293/1000000)⟩⟩, .regular ⟨.polynomial 45,[269, 20],⟨areaIndex (1,3,5),true,(347473/500000)⟩⟩,
   .regular ⟨.polynomial 26,[25, 9, 266],⟨areaIndex (0,2,4),true,(19761/50000)⟩⟩, .regular ⟨.polynomial 27,[287, 283, 15],⟨areaIndex (0,3,9),true,(769/2500)⟩⟩,
   .regular ⟨.polynomial 28,[15, 26, 268],⟨areaIndex (1,2,4),true,(357643/1000000)⟩⟩, .regular ⟨.polynomial 29,[16, 273, 264],⟨areaIndex (1,2,8),true,(77853/250000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(77853/250000)⟩, ⟨areaIndex (1,2,4),true,(357643/1000000)⟩, ⟨areaIndex (0,3,9),true,(769/2500)⟩,
   ⟨areaIndex (0,2,4),true,(19761/50000)⟩, ⟨areaIndex (1,3,5),true,(347473/500000)⟩, ⟨areaIndex (1,4,8),true,(148293/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(24391/50000)⟩, ⟨areaIndex (1,8,9),false,(1023/1600)⟩, ⟨areaIndex (1,2,8),false,(628697/1000000)⟩,
   ⟨areaIndex (0,8,9),false,(313297/500000)⟩, ⟨areaIndex (0,2,8),false,(34889/50000)⟩, ⟨areaIndex (3,4,7),false,(522547/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 38,[14, 269, 262],⟨areaIndex (2,3,4),true,(197283/500000)⟩⟩, .regular ⟨.polynomial 30,[271, 268, 17],⟨areaIndex (2,4,5),true,(313593/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[271, 17, 255],⟨areaIndex (2,4,9),true,(14531/40000)⟩⟩, .regular ⟨.polynomial 40,[297, 267, 292, 284, 26],⟨areaIndex (1,4,5),true,(106283/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[7, 257, 291, 273, 26],⟨areaIndex (0,4,8),true,(147573/1000000)⟩⟩, .regular ⟨.polynomial 9,[241, 2, 292, 287, 247],⟨areaIndex (0,2,9),true,(55553/500000)⟩⟩,
   .regular ⟨.polynomial 34,[7, 292, 3, 56, 288, 19, 248],⟨areaIndex (0,2,7),true,(26049/250000)⟩⟩, .regular ⟨.polynomial 12,[262, 243, 281, 294, 12, 293, 16],⟨areaIndex (1,4,7),true,(139241/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[281, 282, 267, 25, 32, 287, 14],⟨areaIndex (1,5,7),true,(41961/200000)⟩⟩, .regular ⟨.polynomial 35,[13, 278, 268, 10, 287, 7, 28],⟨areaIndex (1,5,8),true,(33759/125000)⟩⟩,
   .regular ⟨.polynomial 42,[1, 279, 284, 8, 0, 280, 257],⟨areaIndex (5,7,8),true,(23777/250000)⟩⟩, .regular ⟨.polynomial 43,[278, 276, 0],⟨areaIndex (2,5,8),true,(70277/250000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(70277/250000)⟩, ⟨areaIndex (5,7,8),true,(23777/250000)⟩, ⟨areaIndex (1,5,8),true,(33759/125000)⟩,
   ⟨areaIndex (1,5,7),true,(41961/200000)⟩, ⟨areaIndex (1,4,7),true,(139241/1000000)⟩, ⟨areaIndex (0,2,7),true,(26049/250000)⟩,
   ⟨areaIndex (0,2,9),true,(55553/500000)⟩, ⟨areaIndex (0,4,8),true,(147573/1000000)⟩, ⟨areaIndex (1,4,5),true,(106283/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(14531/40000)⟩, ⟨areaIndex (2,4,5),true,(313593/1000000)⟩, ⟨areaIndex (2,3,4),true,(197283/500000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 22,[10],⟨areaIndex (2,4,9),false,(686407/1000000)⟩⟩, .support 37 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [13, 25] ⟨areaIndex (1,2,3),true,(138641/1000000)⟩,
   .regular ⟨.polynomial 24,[13],⟨areaIndex (2,4,5),false,(302717/500000)⟩⟩, .regular ⟨.polynomial 24,[13],⟨areaIndex (2,3,4),false,(686407/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[26, 281, 239, 9, 18, 288, 273],⟨areaIndex (3,7,9),true,(121601/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[26, 269, 303, 240, 313, 17, 299],⟨areaIndex (1,2,7),true,(125417/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[26, 283, 292, 0, 14, 16, 274],⟨areaIndex (4,5,7),true,(31899/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[263, 281, 24, 297, 301, 291, 16],⟨areaIndex (2,8,9),true,(88659/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[263, 279, 10, 298, 6, 293],⟨areaIndex (2,3,8),true,(208569/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,0,4, true⟩,[28, 273, 250, 295, 315, 16, 308],⟨areaIndex (0,4,7),true,(198059/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[238, 281, 10, 1, 8, 265],⟨areaIndex (1,3,8),false,(283771/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[8, 4, 290, 293, 7, 238],⟨areaIndex (3,4,7),false,(104507/200000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(104507/200000)⟩, ⟨areaIndex (1,3,8),false,(283771/500000)⟩, ⟨areaIndex (0,4,7),true,(198059/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(208569/1000000)⟩, ⟨areaIndex (2,8,9),true,(88659/500000)⟩, ⟨areaIndex (4,5,7),true,(31899/250000)⟩,
   ⟨areaIndex (1,2,7),true,(125417/1000000)⟩, ⟨areaIndex (3,7,9),true,(121601/1000000)⟩, ⟨areaIndex (2,3,4),false,(686407/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(302717/500000)⟩, ⟨areaIndex (1,2,3),true,(138641/1000000)⟩, ⟨areaIndex (2,4,9),false,(686407/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,4), 8,0,2, true⟩,[11, 277, 4, 293, 275, 273],⟨areaIndex (0,2,8),false,(697777/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,0,9, true⟩,[12, 278, 5, 294, 19, 273],⟨areaIndex (0,8,9),false,(156647/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,2,3, true⟩,[13, 279, 6, 295, 10, 298],⟨areaIndex (2,3,8),false,(487807/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,4, true⟩,[3, 282, 285, 289, 308, 19],⟨areaIndex (1,4,8),true,(74149/500000)⟩⟩,
   .regular ⟨.polynomial 45,[302, 17],⟨areaIndex (1,3,5),true,(347479/500000)⟩⟩, .regular ⟨.polynomial 27,[319, 315, 12],⟨areaIndex (0,3,9),true,(307601/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[12, 22, 300],⟨areaIndex (1,2,4),true,(178829/500000)⟩⟩, .regular ⟨.polynomial 29,[13, 305, 296],⟨areaIndex (1,2,8),true,(311417/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[302, 299, 13],⟨areaIndex (2,4,5),true,(78399/250000)⟩⟩, .regular ⟨.polynomial 31,[302, 13, 286],⟨areaIndex (2,4,9),true,(181659/500000)⟩⟩,
   .regular ⟨.polynomial 34,[3, 320, 0, 84, 316, 12, 276],⟨areaIndex (0,2,7),true,(26051/250000)⟩⟩, .regular ⟨.polynomial 12,[290, 271, 309, 322, 7, 321, 9],⟨areaIndex (1,4,7),true,(139243/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(139243/1000000)⟩, ⟨areaIndex (0,2,7),true,(26051/250000)⟩, ⟨areaIndex (2,4,9),true,(181659/500000)⟩,
   ⟨areaIndex (2,4,5),true,(78399/250000)⟩, ⟨areaIndex (1,2,8),true,(311417/1000000)⟩, ⟨areaIndex (1,2,4),true,(178829/500000)⟩,
   ⟨areaIndex (0,3,9),true,(307601/1000000)⟩, ⟨areaIndex (1,3,5),true,(347479/500000)⟩, ⟨areaIndex (1,4,8),true,(74149/500000)⟩,
   ⟨areaIndex (2,3,8),false,(487807/1000000)⟩, ⟨areaIndex (0,8,9),false,(156647/250000)⟩, ⟨areaIndex (0,2,8),false,(697777/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 41,[309, 310, 295, 18, 24, 315, 9],⟨areaIndex (1,5,7),true,(104907/500000)⟩⟩, .regular ⟨.polynomial 35,[8, 306, 296, 6, 315, 4, 21],⟨areaIndex (1,5,8),true,(135041/500000)⟩⟩,
   .regular ⟨.polynomial 42,[1, 307, 312, 5, 0, 308, 285],⟨areaIndex (5,7,8),true,(9511/100000)⟩⟩, .regular ⟨.polynomial 43,[306, 304, 0],⟨areaIndex (2,5,8),true,(28111/100000)⟩⟩,
   .regular ⟨.polynomial 22,[7],⟨areaIndex (2,4,9),false,(171601/250000)⟩⟩, .support 37 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [9, 18] ⟨areaIndex (1,2,3),true,(17331/125000)⟩,
   .regular ⟨.polynomial 24,[9],⟨areaIndex (2,3,4),false,(171601/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[18, 308, 266, 8, 13, 315, 300],⟨areaIndex (3,7,9),true,(60801/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[18, 296, 330, 267, 340, 12, 326],⟨areaIndex (1,2,7),true,(62709/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[289, 307, 17, 323, 327, 317, 11],⟨areaIndex (2,8,9),true,(44333/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[289, 305, 8, 324, 4, 319],⟨areaIndex (2,3,8),true,(20857/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,2,3, true⟩,[6, 300, 1, 316, 4, 319],⟨areaIndex (2,3,8),false,(121951/250000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(121951/250000)⟩, ⟨areaIndex (2,3,8),true,(20857/100000)⟩, ⟨areaIndex (2,8,9),true,(44333/250000)⟩,
   ⟨areaIndex (1,2,7),true,(62709/500000)⟩, ⟨areaIndex (3,7,9),true,(60801/500000)⟩, ⟨areaIndex (2,3,4),false,(171601/250000)⟩,
   ⟨areaIndex (1,2,3),true,(17331/125000)⟩, ⟨areaIndex (2,4,9),false,(171601/250000)⟩, ⟨areaIndex (2,5,8),true,(28111/100000)⟩,
   ⟨areaIndex (5,7,8),true,(9511/100000)⟩, ⟨areaIndex (1,5,8),true,(135041/500000)⟩, ⟨areaIndex (1,5,7),true,(104907/500000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 45,[322, 9],⟨areaIndex (1,3,5),true,(8687/12500)⟩⟩, .regular ⟨.polynomial 27,[339, 335, 5],⟨areaIndex (0,3,9),true,(153801/500000)⟩⟩,
   .regular ⟨.polynomial 28,[5, 14, 320],⟨areaIndex (1,2,4),true,(357661/1000000)⟩⟩, .regular ⟨.polynomial 38,[4, 320, 313],⟨areaIndex (2,3,4),true,(39457/100000)⟩⟩,
   .regular ⟨.polynomial 41,[325, 326, 311, 7, 12, 331, 4],⟨areaIndex (1,5,7),true,(26227/125000)⟩⟩, .regular ⟨.polynomial 35,[4, 322, 312, 2, 331, 20, 10],⟨areaIndex (1,5,8),true,(67521/250000)⟩⟩,
   .regular ⟨.polynomial 42,[1, 323, 328, 21, 0, 324, 301],⟨areaIndex (5,7,8),true,(95111/1000000)⟩⟩, .regular ⟨.polynomial 24,[3],⟨areaIndex (2,4,5),false,(60543/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[0, 37, 323, 326, 13, 271],⟨areaIndex (3,4,7),false,(130633/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,4, true⟩,[0, 312, 315, 319, 338, 21],⟨areaIndex (1,4,8),true,(1483/10000)⟩⟩,
   .regular ⟨.polynomial 45,[332, 3],⟨areaIndex (1,3,5),true,(694961/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (1,3,5),true,(694961/1000000)⟩, ⟨areaIndex (1,4,8),true,(1483/10000)⟩, ⟨areaIndex (3,4,7),false,(130633/250000)⟩,
   ⟨areaIndex (2,4,5),false,(60543/100000)⟩, ⟨areaIndex (5,7,8),true,(95111/1000000)⟩, ⟨areaIndex (1,5,8),true,(67521/250000)⟩,
   ⟨areaIndex (1,5,7),true,(26227/125000)⟩, ⟨areaIndex (2,3,4),true,(39457/100000)⟩, ⟨areaIndex (1,2,4),true,(357661/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(153801/500000)⟩, ⟨areaIndex (1,3,5),true,(8687/12500)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(153801/500000)⟩, ⟨areaIndex (1,2,4),true,(357661/1000000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩,
   ⟨areaIndex (1,3,5),true,(694961/1000000)⟩, ⟨areaIndex (1,4,8),true,(1483/10000)⟩, ⟨areaIndex (1,5,7),true,(26227/125000)⟩,
   ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩]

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


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpppmpmppStage0
