module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage SE_HA/rmpmppmmp-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmppmmpStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(28421/50000)), ((21139/200000),(27067/50000)), ((54161/100000),(881577/1000000)), ((102787/200000),(907/1000)), ((54161/100000),(881577/1000000)), ((551443/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((8973/25000),(788577/1000000)), ((10107/31250),(742417/1000000)), ((147589/1000000),(577247/1000000)), ((10267/31250),(153649/200000)), ((71/100),(1)), ((119863/1000000),(463537/1000000))]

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
   Bracket.fact (0,4,8) false, Bracket.fact (1,3,7) true, Bracket.fact (2,4,7) true,
   Bracket.fact (1,4,7) false, Bracket.fact (5,7,9) false, Bracket.fact (5,8,9) true,
   Bracket.fact (0,4,7) false, Bracket.fact (1,3,8) true, Bracket.fact (2,4,8) true,
   Bracket.fact (4,8,9) true, Bracket.fact (4,7,9) true, Bracket.fact (1,4,8) true]

def seeds : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(70944627457/100000000000)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (2,3,5),false,(94963027/100000000)⟩,
   ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (0,5,9),false,(880137/1000000)⟩,
   ⟨areaIndex (0,5,7),false,(694055795049/1000000000000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩,
   ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,3,4),false,(8333795801/12500000000)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩,
   ⟨areaIndex (0,2,3),false,(43345217033/50000000000)⟩, ⟨areaIndex (0,1,4),false,(36736875777/50000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,8,9),true,(279/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(279/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(279/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(279/1000)⟩,
   ⟨areaIndex (2,4,9),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,4),true,(118423/1000000)⟩, ⟨areaIndex (1,5,8),true,(93/1000)⟩, ⟨areaIndex (1,5,7),true,(279/1000)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,3,8),true,(279/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,9),true,(279/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(279/1000)⟩,
   ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(279/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,2,4),true,(347/500)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (70944627457/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (94963027/100000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,7) false false
      [((1),[5, 8]), ((-1),[0, 8])] (694055795049/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (8333795801/12500000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (43345217033/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (36736875777/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (118423/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,2,4) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,4,9) 8

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .fan (2,4,5) 7

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (2,4,5) 8

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨2,0,1,4,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨2,0,4,5,7⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨4,0,2,5,7⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨4,0,2,7,9⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨5,2,3,8,9⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨7,1,2,4,5⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .plucker ⟨8,0,3,4,9⟩

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .plucker ⟨8,2,4,5,9⟩

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 0 1 2 4 5 7

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 0 8 2 4 5 7

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 2 4 0 3 5 7

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 2 4 0 5 7 9

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 5 8 0 2 4 7

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 7 8 0 2 4 9

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .affine (0,1,3,7)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (0,2,4,7)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (0,2,4,8)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (0,3,4,8)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (0,3,7,9)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (1,2,4,7)

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (2,3,7,8)

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .affine (2,4,7,8)

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .affine (2,5,8,9)

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .affine (4,5,7,9)

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .affine (4,7,8,9)

def clause31 : Clause := [(relation31.index facts true).getD []]

def terms32 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms33 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms34 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms34 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms34,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms35 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms36 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause36 : Clause := [(terms36.index facts).getD []]

theorem clause36_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause36).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms36 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms36,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms37 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,4)]), ((-1),[(0,7,8)]), ((-1),[(2,7,8)])]

def clause37 : Clause := [(terms37.index facts).getD []]

theorem clause37_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause37).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms37 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 0 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms37,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation38 : Relation := .fan (0,1,4) 8

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .fan (0,3,4) 8

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .fan (0,5,9) 8

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .fan (1,2,4) 7

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .fan (2,5,9) 8

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .fan (3,5,9) 7

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .fan (3,8,9) 7

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .plucker ⟨8,0,1,3,4⟩

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .plucker ⟨8,0,3,4,5⟩

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .six 2 4 3 5 7 8

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .six 5 8 0 1 2 4

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .six 5 9 0 2 4 7

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .six 7 8 2 3 4 5

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .affine (0,1,4,8)

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .affine (0,4,7,8)

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .affine (0,5,8,9)

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .affine (2,5,7,8)

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .fan (4,8,9) 7

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .six 5 9 2 4 7 8

def clause56 : Clause := [(relation56.index facts true).getD []]

def terms57 : SignedPoly := [((-10137/20000),[]), ((1),[(2,4,5)]), ((1),[(4,7,8)]), ((1),[(5,7,8)])]

def clause57 : Clause := [(terms57.index facts).getD []]

theorem clause57_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause57).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms57 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 4 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms57,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation58 : Relation := .six 1 8 2 3 5 9

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .affine (1,5,8,9)

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .six 5 9 1 2 4 7

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .plucker ⟨4,2,3,5,9⟩

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .six 5 9 2 3 4 7

def clause62 : Clause := [(relation62.index facts false).getD []]

def relation63 : Relation := .six 7 9 0 3 4 8

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .affine (0,2,3,7)

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .affine (0,3,4,7)

def clause65 : Clause := [(relation65.index facts false).getD []]

def relation66 : Relation := .affine (0,3,5,8)

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .affine (3,5,7,9)

def clause67 : Clause := [(relation67.index facts false).getD []]

def terms68 : SignedPoly := [((1),[(0,5,9),(2,5,9)]), ((1023/1000),[(0,5,9)]), ((1023/1000),[(0,2,5)])]

def clause68 : Clause := [(terms68.index facts).getD []]

theorem clause68_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause68).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms68 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 0) (c := 1) (d := 2) (e := 9) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms68,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   clause32_holds S hbox hs,
   clause33_holds S hbox hs,
   clause34_holds S hbox hs,
   clause35_holds S hs,
   clause36_holds S hs,
   clause37_holds S hs,
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   clause57_holds S hs,
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 false (by decide) (by decide +kernel),
   clause68_holds S hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[11, 50, 32],⟨areaIndex (0,2,7),false,(509577/1000000)⟩⟩, .regular ⟨.polynomial 1,[8, 50, 19],⟨areaIndex (0,8,9),false,(508137/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[3, 34, 31],⟨areaIndex (4,5,7),false,(509577/1000000)⟩⟩, .regular ⟨.polynomial 3,[4, 34, 31],⟨areaIndex (4,5,8),false,(509577/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[62, 55, 60, 59, 17],⟨areaIndex (0,2,5),true,(19923/200000)⟩⟩, .regular ⟨.polynomial 5,[63, 35, 60, 48, 9],⟨areaIndex (0,2,9),true,(23583/250000)⟩⟩,
   .regular ⟨.polynomial 6,[61, 35, 1, 38, 7],⟨areaIndex (0,2,7),true,(3596/15625)⟩⟩, .regular ⟨.polynomial 7,[43, 36, 42, 39, 8],⟨areaIndex (2,3,7),true,(11069/100000)⟩⟩,
   .regular ⟨.polynomial 8,[44, 35, 42, 41, 10],⟨areaIndex (2,4,9),true,(102757/1000000)⟩⟩, .regular ⟨.polynomial 9,[60, 41, 59, 42, 20],⟨areaIndex (4,5,7),true,(114723/500000)⟩⟩,
   .regular ⟨.polynomial 10,[60, 1, 58, 42, 21],⟨areaIndex (4,7,9),true,(26433/250000)⟩⟩, .regular ⟨.polynomial 11,[46, 26, 39, 34, 11],⟨areaIndex (3,5,8),true,(31887/250000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(31887/250000)⟩, ⟨areaIndex (4,7,9),true,(26433/250000)⟩, ⟨areaIndex (4,5,7),true,(114723/500000)⟩,
   ⟨areaIndex (2,4,9),true,(102757/1000000)⟩, ⟨areaIndex (2,3,7),true,(11069/100000)⟩, ⟨areaIndex (0,2,7),true,(3596/15625)⟩,
   ⟨areaIndex (0,2,9),true,(23583/250000)⟩, ⟨areaIndex (0,2,5),true,(19923/200000)⟩, ⟨areaIndex (4,5,8),false,(509577/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(509577/1000000)⟩, ⟨areaIndex (0,8,9),false,(508137/1000000)⟩, ⟨areaIndex (0,2,7),false,(509577/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[52, 41, 50, 44, 9],⟨areaIndex (1,2,7),true,(101837/1000000)⟩⟩, .regular ⟨.polynomial 13,[65, 31, 62, 33, 11],⟨areaIndex (3,4,8),true,(51063/500000)⟩⟩,
   .regular ⟨.polynomial 14,[45, 29, 42, 32, 10],⟨areaIndex (2,8,9),true,(101837/1000000)⟩⟩, .regular ⟨.polynomial 15,[5, 73, 44, 72, 47, 71, 16],⟨areaIndex (0,1,7),true,(122313/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[49, 60, 45, 65, 48, 62, 13],⟨areaIndex (0,2,8),true,(194549/1000000)⟩⟩, .regular ⟨.polynomial 17,[71, 49, 64, 53, 70, 50, 28],⟨areaIndex (3,5,7),true,(70061/500000)⟩⟩,
   .regular ⟨.polynomial 18,[65, 9, 34, 73, 63, 50, 19],⟨areaIndex (0,7,9),true,(33791/250000)⟩⟩, .regular ⟨.polynomial 19,[74, 36, 51, 65, 69, 47, 18],⟨areaIndex (4,5,8),true,(194549/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[75, 34, 11, 64, 14, 39, 27],⟨areaIndex (2,7,8),true,(94157/1000000)⟩⟩, .regular ⟨.polynomial 21,[5, 74, 63],⟨areaIndex (0,1,3),true,(308313/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[33, 15, 54],⟨areaIndex (0,4,7),false,(558433/1000000)⟩⟩, .regular ⟨.polynomial 23,[34, 6, 72],⟨areaIndex (2,4,8),false,(148507/250000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(148507/250000)⟩, ⟨areaIndex (0,4,7),false,(558433/1000000)⟩, ⟨areaIndex (0,1,3),true,(308313/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(94157/1000000)⟩, ⟨areaIndex (4,5,8),true,(194549/1000000)⟩, ⟨areaIndex (0,7,9),true,(33791/250000)⟩,
   ⟨areaIndex (3,5,7),true,(70061/500000)⟩, ⟨areaIndex (0,2,8),true,(194549/1000000)⟩, ⟨areaIndex (0,1,7),true,(122313/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(101837/1000000)⟩, ⟨areaIndex (3,4,8),true,(51063/500000)⟩, ⟨areaIndex (1,2,7),true,(101837/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[76, 73, 10],⟨areaIndex (0,3,4),true,(144063/500000)⟩⟩, .regular ⟨.polynomial 25,[78, 6, 46],⟨areaIndex (0,3,9),true,(80291/250000)⟩⟩,
   .regular ⟨.polynomial 26,[13, 66, 58],⟨areaIndex (1,2,4),true,(287837/1000000)⟩⟩, .regular ⟨.polynomial 27,[19, 6, 49],⟨areaIndex (2,3,8),true,(297847/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[60, 7, 47],⟨areaIndex (2,4,8),true,(280157/1000000)⟩⟩, .regular ⟨.polynomial 29,[57, 14, 44],⟨areaIndex (2,5,9),true,(287837/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[20, 19, 46],⟨areaIndex (4,5,9),true,(214089/500000)⟩⟩, .regular ⟨.polynomial 31,[50, 20, 45],⟨areaIndex (4,8,9),true,(72933/250000)⟩⟩,
   .regular ⟨.polynomial 32,[65],⟨areaIndex (2,4,9),false,(153/500)⟩⟩, .regular ⟨.polynomial 33,[2],⟨areaIndex (2,5,9),false,(285911/500000)⟩⟩,
   .regular ⟨.polynomial 33,[4],⟨areaIndex (4,5,9),false,(712163/1000000)⟩⟩, .regular ⟨.polynomial 34,[61],⟨areaIndex (3,5,9),false,(787137/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(787137/1000000)⟩, ⟨areaIndex (4,5,9),false,(712163/1000000)⟩, ⟨areaIndex (2,5,9),false,(285911/500000)⟩,
   ⟨areaIndex (2,4,9),false,(153/500)⟩, ⟨areaIndex (4,8,9),true,(72933/250000)⟩, ⟨areaIndex (4,5,9),true,(214089/500000)⟩,
   ⟨areaIndex (2,5,9),true,(287837/1000000)⟩, ⟨areaIndex (2,4,8),true,(280157/1000000)⟩, ⟨areaIndex (2,3,8),true,(297847/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(287837/1000000)⟩, ⟨areaIndex (0,3,9),true,(80291/250000)⟩, ⟨areaIndex (0,3,4),true,(144063/500000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 35,[62],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 35,[72],⟨areaIndex (3,4,5),false,(153/500)⟩⟩,
   .regular ⟨.polynomial 36,[71],⟨areaIndex (2,3,4),false,(153/500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,3,4, false⟩,[50, 10, 88, 22, 14, 75],⟨areaIndex (3,4,8),true,(13007/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,0,9, false⟩,[50, 0, 89, 92, 14, 88],⟨areaIndex (0,8,9),true,(141607/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,2, false⟩,[18, 60, 85, 90, 99, 14, 28],⟨areaIndex (1,2,8),true,(126919/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[48, 59, 86, 88, 17, 68, 67],⟨areaIndex (3,4,8),true,(23829/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[46, 31, 80, 84, 86, 77, 13],⟨areaIndex (2,8,9),true,(147899/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[7, 32, 72, 16, 102, 22, 100],⟨areaIndex (0,1,8),true,(115077/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[46, 25, 73, 16, 6, 7],⟨areaIndex (3,4,8),false,(6843/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[22, 65, 25, 78, 80, 70, 66],⟨areaIndex (3,7,9),true,(122119/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,2,4, true⟩,[13, 62, 3, 75, 48, 38],⟨areaIndex (2,4,8),false,(578109/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(578109/1000000)⟩, ⟨areaIndex (3,7,9),true,(122119/1000000)⟩, ⟨areaIndex (3,4,8),false,(6843/25000)⟩,
   ⟨areaIndex (0,1,8),true,(115077/1000000)⟩, ⟨areaIndex (2,8,9),true,(147899/1000000)⟩, ⟨areaIndex (3,4,8),true,(23829/200000)⟩,
   ⟨areaIndex (1,2,8),true,(126919/1000000)⟩, ⟨areaIndex (0,8,9),true,(141607/1000000)⟩, ⟨areaIndex (3,4,8),true,(13007/125000)⟩,
   ⟨areaIndex (2,3,4),false,(153/500)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,5), 8,4,9, false⟩,[14, 63, 4, 76, 15, 13],⟨areaIndex (4,8,9),false,(530281/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,1,2, false⟩,[0, 63, 38, 68, 22, 7, 92],⟨areaIndex (1,2,7),true,(133933/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[94, 29],⟨areaIndex (0,2,4),true,(694007/1000000)⟩⟩, .regular ⟨.polynomial 38,[6, 100, 90],⟨areaIndex (0,1,4),true,(301077/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[104, 101, 9],⟨areaIndex (0,3,4),true,(61029/200000)⟩⟩, .regular ⟨.polynomial 40,[99, 12, 68],⟨areaIndex (0,5,9),true,(327607/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[4, 94, 86],⟨areaIndex (1,2,4),true,(319933/1000000)⟩⟩, .regular ⟨.polynomial 42,[83, 11, 70],⟨areaIndex (2,5,9),true,(333899/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[38, 9, 72],⟨areaIndex (3,5,9),true,(355241/1000000)⟩⟩, .regular ⟨.polynomial 44,[79, 10, 71],⟨areaIndex (3,8,9),true,(308119/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[116, 49, 7, 101, 62],⟨areaIndex (0,2,9),true,(47751/500000)⟩⟩, .regular ⟨.polynomial 8,[95, 3, 93, 92, 22],⟨areaIndex (2,4,9),true,(22951/200000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(22951/200000)⟩, ⟨areaIndex (0,2,9),true,(47751/500000)⟩, ⟨areaIndex (3,8,9),true,(308119/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(355241/1000000)⟩, ⟨areaIndex (2,5,9),true,(333899/1000000)⟩, ⟨areaIndex (1,2,4),true,(319933/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(327607/1000000)⟩, ⟨areaIndex (0,3,4),true,(61029/200000)⟩, ⟨areaIndex (0,1,4),true,(301077/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(694007/1000000)⟩, ⟨areaIndex (1,2,7),true,(133933/1000000)⟩, ⟨areaIndex (4,8,9),false,(530281/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 10,[110, 0, 108, 92, 71],⟨areaIndex (4,7,9),true,(109529/1000000)⟩⟩, .regular ⟨.polynomial 11,[96, 76, 89, 4, 27],⟨areaIndex (3,5,8),true,(85323/500000)⟩⟩,
   .regular ⟨.polynomial 45,[114, 101, 111, 103, 16],⟨areaIndex (0,1,8),true,(126391/1000000)⟩⟩, .regular ⟨.polynomial 46,[115, 43, 112, 1, 17],⟨areaIndex (0,5,8),true,(124079/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[116, 32, 113, 6, 18],⟨areaIndex (0,8,9),true,(203807/1000000)⟩⟩, .regular ⟨.polynomial 47,[82, 101, 87, 98, 3, 97, 17],⟨areaIndex (3,5,7),true,(31629/200000)⟩⟩,
   .regular ⟨.polynomial 48,[124, 46, 11, 2, 14, 94, 77],⟨areaIndex (1,5,8),true,(48657/500000)⟩⟩, .regular ⟨.polynomial 19,[16, 84, 99, 3, 117, 95, 66],⟨areaIndex (4,5,8),true,(100111/500000)⟩⟩,
   .regular ⟨.polynomial 49,[17, 84, 100, 14, 118, 12, 33],⟨areaIndex (0,2,7),true,(13211/50000)⟩⟩, .regular ⟨.polynomial 20,[18, 83, 9, 113, 10, 88, 76],⟨areaIndex (2,7,8),true,(95549/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[106, 87, 96, 0, 103, 92, 33],⟨areaIndex (4,7,8),true,(93099/1000000)⟩⟩, .regular ⟨.polynomial 51,[8, 120, 110],⟨areaIndex (0,1,4),true,(312391/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(312391/1000000)⟩, ⟨areaIndex (4,7,8),true,(93099/1000000)⟩, ⟨areaIndex (2,7,8),true,(95549/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(13211/50000)⟩, ⟨areaIndex (4,5,8),true,(100111/500000)⟩, ⟨areaIndex (1,5,8),true,(48657/500000)⟩,
   ⟨areaIndex (3,5,7),true,(31629/200000)⟩, ⟨areaIndex (0,8,9),true,(203807/1000000)⟩, ⟨areaIndex (0,5,8),true,(124079/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(126391/1000000)⟩, ⟨areaIndex (3,5,8),true,(85323/500000)⟩, ⟨areaIndex (4,7,9),true,(109529/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 52,[121, 116, 1],⟨areaIndex (0,4,7),true,(279099/1000000)⟩⟩, .regular ⟨.polynomial 53,[9, 8, 88],⟨areaIndex (0,5,9),true,(210443/500000)⟩⟩,
   .regular ⟨.polynomial 28,[106, 4, 3],⟨areaIndex (2,4,8),true,(17603/62500)⟩⟩, .regular ⟨.polynomial 54,[103, 5, 92],⟨areaIndex (2,5,7),true,(281549/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[66, 15, 92],⟨areaIndex (4,5,9),true,(17279/40000)⟩⟩, .regular ⟨.polynomial 31,[6, 16, 91],⟨areaIndex (4,8,9),true,(73907/250000)⟩⟩,
   .regular ⟨.polynomial 33,[1],⟨areaIndex (2,5,9),false,(22721/40000)⟩⟩, .regular ⟨.polynomial 33,[23],⟨areaIndex (4,5,9),false,(666101/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,0,2, true⟩,[91, 112, 7, 11, 91],⟨areaIndex (0,2,7),false,(254739/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,4,5, false⟩,[92, 113, 8, 12, 132, 114],⟨areaIndex (4,5,7),true,(57381/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,4,9, true⟩,[93, 114, 9, 13, 130, 22],⟨areaIndex (4,7,9),true,(54771/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[90, 5, 18, 132, 141, 28, 126],⟨areaIndex (1,2,8),true,(145549/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(145549/1000000)⟩, ⟨areaIndex (4,7,9),true,(54771/500000)⟩, ⟨areaIndex (4,5,7),true,(57381/250000)⟩,
   ⟨areaIndex (0,2,7),false,(254739/500000)⟩, ⟨areaIndex (4,5,9),false,(666101/1000000)⟩, ⟨areaIndex (2,5,9),false,(22721/40000)⟩,
   ⟨areaIndex (4,8,9),true,(73907/250000)⟩, ⟨areaIndex (4,5,9),true,(17279/40000)⟩, ⟨areaIndex (2,5,7),true,(281549/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(17603/62500)⟩, ⟨areaIndex (0,5,9),true,(210443/500000)⟩, ⟨areaIndex (0,4,7),true,(279099/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,4), 8,2,4, true⟩,[91, 6, 19, 133, 95, 24],⟨areaIndex (2,4,8),false,(572159/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[91, 102, 129, 21, 32, 111, 110],⟨areaIndex (3,4,8),true,(60713/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[89, 24, 19, 127, 129, 120, 30],⟨areaIndex (2,8,9),true,(80439/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[2, 16, 17, 119, 121, 111, 29],⟨areaIndex (3,7,9),true,(25593/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,4,9, false⟩,[9, 103, 1, 116, 55, 8],⟨areaIndex (4,8,9),false,(249043/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,4,5, true⟩,[9, 105, 6, 7, 9],⟨areaIndex (4,5,7),false,(463559/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,1,2, false⟩,[1, 104, 7, 19, 35, 6, 133],⟨areaIndex (1,2,7),true,(9183/62500)⟩⟩, .regular ⟨.polynomial 37,[135, 21],⟨areaIndex (0,2,4),true,(695399/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[144, 141, 6],⟨areaIndex (0,3,4),true,(153713/500000)⟩⟩, .regular ⟨.polynomial 41,[2, 133, 125],⟨areaIndex (1,2,4),true,(5202/15625)⟩⟩,
   .regular ⟨.polynomial 42,[122, 7, 109],⟨areaIndex (2,5,9),true,(173439/500000)⟩⟩, .regular ⟨.polynomial 43,[29, 7, 111],⟨areaIndex (3,5,9),true,(37911/100000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(37911/100000)⟩, ⟨areaIndex (2,5,9),true,(173439/500000)⟩, ⟨areaIndex (1,2,4),true,(5202/15625)⟩,
   ⟨areaIndex (0,3,4),true,(153713/500000)⟩, ⟨areaIndex (0,2,4),true,(695399/1000000)⟩, ⟨areaIndex (1,2,7),true,(9183/62500)⟩,
   ⟨areaIndex (4,5,7),false,(463559/1000000)⟩, ⟨areaIndex (4,8,9),false,(249043/500000)⟩, ⟨areaIndex (3,7,9),true,(25593/200000)⟩,
   ⟨areaIndex (2,8,9),true,(80439/500000)⟩, ⟨areaIndex (3,4,8),true,(60713/500000)⟩, ⟨areaIndex (2,4,8),false,(572159/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 44,[118, 8, 110],⟨areaIndex (3,8,9),true,(62793/200000)⟩⟩, .regular ⟨.polynomial 55,[26, 14, 111],⟨areaIndex (4,8,9),true,(295641/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[134, 3, 132, 131, 61],⟨areaIndex (2,4,9),true,(2329/20000)⟩⟩, .regular ⟨.polynomial 10,[26, 0, 147, 131, 110],⟨areaIndex (4,7,9),true,(55039/500000)⟩⟩,
   .regular ⟨.polynomial 11,[135, 115, 128, 4, 21],⟨areaIndex (3,5,8),true,(35139/200000)⟩⟩, .regular ⟨.polynomial 46,[153, 33, 150, 0, 55],⟨areaIndex (0,5,8),true,(63861/500000)⟩⟩,
   .regular ⟨.polynomial 13,[154, 4, 151, 5, 56],⟨areaIndex (0,8,9),true,(207121/1000000)⟩⟩, .regular ⟨.polynomial 16,[136, 147, 27, 152, 135, 1, 13],⟨areaIndex (0,2,8),true,(11067/50000)⟩⟩,
   .regular ⟨.polynomial 47,[121, 140, 126, 137, 3, 136, 19],⟨areaIndex (3,5,7),true,(16061/100000)⟩⟩, .regular ⟨.polynomial 48,[163, 37, 11, 3, 33, 133, 116],⟨areaIndex (1,5,8),true,(102311/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[14, 123, 138, 4, 33, 134, 25],⟨areaIndex (4,5,8),true,(100599/500000)⟩⟩, .regular ⟨.polynomial 49,[15, 123, 139, 33, 34, 12, 27],⟨areaIndex (0,2,7),true,(301197/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(301197/1000000)⟩, ⟨areaIndex (4,5,8),true,(100599/500000)⟩, ⟨areaIndex (1,5,8),true,(102311/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(16061/100000)⟩, ⟨areaIndex (0,2,8),true,(11067/50000)⟩, ⟨areaIndex (0,8,9),true,(207121/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(63861/500000)⟩, ⟨areaIndex (3,5,8),true,(35139/200000)⟩, ⟨areaIndex (4,7,9),true,(55039/500000)⟩,
   ⟨areaIndex (2,4,9),true,(2329/20000)⟩, ⟨areaIndex (4,8,9),true,(295641/1000000)⟩, ⟨areaIndex (3,8,9),true,(62793/200000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 56,[140, 123, 37, 13, 33, 124, 28],⟨areaIndex (2,7,8),true,(100789/1000000)⟩⟩, .regular ⟨.polynomial 50,[145, 126, 135, 0, 142, 131, 72],⟨areaIndex (4,7,8),true,(23409/250000)⟩⟩,
   .regular ⟨.polynomial 23,[121, 6, 159],⟨areaIndex (2,4,8),false,(567237/1000000)⟩⟩, .regular ⟨.polynomial 52,[160, 155, 1],⟨areaIndex (0,4,7),true,(69909/250000)⟩⟩,
   .regular ⟨.polynomial 53,[10, 9, 127],⟨areaIndex (0,5,9),true,(427843/1000000)⟩⟩, .regular ⟨.polynomial 28,[145, 4, 3],⟨areaIndex (2,4,8),true,(11497/40000)⟩⟩,
   .regular ⟨.polynomial 54,[142, 5, 131],⟨areaIndex (2,5,7),true,(286789/1000000)⟩⟩, .regular ⟨.polynomial 30,[33, 15, 131],⟨areaIndex (4,5,9),true,(216301/500000)⟩⟩,
   .regular ⟨.polynomial 31,[6, 16, 130],⟨areaIndex (4,8,9),true,(148357/500000)⟩⟩, .regular ⟨.polynomial 33,[1],⟨areaIndex (2,5,9),false,(283699/500000)⟩⟩,
   .regular ⟨.polynomial 33,[23],⟨areaIndex (4,5,9),false,(326561/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,0,2, true⟩,[130, 151, 7, 11, 130],⟨areaIndex (0,2,7),false,(508941/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,2,7),false,(508941/1000000)⟩, ⟨areaIndex (4,5,9),false,(326561/500000)⟩, ⟨areaIndex (2,5,9),false,(283699/500000)⟩,
   ⟨areaIndex (4,8,9),true,(148357/500000)⟩, ⟨areaIndex (4,5,9),true,(216301/500000)⟩, ⟨areaIndex (2,5,7),true,(286789/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(11497/40000)⟩, ⟨areaIndex (0,5,9),true,(427843/1000000)⟩, ⟨areaIndex (0,4,7),true,(69909/250000)⟩,
   ⟨areaIndex (2,4,8),false,(567237/1000000)⟩, ⟨areaIndex (4,7,8),true,(23409/250000)⟩, ⟨areaIndex (2,7,8),true,(100789/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,4), 7,4,5, false⟩,[131, 152, 8, 12, 171, 153],⟨areaIndex (4,5,7),true,(229947/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,4,9, true⟩,[132, 153, 9, 13, 169, 22],⟨areaIndex (4,7,9),true,(110149/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[129, 5, 19, 171, 180, 28, 165],⟨areaIndex (1,2,8),true,(149461/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[129, 140, 167, 21, 30, 149, 148],⟨areaIndex (3,4,8),true,(30433/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[127, 23, 18, 165, 167, 158, 29],⟨areaIndex (2,8,9),true,(32907/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[14, 15, 16, 157, 159, 149, 28],⟨areaIndex (3,7,9),true,(129227/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,4,9, false⟩,[8, 141, 1, 154, 93, 7],⟨areaIndex (4,8,9),false,(61147/125000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,4,5, true⟩,[8, 143, 5, 6, 8],⟨areaIndex (4,5,7),false,(449973/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,1,2, false⟩,[1, 142, 6, 18, 34, 5, 171],⟨areaIndex (1,2,7),true,(151327/1000000)⟩⟩, .regular ⟨.polynomial 37,[173, 20],⟨areaIndex (0,2,4),true,(700639/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[182, 179, 6],⟨areaIndex (0,3,4),true,(76933/250000)⟩⟩, .regular ⟨.polynomial 41,[2, 171, 163],⟨areaIndex (1,2,4),true,(337327/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(337327/1000000)⟩, ⟨areaIndex (0,3,4),true,(76933/250000)⟩, ⟨areaIndex (0,2,4),true,(700639/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(151327/1000000)⟩, ⟨areaIndex (4,5,7),false,(449973/1000000)⟩, ⟨areaIndex (4,8,9),false,(61147/125000)⟩,
   ⟨areaIndex (3,7,9),true,(129227/1000000)⟩, ⟨areaIndex (2,8,9),true,(32907/200000)⟩, ⟨areaIndex (3,4,8),true,(30433/250000)⟩,
   ⟨areaIndex (1,2,8),true,(149461/1000000)⟩, ⟨areaIndex (4,7,9),true,(110149/1000000)⟩, ⟨areaIndex (4,5,7),true,(229947/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 42,[160, 7, 147],⟨areaIndex (2,5,9),true,(70107/200000)⟩⟩, .regular ⟨.polynomial 43,[28, 7, 149],⟨areaIndex (3,5,9),true,(382837/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[156, 8, 148],⟨areaIndex (3,8,9),true,(315227/1000000)⟩⟩, .regular ⟨.polynomial 55,[25, 13, 149],⟨areaIndex (4,8,9),true,(59357/200000)⟩⟩,
   .regular ⟨.polynomial 8,[172, 3, 170, 169, 99],⟨areaIndex (2,4,9),true,(116927/1000000)⟩⟩, .regular ⟨.polynomial 10,[25, 0, 185, 169, 148],⟨areaIndex (4,7,9),true,(110301/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[173, 153, 166, 4, 20],⟨areaIndex (3,5,8),true,(353/2000)⟩⟩, .regular ⟨.polynomial 46,[191, 32, 188, 0, 93],⟨areaIndex (0,5,8),true,(128327/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[192, 4, 189, 5, 94],⟨areaIndex (0,8,9),true,(207939/1000000)⟩⟩, .regular ⟨.polynomial 16,[174, 185, 26, 190, 173, 1, 13],⟨areaIndex (0,2,8),true,(229231/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[159, 178, 164, 175, 3, 174, 31],⟨areaIndex (3,5,7),true,(20267/125000)⟩⟩, .regular ⟨.polynomial 48,[201, 36, 11, 3, 71, 171, 154],⟨areaIndex (1,5,8),true,(103283/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(103283/1000000)⟩, ⟨areaIndex (3,5,7),true,(20267/125000)⟩, ⟨areaIndex (0,2,8),true,(229231/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(207939/1000000)⟩, ⟨areaIndex (0,5,8),true,(128327/1000000)⟩, ⟨areaIndex (3,5,8),true,(353/2000)⟩,
   ⟨areaIndex (4,7,9),true,(110301/1000000)⟩, ⟨areaIndex (2,4,9),true,(116927/1000000)⟩, ⟨areaIndex (4,8,9),true,(59357/200000)⟩,
   ⟨areaIndex (3,8,9),true,(315227/1000000)⟩, ⟨areaIndex (3,5,9),true,(382837/1000000)⟩, ⟨areaIndex (2,5,9),true,(70107/200000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 19,[14, 161, 176, 4, 32, 172, 24],⟨areaIndex (4,5,8),true,(202577/1000000)⟩⟩, .regular ⟨.polynomial 49,[15, 161, 177, 32, 33, 12, 26],⟨areaIndex (0,2,7),true,(31077/100000)⟩⟩,
   .regular ⟨.polynomial 56,[178, 161, 36, 13, 32, 162, 27],⟨areaIndex (2,7,8),true,(13053/125000)⟩⟩, .regular ⟨.polynomial 50,[183, 164, 173, 0, 180, 169, 110],⟨areaIndex (4,7,8),true,(94009/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[159, 2, 180],⟨areaIndex (0,4,7),false,(477807/1000000)⟩⟩, .regular ⟨.polynomial 23,[160, 7, 198],⟨areaIndex (2,4,8),false,(279673/500000)⟩⟩,
   .regular ⟨.polynomial 52,[199, 194, 2],⟨areaIndex (0,4,7),true,(280009/1000000)⟩⟩, .regular ⟨.polynomial 53,[11, 10, 166],⟨areaIndex (0,5,9),true,(214633/500000)⟩⟩,
   .regular ⟨.polynomial 28,[184, 5, 4],⟨areaIndex (2,4,8),true,(291433/1000000)⟩⟩, .regular ⟨.polynomial 54,[181, 6, 170],⟨areaIndex (2,5,7),true,(36303/125000)⟩⟩,
   .regular ⟨.polynomial 30,[33, 16, 170],⟨areaIndex (4,5,9),true,(13539/31250)⟩⟩, .regular ⟨.polynomial 33,[0],⟨areaIndex (2,5,9),false,(17711/31250)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(17711/31250)⟩, ⟨areaIndex (4,5,9),true,(13539/31250)⟩, ⟨areaIndex (2,5,7),true,(36303/125000)⟩,
   ⟨areaIndex (2,4,8),true,(291433/1000000)⟩, ⟨areaIndex (0,5,9),true,(214633/500000)⟩, ⟨areaIndex (0,4,7),true,(280009/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(279673/500000)⟩, ⟨areaIndex (0,4,7),false,(477807/1000000)⟩, ⟨areaIndex (4,7,8),true,(94009/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(13053/125000)⟩, ⟨areaIndex (0,2,7),true,(31077/100000)⟩, ⟨areaIndex (4,5,8),true,(202577/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 33,[23],⟨areaIndex (4,5,9),false,(129893/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,0,2, true⟩,[168, 189, 6, 11, 168],⟨areaIndex (0,2,7),false,(63571/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,4,5, false⟩,[169, 190, 7, 12, 209, 191],⟨areaIndex (4,5,7),true,(230241/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,4,9, true⟩,[170, 191, 8, 13, 207, 22],⟨areaIndex (4,7,9),true,(2207/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,1,2, false⟩,[11, 12, 204, 209, 218, 28, 31],⟨areaIndex (1,2,8),true,(37977/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[167, 178, 205, 21, 30, 187, 186],⟨areaIndex (3,4,8),true,(121773/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[165, 23, 18, 203, 205, 196, 29],⟨areaIndex (2,8,9),true,(33113/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[13, 15, 16, 195, 197, 187, 28],⟨areaIndex (3,7,9),true,(32487/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,4,9, false⟩,[8, 179, 1, 192, 131, 7],⟨areaIndex (4,8,9),false,(486533/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,4,5, true⟩,[8, 181, 5, 6, 8],⟨areaIndex (4,5,7),false,(89223/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,1,2, false⟩,[1, 180, 6, 18, 34, 5, 209],⟨areaIndex (1,2,7),true,(153063/1000000)⟩⟩, .regular ⟨.polynomial 37,[211, 20],⟨areaIndex (0,2,4),true,(352137/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(352137/500000)⟩, ⟨areaIndex (1,2,7),true,(153063/1000000)⟩, ⟨areaIndex (4,5,7),false,(89223/200000)⟩,
   ⟨areaIndex (4,8,9),false,(486533/1000000)⟩, ⟨areaIndex (3,7,9),true,(32487/250000)⟩, ⟨areaIndex (2,8,9),true,(33113/200000)⟩,
   ⟨areaIndex (3,4,8),true,(121773/1000000)⟩, ⟨areaIndex (1,2,8),true,(37977/250000)⟩, ⟨areaIndex (4,7,9),true,(2207/20000)⟩,
   ⟨areaIndex (4,5,7),true,(230241/1000000)⟩, ⟨areaIndex (0,2,7),false,(63571/125000)⟩, ⟨areaIndex (4,5,9),false,(129893/200000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 39,[220, 217, 6],⟨areaIndex (0,3,4),true,(307773/1000000)⟩⟩, .regular ⟨.polynomial 41,[2, 209, 201],⟨areaIndex (1,2,4),true,(339063/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[198, 7, 185],⟨areaIndex (2,5,9),true,(70313/200000)⟩⟩, .regular ⟨.polynomial 43,[28, 7, 187],⟨areaIndex (3,5,9),true,(96271/250000)⟩⟩,
   .regular ⟨.polynomial 44,[194, 8, 186],⟨areaIndex (3,8,9),true,(78987/250000)⟩⟩, .regular ⟨.polynomial 55,[25, 13, 187],⟨areaIndex (4,8,9),true,(297359/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[210, 3, 208, 207, 137],⟨areaIndex (2,4,9),true,(58531/500000)⟩⟩, .regular ⟨.polynomial 10,[24, 0, 223, 207, 186],⟨areaIndex (4,7,9),true,(110393/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[211, 191, 204, 4, 20],⟨areaIndex (3,5,8),true,(17707/100000)⟩⟩, .regular ⟨.polynomial 46,[229, 32, 226, 0, 131],⟨areaIndex (0,5,8),true,(12899/100000)⟩⟩,
   .regular ⟨.polynomial 13,[230, 4, 227, 5, 132],⟨areaIndex (0,8,9),true,(208379/1000000)⟩⟩, .regular ⟨.polynomial 16,[212, 223, 25, 228, 211, 1, 13],⟨areaIndex (0,2,8),true,(232109/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(232109/1000000)⟩, ⟨areaIndex (0,8,9),true,(208379/1000000)⟩, ⟨areaIndex (0,5,8),true,(12899/100000)⟩,
   ⟨areaIndex (3,5,8),true,(17707/100000)⟩, ⟨areaIndex (4,7,9),true,(110393/1000000)⟩, ⟨areaIndex (2,4,9),true,(58531/500000)⟩,
   ⟨areaIndex (4,8,9),true,(297359/1000000)⟩, ⟨areaIndex (3,8,9),true,(78987/250000)⟩, ⟨areaIndex (3,5,9),true,(96271/250000)⟩,
   ⟨areaIndex (2,5,9),true,(70313/200000)⟩, ⟨areaIndex (1,2,4),true,(339063/1000000)⟩, ⟨areaIndex (0,3,4),true,(307773/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 47,[197, 216, 202, 213, 3, 212, 30],⟨areaIndex (3,5,7),true,(82259/500000)⟩⟩, .regular ⟨.polynomial 48,[239, 36, 11, 3, 109, 209, 192],⟨areaIndex (1,5,8),true,(1624/15625)⟩⟩,
   .regular ⟨.polynomial 19,[14, 199, 214, 4, 31, 210, 24],⟨areaIndex (4,5,8),true,(10179/50000)⟩⟩, .regular ⟨.polynomial 49,[15, 199, 215, 31, 32, 12, 26],⟨areaIndex (0,2,7),true,(31389/100000)⟩⟩,
   .regular ⟨.polynomial 56,[216, 199, 36, 13, 31, 200, 27],⟨areaIndex (2,7,8),true,(105937/1000000)⟩⟩, .regular ⟨.polynomial 50,[221, 202, 211, 0, 218, 207, 148],⟨areaIndex (4,7,8),true,(23541/250000)⟩⟩,
   .regular ⟨.polynomial 22,[197, 2, 218],⟨areaIndex (0,4,7),false,(474687/1000000)⟩⟩, .regular ⟨.polynomial 23,[198, 7, 236],⟨areaIndex (2,4,8),false,(139117/250000)⟩⟩,
   .regular ⟨.polynomial 52,[237, 232, 2],⟨areaIndex (0,4,7),true,(70041/250000)⟩⟩, .regular ⟨.polynomial 53,[11, 10, 204],⟨areaIndex (0,5,9),true,(430369/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[222, 5, 4],⟨areaIndex (2,4,8),true,(293101/1000000)⟩⟩, .regular ⟨.polynomial 54,[219, 6, 208],⟨areaIndex (2,5,7),true,(291937/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(291937/1000000)⟩, ⟨areaIndex (2,4,8),true,(293101/1000000)⟩, ⟨areaIndex (0,5,9),true,(430369/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(70041/250000)⟩, ⟨areaIndex (2,4,8),false,(139117/250000)⟩, ⟨areaIndex (0,4,7),false,(474687/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(23541/250000)⟩, ⟨areaIndex (2,7,8),true,(105937/1000000)⟩, ⟨areaIndex (0,2,7),true,(31389/100000)⟩,
   ⟨areaIndex (4,5,8),true,(10179/50000)⟩, ⟨areaIndex (1,5,8),true,(1624/15625)⟩, ⟨areaIndex (3,5,7),true,(82259/500000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 30,[33, 16, 208],⟨areaIndex (4,5,9),true,(216817/500000)⟩⟩, .regular ⟨.polynomial 33,[0],⟨areaIndex (2,5,9),false,(283183/500000)⟩⟩,
   .regular ⟨.polynomial 33,[23],⟨areaIndex (4,5,9),false,(129687/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,0,2, true⟩,[206, 227, 6, 11, 206],⟨areaIndex (0,2,7),false,(508413/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,4,5, false⟩,[207, 228, 7, 12, 247, 229],⟨areaIndex (4,5,7),true,(230363/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,4,9, true⟩,[208, 229, 8, 13, 245, 22],⟨areaIndex (4,7,9),true,(55207/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,1,2, false⟩,[11, 12, 242, 247, 256, 28, 31],⟨areaIndex (1,2,8),true,(6119/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[205, 216, 243, 21, 30, 225, 224],⟨areaIndex (3,4,8),true,(60889/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[203, 23, 18, 241, 243, 234, 29],⟨areaIndex (2,8,9),true,(33171/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[13, 15, 16, 233, 235, 225, 28],⟨areaIndex (3,7,9),true,(6513/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,4,9, false⟩,[8, 217, 1, 230, 169, 7],⟨areaIndex (4,8,9),false,(48573/100000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,4,5, true⟩,[8, 219, 5, 6, 8],⟨areaIndex (4,5,7),false,(445021/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(445021/1000000)⟩, ⟨areaIndex (4,8,9),false,(48573/100000)⟩, ⟨areaIndex (3,7,9),true,(6513/50000)⟩,
   ⟨areaIndex (2,8,9),true,(33171/200000)⟩, ⟨areaIndex (3,4,8),true,(60889/500000)⟩, ⟨areaIndex (1,2,8),true,(6119/40000)⟩,
   ⟨areaIndex (4,7,9),true,(55207/500000)⟩, ⟨areaIndex (4,5,7),true,(230363/1000000)⟩, ⟨areaIndex (0,2,7),false,(508413/1000000)⟩,
   ⟨areaIndex (4,5,9),false,(129687/200000)⟩, ⟨areaIndex (2,5,9),false,(283183/500000)⟩, ⟨areaIndex (4,5,9),true,(216817/500000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(4,8,9), 7,1,2, false⟩,[1, 218, 6, 18, 34, 5, 247],⟨areaIndex (1,2,7),true,(30749/200000)⟩⟩, .regular ⟨.polynomial 37,[249, 20],⟨areaIndex (0,2,4),true,(705787/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[20, 223],⟨areaIndex (2,4,5),true,(347007/500000)⟩⟩, .regular ⟨.polynomial 39,[259, 256, 7],⟨areaIndex (0,3,4),true,(153889/500000)⟩⟩,
   .regular ⟨.polynomial 41,[3, 248, 240],⟨areaIndex (1,2,4),true,(67949/200000)⟩⟩, .regular ⟨.polynomial 42,[237, 8, 224],⟨areaIndex (2,5,9),true,(70371/200000)⟩⟩,
   .regular ⟨.polynomial 43,[29, 8, 226],⟨areaIndex (3,5,9),true,(193889/500000)⟩⟩, .regular ⟨.polynomial 44,[233, 9, 225],⟨areaIndex (3,8,9),true,(15813/50000)⟩⟩,
   .regular ⟨.polynomial 55,[26, 14, 226],⟨areaIndex (4,8,9),true,(148789/500000)⟩⟩, .regular ⟨.polynomial 8,[249, 3, 247, 6, 176],⟨areaIndex (2,4,9),true,(117101/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[265, 246, 25, 7, 225],⟨areaIndex (4,5,7),true,(230367/1000000)⟩⟩, .regular ⟨.polynomial 10,[26, 1, 263, 247, 226],⟨areaIndex (4,7,9),true,(55213/500000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(55213/500000)⟩, ⟨areaIndex (4,5,7),true,(230367/1000000)⟩, ⟨areaIndex (2,4,9),true,(117101/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(148789/500000)⟩, ⟨areaIndex (3,8,9),true,(15813/50000)⟩, ⟨areaIndex (3,5,9),true,(193889/500000)⟩,
   ⟨areaIndex (2,5,9),true,(70371/200000)⟩, ⟨areaIndex (1,2,4),true,(67949/200000)⟩, ⟨areaIndex (0,3,4),true,(153889/500000)⟩,
   ⟨areaIndex (2,4,5),true,(347007/500000)⟩, ⟨areaIndex (0,2,4),true,(705787/1000000)⟩, ⟨areaIndex (1,2,7),true,(30749/200000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 11,[251, 231, 244, 5, 22],⟨areaIndex (3,5,8),true,(177633/1000000)⟩⟩, .regular ⟨.polynomial 46,[269, 34, 266, 0, 171],⟨areaIndex (0,5,8),true,(64761/500000)⟩⟩,
   .regular ⟨.polynomial 13,[270, 5, 267, 6, 172],⟨areaIndex (0,8,9),true,(208559/1000000)⟩⟩, .regular ⟨.polynomial 16,[12, 263, 27, 268, 251, 1, 15],⟨areaIndex (0,2,8),true,(23311/100000)⟩⟩,
   .regular ⟨.polynomial 58,[9, 21, 10, 261, 254, 38, 183],⟨areaIndex (1,8,9),true,(184293/1000000)⟩⟩, .regular ⟨.polynomial 47,[238, 257, 243, 14, 4, 253, 33],⟨areaIndex (3,5,7),true,(33093/200000)⟩⟩,
   .regular ⟨.polynomial 48,[280, 39, 13, 4, 150, 250, 233],⟨areaIndex (1,5,8),true,(52173/500000)⟩⟩, .regular ⟨.polynomial 19,[17, 240, 255, 5, 34, 251, 27],⟨areaIndex (4,5,8),true,(51011/250000)⟩⟩,
   .regular ⟨.polynomial 49,[18, 240, 256, 34, 35, 14, 29],⟨areaIndex (0,2,7),true,(314973/1000000)⟩⟩, .regular ⟨.polynomial 56,[257, 240, 39, 15, 34, 241, 30],⟨areaIndex (2,7,8),true,(10647/100000)⟩⟩,
   .regular ⟨.polynomial 50,[262, 243, 252, 0, 19, 248, 189],⟨areaIndex (4,7,8),true,(4711/50000)⟩⟩, .regular ⟨.polynomial 22,[238, 2, 259],⟨areaIndex (0,4,7),false,(118401/250000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,4,7),false,(118401/250000)⟩, ⟨areaIndex (4,7,8),true,(4711/50000)⟩, ⟨areaIndex (2,7,8),true,(10647/100000)⟩,
   ⟨areaIndex (0,2,7),true,(314973/1000000)⟩, ⟨areaIndex (4,5,8),true,(51011/250000)⟩, ⟨areaIndex (1,5,8),true,(52173/500000)⟩,
   ⟨areaIndex (3,5,7),true,(33093/200000)⟩, ⟨areaIndex (1,8,9),true,(184293/1000000)⟩, ⟨areaIndex (0,2,8),true,(23311/100000)⟩,
   ⟨areaIndex (0,8,9),true,(208559/1000000)⟩, ⟨areaIndex (0,5,8),true,(64761/500000)⟩, ⟨areaIndex (3,5,8),true,(177633/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 23,[239, 8, 277],⟨areaIndex (2,4,8),false,(555467/1000000)⟩⟩, .regular ⟨.polynomial 52,[278, 273, 2],⟨areaIndex (0,4,7),true,(14011/50000)⟩⟩,
   .regular ⟨.polynomial 53,[12, 11, 245],⟨areaIndex (0,5,9),true,(431081/1000000)⟩⟩, .regular ⟨.polynomial 59,[8, 10, 246],⟨areaIndex (1,5,9),true,(381639/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[264, 6, 5],⟨areaIndex (2,4,8),true,(29369/100000)⟩⟩, .regular ⟨.polynomial 54,[261, 7, 250],⟨areaIndex (2,5,7),true,(29247/100000)⟩⟩,
   .regular ⟨.polynomial 30,[19, 18, 250],⟨areaIndex (4,5,9),true,(433793/1000000)⟩⟩, .regular ⟨.polynomial 32,[28],⟨areaIndex (2,4,9),false,(152993/500000)⟩⟩,
   .regular ⟨.polynomial 33,[1],⟨areaIndex (2,5,9),false,(566207/1000000)⟩⟩, .regular ⟨.polynomial 33,[27],⟨areaIndex (4,5,9),false,(129629/200000)⟩⟩,
   .regular ⟨.polynomial 36,[31],⟨areaIndex (2,3,4),false,(152993/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,0,2, true⟩,[250, 271, 9, 14, 250],⟨areaIndex (0,2,7),false,(508357/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,2,7),false,(508357/1000000)⟩, ⟨areaIndex (2,3,4),false,(152993/500000)⟩, ⟨areaIndex (4,5,9),false,(129629/200000)⟩,
   ⟨areaIndex (2,5,9),false,(566207/1000000)⟩, ⟨areaIndex (2,4,9),false,(152993/500000)⟩, ⟨areaIndex (4,5,9),true,(433793/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(29247/100000)⟩, ⟨areaIndex (2,4,8),true,(29369/100000)⟩, ⟨areaIndex (1,5,9),true,(381639/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(431081/1000000)⟩, ⟨areaIndex (0,4,7),true,(14011/50000)⟩, ⟨areaIndex (2,4,8),false,(555467/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,4), 7,4,5, false⟩,[251, 272, 10, 15, 291, 33],⟨areaIndex (4,5,7),true,(230411/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,4,9, true⟩,[252, 273, 11, 16, 289, 27],⟨areaIndex (4,7,9),true,(110433/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,1,2, false⟩,[14, 15, 286, 291, 300, 33, 37],⟨areaIndex (1,2,8),true,(7669/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[249, 260, 287, 25, 35, 269, 268],⟨areaIndex (3,4,8),true,(121779/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[247, 27, 21, 285, 287, 278, 34],⟨areaIndex (2,8,9),true,(165937/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[246, 21, 273, 12, 6, 207],⟨areaIndex (3,4,8),false,(68429/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[17, 19, 20, 278, 280, 270, 34],⟨areaIndex (3,7,9),true,(130379/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,4,9, false⟩,[10, 262, 2, 275, 11, 9],⟨areaIndex (4,8,9),false,(485487/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,4,5, true⟩,[10, 264, 6, 7, 10],⟨areaIndex (4,5,7),false,(55589/125000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,1,2, false⟩,[1, 263, 7, 22, 40, 6, 292],⟨areaIndex (1,2,7),true,(154001/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[294, 24],⟨areaIndex (0,2,4),true,(8829/12500)⟩⟩, .regular ⟨.polynomial 57,[24, 268],⟨areaIndex (2,4,5),true,(69407/100000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(69407/100000)⟩, ⟨areaIndex (0,2,4),true,(8829/12500)⟩, ⟨areaIndex (1,2,7),true,(154001/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(55589/125000)⟩, ⟨areaIndex (4,8,9),false,(485487/1000000)⟩, ⟨areaIndex (3,7,9),true,(130379/1000000)⟩,
   ⟨areaIndex (3,4,8),false,(68429/250000)⟩, ⟨areaIndex (2,8,9),true,(165937/1000000)⟩, ⟨areaIndex (3,4,8),true,(121779/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(7669/50000)⟩, ⟨areaIndex (4,7,9),true,(110433/1000000)⟩, ⟨areaIndex (4,5,7),true,(230411/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 39,[304, 301, 8],⟨areaIndex (0,3,4),true,(307779/1000000)⟩⟩, .regular ⟨.polynomial 41,[3, 293, 285],⟨areaIndex (1,2,4),true,(340001/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[282, 9, 269],⟨areaIndex (2,5,9),true,(351937/1000000)⟩⟩, .regular ⟨.polynomial 43,[33, 8, 271],⟨areaIndex (3,5,9),true,(97211/250000)⟩⟩,
   .regular ⟨.polynomial 44,[278, 9, 270],⟨areaIndex (3,8,9),true,(316379/1000000)⟩⟩, .regular ⟨.polynomial 55,[30, 15, 271],⟨areaIndex (4,8,9),true,(297653/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[294, 3, 292, 6, 221],⟨areaIndex (2,4,9),true,(117117/1000000)⟩⟩, .regular ⟨.polynomial 9,[310, 291, 29, 7, 270],⟨areaIndex (4,5,7),true,(230429/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[30, 1, 308, 292, 271],⟨areaIndex (4,7,9),true,(110439/1000000)⟩⟩, .regular ⟨.polynomial 11,[296, 276, 289, 5, 24],⟨areaIndex (3,5,8),true,(88929/500000)⟩⟩,
   .regular ⟨.polynomial 45,[314, 301, 311, 303, 16],⟨areaIndex (0,1,8),true,(126393/1000000)⟩⟩, .regular ⟨.polynomial 46,[315, 39, 312, 1, 17],⟨areaIndex (0,5,8),true,(64879/500000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(64879/500000)⟩, ⟨areaIndex (0,1,8),true,(126393/1000000)⟩, ⟨areaIndex (3,5,8),true,(88929/500000)⟩,
   ⟨areaIndex (4,7,9),true,(110439/1000000)⟩, ⟨areaIndex (4,5,7),true,(230429/1000000)⟩, ⟨areaIndex (2,4,9),true,(117117/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(297653/1000000)⟩, ⟨areaIndex (3,8,9),true,(316379/1000000)⟩, ⟨areaIndex (3,5,9),true,(97211/250000)⟩,
   ⟨areaIndex (2,5,9),true,(351937/1000000)⟩, ⟨areaIndex (1,2,4),true,(340001/1000000)⟩, ⟨areaIndex (0,3,4),true,(307779/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 13,[316, 6, 313, 7, 18],⟨areaIndex (0,8,9),true,(52157/250000)⟩⟩, .regular ⟨.polynomial 16,[13, 309, 31, 314, 297, 1, 16],⟨areaIndex (0,2,8),true,(58361/250000)⟩⟩,
   .regular ⟨.polynomial 58,[10, 23, 11, 307, 300, 43, 229],⟨areaIndex (1,8,9),true,(184713/1000000)⟩⟩, .regular ⟨.polynomial 47,[284, 303, 289, 15, 5, 299, 38],⟨areaIndex (3,5,7),true,(165811/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[326, 44, 14, 4, 196, 296, 279],⟨areaIndex (1,5,8),true,(26131/250000)⟩⟩, .regular ⟨.polynomial 19,[18, 286, 301, 5, 39, 297, 29],⟨areaIndex (4,5,8),true,(102109/500000)⟩⟩,
   .regular ⟨.polynomial 49,[19, 286, 302, 39, 40, 15, 32],⟨areaIndex (0,2,7),true,(157679/500000)⟩⟩, .regular ⟨.polynomial 60,[17, 287, 303, 39, 311, 16, 33],⟨areaIndex (1,2,7),true,(154043/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[304, 287, 45, 17, 39, 288, 34],⟨areaIndex (2,7,8),true,(21329/200000)⟩⟩, .regular ⟨.polynomial 50,[309, 290, 299, 0, 21, 295, 236],⟨areaIndex (4,7,8),true,(23561/250000)⟩⟩,
   .regular ⟨.polynomial 51,[11, 323, 313],⟨areaIndex (0,1,4),true,(312393/1000000)⟩⟩, .regular ⟨.polynomial 22,[286, 4, 307],⟨areaIndex (0,4,7),false,(473219/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,4,7),false,(473219/1000000)⟩, ⟨areaIndex (0,1,4),true,(312393/1000000)⟩, ⟨areaIndex (4,7,8),true,(23561/250000)⟩,
   ⟨areaIndex (2,7,8),true,(21329/200000)⟩, ⟨areaIndex (1,2,7),true,(154043/1000000)⟩, ⟨areaIndex (0,2,7),true,(157679/500000)⟩,
   ⟨areaIndex (4,5,8),true,(102109/500000)⟩, ⟨areaIndex (1,5,8),true,(26131/250000)⟩, ⟨areaIndex (3,5,7),true,(165811/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(184713/1000000)⟩, ⟨areaIndex (0,2,8),true,(58361/250000)⟩, ⟨areaIndex (0,8,9),true,(52157/250000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 23,[287, 10, 325],⟨areaIndex (2,4,8),false,(555133/1000000)⟩⟩, .regular ⟨.polynomial 52,[326, 321, 3],⟨areaIndex (0,4,7),true,(70061/250000)⟩⟩,
   .regular ⟨.polynomial 53,[14, 13, 293],⟨areaIndex (0,5,9),true,(215693/500000)⟩⟩, .regular ⟨.polynomial 26,[7, 319, 311],⟨areaIndex (1,2,4),true,(340043/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[11, 13, 295],⟨areaIndex (1,5,9),true,(382237/1000000)⟩⟩, .regular ⟨.polynomial 28,[313, 8, 7],⟨areaIndex (2,4,8),true,(293889/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[310, 9, 299],⟨areaIndex (2,5,7),true,(58529/200000)⟩⟩, .regular ⟨.polynomial 30,[23, 22, 299],⟨areaIndex (4,5,9),true,(108467/250000)⟩⟩,
   .regular ⟨.polynomial 32,[32],⟨areaIndex (2,4,9),false,(30593/100000)⟩⟩, .regular ⟨.polynomial 33,[1],⟨areaIndex (2,5,9),false,(141533/250000)⟩⟩,
   .regular ⟨.polynomial 33,[31],⟨areaIndex (4,5,9),false,(648063/1000000)⟩⟩, .regular ⟨.polynomial 36,[35],⟨areaIndex (2,3,4),false,(30593/100000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(30593/100000)⟩, ⟨areaIndex (4,5,9),false,(648063/1000000)⟩, ⟨areaIndex (2,5,9),false,(141533/250000)⟩,
   ⟨areaIndex (2,4,9),false,(30593/100000)⟩, ⟨areaIndex (4,5,9),true,(108467/250000)⟩, ⟨areaIndex (2,5,7),true,(58529/200000)⟩,
   ⟨areaIndex (2,4,8),true,(293889/1000000)⟩, ⟨areaIndex (1,5,9),true,(382237/1000000)⟩, ⟨areaIndex (1,2,4),true,(340043/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(215693/500000)⟩, ⟨areaIndex (0,4,7),true,(70061/250000)⟩, ⟨areaIndex (2,4,8),false,(555133/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,4), 7,0,2, true⟩,[299, 320, 10, 17, 299],⟨areaIndex (0,2,7),false,(508333/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,4,5, false⟩,[300, 321, 11, 18, 340, 37],⟨areaIndex (4,5,7),true,(14403/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,4,9, true⟩,[301, 322, 12, 19, 338, 31],⟨areaIndex (4,7,9),true,(55221/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,2, false⟩,[15, 17, 335, 340, 349, 11, 19],⟨areaIndex (1,2,8),true,(153547/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[295, 30, 23, 333, 335, 326, 37],⟨areaIndex (2,8,9),true,(4149/25000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[294, 23, 321, 11, 5, 255],⟨areaIndex (3,4,8),false,(273703/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[17, 20, 21, 326, 328, 318, 37],⟨areaIndex (3,7,9),true,(65211/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,4,9, false⟩,[9, 310, 2, 323, 10, 8],⟨areaIndex (4,8,9),false,(485401/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,4,5, true⟩,[9, 312, 5, 6, 9],⟨areaIndex (4,5,7),false,(444621/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,1,2, false⟩,[1, 311, 6, 23, 17, 5, 340],⟨areaIndex (1,2,7),true,(38527/250000)⟩⟩,
   .regular ⟨.polynomial 37,[342, 25],⟨areaIndex (0,2,4),true,(141299/200000)⟩⟩, .regular ⟨.polynomial 57,[25, 316],⟨areaIndex (2,4,5),true,(347047/500000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(347047/500000)⟩, ⟨areaIndex (0,2,4),true,(141299/200000)⟩, ⟨areaIndex (1,2,7),true,(38527/250000)⟩,
   ⟨areaIndex (4,5,7),false,(444621/1000000)⟩, ⟨areaIndex (4,8,9),false,(485401/1000000)⟩, ⟨areaIndex (3,7,9),true,(65211/500000)⟩,
   ⟨areaIndex (3,4,8),false,(273703/1000000)⟩, ⟨areaIndex (2,8,9),true,(4149/25000)⟩, ⟨areaIndex (1,2,8),true,(153547/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(55221/500000)⟩, ⟨areaIndex (4,5,7),true,(14403/62500)⟩, ⟨areaIndex (0,2,7),false,(508333/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 41,[2, 340, 332],⟨areaIndex (1,2,4),true,(85027/250000)⟩⟩, .regular ⟨.polynomial 42,[329, 8, 316],⟨areaIndex (2,5,9),true,(8799/25000)⟩⟩,
   .regular ⟨.polynomial 43,[34, 7, 318],⟨areaIndex (3,5,9),true,(389233/1000000)⟩⟩, .regular ⟨.polynomial 44,[325, 8, 317],⟨areaIndex (3,8,9),true,(158211/500000)⟩⟩,
   .regular ⟨.polynomial 55,[30, 13, 318],⟨areaIndex (4,8,9),true,(148843/500000)⟩⟩, .regular ⟨.polynomial 8,[341, 3, 339, 5, 268],⟨areaIndex (2,4,9),true,(117123/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[357, 338, 28, 6, 317],⟨areaIndex (4,5,7),true,(46091/200000)⟩⟩, .regular ⟨.polynomial 10,[29, 1, 355, 339, 318],⟨areaIndex (4,7,9),true,(27611/250000)⟩⟩,
   .regular ⟨.polynomial 11,[343, 323, 336, 5, 22],⟨areaIndex (3,5,8),true,(35589/200000)⟩⟩, .regular ⟨.polynomial 45,[361, 348, 358, 350, 15],⟨areaIndex (0,1,8),true,(126399/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[362, 40, 359, 1, 16],⟨areaIndex (0,5,8),true,(129853/1000000)⟩⟩, .regular ⟨.polynomial 13,[363, 6, 360, 7, 17],⟨areaIndex (0,8,9),true,(26083/125000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(26083/125000)⟩, ⟨areaIndex (0,5,8),true,(129853/1000000)⟩, ⟨areaIndex (0,1,8),true,(126399/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(35589/200000)⟩, ⟨areaIndex (4,7,9),true,(27611/250000)⟩, ⟨areaIndex (4,5,7),true,(46091/200000)⟩,
   ⟨areaIndex (2,4,9),true,(117123/1000000)⟩, ⟨areaIndex (4,8,9),true,(148843/500000)⟩, ⟨areaIndex (3,8,9),true,(158211/500000)⟩,
   ⟨areaIndex (3,5,9),true,(389233/1000000)⟩, ⟨areaIndex (2,5,9),true,(8799/25000)⟩, ⟨areaIndex (1,2,4),true,(85027/250000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 16,[12, 356, 29, 361, 344, 1, 15],⟨areaIndex (0,2,8),true,(116777/500000)⟩⟩, .regular ⟨.polynomial 47,[330, 349, 335, 13, 4, 345, 36],⟨areaIndex (3,5,7),true,(165929/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[372, 44, 13, 3, 39, 342, 325],⟨areaIndex (1,5,8),true,(20919/200000)⟩⟩, .regular ⟨.polynomial 19,[16, 332, 347, 4, 37, 343, 26],⟨areaIndex (4,5,8),true,(204281/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[17, 332, 348, 37, 38, 14, 29],⟨areaIndex (0,2,7),true,(31549/100000)⟩⟩, .regular ⟨.polynomial 60,[16, 333, 349, 36, 357, 15, 30],⟨areaIndex (1,2,7),true,(154167/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[350, 333, 44, 16, 36, 334, 31],⟨areaIndex (2,7,8),true,(106703/1000000)⟩⟩, .regular ⟨.polynomial 50,[355, 336, 345, 0, 19, 341, 282],⟨areaIndex (4,7,8),true,(23563/250000)⟩⟩,
   .regular ⟨.polynomial 51,[10, 369, 359],⟨areaIndex (0,1,4),true,(312399/1000000)⟩⟩, .regular ⟨.polynomial 23,[332, 8, 370],⟨areaIndex (2,4,8),false,(555023/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[371, 366, 2],⟨areaIndex (0,4,7),true,(70063/250000)⟩⟩, .regular ⟨.polynomial 53,[12, 11, 338],⟨areaIndex (0,5,9),true,(431517/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(431517/1000000)⟩, ⟨areaIndex (0,4,7),true,(70063/250000)⟩, ⟨areaIndex (2,4,8),false,(555023/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(312399/1000000)⟩, ⟨areaIndex (4,7,8),true,(23563/250000)⟩, ⟨areaIndex (2,7,8),true,(106703/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(154167/1000000)⟩, ⟨areaIndex (0,2,7),true,(31549/100000)⟩, ⟨areaIndex (4,5,8),true,(204281/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(20919/200000)⟩, ⟨areaIndex (3,5,7),true,(165929/1000000)⟩, ⟨areaIndex (0,2,8),true,(116777/500000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 26,[6, 364, 356],⟨areaIndex (1,2,4),true,(340167/1000000)⟩⟩, .regular ⟨.polynomial 28,[357, 6, 5],⟨areaIndex (2,4,8),true,(58791/200000)⟩⟩,
   .regular ⟨.polynomial 54,[354, 7, 343],⟨areaIndex (2,5,7),true,(292703/1000000)⟩⟩, .regular ⟨.polynomial 30,[20, 19, 343],⟨areaIndex (4,5,9),true,(433899/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[0],⟨areaIndex (2,5,9),false,(566101/1000000)⟩⟩, .regular ⟨.polynomial 33,[27],⟨areaIndex (4,5,9),false,(16201/25000)⟩⟩,
   .regular ⟨.polynomial 36,[30],⟨areaIndex (2,3,4),false,(152953/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,0,2, true⟩,[342, 363, 8, 14, 342],⟨areaIndex (0,2,7),false,(20333/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,4,5, false⟩,[343, 364, 9, 15, 383, 32],⟨areaIndex (4,5,7),true,(115231/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,4,9, true⟩,[344, 365, 10, 16, 381, 27],⟨areaIndex (4,7,9),true,(22089/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[337, 25, 19, 375, 377, 368, 32],⟨areaIndex (2,8,9),true,(165967/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[336, 19, 363, 9, 4, 297],⟨areaIndex (3,4,8),false,(136849/500000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (3,4,8),false,(136849/500000)⟩, ⟨areaIndex (2,8,9),true,(165967/1000000)⟩, ⟨areaIndex (4,7,9),true,(22089/200000)⟩,
   ⟨areaIndex (4,5,7),true,(115231/500000)⟩, ⟨areaIndex (0,2,7),false,(20333/40000)⟩, ⟨areaIndex (2,3,4),false,(152953/500000)⟩,
   ⟨areaIndex (4,5,9),false,(16201/25000)⟩, ⟨areaIndex (2,5,9),false,(566101/1000000)⟩, ⟨areaIndex (4,5,9),true,(433899/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(292703/1000000)⟩, ⟨areaIndex (2,4,8),true,(58791/200000)⟩, ⟨areaIndex (1,2,4),true,(340167/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[14, 16, 17, 368, 370, 360, 32],⟨areaIndex (3,7,9),true,(32609/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,4,5, true⟩,[7, 353, 3, 4, 7],⟨areaIndex (4,5,7),false,(88919/200000)⟩⟩,
   .regular ⟨.polynomial 37,[382, 19],⟨areaIndex (0,2,4),true,(706553/1000000)⟩⟩, .regular ⟨.polynomial 57,[19, 356],⟨areaIndex (2,4,5),true,(347051/500000)⟩⟩,
   .regular ⟨.polynomial 42,[368, 5, 355],⟨areaIndex (2,5,9),true,(351967/1000000)⟩⟩, .regular ⟨.polynomial 43,[27, 4, 357],⟨areaIndex (3,5,9),true,(77873/200000)⟩⟩,
   .regular ⟨.polynomial 44,[364, 5, 356],⟨areaIndex (3,8,9),true,(79109/250000)⟩⟩, .regular ⟨.polynomial 55,[23, 9, 357],⟨areaIndex (4,8,9),true,(297697/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[380, 3, 378, 4, 307],⟨areaIndex (2,4,9),true,(937/8000)⟩⟩, .regular ⟨.polynomial 9,[396, 377, 22, 5, 356],⟨areaIndex (4,5,7),true,(3601/15625)⟩⟩,
   .regular ⟨.polynomial 11,[381, 361, 374, 4, 17],⟨areaIndex (3,5,8),true,(22247/125000)⟩⟩, .regular ⟨.polynomial 46,[399, 31, 396, 0, 11],⟨areaIndex (0,5,8),true,(129887/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(129887/1000000)⟩, ⟨areaIndex (3,5,8),true,(22247/125000)⟩, ⟨areaIndex (4,5,7),true,(3601/15625)⟩,
   ⟨areaIndex (2,4,9),true,(937/8000)⟩, ⟨areaIndex (4,8,9),true,(297697/1000000)⟩, ⟨areaIndex (3,8,9),true,(79109/250000)⟩,
   ⟨areaIndex (3,5,9),true,(77873/200000)⟩, ⟨areaIndex (2,5,9),true,(351967/1000000)⟩, ⟨areaIndex (2,4,5),true,(347051/500000)⟩,
   ⟨areaIndex (0,2,4),true,(706553/1000000)⟩, ⟨areaIndex (4,5,7),false,(88919/200000)⟩, ⟨areaIndex (3,7,9),true,(32609/250000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 13,[400, 4, 397, 5, 12],⟨areaIndex (0,8,9),true,(52169/250000)⟩⟩, .regular ⟨.polynomial 16,[9, 393, 22, 398, 381, 1, 11],⟨areaIndex (0,2,8),true,(58397/250000)⟩⟩,
   .regular ⟨.polynomial 47,[367, 386, 372, 10, 3, 382, 28],⟨areaIndex (3,5,7),true,(10373/62500)⟩⟩, .regular ⟨.polynomial 48,[409, 35, 26, 3, 30, 379, 362],⟨areaIndex (1,5,8),true,(6539/62500)⟩⟩,
   .regular ⟨.polynomial 19,[13, 369, 384, 4, 29, 380, 20],⟨areaIndex (4,5,8),true,(204303/1000000)⟩⟩, .regular ⟨.polynomial 49,[14, 369, 385, 29, 30, 12, 23],⟨areaIndex (0,2,7),true,(19721/62500)⟩⟩,
   .regular ⟨.polynomial 56,[386, 369, 34, 13, 28, 370, 24],⟨areaIndex (2,7,8),true,(53361/500000)⟩⟩, .regular ⟨.polynomial 50,[391, 372, 381, 0, 15, 377, 318],⟨areaIndex (4,7,8),true,(18851/200000)⟩⟩,
   .regular ⟨.polynomial 23,[367, 6, 405],⟨areaIndex (2,4,8),false,(554989/1000000)⟩⟩, .regular ⟨.polynomial 52,[406, 401, 1],⟨areaIndex (0,4,7),true,(56051/200000)⟩⟩,
   .regular ⟨.polynomial 53,[10, 9, 373],⟨areaIndex (0,5,9),true,(431563/1000000)⟩⟩, .regular ⟨.polynomial 28,[391, 4, 3],⟨areaIndex (2,4,8),true,(293977/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(293977/1000000)⟩, ⟨areaIndex (0,5,9),true,(431563/1000000)⟩, ⟨areaIndex (0,4,7),true,(56051/200000)⟩,
   ⟨areaIndex (2,4,8),false,(554989/1000000)⟩, ⟨areaIndex (4,7,8),true,(18851/200000)⟩, ⟨areaIndex (2,7,8),true,(53361/500000)⟩,
   ⟨areaIndex (0,2,7),true,(19721/62500)⟩, ⟨areaIndex (4,5,8),true,(204303/1000000)⟩, ⟨areaIndex (1,5,8),true,(6539/62500)⟩,
   ⟨areaIndex (3,5,7),true,(10373/62500)⟩, ⟨areaIndex (0,2,8),true,(58397/250000)⟩, ⟨areaIndex (0,8,9),true,(52169/250000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 54,[388, 5, 377],⟨areaIndex (2,5,7),true,(146361/500000)⟩⟩, .regular ⟨.polynomial 30,[15, 27, 377],⟨areaIndex (4,5,9),true,(433909/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[0],⟨areaIndex (2,5,9),false,(566091/1000000)⟩⟩, .regular ⟨.polynomial 33,[22],⟨areaIndex (4,5,9),false,(648033/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[24],⟨areaIndex (2,3,4),false,(152949/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,0,2, true⟩,[376, 397, 7, 11, 376],⟨areaIndex (0,2,7),false,(254161/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,4,5, false⟩,[377, 398, 8, 12, 417, 26],⟨areaIndex (4,5,7),true,(230467/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,4,9, true⟩,[378, 399, 9, 13, 415, 22],⟨areaIndex (4,7,9),true,(55223/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[371, 21, 16, 409, 411, 402, 27],⟨areaIndex (2,8,9),true,(165969/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[370, 2, 8, 401, 4, 331],⟨areaIndex (3,4,7),false,(12773/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[371, 17, 398, 10, 5, 332],⟨areaIndex (3,4,8),false,(8553/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[14, 15, 16, 403, 405, 395, 28],⟨areaIndex (3,7,9),true,(130441/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(130441/1000000)⟩, ⟨areaIndex (3,4,8),false,(8553/31250)⟩, ⟨areaIndex (3,4,7),false,(12773/62500)⟩,
   ⟨areaIndex (2,8,9),true,(165969/1000000)⟩, ⟨areaIndex (4,7,9),true,(55223/500000)⟩, ⟨areaIndex (4,5,7),true,(230467/1000000)⟩,
   ⟨areaIndex (0,2,7),false,(254161/500000)⟩, ⟨areaIndex (2,3,4),false,(152949/500000)⟩, ⟨areaIndex (4,5,9),false,(648033/1000000)⟩,
   ⟨areaIndex (2,5,9),false,(566091/1000000)⟩, ⟨areaIndex (4,5,9),true,(433909/1000000)⟩, ⟨areaIndex (2,5,7),true,(146361/500000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,9), 7,4,5, true⟩,[8, 388, 4, 5, 8],⟨areaIndex (4,5,7),false,(444587/1000000)⟩⟩, .regular ⟨.polynomial 37,[417, 18],⟨areaIndex (0,2,4),true,(176643/250000)⟩⟩,
   .regular ⟨.polynomial 57,[18, 391],⟨areaIndex (2,4,5),true,(138821/200000)⟩⟩, .regular ⟨.polynomial 42,[403, 6, 390],⟨areaIndex (2,5,9),true,(351969/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[25, 4, 392],⟨areaIndex (3,5,9),true,(389409/1000000)⟩⟩, .regular ⟨.polynomial 44,[399, 5, 391],⟨areaIndex (3,8,9),true,(316441/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[22, 10, 392],⟨areaIndex (4,8,9),true,(297701/1000000)⟩⟩, .regular ⟨.polynomial 5,[437, 34, 5, 422, 383],⟨areaIndex (0,2,9),true,(98731/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[431, 412, 22, 5, 391],⟨areaIndex (4,5,7),true,(57617/250000)⟩⟩, .regular ⟨.polynomial 61,[16, 17, 36, 407, 6],⟨areaIndex (3,4,9),false,(269901/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[417, 397, 410, 5, 19],⟨areaIndex (3,5,8),true,(177987/1000000)⟩⟩, .regular ⟨.polynomial 46,[435, 30, 432, 0, 12],⟨areaIndex (0,5,8),true,(129899/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(129899/1000000)⟩, ⟨areaIndex (3,5,8),true,(177987/1000000)⟩, ⟨areaIndex (3,4,9),false,(269901/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(57617/250000)⟩, ⟨areaIndex (0,2,9),true,(98731/1000000)⟩, ⟨areaIndex (4,8,9),true,(297701/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(316441/1000000)⟩, ⟨areaIndex (3,5,9),true,(389409/1000000)⟩, ⟨areaIndex (2,5,9),true,(351969/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(138821/200000)⟩, ⟨areaIndex (0,2,4),true,(176643/250000)⟩, ⟨areaIndex (4,5,7),false,(444587/1000000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 13,[436, 5, 433, 6, 13],⟨areaIndex (0,8,9),true,(208681/1000000)⟩⟩, .regular ⟨.polynomial 16,[10, 429, 24, 434, 417, 1, 12],⟨areaIndex (0,2,8),true,(233599/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[403, 422, 408, 11, 3, 418, 29],⟨areaIndex (3,5,7),true,(165981/1000000)⟩⟩, .regular ⟨.polynomial 19,[13, 404, 419, 3, 29, 415, 21],⟨areaIndex (4,5,8),true,(20431/100000)⟩⟩,
   .regular ⟨.polynomial 49,[14, 404, 420, 29, 30, 12, 24],⟨areaIndex (0,2,7),true,(315551/1000000)⟩⟩, .regular ⟨.polynomial 62,[425, 405, 414, 13, 421, 12, 25],⟨areaIndex (2,3,7),true,(123391/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[422, 405, 34, 14, 30, 406, 26],⟨areaIndex (2,7,8),true,(13341/125000)⟩⟩, .regular ⟨.polynomial 50,[427, 408, 417, 0, 16, 413, 354],⟨areaIndex (4,7,8),true,(5891/62500)⟩⟩,
   .regular ⟨.polynomial 63,[139, 406, 441, 20, 444, 24, 21],⟨areaIndex (0,7,9),true,(2913/15625)⟩⟩, .regular ⟨.polynomial 64,[4, 446, 3],⟨areaIndex (0,2,3),true,(265971/500000)⟩⟩,
   .regular ⟨.polynomial 22,[405, 5, 426],⟨areaIndex (0,4,7),false,(236513/500000)⟩⟩, .regular ⟨.polynomial 23,[406, 9, 444],⟨areaIndex (2,4,8),false,(277489/500000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(277489/500000)⟩, ⟨areaIndex (0,4,7),false,(236513/500000)⟩, ⟨areaIndex (0,2,3),true,(265971/500000)⟩,
   ⟨areaIndex (0,7,9),true,(2913/15625)⟩, ⟨areaIndex (4,7,8),true,(5891/62500)⟩, ⟨areaIndex (2,7,8),true,(13341/125000)⟩,
   ⟨areaIndex (2,3,7),true,(123391/1000000)⟩, ⟨areaIndex (0,2,7),true,(315551/1000000)⟩, ⟨areaIndex (4,5,8),true,(20431/100000)⟩,
   ⟨areaIndex (3,5,7),true,(165981/1000000)⟩, ⟨areaIndex (0,2,8),true,(233599/1000000)⟩, ⟨areaIndex (0,8,9),true,(208681/1000000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 65,[449, 1, 26],⟨areaIndex (0,3,4),false,(292197/500000)⟩⟩, .regular ⟨.polynomial 66,[449, 13, 14],⟨areaIndex (0,3,5),true,(200443/500000)⟩⟩,
   .regular ⟨.polynomial 25,[451, 5, 26],⟨areaIndex (0,3,9),true,(409873/1000000)⟩⟩, .regular ⟨.polynomial 52,[448, 443, 7],⟨areaIndex (0,4,7),true,(4379/15625)⟩⟩,
   .regular ⟨.polynomial 53,[16, 15, 415],⟨areaIndex (0,5,9),true,(21579/50000)⟩⟩, .regular ⟨.polynomial 28,[433, 10, 9],⟨areaIndex (2,4,8),true,(9187/31250)⟩⟩,
   .regular ⟨.polynomial 54,[430, 11, 419],⟨areaIndex (2,5,7),true,(36591/125000)⟩⟩, .regular ⟨.polynomial 67,[16, 31, 419],⟨areaIndex (3,5,9),true,(194711/500000)⟩⟩,
   .regular ⟨.polynomial 30,[23, 36, 420],⟨areaIndex (4,5,9),true,(216957/500000)⟩⟩, .regular ⟨.polynomial 31,[13, 37, 419],⟨areaIndex (4,8,9),true,(148851/500000)⟩⟩,
   .regular ⟨.polynomial 32,[31],⟨areaIndex (2,4,9),false,(61179/200000)⟩⟩, .regular ⟨.polynomial 33,[2],⟨areaIndex (2,5,9),false,(283043/500000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(283043/500000)⟩, ⟨areaIndex (2,4,9),false,(61179/200000)⟩, ⟨areaIndex (4,8,9),true,(148851/500000)⟩,
   ⟨areaIndex (4,5,9),true,(216957/500000)⟩, ⟨areaIndex (3,5,9),true,(194711/500000)⟩, ⟨areaIndex (2,5,7),true,(36591/125000)⟩,
   ⟨areaIndex (2,4,8),true,(9187/31250)⟩, ⟨areaIndex (0,5,9),true,(21579/50000)⟩, ⟨areaIndex (0,4,7),true,(4379/15625)⟩,
   ⟨areaIndex (0,3,9),true,(409873/1000000)⟩, ⟨areaIndex (0,3,5),true,(200443/500000)⟩, ⟨areaIndex (0,3,4),false,(292197/500000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 33,[32],⟨areaIndex (4,5,9),false,(648031/1000000)⟩⟩, .support 68 ⟨areaIndex (0,5,9), areaIndex (2,5,9), areaIndex (0,2,5), (1023/1000)⟩ [8, 1] ⟨areaIndex (0,2,5),true,(192761/1000000)⟩,
   .regular ⟨.polynomial 36,[35],⟨areaIndex (2,3,4),false,(61179/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,0,2, true⟩,[422, 443, 11, 22, 422],⟨areaIndex (0,2,7),false,(508321/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,2,5, false⟩,[423, 444, 12, 23, 2, 413],⟨areaIndex (2,5,7),false,(487987/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,0,9, true⟩,[424, 11, 462, 27, 33, 420],⟨areaIndex (0,8,9),false,(48337/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,3,9, false⟩,[17, 170, 463, 466, 422, 32],⟨areaIndex (3,8,9),false,(579561/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,3, false⟩,[416, 34, 12, 447, 427, 162, 17],⟨areaIndex (0,3,7),false,(85777/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[417, 28, 444, 14, 5, 378],⟨areaIndex (3,4,8),false,(54739/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[21, 25, 26, 449, 451, 441, 39],⟨areaIndex (3,7,9),true,(65221/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,4,7, false⟩,[5, 435, 27, 446, 450, 45],⟨areaIndex (4,7,8),false,(128703/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,2,9, true⟩,[11, 434, 50, 447, 11],⟨areaIndex (2,8,9),false,(190043/500000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (2,8,9),false,(190043/500000)⟩, ⟨areaIndex (4,7,8),false,(128703/500000)⟩, ⟨areaIndex (3,7,9),true,(65221/500000)⟩,
   ⟨areaIndex (3,4,8),false,(54739/200000)⟩, ⟨areaIndex (0,3,7),false,(85777/250000)⟩, ⟨areaIndex (3,8,9),false,(579561/1000000)⟩,
   ⟨areaIndex (0,8,9),false,(48337/100000)⟩, ⟨areaIndex (2,5,7),false,(487987/1000000)⟩, ⟨areaIndex (0,2,7),false,(508321/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(61179/200000)⟩, ⟨areaIndex (0,2,5),true,(192761/1000000)⟩, ⟨areaIndex (4,5,9),false,(648031/1000000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(265971/500000)⟩, ⟨areaIndex (0,2,3),false,(43345217033/50000000000)⟩, ⟨areaIndex (0,2,4),true,(176643/250000)⟩,
   ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (0,2,7),true,(315551/1000000)⟩, ⟨areaIndex (0,2,7),false,(508321/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(307779/1000000)⟩, ⟨areaIndex (0,3,5),true,(200443/500000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,7),false,(85777/250000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,9),true,(409873/1000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,4,7),true,(4379/15625)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,5,9),true,(21579/50000)⟩,
   ⟨areaIndex (0,5,9),false,(880137/1000000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,8,9),true,(208681/1000000)⟩,
   ⟨areaIndex (0,8,9),false,(48337/100000)⟩, ⟨areaIndex (2,3,4),true,(118423/1000000)⟩, ⟨areaIndex (2,3,4),false,(61179/200000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(138821/200000)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(9187/31250)⟩, ⟨areaIndex (2,4,8),false,(277489/500000)⟩,
   ⟨areaIndex (2,4,9),true,(937/8000)⟩, ⟨areaIndex (2,4,9),false,(61179/200000)⟩, ⟨areaIndex (2,5,7),true,(36591/125000)⟩,
   ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(351969/1000000)⟩, ⟨areaIndex (2,7,8),true,(13341/125000)⟩,
   ⟨areaIndex (2,8,9),true,(165969/1000000)⟩, ⟨areaIndex (2,8,9),false,(190043/500000)⟩, ⟨areaIndex (3,4,8),true,(121779/1000000)⟩,
   ⟨areaIndex (3,4,8),false,(54739/200000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,9),false,(269901/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(194711/500000)⟩, ⟨areaIndex (3,5,9),false,(787137/1000000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,7,9),true,(65221/500000)⟩, ⟨areaIndex (3,8,9),true,(316441/1000000)⟩, ⟨areaIndex (3,8,9),false,(579561/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(57617/250000)⟩, ⟨areaIndex (4,5,9),true,(216957/500000)⟩, ⟨areaIndex (4,5,9),false,(648031/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(5891/62500)⟩, ⟨areaIndex (4,7,8),false,(128703/500000)⟩, ⟨areaIndex (4,8,9),true,(148851/500000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩]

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
  have hsub : exported.all (state34.contains) = true := by decide +kernel
  intro e he
  exact hb35 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmppmmpStage1
