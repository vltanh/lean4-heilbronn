module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage SE_HA/rpmmmpmpm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RpmmmpmpmStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(284131/1000000)), ((21139/200000),(74379/200000)), ((490521/1000000),(881577/1000000)), ((439141/1000000),(907/1000)), ((28237/200000),(561937/1000000)), ((813863/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((217129/500000),(6669/8000)), ((356131/1000000),(7137/10000)), ((107761/500000),(31619/62500)), ((29637/62500),(12476/15625)), ((815021/1000000),(1)), ((119863/1000000),(251499/500000))]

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
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) true, Bracket.fact (0,4,7) false,
   Bracket.fact (0,4,8) false, Bracket.fact (2,4,7) false, Bracket.fact (2,4,8) true,
   Bracket.fact (1,4,8) false, Bracket.fact (4,7,9) true, Bracket.fact (5,7,9) false,
   Bracket.fact (1,3,7) true, Bracket.fact (1,3,8) true, Bracket.fact (1,4,7) false,
   Bracket.fact (4,8,9) true, Bracket.fact (5,8,9) true, Bracket.fact (0,3,8) true]

def seeds : List Endpoint :=
  [⟨areaIndex (3,4,8),false,(11116461413/25000000000)⟩, ⟨areaIndex (2,5,9),false,(378105040979/500000000000)⟩, ⟨areaIndex (2,3,5),false,(954381547/1000000000)⟩,
   ⟨areaIndex (1,4,9),false,(89005106213/100000000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,3,4),false,(87871988591/100000000000)⟩,
   ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(83505973557/100000000000)⟩, ⟨areaIndex (0,1,3),false,(103154573351/200000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,8,9),true,(279/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(279/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(279/1000)⟩, ⟨areaIndex (3,5,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(279/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (1,4,9),true,(347/500)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(13457899787/100000000000)⟩,
   ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,3,4),true,(347/500)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,8),true,(279/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(347/500)⟩,
   ⟨areaIndex (0,3,4),true,(347/500)⟩, ⟨areaIndex (0,2,3),true,(138237781919/500000000000)⟩, ⟨areaIndex (0,1,9),true,(97690862123/1000000000000)⟩,
   ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(10994893787/100000000000)⟩,
   ⟨areaIndex (0,1,3),true,(15360908821/100000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,4,8) true false
      [((1),[4, 11]), ((-1),[3, 4]), ((-1),[11]), ((-1),[10]), ((1),[]), ((1),[3, 10])] (11116461413/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (378105040979/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (954381547/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (89005106213/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (87871988591/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (83505973557/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (103154573351/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (13457899787/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (138237781919/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true true
      [((-1),[1, 13]), ((1),[0, 1]), ((-1),[0, 12])] (97690862123/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (10994893787/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (15360908821/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,4,9) 8

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨3,0,2,5,7⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨3,0,2,5,9⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨4,0,1,8,9⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨4,0,3,8,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨9,0,1,2,4⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .six 0 3 1 2 4 8

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .six 0 3 1 4 5 8

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 0 4 3 5 8 9

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 1 4 0 3 5 8

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 1 4 0 3 8 9

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 1 4 3 5 8 9

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 2 9 0 3 4 8

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 3 7 0 4 8 9

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 4 9 0 1 3 7

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 7 8 0 1 4 9

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 7 9 0 3 4 8

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (0,3,4,8)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (0,4,7,8)

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .affine (1,2,4,8)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (1,3,4,8)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (1,3,7,8)

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .affine (1,5,7,8)

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .affine (2,3,7,8)

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .affine (2,5,8,9)

def clause26 : Clause := [(relation26.index facts true).getD []]

def terms27 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms27,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms28 : SignedPoly := [((1),[(3,8,9),(1,3,8)]), ((-1023/1000),[(3,8,9)]), ((-1023/1000),[(1,3,9)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 9) (c := 2) (d := 1) (e := 8) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms29 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms30 : SignedPoly := [((-10137/20000),[]), ((-1),[(1,4,9)]), ((-1),[(1,7,8)]), ((-1),[(7,8,9)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 1 9 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation31 : Relation := .fan (0,3,8) 7

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .fan (0,5,9) 8

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .fan (1,2,4) 8

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .fan (1,3,8) 7

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .fan (1,5,9) 8

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .fan (2,4,9) 7

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .fan (2,5,9) 8

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .fan (3,5,9) 7

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .plucker ⟨1,2,3,4,9⟩

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .plucker ⟨3,0,5,7,8⟩

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .plucker ⟨7,0,3,8,9⟩

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .six 1 4 3 5 7 8

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .six 5 9 0 3 7 8

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .six 5 9 1 3 7 8

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .six 7 8 0 3 4 5

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .affine (0,3,7,8)

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .affine (0,5,7,8)

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .affine (0,5,8,9)

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .affine (3,7,8,9)

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .affine (4,7,8,9)

def clause50 : Clause := [(relation50.index facts true).getD []]

def terms51 : SignedPoly := [((1),[(3,8,9),(0,3,8)]), ((-1023/1000),[(3,8,9)]), ((-1023/1000),[(0,3,9)])]

def clause51 : Clause := [(terms51.index facts).getD []]

theorem clause51_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause51).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms51 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 9) (c := 1) (d := 0) (e := 8) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms51,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms52 : SignedPoly := [((-10137/20000),[]), ((1),[(0,3,4)]), ((1),[(3,7,8)]), ((1),[(4,7,8)])]

def clause52 : Clause := [(terms52.index facts).getD []]

theorem clause52_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause52).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms52 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 0 3 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms52,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms53 : SignedPoly := [((-10137/20000),[]), ((-1),[(0,4,9)]), ((-1),[(0,7,8)]), ((-1),[(7,8,9)])]

def clause53 : Clause := [(terms53.index facts).getD []]

theorem clause53_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause53).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms53 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 0 9 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms53,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms54 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,4)]), ((1),[(3,7,8)]), ((1),[(4,7,8)])]

def clause54 : Clause := [(terms54.index facts).getD []]

theorem clause54_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause54).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms54 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 1 3 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms54,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation55 : Relation := .fan (0,3,4) 8

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .fan (2,3,8) 7

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .plucker ⟨1,0,2,4,9⟩

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .plucker ⟨3,0,1,4,7⟩

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .plucker ⟨8,0,3,4,9⟩

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .six 5 9 2 3 7 8

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .affine (0,3,8,9)

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .plucker ⟨3,0,2,7,8⟩

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .six 0 3 1 4 8 9

def clause63 : Clause := [(relation63.index facts false).getD []]

def relation64 : Relation := .affine (1,5,8,9)

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .plucker ⟨8,0,3,5,7⟩

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .six 3 7 0 1 4 9

def clause66 : Clause := [(relation66.index facts false).getD []]

def relation67 : Relation := .plucker ⟨8,0,1,4,9⟩

def clause67 : Clause := [(relation67.index facts true).getD []]

def relation68 : Relation := .affine (0,4,7,9)

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .plucker ⟨7,0,4,5,9⟩

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .affine (1,4,7,8)

def clause70 : Clause := [(relation70.index facts false).getD []]

def relation71 : Relation := .affine (2,3,4,7)

def clause71 : Clause := [(relation71.index facts true).getD []]

def relation72 : Relation := .affine (3,5,7,9)

def clause72 : Clause := [(relation72.index facts false).getD []]

def relation73 : Relation := .affine (4,5,7,9)

def clause73 : Clause := [(relation73.index facts false).getD []]

def terms74 : SignedPoly := [((1),[]), ((-1),[(0,1,4)]), ((-1),[(1,3,4)])]

def clause74 : Clause := [(terms74.index facts).getD []]

theorem clause74_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause74).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms74 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms74,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms75 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause75 : Clause := [(terms75.index facts).getD []]

theorem clause75_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause75).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms75 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms75,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   clause27_holds S hbox hs,
   clause28_holds S hs,
   clause29_holds S hs,
   clause30_holds S hs,
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   clause51_holds S hs,
   clause52_holds S hs,
   clause53_holds S hs,
   clause54_holds S hs,
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 false (by decide) (by decide +kernel),
   clause74_holds S hbox hs,
   clause75_holds S hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[7, 43, 15],⟨areaIndex (0,8,9),false,(508137/1000000)⟩⟩, .regular ⟨.polynomial 1,[56, 37, 53, 41, 11],⟨areaIndex (1,2,5),true,(28381/200000)⟩⟩,
   .regular ⟨.polynomial 2,[0, 33, 40, 34, 3],⟨areaIndex (1,2,3),true,(102801/1000000)⟩⟩, .regular ⟨.polynomial 3,[52, 26, 49, 35, 11],⟨areaIndex (2,3,7),true,(20509/200000)⟩⟩,
   .regular ⟨.polynomial 4,[53, 26, 51, 35, 6],⟨areaIndex (0,3,9),true,(2969/20000)⟩⟩, .regular ⟨.polynomial 5,[58, 20, 47, 39, 8],⟨areaIndex (0,4,8),true,(5349/50000)⟩⟩,
   .regular ⟨.polynomial 6,[54, 21, 0, 30, 13],⟨areaIndex (3,4,8),true,(231299/1000000)⟩⟩, .regular ⟨.polynomial 7,[57, 35, 49, 45, 10],⟨areaIndex (0,2,9),true,(103137/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[47, 53, 37, 62, 42, 57, 17],⟨areaIndex (1,2,8),true,(70557/500000)⟩⟩, .regular ⟨.polynomial 9,[44, 54, 27, 63, 43, 56, 18],⟨areaIndex (1,5,8),true,(139361/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[22, 58, 29, 54, 32, 4, 17],⟨areaIndex (3,5,8),true,(34181/250000)⟩⟩, .regular ⟨.polynomial 11,[58, 45, 0, 64, 56, 46, 16],⟨areaIndex (0,5,8),true,(133287/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(133287/1000000)⟩, ⟨areaIndex (3,5,8),true,(34181/250000)⟩, ⟨areaIndex (1,5,8),true,(139361/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(70557/500000)⟩, ⟨areaIndex (0,2,9),true,(103137/1000000)⟩, ⟨areaIndex (3,4,8),true,(231299/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(5349/50000)⟩, ⟨areaIndex (0,3,9),true,(2969/20000)⟩, ⟨areaIndex (2,3,7),true,(20509/200000)⟩,
   ⟨areaIndex (1,2,3),true,(102801/1000000)⟩, ⟨areaIndex (1,2,5),true,(28381/200000)⟩, ⟨areaIndex (0,8,9),false,(508137/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[57, 45, 31, 65, 7, 46, 17],⟨areaIndex (0,8,9),true,(27097/100000)⟩⟩, .regular ⟨.polynomial 13,[25, 50, 32, 48, 35, 47, 16],⟨areaIndex (3,5,8),true,(143853/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[7, 6, 8, 45, 59, 42, 23],⟨areaIndex (2,8,9),true,(133697/1000000)⟩⟩, .regular ⟨.polynomial 15,[9, 35, 30, 61, 57, 36, 14],⟨areaIndex (3,4,7),true,(197659/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[70, 32, 62, 49, 67, 40, 23],⟨areaIndex (1,3,7),true,(99389/1000000)⟩⟩, .regular ⟨.polynomial 17,[70, 28, 50, 58, 67, 34, 24],⟨areaIndex (1,7,8),true,(11909/125000)⟩⟩,
   .regular ⟨.polynomial 18,[66, 29, 12, 38, 63, 34, 18],⟨areaIndex (0,7,9),true,(225877/1000000)⟩⟩, .regular ⟨.polynomial 19,[28, 13, 12],⟨areaIndex (0,3,8),false,(496781/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[14, 61, 37],⟨areaIndex (0,4,7),true,(14649/50000)⟩⟩, .regular ⟨.polynomial 21,[12, 55, 50],⟨areaIndex (1,2,4),true,(163557/500000)⟩⟩,
   .regular ⟨.polynomial 22,[27, 56, 15],⟨areaIndex (1,3,8),false,(554421/1000000)⟩⟩, .regular ⟨.polynomial 23,[6, 5, 44],⟨areaIndex (1,3,8),true,(287661/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(287661/1000000)⟩, ⟨areaIndex (1,3,8),false,(554421/1000000)⟩, ⟨areaIndex (1,2,4),true,(163557/500000)⟩,
   ⟨areaIndex (0,4,7),true,(14649/50000)⟩, ⟨areaIndex (0,3,8),false,(496781/1000000)⟩, ⟨areaIndex (0,7,9),true,(225877/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(11909/125000)⟩, ⟨areaIndex (1,3,7),true,(99389/1000000)⟩, ⟨areaIndex (3,4,7),true,(197659/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(133697/1000000)⟩, ⟨areaIndex (3,5,8),true,(143853/1000000)⟩, ⟨areaIndex (0,8,9),true,(27097/100000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[14, 6, 38],⟨areaIndex (1,5,7),true,(327633/1000000)⟩⟩, .regular ⟨.polynomial 25,[21, 51, 46],⟨areaIndex (2,3,8),true,(57709/200000)⟩⟩,
   .regular ⟨.polynomial 26,[53, 11, 38],⟨areaIndex (2,5,9),true,(319697/1000000)⟩⟩, .regular ⟨.polynomial 27,[52],⟨areaIndex (3,5,9),false,(787137/1000000)⟩⟩,
   .support 28 ⟨areaIndex (3,8,9), areaIndex (1,3,8), areaIndex (1,3,9), (1023/1000)⟩ [47, 5] ⟨areaIndex (1,3,9),true,(63897/500000)⟩, .regular ⟨.polynomial 29,[54],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,1,3, false⟩,[39, 14, 9, 76, 84, 67],⟨areaIndex (1,3,7),true,(113649/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,4, false⟩,[40, 15, 10, 77, 84, 36],⟨areaIndex (1,4,7),false,(13671/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[41, 25, 26, 77, 87, 29, 10],⟨areaIndex (1,2,8),true,(86237/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[42, 26, 27, 78, 83, 4, 66],⟨areaIndex (1,8,9),true,(150389/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[42, 20, 22, 79, 26, 65, 7],⟨areaIndex (2,8,9),true,(83259/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,3,5, false⟩,[15, 56, 76, 81, 82, 21],⟨areaIndex (3,5,7),true,(3137/20000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(3137/20000)⟩, ⟨areaIndex (2,8,9),true,(83259/500000)⟩, ⟨areaIndex (1,8,9),true,(150389/500000)⟩,
   ⟨areaIndex (1,2,8),true,(86237/500000)⟩, ⟨areaIndex (1,4,7),false,(13671/25000)⟩, ⟨areaIndex (1,3,7),true,(113649/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,3,9),true,(63897/500000)⟩, ⟨areaIndex (3,5,9),false,(787137/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(319697/1000000)⟩, ⟨areaIndex (2,3,8),true,(57709/200000)⟩, ⟨areaIndex (1,5,7),true,(327633/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[41, 29, 70, 12, 88, 83, 80],⟨areaIndex (0,5,8),true,(156607/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[41, 1, 12, 6, 75, 68, 10],⟨areaIndex (2,7,9),true,(119019/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,3, true⟩,[41, 53, 4, 72, 92, 47, 33],⟨areaIndex (0,3,8),false,(211191/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,9, true⟩,[42, 54, 5, 73, 89, 46],⟨areaIndex (0,8,9),false,(240829/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,1,3, true⟩,[43, 55, 6, 74, 45, 11],⟨areaIndex (1,3,8),false,(498103/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[11, 27, 68, 15, 96, 95, 93],⟨areaIndex (0,1,8),true,(49607/500000)⟩⟩,
   .regular ⟨.polynomial 30,[24, 53],⟨areaIndex (1,4,9),true,(347561/500000)⟩⟩, .regular ⟨.polynomial 31,[4, 89, 64],⟨areaIndex (0,7,8),false,(118191/500000)⟩⟩,
   .regular ⟨.polynomial 32,[7, 31, 56],⟨areaIndex (0,5,9),true,(520577/1000000)⟩⟩, .regular ⟨.polynomial 33,[12, 79, 74],⟨areaIndex (1,2,4),true,(179237/500000)⟩⟩,
   .regular ⟨.polynomial 34,[15, 28, 67],⟨areaIndex (1,3,8),true,(301921/1000000)⟩⟩, .regular ⟨.polynomial 35,[37, 13, 59],⟨areaIndex (1,5,9),true,(533139/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,5,9),true,(533139/1000000)⟩, ⟨areaIndex (1,3,8),true,(301921/1000000)⟩, ⟨areaIndex (1,2,4),true,(179237/500000)⟩,
   ⟨areaIndex (0,5,9),true,(520577/1000000)⟩, ⟨areaIndex (0,7,8),false,(118191/500000)⟩, ⟨areaIndex (1,4,9),true,(347561/500000)⟩,
   ⟨areaIndex (0,1,8),true,(49607/500000)⟩, ⟨areaIndex (1,3,8),false,(498103/1000000)⟩, ⟨areaIndex (0,8,9),false,(240829/500000)⟩,
   ⟨areaIndex (0,3,8),false,(211191/500000)⟩, ⟨areaIndex (2,7,9),true,(119019/1000000)⟩, ⟨areaIndex (0,5,8),true,(156607/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 36,[78, 10, 64],⟨areaIndex (2,4,9),true,(305019/1000000)⟩⟩, .regular ⟨.polynomial 37,[76, 14, 61],⟨areaIndex (2,5,9),true,(176259/500000)⟩⟩,
   .regular ⟨.polynomial 38,[14, 70, 63],⟨areaIndex (3,5,9),true,(6857/20000)⟩⟩, .regular ⟨.polynomial 39,[5, 22, 89, 88, 54],⟨areaIndex (1,2,3),true,(7749/62500)⟩⟩,
   .regular ⟨.polynomial 4,[101, 1, 99, 83, 22],⟨areaIndex (0,3,9),true,(43917/250000)⟩⟩, .regular ⟨.polynomial 40,[100, 74, 99, 39, 14],⟨areaIndex (3,5,7),true,(92239/500000)⟩⟩,
   .regular ⟨.polynomial 41,[100, 65, 35, 75, 10],⟨areaIndex (3,7,9),true,(7841/62500)⟩⟩, .regular ⟨.polynomial 7,[105, 6, 97, 93, 58],⟨areaIndex (0,2,9),true,(105993/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[101, 13, 75, 109, 3, 90, 61],⟨areaIndex (0,8,9),true,(274207/1000000)⟩⟩, .regular ⟨.polynomial 42,[3, 91, 71, 94, 78, 92, 25],⟨areaIndex (3,5,8),true,(2692/15625)⟩⟩,
   .regular ⟨.polynomial 15,[52, 3, 73, 104, 100, 79, 18],⟨areaIndex (3,4,7),true,(107867/500000)⟩⟩, .regular ⟨.polynomial 43,[105, 71, 80, 14, 104, 72, 31],⟨areaIndex (0,7,8),true,(105457/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(105457/1000000)⟩, ⟨areaIndex (3,4,7),true,(107867/500000)⟩, ⟨areaIndex (3,5,8),true,(2692/15625)⟩,
   ⟨areaIndex (0,8,9),true,(274207/1000000)⟩, ⟨areaIndex (0,2,9),true,(105993/1000000)⟩, ⟨areaIndex (3,7,9),true,(7841/62500)⟩,
   ⟨areaIndex (3,5,7),true,(92239/500000)⟩, ⟨areaIndex (0,3,9),true,(43917/250000)⟩, ⟨areaIndex (1,2,3),true,(7749/62500)⟩,
   ⟨areaIndex (3,5,9),true,(6857/20000)⟩, ⟨areaIndex (2,5,9),true,(176259/500000)⟩, ⟨areaIndex (2,4,9),true,(305019/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 44,[29, 72, 81, 12, 13, 73, 32],⟨areaIndex (1,7,8),true,(112089/1000000)⟩⟩, .regular ⟨.polynomial 45,[109, 75, 86, 1, 105, 82, 69],⟨areaIndex (4,7,8),true,(94301/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[110, 73, 56, 7, 107, 78, 62],⟨areaIndex (0,7,9),true,(46737/200000)⟩⟩, .regular ⟨.polynomial 46,[109, 3, 84],⟨areaIndex (0,3,8),true,(291457/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[58, 4, 2],⟨areaIndex (0,4,7),true,(153369/500000)⟩⟩, .regular ⟨.polynomial 47,[28, 5, 79],⟨areaIndex (0,5,7),true,(44383/125000)⟩⟩,
   .regular ⟨.polynomial 48,[29, 9, 78],⟨areaIndex (0,5,9),true,(261907/500000)⟩⟩, .regular ⟨.polynomial 24,[57, 6, 81],⟨areaIndex (1,5,7),true,(6889/20000)⟩⟩,
   .regular ⟨.polynomial 49,[89, 13, 79],⟨areaIndex (3,8,9),true,(9733/31250)⟩⟩, .regular ⟨.polynomial 50,[7, 85, 80],⟨areaIndex (4,8,9),true,(280301/1000000)⟩⟩,
   .support 51 ⟨areaIndex (3,8,9), areaIndex (0,3,8), areaIndex (0,3,9), (1023/1000)⟩ [1, 31] ⟨areaIndex (0,3,9),true,(9143/50000)⟩, .support 28 ⟨areaIndex (3,8,9), areaIndex (1,3,8), areaIndex (1,3,9), (1023/1000)⟩ [2, 30] ⟨areaIndex (1,3,9),true,(79903/500000)⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(79903/500000)⟩, ⟨areaIndex (0,3,9),true,(9143/50000)⟩, ⟨areaIndex (4,8,9),true,(280301/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(9733/31250)⟩, ⟨areaIndex (1,5,7),true,(6889/20000)⟩, ⟨areaIndex (0,5,9),true,(261907/500000)⟩,
   ⟨areaIndex (0,5,7),true,(44383/125000)⟩, ⟨areaIndex (0,4,7),true,(153369/500000)⟩, ⟨areaIndex (0,3,8),true,(291457/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(46737/200000)⟩, ⟨areaIndex (4,7,8),true,(94301/1000000)⟩, ⟨areaIndex (1,7,8),true,(112089/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 7,1,3, false⟩,[81, 13, 7, 118, 126, 109],⟨areaIndex (1,3,7),true,(58487/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,4, false⟩,[82, 14, 8, 119, 126, 78],⟨areaIndex (1,4,7),false,(1642/3125)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[83, 67, 68, 10, 129, 22, 28],⟨areaIndex (1,2,8),true,(94813/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[84, 68, 69, 11, 125, 3, 32],⟨areaIndex (1,8,9),true,(314167/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,3, false⟩,[84, 22, 10, 122, 125, 108],⟨areaIndex (2,3,7),true,(131281/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[85, 19, 40, 13, 21, 108, 27],⟨areaIndex (2,8,9),true,(90741/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,3,5, false⟩,[39, 99, 18, 124, 125, 20],⟨areaIndex (3,5,7),true,(190739/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[83, 0, 11, 6, 117, 110, 29],⟨areaIndex (2,7,9),true,(61829/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,3, true⟩,[83, 10, 4, 114, 134, 89, 9],⟨areaIndex (0,3,8),false,(417341/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,4, true⟩,[84, 11, 5, 115, 134, 123],⟨areaIndex (0,4,8),true,(5357/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,9, true⟩,[85, 12, 6, 116, 132, 89],⟨areaIndex (0,8,9),false,(480229/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,1,3, true⟩,[86, 13, 7, 117, 88, 11],⟨areaIndex (1,3,8),false,(246737/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,3,8),false,(246737/500000)⟩, ⟨areaIndex (0,8,9),false,(480229/1000000)⟩, ⟨areaIndex (0,4,8),true,(5357/50000)⟩,
   ⟨areaIndex (0,3,8),false,(417341/1000000)⟩, ⟨areaIndex (2,7,9),true,(61829/500000)⟩, ⟨areaIndex (3,5,7),true,(190739/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(90741/500000)⟩, ⟨areaIndex (2,3,7),true,(131281/1000000)⟩, ⟨areaIndex (1,8,9),true,(314167/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(94813/500000)⟩, ⟨areaIndex (1,4,7),false,(1642/3125)⟩, ⟨areaIndex (1,3,7),true,(58487/500000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 52,[105, 22],⟨areaIndex (0,3,4),true,(694151/1000000)⟩⟩, .regular ⟨.polynomial 53,[25, 96],⟨areaIndex (0,4,9),true,(705307/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[107, 24],⟨areaIndex (1,3,4),true,(694151/1000000)⟩⟩, .regular ⟨.polynomial 30,[26, 98],⟨areaIndex (1,4,9),true,(711939/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[97, 24, 6],⟨areaIndex (3,4,8),false,(436463/1000000)⟩⟩, .regular ⟨.polynomial 31,[8, 135, 110],⟨areaIndex (0,7,8),false,(231341/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[15, 124, 119],⟨areaIndex (1,2,4),true,(187813/500000)⟩⟩, .regular ⟨.polynomial 34,[18, 30, 112],⟨areaIndex (1,3,8),true,(322063/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[82, 16, 104],⟨areaIndex (1,5,9),true,(17079/31250)⟩⟩, .regular ⟨.polynomial 56,[16, 119, 114],⟨areaIndex (2,3,8),true,(317281/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[124, 14, 110],⟨areaIndex (2,4,9),true,(154829/500000)⟩⟩, .regular ⟨.polynomial 37,[122, 17, 107],⟨areaIndex (2,5,9),true,(183741/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(183741/500000)⟩, ⟨areaIndex (2,4,9),true,(154829/500000)⟩, ⟨areaIndex (2,3,8),true,(317281/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(17079/31250)⟩, ⟨areaIndex (1,3,8),true,(322063/1000000)⟩, ⟨areaIndex (1,2,4),true,(187813/500000)⟩,
   ⟨areaIndex (0,7,8),false,(231341/1000000)⟩, ⟨areaIndex (3,4,8),false,(436463/1000000)⟩, ⟨areaIndex (1,4,9),true,(711939/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(694151/1000000)⟩, ⟨areaIndex (0,4,9),true,(705307/1000000)⟩, ⟨areaIndex (0,3,4),true,(694151/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 38,[17, 41, 109],⟨areaIndex (3,5,9),true,(81839/200000)⟩⟩, .regular ⟨.polynomial 57,[152, 9, 150, 135, 103],⟨areaIndex (0,1,9),true,(49257/500000)⟩⟩,
   .regular ⟨.polynomial 39,[7, 26, 136, 11, 101],⟨areaIndex (1,2,3),true,(139973/1000000)⟩⟩, .regular ⟨.polynomial 58,[153, 40, 145, 12, 108],⟨areaIndex (1,3,7),true,(116991/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[149, 21, 146, 132, 108],⟨areaIndex (2,3,7),true,(2082/15625)⟩⟩, .regular ⟨.polynomial 4,[150, 4, 148, 132, 71],⟨areaIndex (0,3,9),true,(48973/250000)⟩⟩,
   .regular ⟨.polynomial 40,[149, 123, 148, 44, 21],⟨areaIndex (3,5,7),true,(193043/1000000)⟩⟩, .regular ⟨.polynomial 5,[156, 33, 17, 137, 106],⟨areaIndex (0,4,8),true,(54161/500000)⟩⟩,
   .regular ⟨.polynomial 41,[150, 115, 41, 125, 14],⟨areaIndex (3,7,9),true,(2052/15625)⟩⟩, .regular ⟨.polynomial 59,[41, 35, 1, 36, 22],⟨areaIndex (3,4,8),true,(240371/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[8, 11, 20, 144, 109],⟨areaIndex (0,2,9),true,(10797/100000)⟩⟩, .regular ⟨.polynomial 9,[142, 43, 125, 161, 141, 154, 116],⟨areaIndex (1,5,8),true,(141369/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(141369/1000000)⟩, ⟨areaIndex (0,2,9),true,(10797/100000)⟩, ⟨areaIndex (3,4,8),true,(240371/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(2052/15625)⟩, ⟨areaIndex (0,4,8),true,(54161/500000)⟩, ⟨areaIndex (3,5,7),true,(193043/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(48973/250000)⟩, ⟨areaIndex (2,3,7),true,(2082/15625)⟩, ⟨areaIndex (1,3,7),true,(116991/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(139973/1000000)⟩, ⟨areaIndex (0,1,9),true,(49257/500000)⟩, ⟨areaIndex (3,5,9),true,(81839/200000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 12,[44, 20, 39, 161, 6, 142, 113],⟨areaIndex (0,8,9),true,(295841/1000000)⟩⟩, .regular ⟨.polynomial 42,[6, 143, 123, 22, 130, 144, 35],⟨areaIndex (3,5,8),true,(11303/62500)⟩⟩,
   .regular ⟨.polynomial 15,[6, 5, 40, 156, 24, 131, 27],⟨areaIndex (3,4,7),true,(220493/1000000)⟩⟩, .regular ⟨.polynomial 43,[157, 123, 132, 44, 47, 124, 83],⟨areaIndex (0,7,8),true,(107311/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[12, 124, 133, 19, 20, 125, 84],⟨areaIndex (1,7,8),true,(58223/500000)⟩⟩, .regular ⟨.polynomial 60,[12, 125, 134, 17, 19, 126, 85],⟨areaIndex (2,7,8),true,(96647/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[29, 128, 139, 2, 158, 135, 122],⟨areaIndex (4,7,8),true,(94513/1000000)⟩⟩, .regular ⟨.polynomial 18,[30, 126, 11, 10, 51, 131, 26],⟨areaIndex (0,7,9),true,(242603/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[162, 4, 137],⟨areaIndex (0,3,8),true,(293311/1000000)⟩⟩, .regular ⟨.polynomial 20,[13, 5, 2],⟨areaIndex (0,4,7),true,(155073/500000)⟩⟩,
   .regular ⟨.polynomial 47,[81, 6, 132],⟨areaIndex (0,5,7),true,(178459/500000)⟩⟩, .regular ⟨.polynomial 48,[82, 10, 131],⟨areaIndex (0,5,9),true,(68181/125000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(68181/125000)⟩, ⟨areaIndex (0,5,7),true,(178459/500000)⟩, ⟨areaIndex (0,4,7),true,(155073/500000)⟩,
   ⟨areaIndex (0,3,8),true,(293311/1000000)⟩, ⟨areaIndex (0,7,9),true,(242603/1000000)⟩, ⟨areaIndex (4,7,8),true,(94513/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(96647/1000000)⟩, ⟨areaIndex (1,7,8),true,(58223/500000)⟩, ⟨areaIndex (0,7,8),true,(107311/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(220493/1000000)⟩, ⟨areaIndex (3,5,8),true,(11303/62500)⟩, ⟨areaIndex (0,8,9),true,(295841/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 24,[12, 7, 134],⟨areaIndex (1,5,7),true,(70163/200000)⟩⟩, .regular ⟨.polynomial 49,[142, 16, 132],⟨areaIndex (3,8,9),true,(19833/62500)⟩⟩,
   .regular ⟨.polynomial 50,[7, 138, 133],⟨areaIndex (4,8,9),true,(280513/1000000)⟩⟩, .support 28 ⟨areaIndex (3,8,9), areaIndex (1,3,8), areaIndex (1,3,9), (1023/1000)⟩ [1, 39] ⟨areaIndex (1,3,9),true,(32851/200000)⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,1,3, false⟩,[133, 13, 6, 170, 178, 37],⟨areaIndex (1,3,7),true,(58933/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,4, false⟩,[134, 14, 7, 171, 178, 130],⟨areaIndex (1,4,7),false,(103961/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[135, 20, 22, 9, 181, 27, 35],⟨areaIndex (1,2,8),true,(49591/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[136, 21, 23, 10, 29, 3, 39],⟨areaIndex (1,8,9),true,(40313/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,3, false⟩,[136, 25, 9, 174, 177, 160],⟨areaIndex (2,3,7),true,(133971/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[137, 19, 92, 12, 22, 160, 33],⟨areaIndex (2,8,9),true,(46887/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,3,5, false⟩,[49, 151, 18, 176, 177, 20],⟨areaIndex (3,5,7),true,(3899/20000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[135, 0, 10, 6, 169, 162, 35],⟨areaIndex (2,7,9),true,(125673/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(125673/1000000)⟩, ⟨areaIndex (3,5,7),true,(3899/20000)⟩, ⟨areaIndex (2,8,9),true,(46887/250000)⟩,
   ⟨areaIndex (2,3,7),true,(133971/1000000)⟩, ⟨areaIndex (1,8,9),true,(40313/125000)⟩, ⟨areaIndex (1,2,8),true,(49591/250000)⟩,
   ⟨areaIndex (1,4,7),false,(103961/200000)⟩, ⟨areaIndex (1,3,7),true,(58933/500000)⟩, ⟨areaIndex (1,3,9),true,(32851/200000)⟩,
   ⟨areaIndex (4,8,9),true,(280513/1000000)⟩, ⟨areaIndex (3,8,9),true,(19833/62500)⟩, ⟨areaIndex (1,5,7),true,(70163/200000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,4), 8,0,3, true⟩,[135, 9, 4, 166, 186, 141, 30],⟨areaIndex (0,3,8),false,(6496/15625)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,4, true⟩,[136, 10, 5, 167, 186, 47],⟨areaIndex (0,4,8),true,(27087/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,9, true⟩,[137, 11, 6, 168, 36, 141],⟨areaIndex (0,8,9),false,(479737/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,1,3, true⟩,[138, 12, 7, 169, 140, 11],⟨areaIndex (1,3,8),false,(308/625)⟩⟩,
   .regular ⟨.polynomial 52,[157, 21],⟨areaIndex (0,3,4),true,(694363/1000000)⟩⟩, .regular ⟨.polynomial 53,[25, 148],⟨areaIndex (0,4,9),true,(707161/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[159, 23],⟨areaIndex (1,3,4),true,(694363/1000000)⟩⟩, .regular ⟨.polynomial 30,[26, 150],⟨areaIndex (1,4,9),true,(89537/125000)⟩⟩,
   .regular ⟨.polynomial 55,[149, 23, 6],⟨areaIndex (3,4,8),false,(433401/1000000)⟩⟩, .regular ⟨.polynomial 31,[8, 187, 162],⟨areaIndex (0,7,8),false,(14359/62500)⟩⟩,
   .regular ⟨.polynomial 33,[15, 176, 171],⟨areaIndex (1,2,4),true,(96091/250000)⟩⟩, .regular ⟨.polynomial 34,[18, 30, 164],⟨areaIndex (1,3,8),true,(20457/62500)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(20457/62500)⟩, ⟨areaIndex (1,2,4),true,(96091/250000)⟩, ⟨areaIndex (0,7,8),false,(14359/62500)⟩,
   ⟨areaIndex (3,4,8),false,(433401/1000000)⟩, ⟨areaIndex (1,4,9),true,(89537/125000)⟩, ⟨areaIndex (1,3,4),true,(694363/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(707161/1000000)⟩, ⟨areaIndex (0,3,4),true,(694363/1000000)⟩, ⟨areaIndex (1,3,8),false,(308/625)⟩,
   ⟨areaIndex (0,8,9),false,(479737/1000000)⟩, ⟨areaIndex (0,4,8),true,(27087/250000)⟩, ⟨areaIndex (0,3,8),false,(6496/15625)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 35,[36, 16, 156],⟨areaIndex (1,5,9),true,(556873/1000000)⟩⟩, .regular ⟨.polynomial 56,[16, 31, 166],⟨areaIndex (2,3,8),true,(161809/500000)⟩⟩,
   .regular ⟨.polynomial 36,[176, 14, 162],⟨areaIndex (2,4,9),true,(311673/1000000)⟩⟩, .regular ⟨.polynomial 37,[174, 17, 159],⟨areaIndex (2,5,9),true,(93387/250000)⟩⟩,
   .regular ⟨.polynomial 38,[17, 43, 161],⟨areaIndex (3,5,9),true,(209639/500000)⟩⟩, .regular ⟨.polynomial 57,[204, 9, 202, 187, 155],⟨areaIndex (0,1,9),true,(24759/250000)⟩⟩,
   .regular ⟨.polynomial 39,[7, 26, 188, 11, 153],⟨areaIndex (1,2,3),true,(28697/200000)⟩⟩, .regular ⟨.polynomial 58,[205, 40, 197, 12, 160],⟨areaIndex (1,3,7),true,(11789/100000)⟩⟩,
   .regular ⟨.polynomial 3,[201, 21, 198, 184, 160],⟨areaIndex (2,3,7),true,(13457/100000)⟩⟩, .regular ⟨.polynomial 4,[202, 4, 200, 184, 123],⟨areaIndex (0,3,9),true,(39793/200000)⟩⟩,
   .regular ⟨.polynomial 40,[201, 175, 200, 44, 21],⟨areaIndex (3,5,7),true,(195699/1000000)⟩⟩, .regular ⟨.polynomial 5,[208, 32, 17, 189, 158],⟨areaIndex (0,4,8),true,(54271/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(54271/500000)⟩, ⟨areaIndex (3,5,7),true,(195699/1000000)⟩, ⟨areaIndex (0,3,9),true,(39793/200000)⟩,
   ⟨areaIndex (2,3,7),true,(13457/100000)⟩, ⟨areaIndex (1,3,7),true,(11789/100000)⟩, ⟨areaIndex (1,2,3),true,(28697/200000)⟩,
   ⟨areaIndex (0,1,9),true,(24759/250000)⟩, ⟨areaIndex (3,5,9),true,(209639/500000)⟩, ⟨areaIndex (2,5,9),true,(93387/250000)⟩,
   ⟨areaIndex (2,4,9),true,(311673/1000000)⟩, ⟨areaIndex (2,3,8),true,(161809/500000)⟩, ⟨areaIndex (1,5,9),true,(556873/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 41,[202, 167, 40, 177, 14],⟨areaIndex (3,7,9),true,(135851/1000000)⟩⟩, .regular ⟨.polynomial 59,[40, 34, 1, 35, 22],⟨areaIndex (3,4,8),true,(243301/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[8, 11, 20, 196, 161],⟨areaIndex (0,2,9),true,(108569/1000000)⟩⟩, .regular ⟨.polynomial 9,[194, 42, 177, 213, 193, 206, 168],⟨areaIndex (1,5,8),true,(141667/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[43, 20, 38, 213, 6, 194, 165],⟨areaIndex (0,8,9),true,(299857/1000000)⟩⟩, .regular ⟨.polynomial 42,[6, 195, 175, 22, 182, 196, 35],⟨areaIndex (3,5,8),true,(183321/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[6, 5, 39, 208, 24, 183, 27],⟨areaIndex (3,4,7),true,(222203/1000000)⟩⟩, .regular ⟨.polynomial 43,[209, 175, 184, 43, 46, 176, 135],⟨areaIndex (0,7,8),true,(110087/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[12, 176, 185, 19, 20, 177, 136],⟨areaIndex (1,7,8),true,(59197/500000)⟩⟩, .regular ⟨.polynomial 60,[12, 177, 186, 17, 19, 178, 137],⟨areaIndex (2,7,8),true,(98269/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[29, 180, 191, 2, 210, 187, 174],⟨areaIndex (4,7,8),true,(94829/1000000)⟩⟩, .regular ⟨.polynomial 18,[30, 178, 11, 10, 50, 183, 26],⟨areaIndex (0,7,9),true,(245959/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(245959/1000000)⟩, ⟨areaIndex (4,7,8),true,(94829/1000000)⟩, ⟨areaIndex (2,7,8),true,(98269/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(59197/500000)⟩, ⟨areaIndex (0,7,8),true,(110087/1000000)⟩, ⟨areaIndex (3,4,7),true,(222203/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(183321/1000000)⟩, ⟨areaIndex (0,8,9),true,(299857/1000000)⟩, ⟨areaIndex (1,5,8),true,(141667/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(108569/1000000)⟩, ⟨areaIndex (3,4,8),true,(243301/1000000)⟩, ⟨areaIndex (3,7,9),true,(135851/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 46,[214, 4, 189],⟨areaIndex (0,3,8),true,(296087/1000000)⟩⟩, .regular ⟨.polynomial 61,[36, 8, 47],⟨areaIndex (0,3,9),true,(201441/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[14, 6, 3],⟨areaIndex (0,4,7),true,(156729/500000)⟩⟩, .regular ⟨.polynomial 47,[134, 7, 185],⟨areaIndex (0,5,7),true,(179847/500000)⟩⟩,
   .regular ⟨.polynomial 48,[135, 11, 184],⟨areaIndex (0,5,9),true,(68683/125000)⟩⟩, .regular ⟨.polynomial 24,[13, 8, 187],⟨areaIndex (1,5,7),true,(353061/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[195, 17, 185],⟨areaIndex (3,8,9),true,(321851/1000000)⟩⟩, .regular ⟨.polynomial 50,[8, 191, 186],⟨areaIndex (4,8,9),true,(280829/1000000)⟩⟩,
   .support 28 ⟨areaIndex (3,8,9), areaIndex (1,3,8), areaIndex (1,3,9), (1023/1000)⟩ [1, 40] ⟨areaIndex (1,3,9),true,(20851/125000)⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,3, false⟩,[186, 14, 6, 223, 231, 38],⟨areaIndex (1,3,7),true,(29551/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,1,4, false⟩,[187, 15, 7, 224, 231, 183],⟨areaIndex (1,4,7),false,(517781/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[188, 21, 23, 10, 234, 28, 36],⟨areaIndex (1,2,8),true,(20287/100000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(20287/100000)⟩, ⟨areaIndex (1,4,7),false,(517781/1000000)⟩, ⟨areaIndex (1,3,7),true,(29551/250000)⟩,
   ⟨areaIndex (1,3,9),true,(20851/125000)⟩, ⟨areaIndex (4,8,9),true,(280829/1000000)⟩, ⟨areaIndex (3,8,9),true,(321851/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(353061/1000000)⟩, ⟨areaIndex (0,5,9),true,(68683/125000)⟩, ⟨areaIndex (0,5,7),true,(179847/500000)⟩,
   ⟨areaIndex (0,4,7),true,(156729/500000)⟩, ⟨areaIndex (0,3,9),true,(201441/1000000)⟩, ⟨areaIndex (0,3,8),true,(296087/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[189, 22, 24, 11, 30, 3, 40],⟨areaIndex (1,8,9),true,(163353/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,3, false⟩,[189, 26, 9, 227, 230, 213],⟨areaIndex (2,3,7),true,(67403/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[190, 20, 145, 13, 23, 213, 34],⟨areaIndex (2,8,9),true,(95311/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,3,5, false⟩,[50, 204, 19, 229, 230, 21],⟨areaIndex (3,5,7),true,(49063/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[188, 0, 10, 6, 222, 215, 36],⟨areaIndex (2,7,9),true,(126491/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,3, true⟩,[188, 9, 4, 219, 239, 194, 15],⟨areaIndex (0,3,8),false,(414813/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,4, true⟩,[189, 10, 5, 220, 239, 48],⟨areaIndex (0,4,8),true,(108581/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,9, true⟩,[190, 11, 6, 221, 37, 194],⟨areaIndex (0,8,9),false,(19169/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,1,3, true⟩,[191, 12, 7, 222, 193, 11],⟨areaIndex (1,3,8),false,(492221/1000000)⟩⟩, .regular ⟨.polynomial 52,[210, 22],⟨areaIndex (0,3,4),true,(694679/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[26, 201],⟨areaIndex (0,4,9),true,(709937/1000000)⟩⟩, .regular ⟨.polynomial 54,[212, 24],⟨areaIndex (1,3,4),true,(694679/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(694679/1000000)⟩, ⟨areaIndex (0,4,9),true,(709937/1000000)⟩, ⟨areaIndex (0,3,4),true,(694679/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(492221/1000000)⟩, ⟨areaIndex (0,8,9),false,(19169/40000)⟩, ⟨areaIndex (0,4,8),true,(108581/1000000)⟩,
   ⟨areaIndex (0,3,8),false,(414813/1000000)⟩, ⟨areaIndex (2,7,9),true,(126491/1000000)⟩, ⟨areaIndex (3,5,7),true,(49063/250000)⟩,
   ⟨areaIndex (2,8,9),true,(95311/500000)⟩, ⟨areaIndex (2,3,7),true,(67403/500000)⟩, ⟨areaIndex (1,8,9),true,(163353/500000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 30,[27, 203],⟨areaIndex (1,4,9),true,(179561/250000)⟩⟩, .regular ⟨.polynomial 55,[202, 24, 6],⟨areaIndex (3,4,8),false,(53799/125000)⟩⟩,
   .regular ⟨.polynomial 31,[8, 240, 215],⟨areaIndex (0,7,8),false,(228813/1000000)⟩⟩, .regular ⟨.polynomial 33,[15, 229, 224],⟨areaIndex (1,2,4),true,(38887/100000)⟩⟩,
   .regular ⟨.polynomial 34,[18, 31, 217],⟨areaIndex (1,3,8),true,(164799/500000)⟩⟩, .regular ⟨.polynomial 35,[37, 16, 209],⟨areaIndex (1,5,9),true,(561373/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[16, 32, 219],⟨areaIndex (2,3,8),true,(13043/40000)⟩⟩, .regular ⟨.polynomial 36,[229, 14, 215],⟨areaIndex (2,4,9),true,(312491/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[227, 17, 212],⟨areaIndex (2,5,9),true,(188311/500000)⟩⟩, .regular ⟨.polynomial 57,[256, 8, 254, 239, 207],⟨areaIndex (0,1,9),true,(9927/100000)⟩⟩,
   .regular ⟨.polynomial 39,[6, 25, 240, 10, 205],⟨areaIndex (1,2,3),true,(29093/200000)⟩⟩, .regular ⟨.polynomial 58,[257, 40, 249, 11, 212],⟨areaIndex (1,3,7),true,(739/6250)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(739/6250)⟩, ⟨areaIndex (1,2,3),true,(29093/200000)⟩, ⟨areaIndex (0,1,9),true,(9927/100000)⟩,
   ⟨areaIndex (2,5,9),true,(188311/500000)⟩, ⟨areaIndex (2,4,9),true,(312491/1000000)⟩, ⟨areaIndex (2,3,8),true,(13043/40000)⟩,
   ⟨areaIndex (1,5,9),true,(561373/1000000)⟩, ⟨areaIndex (1,3,8),true,(164799/500000)⟩, ⟨areaIndex (1,2,4),true,(38887/100000)⟩,
   ⟨areaIndex (0,7,8),false,(228813/1000000)⟩, ⟨areaIndex (3,4,8),false,(53799/125000)⟩, ⟨areaIndex (1,4,9),true,(179561/250000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 62,[253, 225, 250, 5, 18],⟨areaIndex (2,3,7),true,(13509/100000)⟩⟩, .regular ⟨.polynomial 40,[252, 226, 251, 43, 19],⟨areaIndex (3,5,7),true,(196693/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[259, 30, 15, 240, 209],⟨areaIndex (0,4,8),true,(108871/1000000)⟩⟩, .regular ⟨.polynomial 41,[253, 218, 39, 228, 12],⟨areaIndex (3,7,9),true,(17221/125000)⟩⟩,
   .regular ⟨.polynomial 59,[39, 32, 1, 33, 20],⟨areaIndex (3,4,8),true,(246627/1000000)⟩⟩, .regular ⟨.polynomial 7,[7, 9, 18, 247, 212],⟨areaIndex (0,2,9),true,(109033/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[245, 41, 228, 264, 244, 257, 219],⟨areaIndex (1,5,8),true,(28423/200000)⟩⟩, .regular ⟨.polynomial 63,[245, 41, 35, 265, 18, 42, 220],⟨areaIndex (1,8,9),true,(8219/25000)⟩⟩,
   .regular ⟨.polynomial 12,[43, 19, 37, 265, 42, 246, 217],⟨areaIndex (0,8,9),true,(60721/200000)⟩⟩, .regular ⟨.polynomial 42,[7, 247, 227, 21, 234, 248, 34],⟨areaIndex (3,5,8),true,(184273/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[7, 6, 38, 260, 23, 235, 26],⟨areaIndex (3,4,7),true,(223569/1000000)⟩⟩, .regular ⟨.polynomial 43,[261, 227, 236, 42, 46, 228, 187],⟨areaIndex (0,7,8),true,(110889/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(110889/1000000)⟩, ⟨areaIndex (3,4,7),true,(223569/1000000)⟩, ⟨areaIndex (3,5,8),true,(184273/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(60721/200000)⟩, ⟨areaIndex (1,8,9),true,(8219/25000)⟩, ⟨areaIndex (1,5,8),true,(28423/200000)⟩,
   ⟨areaIndex (0,2,9),true,(109033/1000000)⟩, ⟨areaIndex (3,4,8),true,(246627/1000000)⟩, ⟨areaIndex (3,7,9),true,(17221/125000)⟩,
   ⟨areaIndex (0,4,8),true,(108871/1000000)⟩, ⟨areaIndex (3,5,7),true,(196693/1000000)⟩, ⟨areaIndex (2,3,7),true,(13509/100000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 44,[12, 228, 237, 18, 19, 229, 188],⟨areaIndex (1,7,8),true,(119237/1000000)⟩⟩, .regular ⟨.polynomial 60,[12, 229, 238, 16, 18, 230, 189],⟨areaIndex (2,7,8),true,(12373/125000)⟩⟩,
   .regular ⟨.polynomial 45,[28, 232, 243, 2, 262, 239, 226],⟨areaIndex (4,7,8),true,(94947/1000000)⟩⟩, .regular ⟨.polynomial 18,[29, 230, 12, 11, 50, 235, 25],⟨areaIndex (0,7,9),true,(31117/125000)⟩⟩,
   .regular ⟨.polynomial 46,[266, 4, 241],⟨areaIndex (0,3,8),true,(296889/1000000)⟩⟩, .regular ⟨.polynomial 61,[35, 8, 46],⟨areaIndex (0,3,9),true,(210643/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[15, 6, 3],⟨areaIndex (0,4,7),true,(314707/1000000)⟩⟩, .regular ⟨.polynomial 48,[186, 10, 235],⟨areaIndex (0,5,9),true,(138303/250000)⟩⟩,
   .regular ⟨.polynomial 24,[13, 7, 238],⟨areaIndex (1,5,7),true,(22147/62500)⟩⟩, .regular ⟨.polynomial 64,[14, 13, 237],⟨areaIndex (1,5,9),true,(4511/8000)⟩⟩,
   .regular ⟨.polynomial 25,[21, 8, 247],⟨areaIndex (2,3,8),true,(163537/500000)⟩⟩, .regular ⟨.polynomial 49,[248, 19, 238],⟨areaIndex (3,8,9),true,(40471/125000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(40471/125000)⟩, ⟨areaIndex (2,3,8),true,(163537/500000)⟩, ⟨areaIndex (1,5,9),true,(4511/8000)⟩,
   ⟨areaIndex (1,5,7),true,(22147/62500)⟩, ⟨areaIndex (0,5,9),true,(138303/250000)⟩, ⟨areaIndex (0,4,7),true,(314707/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(210643/1000000)⟩, ⟨areaIndex (0,3,8),true,(296889/1000000)⟩, ⟨areaIndex (0,7,9),true,(31117/125000)⟩,
   ⟨areaIndex (4,7,8),true,(94947/1000000)⟩, ⟨areaIndex (2,7,8),true,(12373/125000)⟩, ⟨areaIndex (1,7,8),true,(119237/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 50,[9, 244, 239],⟨areaIndex (4,8,9),true,(280947/1000000)⟩⟩, .support 28 ⟨areaIndex (3,8,9), areaIndex (1,3,8), areaIndex (1,3,9), (1023/1000)⟩ [1, 40] ⟨areaIndex (1,3,9),true,(33597/200000)⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,1,3, false⟩,[239, 15, 7, 276, 284, 38],⟨areaIndex (1,3,7),true,(118491/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[240, 22, 24, 10, 286, 28, 35],⟨areaIndex (1,2,8),true,(20503/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[240, 18, 195, 11, 22, 263, 31],⟨areaIndex (2,8,9),true,(48007/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,2,3, false⟩,[47, 254, 17, 279, 282, 6],⟨areaIndex (2,3,7),true,(67657/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,3,5, false⟩,[48, 255, 18, 280, 281, 20],⟨areaIndex (3,5,7),true,(98453/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[239, 0, 10, 4, 273, 266, 34],⟨areaIndex (2,7,9),true,(6347/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,3, true⟩,[239, 7, 24, 270, 290, 245, 14],⟨areaIndex (0,3,8),false,(10343/25000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,4, true⟩,[240, 8, 25, 271, 290, 46],⟨areaIndex (0,4,8),true,(21777/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,9, true⟩,[241, 9, 26, 272, 36, 245],⟨areaIndex (0,8,9),false,(479021/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,1,3, true⟩,[242, 10, 27, 273, 244, 9],⟨areaIndex (1,3,8),false,(245991/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,3,8),false,(245991/500000)⟩, ⟨areaIndex (0,8,9),false,(479021/1000000)⟩, ⟨areaIndex (0,4,8),true,(21777/200000)⟩,
   ⟨areaIndex (0,3,8),false,(10343/25000)⟩, ⟨areaIndex (2,7,9),true,(6347/50000)⟩, ⟨areaIndex (3,5,7),true,(98453/500000)⟩,
   ⟨areaIndex (2,3,7),true,(67657/500000)⟩, ⟨areaIndex (2,8,9),true,(48007/250000)⟩, ⟨areaIndex (1,2,8),true,(20503/100000)⟩,
   ⟨areaIndex (1,3,7),true,(118491/1000000)⟩, ⟨areaIndex (1,3,9),true,(33597/200000)⟩, ⟨areaIndex (4,8,9),true,(280947/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 52,[261, 21],⟨areaIndex (0,3,4),true,(694797/1000000)⟩⟩, .regular ⟨.polynomial 53,[25, 252],⟨areaIndex (0,4,9),true,(710739/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[263, 23],⟨areaIndex (1,3,4),true,(694797/1000000)⟩⟩, .regular ⟨.polynomial 30,[26, 254],⟨areaIndex (1,4,9),true,(719087/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[253, 23, 6],⟨areaIndex (3,4,8),false,(214643/500000)⟩⟩, .regular ⟨.polynomial 31,[8, 291, 266],⟨areaIndex (0,7,8),false,(5693/25000)⟩⟩,
   .regular ⟨.polynomial 33,[14, 280, 275],⟨areaIndex (1,2,4),true,(39103/100000)⟩⟩, .regular ⟨.polynomial 34,[16, 30, 268],⟨areaIndex (1,3,8),true,(41341/125000)⟩⟩,
   .regular ⟨.polynomial 56,[14, 30, 269],⟨areaIndex (2,3,8),true,(163649/500000)⟩⟩, .regular ⟨.polynomial 36,[279, 13, 265],⟨areaIndex (2,4,9),true,(15647/50000)⟩⟩,
   .regular ⟨.polynomial 37,[277, 17, 262],⟨areaIndex (2,5,9),true,(94507/250000)⟩⟩, .regular ⟨.polynomial 57,[306, 7, 304, 289, 257],⟨areaIndex (0,1,9),true,(99371/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(99371/1000000)⟩, ⟨areaIndex (2,5,9),true,(94507/250000)⟩, ⟨areaIndex (2,4,9),true,(15647/50000)⟩,
   ⟨areaIndex (2,3,8),true,(163649/500000)⟩, ⟨areaIndex (1,3,8),true,(41341/125000)⟩, ⟨areaIndex (1,2,4),true,(39103/100000)⟩,
   ⟨areaIndex (0,7,8),false,(5693/25000)⟩, ⟨areaIndex (3,4,8),false,(214643/500000)⟩, ⟨areaIndex (1,4,9),true,(719087/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(694797/1000000)⟩, ⟨areaIndex (0,4,9),true,(710739/1000000)⟩, ⟨areaIndex (0,3,4),true,(694797/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 39,[5, 22, 290, 9, 255],⟨areaIndex (1,2,3),true,(146399/1000000)⟩⟩, .regular ⟨.polynomial 62,[302, 274, 299, 4, 16],⟨areaIndex (2,3,7),true,(67861/500000)⟩⟩,
   .regular ⟨.polynomial 5,[307, 25, 12, 288, 257],⟨areaIndex (0,4,8),true,(108969/1000000)⟩⟩, .regular ⟨.polynomial 41,[301, 266, 35, 276, 9],⟨areaIndex (3,7,9),true,(27929/200000)⟩⟩,
   .regular ⟨.polynomial 59,[35, 27, 1, 28, 17],⟨areaIndex (3,4,8),true,(247777/1000000)⟩⟩, .regular ⟨.polynomial 65,[36, 271, 220, 278, 11],⟨areaIndex (3,5,8),true,(92603/500000)⟩⟩,
   .regular ⟨.polynomial 7,[6, 8, 16, 296, 261],⟨areaIndex (0,2,9),true,(54601/500000)⟩⟩, .regular ⟨.polynomial 9,[294, 38, 277, 313, 293, 306, 268],⟨areaIndex (1,5,8),true,(35561/250000)⟩⟩,
   .regular ⟨.polynomial 63,[294, 38, 31, 314, 16, 39, 269],⟨areaIndex (1,8,9),true,(82699/250000)⟩⟩, .regular ⟨.polynomial 12,[40, 17, 33, 314, 39, 295, 266],⟨areaIndex (0,8,9),true,(305759/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[315, 6, 18, 308, 10, 47, 269],⟨areaIndex (1,3,7),true,(118669/1000000)⟩⟩, .regular ⟨.polynomial 15,[8, 7, 34, 309, 21, 284, 24],⟨areaIndex (3,4,7),true,(112149/500000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(112149/500000)⟩, ⟨areaIndex (1,3,7),true,(118669/1000000)⟩, ⟨areaIndex (0,8,9),true,(305759/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(82699/250000)⟩, ⟨areaIndex (1,5,8),true,(35561/250000)⟩, ⟨areaIndex (0,2,9),true,(54601/500000)⟩,
   ⟨areaIndex (3,5,8),true,(92603/500000)⟩, ⟨areaIndex (3,4,8),true,(247777/1000000)⟩, ⟨areaIndex (3,7,9),true,(27929/200000)⟩,
   ⟨areaIndex (0,4,8),true,(108969/1000000)⟩, ⟨areaIndex (2,3,7),true,(67861/500000)⟩, ⟨areaIndex (1,2,3),true,(146399/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 43,[310, 276, 285, 40, 43, 277, 236],⟨areaIndex (0,7,8),true,(111427/1000000)⟩⟩, .regular ⟨.polynomial 44,[2, 277, 286, 39, 17, 278, 237],⟨areaIndex (1,7,8),true,(119717/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[12, 278, 287, 15, 17, 279, 238],⟨areaIndex (2,7,8),true,(99369/1000000)⟩⟩, .regular ⟨.polynomial 45,[26, 281, 292, 2, 311, 288, 275],⟨areaIndex (4,7,8),true,(11877/125000)⟩⟩,
   .regular ⟨.polynomial 18,[27, 279, 13, 12, 47, 284, 23],⟨areaIndex (0,7,9),true,(62571/250000)⟩⟩, .regular ⟨.polynomial 46,[315, 4, 290],⟨areaIndex (0,3,8),true,(297427/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[33, 8, 42],⟨areaIndex (0,3,9),true,(215807/1000000)⟩⟩, .regular ⟨.polynomial 48,[234, 9, 283],⟨areaIndex (0,5,9),true,(277683/500000)⟩⟩,
   .regular ⟨.polynomial 23,[9, 6, 293],⟨areaIndex (1,3,8),true,(165693/500000)⟩⟩, .regular ⟨.polynomial 24,[13, 7, 287],⟨areaIndex (1,5,7),true,(354961/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[14, 13, 286],⟨areaIndex (1,5,9),true,(14151/25000)⟩⟩, .regular ⟨.polynomial 25,[21, 8, 296],⟨areaIndex (2,3,8),true,(328091/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(328091/1000000)⟩, ⟨areaIndex (1,5,9),true,(14151/25000)⟩, ⟨areaIndex (1,5,7),true,(354961/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(165693/500000)⟩, ⟨areaIndex (0,5,9),true,(277683/500000)⟩, ⟨areaIndex (0,3,9),true,(215807/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(297427/1000000)⟩, ⟨areaIndex (0,7,9),true,(62571/250000)⟩, ⟨areaIndex (4,7,8),true,(11877/125000)⟩,
   ⟨areaIndex (2,7,8),true,(99369/1000000)⟩, ⟨areaIndex (1,7,8),true,(119717/1000000)⟩, ⟨areaIndex (0,7,8),true,(111427/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 49,[297, 20, 287],⟨areaIndex (3,8,9),true,(65129/200000)⟩⟩, .regular ⟨.polynomial 50,[9, 293, 288],⟨areaIndex (4,8,9),true,(35127/125000)⟩⟩,
   .support 28 ⟨areaIndex (3,8,9), areaIndex (1,3,8), areaIndex (1,3,9), (1023/1000)⟩ [1, 38] ⟨areaIndex (1,3,9),true,(33807/200000)⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[288, 22, 24, 9, 334, 26, 32],⟨areaIndex (1,2,8),true,(103059/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[288, 22, 243, 10, 21, 311, 29],⟨areaIndex (2,8,9),true,(192729/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,2,3, false⟩,[44, 302, 16, 327, 330, 5],⟨areaIndex (2,3,7),true,(1359/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,3,5, false⟩,[45, 303, 17, 328, 329, 24],⟨areaIndex (3,5,7),true,(49409/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[287, 0, 9, 20, 321, 314, 32],⟨areaIndex (2,7,9),true,(127159/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,3, true⟩,[287, 6, 23, 318, 338, 293, 13],⟨areaIndex (0,3,8),false,(25819/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,4, true⟩,[288, 7, 24, 319, 338, 43],⟨areaIndex (0,4,8),true,(54489/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,9, true⟩,[289, 8, 25, 320, 34, 293],⟨areaIndex (0,8,9),false,(478913/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,1,3, true⟩,[290, 9, 26, 321, 292, 8],⟨areaIndex (1,3,8),false,(122951/250000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,3,8),false,(122951/250000)⟩, ⟨areaIndex (0,8,9),false,(478913/1000000)⟩, ⟨areaIndex (0,4,8),true,(54489/500000)⟩,
   ⟨areaIndex (0,3,8),false,(25819/62500)⟩, ⟨areaIndex (2,7,9),true,(127159/1000000)⟩, ⟨areaIndex (3,5,7),true,(49409/250000)⟩,
   ⟨areaIndex (2,3,7),true,(1359/10000)⟩, ⟨areaIndex (2,8,9),true,(192729/1000000)⟩, ⟨areaIndex (1,2,8),true,(103059/500000)⟩,
   ⟨areaIndex (1,3,9),true,(33807/200000)⟩, ⟨areaIndex (4,8,9),true,(35127/125000)⟩, ⟨areaIndex (3,8,9),true,(65129/200000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,4), 8,1,9, true⟩,[291, 10, 27, 322, 291],⟨areaIndex (1,8,9),false,(129009/250000)⟩⟩, .regular ⟨.polynomial 52,[310, 21],⟨areaIndex (0,3,4),true,(347433/500000)⟩⟩,
   .regular ⟨.polynomial 53,[25, 301],⟨areaIndex (0,4,9),true,(711277/1000000)⟩⟩, .regular ⟨.polynomial 54,[312, 23],⟨areaIndex (1,3,4),true,(347433/500000)⟩⟩,
   .regular ⟨.polynomial 30,[26, 303],⟨areaIndex (1,4,9),true,(719567/1000000)⟩⟩, .regular ⟨.polynomial 55,[302, 23, 7],⟨areaIndex (3,4,8),false,(85731/200000)⟩⟩,
   .regular ⟨.polynomial 31,[9, 340, 315],⟨areaIndex (0,7,8),false,(7097/31250)⟩⟩, .regular ⟨.polynomial 33,[15, 329, 324],⟨areaIndex (1,2,4),true,(196059/500000)⟩⟩,
   .regular ⟨.polynomial 56,[14, 29, 317],⟨areaIndex (2,3,8),true,(328269/1000000)⟩⟩, .regular ⟨.polynomial 36,[327, 13, 313],⟨areaIndex (2,4,9),true,(313159/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[325, 17, 310],⟨areaIndex (2,5,9),true,(378729/1000000)⟩⟩, .regular ⟨.polynomial 57,[354, 6, 352, 337, 305],⟨areaIndex (0,1,9),true,(24857/250000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(24857/250000)⟩, ⟨areaIndex (2,5,9),true,(378729/1000000)⟩, ⟨areaIndex (2,4,9),true,(313159/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(328269/1000000)⟩, ⟨areaIndex (1,2,4),true,(196059/500000)⟩, ⟨areaIndex (0,7,8),false,(7097/31250)⟩,
   ⟨areaIndex (3,4,8),false,(85731/200000)⟩, ⟨areaIndex (1,4,9),true,(719567/1000000)⟩, ⟨areaIndex (1,3,4),true,(347433/500000)⟩,
   ⟨areaIndex (0,4,9),true,(711277/1000000)⟩, ⟨areaIndex (0,3,4),true,(347433/500000)⟩, ⟨areaIndex (1,8,9),false,(129009/250000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 39,[4, 21, 338, 8, 303],⟨areaIndex (1,2,3),true,(73537/500000)⟩⟩, .regular ⟨.polynomial 62,[350, 322, 347, 4, 16],⟨areaIndex (2,3,7),true,(136143/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[348, 313, 33, 323, 7],⟨areaIndex (3,7,9),true,(4393/31250)⟩⟩, .regular ⟨.polynomial 67,[261, 25, 41, 337, 14],⟨areaIndex (0,4,8),true,(27283/250000)⟩⟩,
   .regular ⟨.polynomial 59,[34, 26, 0, 27, 17],⟨areaIndex (3,4,8),true,(24873/100000)⟩⟩, .regular ⟨.polynomial 65,[35, 319, 268, 326, 10],⟨areaIndex (3,5,8),true,(23241/125000)⟩⟩,
   .regular ⟨.polynomial 7,[6, 8, 15, 344, 309],⟨areaIndex (0,2,9),true,(109303/1000000)⟩⟩, .regular ⟨.polynomial 9,[342, 37, 325, 361, 341, 354, 316],⟨areaIndex (1,5,8),true,(142331/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[342, 37, 30, 362, 15, 38, 317],⟨areaIndex (1,8,9),true,(166009/500000)⟩⟩, .regular ⟨.polynomial 12,[39, 16, 32, 362, 38, 343, 314],⟨areaIndex (0,8,9),true,(307143/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[363, 7, 17, 356, 10, 46, 317],⟨areaIndex (1,3,7),true,(118933/1000000)⟩⟩, .regular ⟨.polynomial 15,[7, 8, 33, 357, 20, 332, 24],⟨areaIndex (3,4,7),true,(112363/500000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(112363/500000)⟩, ⟨areaIndex (1,3,7),true,(118933/1000000)⟩, ⟨areaIndex (0,8,9),true,(307143/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(166009/500000)⟩, ⟨areaIndex (1,5,8),true,(142331/1000000)⟩, ⟨areaIndex (0,2,9),true,(109303/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(23241/125000)⟩, ⟨areaIndex (3,4,8),true,(24873/100000)⟩, ⟨areaIndex (0,4,8),true,(27283/250000)⟩,
   ⟨areaIndex (3,7,9),true,(4393/31250)⟩, ⟨areaIndex (2,3,7),true,(136143/1000000)⟩, ⟨areaIndex (1,2,3),true,(73537/500000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 43,[358, 324, 333, 40, 42, 325, 284],⟨areaIndex (0,7,8),true,(22349/200000)⟩⟩, .regular ⟨.polynomial 44,[2, 325, 334, 38, 40, 326, 285],⟨areaIndex (1,7,8),true,(60041/500000)⟩⟩,
   .regular ⟨.polynomial 60,[12, 326, 335, 15, 17, 327, 286],⟨areaIndex (2,7,8),true,(3113/31250)⟩⟩, .regular ⟨.polynomial 45,[25, 329, 340, 2, 359, 336, 323],⟨areaIndex (4,7,8),true,(95057/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[26, 327, 12, 13, 46, 332, 22],⟨areaIndex (0,7,9),true,(10043/40000)⟩⟩, .regular ⟨.polynomial 46,[363, 4, 338],⟨areaIndex (0,3,8),true,(59549/200000)⟩⟩,
   .regular ⟨.polynomial 61,[33, 8, 41],⟨areaIndex (0,3,9),true,(54921/250000)⟩⟩, .regular ⟨.polynomial 48,[282, 9, 331],⟨areaIndex (0,5,9),true,(2227/4000)⟩⟩,
   .regular ⟨.polynomial 23,[9, 6, 341],⟨areaIndex (1,3,8),true,(66403/200000)⟩⟩, .regular ⟨.polynomial 24,[13, 7, 335],⟨areaIndex (1,5,7),true,(355413/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[14, 13, 334],⟨areaIndex (1,5,9),true,(567349/1000000)⟩⟩, .regular ⟨.polynomial 25,[21, 8, 344],⟨areaIndex (2,3,8),true,(328759/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(328759/1000000)⟩, ⟨areaIndex (1,5,9),true,(567349/1000000)⟩, ⟨areaIndex (1,5,7),true,(355413/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(66403/200000)⟩, ⟨areaIndex (0,5,9),true,(2227/4000)⟩, ⟨areaIndex (0,3,9),true,(54921/250000)⟩,
   ⟨areaIndex (0,3,8),true,(59549/200000)⟩, ⟨areaIndex (0,7,9),true,(10043/40000)⟩, ⟨areaIndex (4,7,8),true,(95057/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(3113/31250)⟩, ⟨areaIndex (1,7,8),true,(60041/500000)⟩, ⟨areaIndex (0,7,8),true,(22349/200000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 49,[345, 21, 335],⟨areaIndex (3,8,9),true,(20411/62500)⟩⟩, .regular ⟨.polynomial 50,[9, 341, 336],⟨areaIndex (4,8,9),true,(281057/1000000)⟩⟩,
   .support 28 ⟨areaIndex (3,8,9), areaIndex (1,3,8), areaIndex (1,3,9), (1023/1000)⟩ [1, 38] ⟨areaIndex (1,3,9),true,(6783/40000)⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[336, 22, 23, 9, 382, 26, 31],⟨areaIndex (1,2,8),true,(103359/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,3,4, true⟩,[337, 23, 24, 10, 337],⟨areaIndex (3,4,8),false,(428183/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[337, 23, 292, 11, 22, 360, 30],⟨areaIndex (2,8,9),true,(12069/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,2,3, false⟩,[45, 351, 17, 376, 379, 6],⟨areaIndex (2,3,7),true,(136253/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,3,5, false⟩,[46, 352, 18, 377, 378, 25],⟨areaIndex (3,5,7),true,(198093/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[336, 0, 10, 21, 370, 363, 33],⟨areaIndex (2,7,9),true,(127319/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,3, true⟩,[336, 7, 24, 367, 387, 342, 14],⟨areaIndex (0,3,8),false,(206327/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,9, true⟩,[337, 8, 25, 368, 34, 341],⟨areaIndex (0,8,9),false,(9577/20000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,1,3, true⟩,[338, 9, 26, 369, 340, 8],⟨areaIndex (1,3,8),false,(491707/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (1,3,8),false,(491707/1000000)⟩, ⟨areaIndex (0,8,9),false,(9577/20000)⟩, ⟨areaIndex (0,3,8),false,(206327/500000)⟩,
   ⟨areaIndex (2,7,9),true,(127319/1000000)⟩, ⟨areaIndex (3,5,7),true,(198093/1000000)⟩, ⟨areaIndex (2,3,7),true,(136253/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(12069/62500)⟩, ⟨areaIndex (3,4,8),false,(428183/1000000)⟩, ⟨areaIndex (1,2,8),true,(103359/500000)⟩,
   ⟨areaIndex (1,3,9),true,(6783/40000)⟩, ⟨areaIndex (4,8,9),true,(281057/1000000)⟩, ⟨areaIndex (3,8,9),true,(20411/62500)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,4), 8,1,9, true⟩,[339, 10, 27, 370, 339],⟨areaIndex (1,8,9),false,(103199/200000)⟩⟩, .regular ⟨.polynomial 52,[358, 21],⟨areaIndex (0,3,4),true,(694907/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[25, 349],⟨areaIndex (0,4,9),true,(142319/200000)⟩⟩, .regular ⟨.polynomial 54,[360, 23],⟨areaIndex (1,3,4),true,(694907/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[26, 351],⟨areaIndex (1,4,9),true,(179983/250000)⟩⟩, .regular ⟨.polynomial 31,[7, 387, 362],⟨areaIndex (0,7,8),false,(113327/500000)⟩⟩,
   .regular ⟨.polynomial 33,[14, 376, 371],⟨areaIndex (1,2,4),true,(196359/500000)⟩⟩, .regular ⟨.polynomial 56,[12, 28, 364],⟨areaIndex (2,3,8),true,(328869/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[374, 11, 360],⟨areaIndex (2,4,9),true,(313319/1000000)⟩⟩, .regular ⟨.polynomial 37,[372, 15, 357],⟨areaIndex (2,5,9),true,(11847/31250)⟩⟩,
   .regular ⟨.polynomial 57,[401, 5, 399, 384, 352],⟨areaIndex (0,1,9),true,(6217/62500)⟩⟩, .regular ⟨.polynomial 39,[4, 20, 385, 7, 350],⟨areaIndex (1,2,3),true,(147431/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(147431/1000000)⟩, ⟨areaIndex (0,1,9),true,(6217/62500)⟩, ⟨areaIndex (2,5,9),true,(11847/31250)⟩,
   ⟨areaIndex (2,4,9),true,(313319/1000000)⟩, ⟨areaIndex (2,3,8),true,(328869/1000000)⟩, ⟨areaIndex (1,2,4),true,(196359/500000)⟩,
   ⟨areaIndex (0,7,8),false,(113327/500000)⟩, ⟨areaIndex (1,4,9),true,(179983/250000)⟩, ⟨areaIndex (1,3,4),true,(694907/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(142319/200000)⟩, ⟨areaIndex (0,3,4),true,(694907/1000000)⟩, ⟨areaIndex (1,8,9),false,(103199/200000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 62,[397, 369, 394, 4, 14],⟨areaIndex (2,3,7),true,(68213/500000)⟩⟩, .regular ⟨.polynomial 41,[395, 360, 32, 370, 7],⟨areaIndex (3,7,9),true,(141179/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[308, 24, 40, 384, 13],⟨areaIndex (0,4,8),true,(54699/500000)⟩⟩, .regular ⟨.polynomial 59,[33, 25, 0, 26, 16],⟨areaIndex (3,4,8),true,(31171/125000)⟩⟩,
   .regular ⟨.polynomial 65,[34, 366, 315, 373, 10],⟨areaIndex (3,5,8),true,(46607/250000)⟩⟩, .regular ⟨.polynomial 7,[6, 8, 14, 391, 356],⟨areaIndex (0,2,9),true,(109369/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[389, 36, 372, 408, 388, 401, 363],⟨areaIndex (1,5,8),true,(71191/500000)⟩⟩, .regular ⟨.polynomial 63,[389, 36, 29, 409, 14, 37, 364],⟨areaIndex (1,8,9),true,(166431/500000)⟩⟩,
   .regular ⟨.polynomial 12,[38, 15, 31, 409, 37, 390, 361],⟨areaIndex (0,8,9),true,(154027/500000)⟩⟩, .regular ⟨.polynomial 66,[410, 7, 16, 403, 10, 45, 364],⟨areaIndex (1,3,7),true,(59553/500000)⟩⟩,
   .regular ⟨.polynomial 15,[7, 8, 32, 404, 19, 379, 23],⟨areaIndex (3,4,7),true,(225041/1000000)⟩⟩, .regular ⟨.polynomial 43,[405, 371, 380, 39, 41, 372, 331],⟨areaIndex (0,7,8),true,(55973/500000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(55973/500000)⟩, ⟨areaIndex (3,4,7),true,(225041/1000000)⟩, ⟨areaIndex (1,3,7),true,(59553/500000)⟩,
   ⟨areaIndex (0,8,9),true,(154027/500000)⟩, ⟨areaIndex (1,8,9),true,(166431/500000)⟩, ⟨areaIndex (1,5,8),true,(71191/500000)⟩,
   ⟨areaIndex (0,2,9),true,(109369/1000000)⟩, ⟨areaIndex (3,5,8),true,(46607/250000)⟩, ⟨areaIndex (3,4,8),true,(31171/125000)⟩,
   ⟨areaIndex (0,4,8),true,(54699/500000)⟩, ⟨areaIndex (3,7,9),true,(141179/1000000)⟩, ⟨areaIndex (2,3,7),true,(68213/500000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 44,[2, 372, 381, 37, 39, 373, 332],⟨areaIndex (1,7,8),true,(120331/1000000)⟩⟩, .regular ⟨.polynomial 60,[12, 373, 382, 15, 17, 374, 333],⟨areaIndex (2,7,8),true,(19953/200000)⟩⟩,
   .regular ⟨.polynomial 45,[24, 376, 387, 2, 406, 383, 370],⟨areaIndex (4,7,8),true,(95083/1000000)⟩⟩, .regular ⟨.polynomial 18,[25, 374, 12, 13, 45, 379, 34],⟨areaIndex (0,7,9),true,(251671/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[410, 4, 385],⟨areaIndex (0,3,8),true,(148973/500000)⟩⟩, .regular ⟨.polynomial 61,[31, 8, 40],⟨areaIndex (0,3,9),true,(27747/125000)⟩⟩,
   .regular ⟨.polynomial 48,[329, 9, 378],⟨areaIndex (0,5,9),true,(557661/1000000)⟩⟩, .regular ⟨.polynomial 23,[9, 6, 388],⟨areaIndex (1,3,8),true,(332437/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[13, 12, 380],⟨areaIndex (1,5,9),true,(142061/250000)⟩⟩, .regular ⟨.polynomial 25,[20, 7, 390],⟨areaIndex (2,3,8),true,(329191/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[391, 20, 381],⟨areaIndex (3,8,9),true,(327179/1000000)⟩⟩, .regular ⟨.polynomial 50,[8, 387, 382],⟨areaIndex (4,8,9),true,(281083/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(281083/1000000)⟩, ⟨areaIndex (3,8,9),true,(327179/1000000)⟩, ⟨areaIndex (2,3,8),true,(329191/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(142061/250000)⟩, ⟨areaIndex (1,3,8),true,(332437/1000000)⟩, ⟨areaIndex (0,5,9),true,(557661/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(27747/125000)⟩, ⟨areaIndex (0,3,8),true,(148973/500000)⟩, ⟨areaIndex (0,7,9),true,(251671/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(95083/1000000)⟩, ⟨areaIndex (2,7,8),true,(19953/200000)⟩, ⟨areaIndex (1,7,8),true,(120331/1000000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.support 28 ⟨areaIndex (3,8,9), areaIndex (1,3,8), areaIndex (1,3,9), (1023/1000)⟩ [1, 36] ⟨areaIndex (1,3,9),true,(169919/1000000)⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[382, 21, 22, 8, 428, 25, 30],⟨areaIndex (1,2,8),true,(51767/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,3,4, true⟩,[383, 22, 23, 9, 383],⟨areaIndex (3,4,8),false,(106929/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[383, 22, 338, 10, 21, 406, 29],⟨areaIndex (2,8,9),true,(193319/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,2,3, false⟩,[42, 397, 16, 422, 425, 6],⟨areaIndex (2,3,7),true,(136499/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,3, true⟩,[380, 5, 21, 411, 431, 386, 11],⟨areaIndex (0,3,8),false,(82477/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,9, true⟩,[381, 6, 22, 412, 31, 385],⟨areaIndex (0,8,9),false,(59851/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,1,9, true⟩,[382, 7, 23, 413, 382],⟨areaIndex (1,8,9),false,(515969/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[401, 17],⟨areaIndex (0,3,4),true,(694933/1000000)⟩⟩, .regular ⟨.polynomial 53,[21, 392],⟨areaIndex (0,4,9),true,(177949/250000)⟩⟩,
   .regular ⟨.polynomial 54,[403, 19],⟨areaIndex (1,3,4),true,(694933/1000000)⟩⟩, .regular ⟨.polynomial 30,[22, 394],⟨areaIndex (1,4,9),true,(720181/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(720181/1000000)⟩, ⟨areaIndex (1,3,4),true,(694933/1000000)⟩, ⟨areaIndex (0,4,9),true,(177949/250000)⟩,
   ⟨areaIndex (0,3,4),true,(694933/1000000)⟩, ⟨areaIndex (1,8,9),false,(515969/1000000)⟩, ⟨areaIndex (0,8,9),false,(59851/125000)⟩,
   ⟨areaIndex (0,3,8),false,(82477/200000)⟩, ⟨areaIndex (2,3,7),true,(136499/1000000)⟩, ⟨areaIndex (2,8,9),true,(193319/1000000)⟩,
   ⟨areaIndex (3,4,8),false,(106929/250000)⟩, ⟨areaIndex (1,2,8),true,(51767/250000)⟩, ⟨areaIndex (1,3,9),true,(169919/1000000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 31,[6, 430, 405],⟨areaIndex (0,7,8),false,(45277/200000)⟩⟩, .regular ⟨.polynomial 33,[11, 419, 414],⟨areaIndex (1,2,4),true,(98267/250000)⟩⟩,
   .regular ⟨.polynomial 56,[9, 24, 407],⟨areaIndex (2,3,8),true,(20579/62500)⟩⟩, .regular ⟨.polynomial 37,[414, 11, 399],⟨areaIndex (2,5,9),true,(379319/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[443, 4, 441, 426, 394],⟨areaIndex (0,1,9),true,(49751/500000)⟩⟩, .regular ⟨.polynomial 39,[3, 16, 427, 6, 392],⟨areaIndex (1,2,3),true,(36913/250000)⟩⟩,
   .regular ⟨.polynomial 62,[439, 411, 436, 3, 12],⟨areaIndex (2,3,7),true,(34151/250000)⟩⟩, .regular ⟨.polynomial 41,[437, 402, 27, 412, 6],⟨areaIndex (3,7,9),true,(17699/125000)⟩⟩,
   .regular ⟨.polynomial 67,[350, 20, 35, 426, 12],⟨areaIndex (0,4,8),true,(109573/1000000)⟩⟩, .regular ⟨.polynomial 59,[28, 21, 0, 22, 14],⟨areaIndex (3,4,8),true,(249781/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[29, 408, 357, 415, 9],⟨areaIndex (3,5,8),true,(46683/250000)⟩⟩, .regular ⟨.polynomial 9,[430, 30, 413, 449, 429, 442, 404],⟨areaIndex (1,5,8),true,(71207/500000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(71207/500000)⟩, ⟨areaIndex (3,5,8),true,(46683/250000)⟩, ⟨areaIndex (3,4,8),true,(249781/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(109573/1000000)⟩, ⟨areaIndex (3,7,9),true,(17699/125000)⟩, ⟨areaIndex (2,3,7),true,(34151/250000)⟩,
   ⟨areaIndex (1,2,3),true,(36913/250000)⟩, ⟨areaIndex (0,1,9),true,(49751/500000)⟩, ⟨areaIndex (2,5,9),true,(379319/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(20579/62500)⟩, ⟨areaIndex (1,2,4),true,(98267/250000)⟩, ⟨areaIndex (0,7,8),false,(45277/200000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 63,[430, 30, 24, 450, 12, 31, 405],⟨areaIndex (1,8,9),true,(41673/125000)⟩⟩, .regular ⟨.polynomial 12,[32, 13, 26, 450, 31, 431, 402],⟨areaIndex (0,8,9),true,(308621/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[451, 6, 14, 444, 9, 39, 405],⟨areaIndex (1,3,7),true,(119227/1000000)⟩⟩, .regular ⟨.polynomial 15,[6, 7, 27, 445, 17, 420, 20],⟨areaIndex (3,4,7),true,(225251/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[446, 412, 421, 33, 35, 413, 372],⟨areaIndex (0,7,8),true,(112077/1000000)⟩⟩, .regular ⟨.polynomial 44,[2, 413, 422, 32, 33, 414, 373],⟨areaIndex (1,7,8),true,(120501/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[11, 414, 423, 14, 15, 415, 374],⟨areaIndex (2,7,8),true,(49929/500000)⟩⟩, .regular ⟨.polynomial 45,[22, 417, 428, 2, 447, 424, 411],⟨areaIndex (4,7,8),true,(95099/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[23, 415, 11, 12, 39, 420, 29],⟨areaIndex (0,7,9),true,(126079/500000)⟩⟩, .regular ⟨.polynomial 46,[451, 4, 426],⟨areaIndex (0,3,8),true,(298077/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[28, 8, 35],⟨areaIndex (0,3,9),true,(44683/200000)⟩⟩, .regular ⟨.polynomial 20,[14, 6, 3],⟨areaIndex (0,4,7),true,(316749/1000000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(316749/1000000)⟩, ⟨areaIndex (0,3,9),true,(44683/200000)⟩, ⟨areaIndex (0,3,8),true,(298077/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(126079/500000)⟩, ⟨areaIndex (4,7,8),true,(95099/1000000)⟩, ⟨areaIndex (2,7,8),true,(49929/500000)⟩,
   ⟨areaIndex (1,7,8),true,(120501/1000000)⟩, ⟨areaIndex (0,7,8),true,(112077/1000000)⟩, ⟨areaIndex (3,4,7),true,(225251/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(119227/1000000)⟩, ⟨areaIndex (0,8,9),true,(308621/1000000)⟩, ⟨areaIndex (1,8,9),true,(41673/125000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 68,[0, 415, 424],⟨areaIndex (0,7,9),false,(117597/250000)⟩⟩, .regular ⟨.polynomial 47,[372, 8, 423],⟨areaIndex (0,5,7),true,(90421/250000)⟩⟩,
   .regular ⟨.polynomial 48,[373, 12, 422],⟨areaIndex (0,5,9),true,(139557/250000)⟩⟩, .regular ⟨.polynomial 23,[12, 9, 432],⟨areaIndex (1,3,8),true,(41591/125000)⟩⟩,
   .regular ⟨.polynomial 64,[16, 15, 424],⟨areaIndex (1,5,9),true,(284399/500000)⟩⟩, .regular ⟨.polynomial 25,[22, 10, 434],⟨areaIndex (2,3,8),true,(164731/500000)⟩⟩,
   .regular ⟨.polynomial 49,[435, 22, 425],⟨areaIndex (3,8,9),true,(40949/125000)⟩⟩, .regular ⟨.polynomial 50,[11, 431, 426],⟨areaIndex (4,8,9),true,(281099/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[425, 22, 23, 10, 471, 26, 30],⟨areaIndex (1,2,8),true,(207281/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,3,4, true⟩,[426, 23, 24, 11, 426],⟨areaIndex (3,4,8),false,(42741/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,2,3, false⟩,[40, 439, 17, 464, 467, 4],⟨areaIndex (2,3,7),true,(136649/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,3, true⟩,[422, 3, 22, 453, 473, 428, 12],⟨areaIndex (0,3,8),false,(412217/1000000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (0,3,8),false,(412217/1000000)⟩, ⟨areaIndex (2,3,7),true,(136649/1000000)⟩, ⟨areaIndex (3,4,8),false,(42741/100000)⟩,
   ⟨areaIndex (1,2,8),true,(207281/1000000)⟩, ⟨areaIndex (4,8,9),true,(281099/1000000)⟩, ⟨areaIndex (3,8,9),true,(40949/125000)⟩,
   ⟨areaIndex (2,3,8),true,(164731/500000)⟩, ⟨areaIndex (1,5,9),true,(284399/500000)⟩, ⟨areaIndex (1,3,8),true,(41591/125000)⟩,
   ⟨areaIndex (0,5,9),true,(139557/250000)⟩, ⟨areaIndex (0,5,7),true,(90421/250000)⟩, ⟨areaIndex (0,7,9),false,(117597/250000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,4), 8,0,9, true⟩,[423, 4, 23, 454, 31, 427],⟨areaIndex (0,8,9),false,(23939/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,1,9, true⟩,[424, 5, 24, 455, 424],⟨areaIndex (1,8,9),false,(515953/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[443, 18],⟨areaIndex (0,3,4),true,(694949/1000000)⟩⟩, .regular ⟨.polynomial 53,[22, 434],⟨areaIndex (0,4,9),true,(711927/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[445, 20],⟨areaIndex (1,3,4),true,(694949/1000000)⟩⟩, .regular ⟨.polynomial 30,[23, 436],⟨areaIndex (1,4,9),true,(720351/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[6, 472, 447],⟨areaIndex (0,7,8),false,(226217/1000000)⟩⟩, .regular ⟨.polynomial 33,[10, 461, 456],⟨areaIndex (1,2,4),true,(393281/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[9, 25, 449],⟨areaIndex (2,3,8),true,(329507/1000000)⟩⟩, .regular ⟨.polynomial 57,[484, 3, 482, 467, 435],⟨areaIndex (0,1,9),true,(49761/500000)⟩⟩,
   .regular ⟨.polynomial 62,[479, 451, 476, 1, 10],⟨areaIndex (2,3,7),true,(27343/200000)⟩⟩, .regular ⟨.polynomial 40,[478, 452, 477, 36, 11],⟨areaIndex (3,5,7),true,(198701/1000000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(198701/1000000)⟩, ⟨areaIndex (2,3,7),true,(27343/200000)⟩, ⟨areaIndex (0,1,9),true,(49761/500000)⟩,
   ⟨areaIndex (2,3,8),true,(329507/1000000)⟩, ⟨areaIndex (1,2,4),true,(393281/1000000)⟩, ⟨areaIndex (0,7,8),false,(226217/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(720351/1000000)⟩, ⟨areaIndex (1,3,4),true,(694949/1000000)⟩, ⟨areaIndex (0,4,9),true,(711927/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(694949/1000000)⟩, ⟨areaIndex (1,8,9),false,(515953/1000000)⟩, ⟨areaIndex (0,8,9),false,(23939/50000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 41,[478, 443, 27, 453, 5],⟨areaIndex (3,7,9),true,(141897/1000000)⟩⟩, .regular ⟨.polynomial 69,[25, 446, 23, 449, 24],⟨areaIndex (4,5,7),true,(33533/250000)⟩⟩,
   .regular ⟨.polynomial 67,[392, 18, 36, 468, 12],⟨areaIndex (0,4,8),true,(109681/1000000)⟩⟩, .regular ⟨.polynomial 59,[29, 19, 0, 20, 14],⟨areaIndex (3,4,8),true,(250051/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[30, 450, 399, 457, 9],⟨areaIndex (3,5,8),true,(46731/250000)⟩⟩, .regular ⟨.polynomial 66,[490, 4, 11, 483, 7, 37, 444],⟨areaIndex (1,3,7),true,(7457/62500)⟩⟩,
   .regular ⟨.polynomial 15,[3, 5, 22, 484, 14, 459, 17],⟨areaIndex (3,4,7),true,(45079/200000)⟩⟩, .regular ⟨.polynomial 43,[485, 451, 460, 28, 33, 452, 411],⟨areaIndex (0,7,8),true,(701/6250)⟩⟩,
   .regular ⟨.polynomial 44,[2, 452, 461, 27, 28, 453, 412],⟨areaIndex (1,7,8),true,(120611/1000000)⟩⟩, .regular ⟨.polynomial 45,[18, 455, 466, 1, 485, 462, 449],⟨areaIndex (4,7,8),true,(9511/100000)⟩⟩,
   .regular ⟨.polynomial 18,[19, 453, 7, 9, 36, 458, 24],⟨areaIndex (0,7,9),true,(50497/200000)⟩⟩, .regular ⟨.polynomial 46,[489, 3, 464],⟨areaIndex (0,3,8),true,(3727/12500)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(3727/12500)⟩, ⟨areaIndex (0,7,9),true,(50497/200000)⟩, ⟨areaIndex (4,7,8),true,(9511/100000)⟩,
   ⟨areaIndex (1,7,8),true,(120611/1000000)⟩, ⟨areaIndex (0,7,8),true,(701/6250)⟩, ⟨areaIndex (3,4,7),true,(45079/200000)⟩,
   ⟨areaIndex (1,3,7),true,(7457/62500)⟩, ⟨areaIndex (3,5,8),true,(46731/250000)⟩, ⟨areaIndex (3,4,8),true,(250051/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(109681/1000000)⟩, ⟨areaIndex (4,5,7),true,(33533/250000)⟩, ⟨areaIndex (3,7,9),true,(141897/1000000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 70,[478, 3, 2],⟨areaIndex (1,4,7),true,(308721/1000000)⟩⟩, .regular ⟨.polynomial 71,[14, 475, 6],⟨areaIndex (2,3,4),true,(45511/100000)⟩⟩,
   .regular ⟨.polynomial 72,[14, 13, 459],⟨areaIndex (3,5,9),true,(216799/500000)⟩⟩, .regular ⟨.polynomial 49,[468, 14, 458],⟨areaIndex (3,8,9),true,(327897/1000000)⟩⟩,
   .regular ⟨.polynomial 73,[14, 464, 461],⟨areaIndex (4,5,9),true,(80033/250000)⟩⟩, .regular ⟨.polynomial 50,[7, 465, 460],⟨areaIndex (4,8,9),true,(28111/100000)⟩⟩,
   .regular ⟨.polynomial 74,[25],⟨areaIndex (0,1,4),false,(305051/1000000)⟩⟩, .regular ⟨.polynomial 75,[5],⟨areaIndex (2,4,5),false,(54489/100000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(54489/100000)⟩, ⟨areaIndex (0,1,4),false,(305051/1000000)⟩, ⟨areaIndex (4,8,9),true,(28111/100000)⟩,
   ⟨areaIndex (4,5,9),true,(80033/250000)⟩, ⟨areaIndex (3,8,9),true,(327897/1000000)⟩, ⟨areaIndex (3,5,9),true,(216799/500000)⟩,
   ⟨areaIndex (2,3,4),true,(45511/100000)⟩, ⟨areaIndex (1,4,7),true,(308721/1000000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,4),false,(305051/1000000)⟩, ⟨areaIndex (0,3,4),true,(694949/1000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(3727/12500)⟩, ⟨areaIndex (0,7,8),true,(701/6250)⟩,
   ⟨areaIndex (0,7,9),true,(50497/200000)⟩, ⟨areaIndex (1,2,4),true,(393281/1000000)⟩, ⟨areaIndex (1,3,4),true,(694949/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(308721/1000000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,9),true,(720351/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(54489/100000)⟩, ⟨areaIndex (3,4,7),true,(45079/200000)⟩, ⟨areaIndex (3,4,8),true,(250051/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(46731/250000)⟩, ⟨areaIndex (3,5,9),true,(216799/500000)⟩, ⟨areaIndex (3,7,9),true,(141897/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(327897/1000000)⟩, ⟨areaIndex (4,5,9),true,(80033/250000)⟩, ⟨areaIndex (4,8,9),true,(28111/100000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩]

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
  have hsub : exported.all (state37.contains) = true := by decide +kernel
  intro e he
  exact hb38 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RpmmmpmpmStage0
