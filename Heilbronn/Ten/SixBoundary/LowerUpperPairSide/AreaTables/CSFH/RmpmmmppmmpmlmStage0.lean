module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay


/-! The scalar stage CS_FH/rmpmmmppmmpmLm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmmmppmmpmlmStage0

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(463351/1000000)), ((21139/200000),(201211/500000)), ((135501/250000),(881577/1000000)), ((606061/1000000),(907/1000)), ((21139/200000),(458097/1000000)), ((614811/1000000),(1)), ((21133/200000),(675113/1000000)), ((119863/1000000),(774649/1000000)), ((227027/500000),(851449/1000000)), ((212863/1000000),(554559/1000000)), ((39739/200000),(60683/100000)), ((53647/125000),(444261/500000)), ((159939/200000),(1)), ((119863/1000000),(587447/1000000))]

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
   Bracket.fact (4,5,9) true, Bracket.fact (3,4,5) true, Bracket.fact (0,1,6) true,
   Bracket.fact (1,2,6) true, Bracket.fact (2,6,9) false, Bracket.fact (3,6,9) true,
   Bracket.fact (3,4,6) true, Bracket.fact (4,5,6) true, Bracket.fact (0,5,6) false,
   Bracket.fact (2,5,6) true, Bracket.fact (0,1,7) true, Bracket.fact (1,2,7) true,
   Bracket.fact (2,7,9) false, Bracket.fact (3,7,9) true, Bracket.fact (3,4,7) true,
   Bracket.fact (4,5,7) true, Bracket.fact (0,5,7) false, Bracket.fact (2,5,7) false,
   Bracket.fact (2,3,7) true, Bracket.fact (0,1,8) true, Bracket.fact (1,2,8) true,
   Bracket.fact (2,8,9) false, Bracket.fact (3,8,9) true, Bracket.fact (3,4,8) true,
   Bracket.fact (4,5,8) true, Bracket.fact (0,5,8) false, Bracket.fact (2,5,8) false,
   Bracket.fact (2,3,8) true, Bracket.fact (2,3,6) true, Bracket.fact (0,7,8) true,
   Bracket.fact (1,7,8) true, Bracket.fact (2,7,8) true, Bracket.fact (7,8,9) false,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true,
   Bracket.fact (4,7,9) true, Bracket.fact (4,8,9) true, Bracket.fact (0,2,7) true,
   Bracket.fact (1,5,7) false, Bracket.fact (0,2,8) true, Bracket.fact (1,5,8) false,
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (0,4,8) false,
   Bracket.fact (1,3,7) false, Bracket.fact (2,4,7) false, Bracket.fact (2,4,8) true,
   Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) false, Bracket.fact (1,4,8) false,
   Bracket.fact (5,7,9) true, Bracket.fact (5,8,9) false, Bracket.fact (0,4,6) false,
   Bracket.fact (1,3,6) true, Bracket.fact (1,6,9) false, Bracket.fact (0,4,7) false,
   Bracket.fact (1,4,7) false, Bracket.fact (3,5,7) true, Bracket.fact (1,3,8) true,
   Bracket.fact (1,8,9) false, Bracket.fact (6,7,8) true, Bracket.fact (1,7,9) false,
   Bracket.fact (0,8,9) false, Bracket.fact (3,5,6) true, Bracket.fact (5,6,9) true,
   Bracket.fact (2,4,6) true, Bracket.fact (4,6,9) true, Bracket.fact (2,6,7) false,
   Bracket.fact (2,6,8) false, Bracket.fact (4,6,7) true, Bracket.fact (5,6,7) true,
   Bracket.fact (5,6,8) true, Bracket.fact (6,8,9) false, Bracket.fact (1,6,7) false,
   Bracket.fact (3,6,7) true]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(152980798489/250000000000)⟩, ⟨areaIndex (3,5,9),false,(161153073/200000000)⟩, ⟨areaIndex (2,4,5),false,(15530420943/25000000000)⟩,
   ⟨areaIndex (1,4,9),false,(178861/200000)⟩, ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩,
   ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,3,4),false,(82874830239/100000000000)⟩, ⟨areaIndex (0,1,9),false,(8020155633/15625000000)⟩,
   ⟨areaIndex (0,1,7),false,(3449790811/8000000000)⟩, ⟨areaIndex (0,1,4),false,(17128762677/40000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(279/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,7),true,(279/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,4,9),true,(279/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(9376942807/25000000000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,5,7),true,(58702337869/500000000000)⟩, ⟨areaIndex (1,4,9),true,(347/500)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,4),true,(21883231/40000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,5,9),true,(279/1000)⟩, ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,7),true,(279/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,1,8),true,(93/1000)⟩,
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
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (152980798489/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (161153073/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (15530420943/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (82874830239/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (8020155633/15625000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,7) true false
      [((1),[1, 9]), ((-1),[0, 1]), ((1),[0, 8])] (3449790811/8000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (17128762677/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (9376942807/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,5,7) false true
      [((-1),[1, 9]), ((-1),[5, 8]), ((1),[1, 5])] (58702337869/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (21883231/40000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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

def relation1 : Relation := .fan (1,5,9) 7

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨1,0,2,4,9⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨4,1,2,3,8⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨4,1,2,8,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨5,2,3,8,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨9,0,1,2,4⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨9,0,4,7,8⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .six 2 4 3 5 7 8

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .six 2 4 3 5 8 9

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 5 9 0 4 7 8

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 5 9 1 2 4 8

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .affine (0,4,7,9)

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .affine (0,4,8,9)

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (0,7,8,9)

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .affine (1,2,4,8)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (2,4,5,8)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (2,4,7,9)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (3,5,7,8)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (3,5,8,9)

def clause19 : Clause := [(relation19.index facts false).getD []]

def terms20 : SignedPoly := [((1),[(0,1,7)]), ((-1),[(0,4,7)]), ((-93/125),[])]

def clause20 : Clause := [(terms20.index facts).getD []]

theorem clause20_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause20).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms20 ?_ (by decide +kernel)
  have hc := S.domain.quad_checked hs (q := (0,1,7,4)) (ps := [6, 8]) (by decide +kernel)
  norm_num [terms20,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Nine.QuadrilateralHull.quadArea,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms21 : SignedPoly := [((1),[(0,1,4)]), ((-1),[(1,4,7)]), ((-93/125),[])]

def clause21 : Clause := [(terms21.index facts).getD []]

theorem clause21_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause21).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms21 ?_ (by decide +kernel)
  have hc := S.domain.quad_checked hs (q := (0,1,7,4)) (ps := [6, 8]) (by decide +kernel)
  norm_num [terms21,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Nine.QuadrilateralHull.quadArea,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms22 : SignedPoly := [((1),[(0,1,9)]), ((-1),[(0,4,9)]), ((-93/91),[])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := S.domain.quad_checked hs (q := (0,1,9,4)) (ps := [6, 7, 8]) (by decide +kernel)
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Nine.QuadrilateralHull.quadArea,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms23 : SignedPoly := [((1),[(0,1,4)]), ((-1),[(1,4,9)]), ((-93/91),[])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := S.domain.quad_checked hs (q := (0,1,9,4)) (ps := [6, 7, 8]) (by decide +kernel)
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Nine.QuadrilateralHull.quadArea,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ] at hc ⊢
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

def terms26 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation27 : Relation := .fan (0,8,9) 7

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .fan (1,2,3) 7

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .fan (1,2,4) 8

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .fan (2,4,5) 8

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .fan (2,4,9) 7

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause33 : Clause := [(relation33.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   clause20_holds S hs,
   clause21_holds S hs,
   clause22_holds S hs,
   clause23_holds S hs,
   clause24_holds S hs,
   clause25_holds S hs,
   clause26_holds S hs,
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[6, 44, 15],⟨areaIndex (0,8,9),false,(694137/1000000)⟩⟩, .regular ⟨.polynomial 1,[34, 33, 14],⟨areaIndex (1,5,9),true,(75851/250000)⟩⟩,
   .regular ⟨.polynomial 2,[54, 36, 52, 40, 7],⟨areaIndex (0,1,9),true,(47927/500000)⟩⟩, .regular ⟨.polynomial 3,[40, 30, 38, 34, 8],⟨areaIndex (3,4,8),true,(110533/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[39, 30, 38, 31, 9],⟨areaIndex (4,8,9),true,(116627/1000000)⟩⟩, .regular ⟨.polynomial 5,[35, 17, 30, 25, 6],⟨areaIndex (2,5,8),true,(112301/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[3, 32, 49, 44, 9],⟨areaIndex (0,2,9),true,(102073/1000000)⟩⟩, .regular ⟨.polynomial 7,[50, 18, 48, 2, 6],⟨areaIndex (4,7,9),true,(108607/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[29, 35, 22, 39, 28, 36, 10],⟨areaIndex (3,7,8),true,(55921/500000)⟩⟩, .regular ⟨.polynomial 9,[29, 35, 21, 40, 28, 36, 11],⟨areaIndex (3,8,9),true,(139687/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[55, 22, 26, 52, 54, 23, 10],⟨areaIndex (0,7,8),true,(49469/500000)⟩⟩, .regular ⟨.polynomial 11,[50, 23, 38, 9, 46, 36, 11],⟨areaIndex (1,2,8),true,(32729/250000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(32729/250000)⟩, ⟨areaIndex (0,7,8),true,(49469/500000)⟩, ⟨areaIndex (3,8,9),true,(139687/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(55921/500000)⟩, ⟨areaIndex (4,7,9),true,(108607/1000000)⟩, ⟨areaIndex (0,2,9),true,(102073/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(112301/1000000)⟩, ⟨areaIndex (4,8,9),true,(116627/1000000)⟩, ⟨areaIndex (3,4,8),true,(110533/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(47927/500000)⟩, ⟨areaIndex (1,5,9),true,(75851/250000)⟩, ⟨areaIndex (0,8,9),false,(694137/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[18, 53, 4],⟨areaIndex (0,4,7),false,(67853/100000)⟩⟩, .regular ⟨.polynomial 13,[57, 19, 8],⟨areaIndex (0,8,9),false,(67051/100000)⟩⟩,
   .regular ⟨.polynomial 14,[3, 55, 25],⟨areaIndex (0,8,9),true,(142469/500000)⟩⟩, .regular ⟨.polynomial 15,[3, 50, 42],⟨areaIndex (1,2,4),true,(79229/250000)⟩⟩,
   .regular ⟨.polynomial 16,[43, 10, 33],⟨areaIndex (2,4,5),true,(298301/1000000)⟩⟩, .regular ⟨.polynomial 17,[45, 41, 9],⟨areaIndex (2,4,9),true,(294607/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[38, 9, 32],⟨areaIndex (3,5,7),true,(148921/500000)⟩⟩, .regular ⟨.polynomial 19,[39, 9, 31],⟨areaIndex (3,5,9),true,(325687/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[29],⟨areaIndex (0,4,7),true,(39097/125000)⟩⟩, .regular ⟨.polynomial 21,[31],⟨areaIndex (1,4,7),true,(15789/50000)⟩⟩,
   .regular ⟨.polynomial 22,[28],⟨areaIndex (0,1,9),true,(141841/1000000)⟩⟩, .regular ⟨.polynomial 23,[26],⟨areaIndex (0,1,4),true,(127673/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(127673/1000000)⟩, ⟨areaIndex (0,1,9),true,(141841/1000000)⟩, ⟨areaIndex (1,4,7),true,(15789/50000)⟩,
   ⟨areaIndex (0,4,7),true,(39097/125000)⟩, ⟨areaIndex (3,5,9),true,(325687/1000000)⟩, ⟨areaIndex (3,5,7),true,(148921/500000)⟩,
   ⟨areaIndex (2,4,9),true,(294607/1000000)⟩, ⟨areaIndex (2,4,5),true,(298301/1000000)⟩, ⟨areaIndex (1,2,4),true,(79229/250000)⟩,
   ⟨areaIndex (0,8,9),true,(142469/500000)⟩, ⟨areaIndex (0,8,9),false,(67051/100000)⟩, ⟨areaIndex (0,4,7),false,(67853/100000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[64],⟨areaIndex (1,2,5),true,(279/1000)⟩⟩, .regular ⟨.polynomial 25,[48],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 25,[56],⟨areaIndex (3,4,5),false,(153/500)⟩⟩, .regular ⟨.polynomial 26,[10],⟨areaIndex (2,3,4),false,(701699/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[35, 24, 72, 74, 76, 64, 6],⟨areaIndex (1,7,8),true,(117999/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,0,1, true⟩,[16, 45, 18, 73, 39, 38],⟨areaIndex (0,1,8),false,(185841/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[36, 22, 71, 9, 82, 14, 68],⟨areaIndex (1,2,7),true,(5833/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,4, false⟩,[37, 23, 72, 10, 7, 34],⟨areaIndex (1,4,7),false,(673699/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[38, 27, 17, 76, 84, 16, 70],⟨areaIndex (1,2,8),true,(165491/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,0,1, true⟩,[19, 44, 74, 22, 3, 41],⟨areaIndex (0,1,7),false,(52807/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,0,9, true⟩,[39, 61, 69, 1, 11, 27, 40],⟨areaIndex (0,8,9),false,(159977/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,1,9, true⟩,[40, 62, 70, 2, 73, 38],⟨areaIndex (1,8,9),false,(668769/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,8,9),false,(668769/1000000)⟩, ⟨areaIndex (0,8,9),false,(159977/250000)⟩, ⟨areaIndex (0,1,7),false,(52807/125000)⟩,
   ⟨areaIndex (1,2,8),true,(165491/1000000)⟩, ⟨areaIndex (1,4,7),false,(673699/1000000)⟩, ⟨areaIndex (1,2,7),true,(5833/50000)⟩,
   ⟨areaIndex (0,1,8),false,(185841/500000)⟩, ⟨areaIndex (1,7,8),true,(117999/1000000)⟩, ⟨areaIndex (2,3,4),false,(701699/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(279/1000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,4), 8,4,9, true⟩,[41, 63, 71, 3, 70, 18],⟨areaIndex (4,8,9),true,(118497/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[41, 55, 69, 73, 84, 83, 22],⟨areaIndex (0,7,8),true,(118357/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,0,1, true⟩,[6, 54, 9, 73, 48, 4],⟨areaIndex (0,1,8),false,(368311/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,0,1, true⟩,[3, 50, 71, 10, 0, 47],⟨areaIndex (0,1,7),false,(421751/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[4, 51, 72, 11, 77, 36, 62],⟨areaIndex (3,4,7),true,(158583/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,4,9, true⟩,[5, 52, 73, 12, 75, 4],⟨areaIndex (4,7,9),true,(112987/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[14, 1, 70, 71, 72, 25],⟨areaIndex (2,5,7),true,(26303/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[15, 2, 71, 72, 17, 66],⟨areaIndex (3,5,7),false,(130851/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[16, 3, 72, 73, 46, 17],⟨areaIndex (4,5,7),false,(497107/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[1, 59, 36, 65, 75, 2],⟨areaIndex (2,5,8),true,(117343/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,0,1, false⟩,[47, 58, 36, 66, 97, 95, 23],⟨areaIndex (0,1,8),true,(26917/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[2, 61, 63, 64, 31, 22, 16],⟨areaIndex (1,2,8),true,(36899/200000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(36899/200000)⟩, ⟨areaIndex (0,1,8),true,(26917/250000)⟩, ⟨areaIndex (2,5,8),true,(117343/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(497107/1000000)⟩, ⟨areaIndex (3,5,7),false,(130851/200000)⟩, ⟨areaIndex (2,5,7),true,(26303/200000)⟩,
   ⟨areaIndex (4,7,9),true,(112987/1000000)⟩, ⟨areaIndex (3,4,7),true,(158583/1000000)⟩, ⟨areaIndex (0,1,7),false,(421751/1000000)⟩,
   ⟨areaIndex (0,1,8),false,(368311/1000000)⟩, ⟨areaIndex (0,7,8),true,(118357/1000000)⟩, ⟨areaIndex (4,8,9),true,(118497/1000000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 27,[10, 89, 59],⟨areaIndex (0,8,9),true,(304357/1000000)⟩⟩, .regular ⟨.polynomial 28,[18, 85, 78],⟨areaIndex (1,2,3),true,(15133/50000)⟩⟩,
   .regular ⟨.polynomial 29,[2, 85, 77],⟨areaIndex (1,2,4),true,(74099/200000)⟩⟩, .regular ⟨.polynomial 30,[78, 5, 68],⟨areaIndex (2,4,5),true,(303343/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[80, 76, 10],⟨areaIndex (2,4,9),true,(298987/1000000)⟩⟩, .regular ⟨.polynomial 32,[83, 81, 82, 1, 25],⟨areaIndex (2,5,7),true,(132183/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[89, 1, 88, 81, 59],⟨areaIndex (4,8,9),true,(59511/500000)⟩⟩, .regular ⟨.polynomial 33,[85, 69, 1, 75, 11],⟨areaIndex (2,5,8),true,(58719/500000)⟩⟩,
   .regular ⟨.polynomial 6,[33, 3, 99, 94, 59],⟨areaIndex (0,2,9),true,(11959/100000)⟩⟩, .regular ⟨.polynomial 7,[100, 68, 98, 2, 22],⟨areaIndex (4,7,9),true,(118159/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[39, 85, 72, 89, 78, 86, 60],⟨areaIndex (3,7,8),true,(57331/500000)⟩⟩, .regular ⟨.polynomial 9,[79, 6, 71, 90, 39, 86, 61],⟨areaIndex (3,8,9),true,(149669/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(149669/1000000)⟩, ⟨areaIndex (3,7,8),true,(57331/500000)⟩, ⟨areaIndex (4,7,9),true,(118159/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(11959/100000)⟩, ⟨areaIndex (2,5,8),true,(58719/500000)⟩, ⟨areaIndex (4,8,9),true,(59511/500000)⟩,
   ⟨areaIndex (2,5,7),true,(132183/1000000)⟩, ⟨areaIndex (2,4,9),true,(298987/1000000)⟩, ⟨areaIndex (2,4,5),true,(303343/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(74099/200000)⟩, ⟨areaIndex (1,2,3),true,(15133/50000)⟩, ⟨areaIndex (0,8,9),true,(304357/1000000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 12,[66, 101, 2],⟨areaIndex (0,4,7),false,(334489/500000)⟩⟩, .regular ⟨.polynomial 16,[88, 5, 78],⟨areaIndex (2,4,5),true,(151719/500000)⟩⟩,
   .regular ⟨.polynomial 17,[90, 86, 4],⟨areaIndex (2,4,9),true,(304159/1000000)⟩⟩, .regular ⟨.polynomial 19,[83, 3, 75],⟨areaIndex (3,5,9),true,(335669/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[24],⟨areaIndex (0,4,7),true,(322249/1000000)⟩⟩, .regular ⟨.polynomial 24,[15],⟨areaIndex (1,2,5),true,(15133/50000)⟩⟩,
   .regular ⟨.polynomial 26,[4],⟨areaIndex (2,3,4),false,(348281/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,0,1, true⟩,[6, 83, 29, 111, 77, 27],⟨areaIndex (0,1,8),false,(36779/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[74, 10, 109, 3, 120, 17, 106],⟨areaIndex (1,2,7),true,(122321/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[75, 14, 20, 113, 121, 18, 107],⟨areaIndex (1,2,8),true,(188959/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,0,1, true⟩,[35, 81, 111, 32, 2, 78],⟨areaIndex (0,1,7),false,(208773/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,0,9, true⟩,[76, 98, 106, 1, 48, 14, 77],⟨areaIndex (0,8,9),false,(637809/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,8,9),false,(637809/1000000)⟩, ⟨areaIndex (0,1,7),false,(208773/500000)⟩, ⟨areaIndex (1,2,8),true,(188959/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(122321/1000000)⟩, ⟨areaIndex (0,1,8),false,(36779/100000)⟩, ⟨areaIndex (2,3,4),false,(348281/500000)⟩,
   ⟨areaIndex (1,2,5),true,(15133/50000)⟩, ⟨areaIndex (0,4,7),true,(322249/1000000)⟩, ⟨areaIndex (3,5,9),true,(335669/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(304159/1000000)⟩, ⟨areaIndex (2,4,5),true,(151719/500000)⟩, ⟨areaIndex (0,4,7),false,(334489/500000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,4), 8,4,9, true⟩,[77, 99, 107, 2, 106, 9],⟨areaIndex (4,8,9),true,(59821/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[77, 91, 105, 109, 26, 119, 24],⟨areaIndex (0,7,8),true,(6143/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[7, 33, 102, 103, 104, 12],⟨areaIndex (2,5,7),true,(13317/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[8, 34, 103, 104, 49, 98],⟨areaIndex (3,5,7),false,(652391/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[9, 35, 104, 105, 78, 49],⟨areaIndex (4,5,7),false,(496191/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[1, 91, 18, 97, 107, 2],⟨areaIndex (2,5,8),true,(23583/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[1, 92, 94, 95, 27, 12, 9],⟨areaIndex (1,2,8),true,(50659/250000)⟩⟩, .regular ⟨.polynomial 27,[5, 120, 90],⟨areaIndex (0,8,9),true,(15443/50000)⟩⟩,
   .regular ⟨.polynomial 28,[11, 116, 109],⟨areaIndex (1,2,3),true,(308321/1000000)⟩⟩, .regular ⟨.polynomial 29,[2, 116, 108],⟨areaIndex (1,2,4),true,(97159/250000)⟩⟩,
   .regular ⟨.polynomial 30,[109, 4, 99],⟨areaIndex (2,4,5),true,(60783/200000)⟩⟩, .regular ⟨.polynomial 32,[113, 111, 112, 0, 16],⟨areaIndex (2,5,7),true,(66617/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(66617/500000)⟩, ⟨areaIndex (2,4,5),true,(60783/200000)⟩, ⟨areaIndex (1,2,4),true,(97159/250000)⟩,
   ⟨areaIndex (1,2,3),true,(308321/1000000)⟩, ⟨areaIndex (0,8,9),true,(15443/50000)⟩, ⟨areaIndex (1,2,8),true,(50659/250000)⟩,
   ⟨areaIndex (2,5,8),true,(23583/200000)⟩, ⟨areaIndex (4,5,7),false,(496191/1000000)⟩, ⟨areaIndex (3,5,7),false,(652391/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(13317/100000)⟩, ⟨areaIndex (0,7,8),true,(6143/50000)⟩, ⟨areaIndex (4,8,9),true,(59821/500000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 33,[114, 98, 0, 104, 8],⟨areaIndex (2,5,8),true,(29481/250000)⟩⟩, .regular ⟨.polynomial 6,[62, 22, 128, 123, 88],⟨areaIndex (0,2,9),true,(120411/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[129, 97, 127, 13, 14],⟨areaIndex (4,7,9),true,(59319/500000)⟩⟩, .regular ⟨.polynomial 9,[107, 24, 99, 118, 23, 114, 89],⟨areaIndex (3,8,9),true,(151937/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[115, 3, 105],⟨areaIndex (2,4,5),true,(75981/250000)⟩⟩, .regular ⟨.polynomial 17,[117, 113, 2],⟨areaIndex (2,4,9),true,(152319/500000)⟩⟩,
   .regular ⟨.polynomial 19,[110, 2, 102],⟨areaIndex (3,5,9),true,(337937/1000000)⟩⟩, .regular ⟨.polynomial 20,[20],⟨areaIndex (0,4,7),true,(163227/500000)⟩⟩,
   .regular ⟨.polynomial 24,[11],⟨areaIndex (1,2,5),true,(308321/1000000)⟩⟩, .regular ⟨.polynomial 26,[4],⟨areaIndex (2,3,4),false,(174019/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[100, 7, 135, 2, 146, 12, 132],⟨areaIndex (1,2,7),true,(62119/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,0,9, true⟩,[100, 122, 130, 16, 72, 9, 101],⟨areaIndex (0,8,9),false,(63771/100000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,8,9),false,(63771/100000)⟩, ⟨areaIndex (1,2,7),true,(62119/500000)⟩, ⟨areaIndex (2,3,4),false,(174019/250000)⟩,
   ⟨areaIndex (1,2,5),true,(308321/1000000)⟩, ⟨areaIndex (0,4,7),true,(163227/500000)⟩, ⟨areaIndex (3,5,9),true,(337937/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(152319/500000)⟩, ⟨areaIndex (2,4,5),true,(75981/250000)⟩, ⟨areaIndex (3,8,9),true,(151937/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(59319/500000)⟩, ⟨areaIndex (0,2,9),true,(120411/1000000)⟩, ⟨areaIndex (2,5,8),true,(29481/250000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,4), 8,4,9, true⟩,[101, 123, 131, 17, 130, 6],⟨areaIndex (4,8,9),true,(1197/10000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[101, 115, 129, 133, 50, 143, 17],⟨areaIndex (0,7,8),true,(24691/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[4, 57, 126, 127, 100, 71],⟨areaIndex (4,5,7),false,(62013/125000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[0, 113, 115, 116, 17, 6, 4],⟨areaIndex (1,2,8),true,(20831/100000)⟩⟩,
   .regular ⟨.polynomial 27,[2, 141, 111],⟨areaIndex (0,8,9),true,(61891/200000)⟩⟩, .regular ⟨.polynomial 6,[78, 11, 144, 139, 104],⟨areaIndex (0,2,9),true,(120487/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[145, 113, 143, 5, 6],⟨areaIndex (4,7,9),true,(23733/200000)⟩⟩, .regular ⟨.polynomial 9,[123, 13, 115, 134, 12, 130, 105],⟨areaIndex (3,8,9),true,(38087/250000)⟩⟩,
   .regular ⟨.polynomial 17,[132, 128, 1],⟨areaIndex (2,4,9),true,(60933/200000)⟩⟩, .regular ⟨.polynomial 19,[125, 1, 117],⟨areaIndex (3,5,9),true,(84587/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,0,9, true⟩,[111, 133, 141, 6, 83, 4, 112],⟨areaIndex (0,8,9),false,(637701/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,4,9, true⟩,[112, 134, 142, 7, 141, 2],⟨areaIndex (4,8,9),true,(119703/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(119703/1000000)⟩, ⟨areaIndex (0,8,9),false,(637701/1000000)⟩, ⟨areaIndex (3,5,9),true,(84587/250000)⟩,
   ⟨areaIndex (2,4,9),true,(60933/200000)⟩, ⟨areaIndex (3,8,9),true,(38087/250000)⟩, ⟨areaIndex (4,7,9),true,(23733/200000)⟩,
   ⟨areaIndex (0,2,9),true,(120487/1000000)⟩, ⟨areaIndex (0,8,9),true,(61891/200000)⟩, ⟨areaIndex (1,2,8),true,(20831/100000)⟩,
   ⟨areaIndex (4,5,7),false,(62013/125000)⟩, ⟨areaIndex (0,7,8),true,(24691/200000)⟩, ⟨areaIndex (4,8,9),true,(1197/10000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[112, 126, 140, 144, 61, 154, 7],⟨areaIndex (0,7,8),true,(61767/500000)⟩⟩, .regular ⟨.polynomial 27,[0, 150, 120],⟨areaIndex (0,8,9),true,(154767/500000)⟩⟩,
   .regular ⟨.polynomial 7,[153, 121, 151, 2, 3],⟨areaIndex (4,7,9),true,(118667/1000000)⟩⟩, .regular ⟨.polynomial 9,[131, 6, 123, 142, 5, 138, 113],⟨areaIndex (3,8,9),true,(76207/500000)⟩⟩,
   .regular ⟨.polynomial 17,[140, 136, 1],⟨areaIndex (2,4,9),true,(304667/1000000)⟩⟩, .regular ⟨.polynomial 19,[133, 1, 125],⟨areaIndex (3,5,9),true,(169207/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[118, 132, 146, 150, 67, 160, 4],⟨areaIndex (0,7,8),true,(15443/125000)⟩⟩, .regular ⟨.polynomial 27,[0, 156, 126],⟨areaIndex (0,8,9),true,(38693/125000)⟩⟩,
   .regular ⟨.polynomial 9,[136, 3, 128, 147, 2, 143, 118],⟨areaIndex (3,8,9),true,(19053/125000)⟩⟩, .regular ⟨.polynomial 19,[137, 0, 129],⟨areaIndex (3,5,9),true,(42303/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[122, 136, 150, 154, 71, 164, 2],⟨areaIndex (0,7,8),true,(61773/500000)⟩⟩, .regular ⟨.polynomial 27,[0, 160, 130],⟨areaIndex (0,8,9),true,(154773/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(154773/500000)⟩, ⟨areaIndex (0,7,8),true,(61773/500000)⟩, ⟨areaIndex (3,5,9),true,(42303/125000)⟩,
   ⟨areaIndex (3,8,9),true,(19053/125000)⟩, ⟨areaIndex (0,8,9),true,(38693/125000)⟩, ⟨areaIndex (0,7,8),true,(15443/125000)⟩,
   ⟨areaIndex (3,5,9),true,(169207/500000)⟩, ⟨areaIndex (2,4,9),true,(304667/1000000)⟩, ⟨areaIndex (3,8,9),true,(76207/500000)⟩,
   ⟨areaIndex (4,7,9),true,(118667/1000000)⟩, ⟨areaIndex (0,8,9),true,(154767/500000)⟩, ⟨areaIndex (0,7,8),true,(61767/500000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 9,[140, 7, 132, 151, 2, 147, 122],⟨areaIndex (3,8,9),true,(76213/500000)⟩⟩, .regular ⟨.polynomial 19,[141, 0, 133],⟨areaIndex (3,5,9),true,(169213/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(169213/500000)⟩, ⟨areaIndex (3,8,9),true,(76213/500000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(154773/500000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,9),true,(169213/500000)⟩]

theorem exported_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : ∀ e ∈ exported, e.Holds (areaVars W) := by
  have hx := S.domain.area_vars
  have hr := clauses_hold S hs
  have hb0 := seeds_hold S hbox hs
  have hb1 := replayFast_sound hs hx hr hb0 steps0_checked
  have hb2 := replayFast_sound hs hx hr hb1 steps1_checked
  have hb3 := replayFast_sound hs hx hr hb2 steps2_checked
  have hb4 := replayFast_sound hs hx hr hb3 steps3_checked
  have hb5 := replayFast_sound hs hx hr hb4 steps4_checked
  have hb6 := replayFast_sound hs hx hr hb5 steps5_checked
  have hb7 := replayFast_sound hs hx hr hb6 steps6_checked
  have hb8 := replayFast_sound hs hx hr hb7 steps7_checked
  have hb9 := replayFast_sound hs hx hr hb8 steps8_checked
  have hb10 := replayFast_sound hs hx hr hb9 steps9_checked
  have hb11 := replayFast_sound hs hx hr hb10 steps10_checked
  have hsub : exported.all (state10.contains) = true := by decide +kernel
  intro e he
  exact hb11 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmmmppmmpmlmStage0
