module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_EF/rmpmmpmmpH-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmmpmmphStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((697543/2000000),(112837/200000)), ((142807/1000000),(279493/1000000)), ((282261/500000),(880923/1000000)), ((632301/1000000),(907/1000)), ((142807/1000000),(279493/1000000)), ((391421/500000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((57717/125000),(192173/250000)), ((57261/250000),(553759/1000000)), ((557699/1000000),(109021/125000)), ((599863/1000000),(423253/500000)), ((11368/15625),(1)), ((31499/250000),(96521/200000))]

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
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (1,3,7) false,
   Bracket.fact (2,4,7) false, Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) false,
   Bracket.fact (4,8,9) false, Bracket.fact (5,7,9) true, Bracket.fact (3,5,7) true,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (0,2,7) true,
   Bracket.fact (0,2,8) true, Bracket.fact (0,8,9) false, Bracket.fact (2,4,8) false,
   Bracket.fact (1,7,9) false, Bracket.fact (4,7,9) true, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(163594701/200000000)⟩, ⟨areaIndex (1,3,9),false,(167367790443/250000000000)⟩, ⟨areaIndex (1,3,5),false,(986718949/1000000000)⟩,
   ⟨areaIndex (1,3,4),false,(857193/1000000)⟩, ⟨areaIndex (1,2,4),false,(184529/250000)⟩, ⟨areaIndex (1,2,3),false,(167367803/250000000)⟩,
   ⟨areaIndex (0,5,9),false,(1302457/2000000)⟩, ⟨areaIndex (0,3,5),false,(1302457/2000000)⟩, ⟨areaIndex (0,3,4),false,(1221477005387/2000000000000)⟩,
   ⟨areaIndex (0,2,5),false,(1147364327811/2000000000000)⟩, ⟨areaIndex (0,2,3),false,(173235723649/200000000000)⟩, ⟨areaIndex (0,1,4),false,(279493/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(279/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(279/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(347/500)⟩, ⟨areaIndex (1,4,5),true,(142807/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(740766844287/1000000000000)⟩,
   ⟨areaIndex (1,3,4),true,(720507/1000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(121944790243/1000000000000)⟩, ⟨areaIndex (0,5,7),true,(12620226069/125000000000)⟩,
   ⟨areaIndex (0,4,8),true,(5129588951/31250000000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,2,8),true,(334786426231/1000000000000)⟩, ⟨areaIndex (0,2,4),true,(13063868909/40000000000)⟩, ⟨areaIndex (0,2,3),true,(508830140399/1000000000000)⟩,
   ⟨areaIndex (0,1,8),true,(230367140619/1000000000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(142807/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(778522994613/2000000000000)⟩, ⟨areaIndex (0,1,2),true,(198819983747/2000000000000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (163594701/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,9) false false
      [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3])] (167367790443/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (986718949/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (857193/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (184529/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,3) true false
      [((1),[2, 3]), ((-1),[1, 3])] (167367803/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (1302457/2000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (1302457/2000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (1221477005387/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,5) true false
      [((1),[2, 5]), ((-1),[0, 2])] (1147364327811/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (173235723649/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (279493/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (142807/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (740766844287/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (720507/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,5,8) false true
      [((-1),[5, 10]), ((1),[0, 10])] (121944790243/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,7) false true
      [((-1),[5, 8]), ((1),[0, 8])] (12620226069/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,8) false true
      [((1),[4, 11]), ((-1),[0, 4]), ((-1),[10]), ((1),[0, 10])] (5129588951/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,8) true true
      [((-1),[2, 11]), ((1),[0, 2]), ((-1),[0, 10])] (334786426231/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (13063868909/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (508830140399/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,8) true true
      [((-1),[1, 11]), ((1),[0, 1]), ((-1),[0, 10])] (230367140619/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (142807/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (778522994613/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,2) true true
      [((1),[0, 1]), ((-1),[0, 2])] (198819983747/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,3,4) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,3,5) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (0,5,9) 7

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .fan (1,3,4) 8

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨3,0,1,4,7⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨3,0,1,4,8⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨3,0,2,4,8⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨4,0,2,3,5⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 1 3 0 5 7 9

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 1 3 2 4 7 8

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 2 4 0 3 5 8

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 2 7 1 3 4 8

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .affine (0,3,5,8)

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (0,3,7,9)

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (0,5,7,9)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (1,2,3,7)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (2,4,7,8)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (3,4,7,8)

def clause18 : Clause := [(relation18.index facts true).getD []]

def terms19 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause19 : Clause := [(terms19.index facts).getD []]

theorem clause19_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause19).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms19 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms19,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms20 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause20 : Clause := [(terms20.index facts).getD []]

theorem clause20_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause20).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms20 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms20,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation21 : Relation := .fan (0,2,8) 7

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .fan (0,3,9) 7

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .fan (3,4,9) 8

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .plucker ⟨2,0,4,7,8⟩

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .plucker ⟨3,0,4,8,9⟩

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .six 4 8 0 2 3 5

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .six 7 9 2 3 4 5

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .affine (0,2,7,8)

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .affine (0,3,4,8)

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .affine (3,4,8,9)

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .fan (0,4,9) 7

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .plucker ⟨4,0,5,8,9⟩

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .six 0 3 4 5 8 9

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .six 2 7 0 1 3 4

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .affine (3,5,8,9)

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .fan (1,2,3) 7

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .fan (3,5,9) 8

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .plucker ⟨2,1,3,4,5⟩

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .plucker ⟨3,0,1,2,4⟩

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .plucker ⟨3,0,5,8,9⟩

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .plucker ⟨4,1,2,3,5⟩

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .affine (0,2,3,7)

def clause43 : Clause := [(relation43.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   clause19_holds S hs,
   clause20_holds S hs,
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[41, 39, 19],⟨areaIndex (0,3,4),true,(175073/500000)⟩⟩, .regular ⟨.polynomial 1,[42, 38, 18],⟨areaIndex (0,3,5),true,(38493/125000)⟩⟩,
   .regular ⟨.polynomial 2,[40, 38, 14],⟨areaIndex (0,5,9),true,(286961/1000000)⟩⟩, .regular ⟨.polynomial 3,[6, 33, 22],⟨areaIndex (1,4,8),false,(671193/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[53, 44, 50, 47, 15],⟨areaIndex (0,2,5),true,(141751/1000000)⟩⟩, .regular ⟨.polynomial 5,[53, 25, 4, 36, 8],⟨areaIndex (0,3,7),true,(32937/200000)⟩⟩,
   .regular ⟨.polynomial 6,[54, 25, 47, 39, 14],⟨areaIndex (1,3,8),true,(168989/1000000)⟩⟩, .regular ⟨.polynomial 7,[51, 26, 48, 35, 15],⟨areaIndex (2,3,8),true,(4579/25000)⟩⟩,
   .regular ⟨.polynomial 8,[51, 29, 48, 36, 16],⟨areaIndex (2,4,5),true,(155411/1000000)⟩⟩, .regular ⟨.polynomial 9,[21, 57, 45, 41, 6, 40, 10],⟨areaIndex (0,5,7),true,(196841/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[35, 3, 33, 43, 34, 41, 15],⟨areaIndex (4,7,8),true,(81161/500000)⟩⟩, .regular ⟨.polynomial 11,[9, 35, 28, 54, 52, 2, 11],⟨areaIndex (0,5,8),true,(159837/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(159837/1000000)⟩, ⟨areaIndex (4,7,8),true,(81161/500000)⟩, ⟨areaIndex (0,5,7),true,(196841/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(155411/1000000)⟩, ⟨areaIndex (2,3,8),true,(4579/25000)⟩, ⟨areaIndex (1,3,8),true,(168989/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(32937/200000)⟩, ⟨areaIndex (0,2,5),true,(141751/1000000)⟩, ⟨areaIndex (1,4,8),false,(671193/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(286961/1000000)⟩, ⟨areaIndex (0,3,5),true,(38493/125000)⟩, ⟨areaIndex (0,3,4),true,(175073/500000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[45, 35, 31, 47, 5, 37, 8],⟨areaIndex (2,3,7),true,(136133/1000000)⟩⟩, .regular ⟨.polynomial 13,[54, 1, 30],⟨areaIndex (0,3,5),true,(345837/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[8, 50, 29],⟨areaIndex (0,3,9),true,(70137/200000)⟩⟩, .regular ⟨.polynomial 15,[5, 51, 27],⟨areaIndex (0,5,9),true,(382841/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[51, 47, 3],⟨areaIndex (1,2,3),true,(322133/1000000)⟩⟩, .regular ⟨.polynomial 17,[42, 40, 6],⟨areaIndex (2,4,8),true,(174161/500000)⟩⟩,
   .regular ⟨.polynomial 18,[37, 34, 7],⟨areaIndex (3,4,7),true,(174161/500000)⟩⟩, .regular ⟨.polynomial 19,[2],⟨areaIndex (1,2,5),true,(322133/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[41],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,3,9, true⟩,[29, 40, 60, 62, 6, 39],⟨areaIndex (3,8,9),true,(19177/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,0,2, true⟩,[29, 39, 10, 63, 32, 31],⟨areaIndex (0,2,8),false,(87589/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,0,4, false⟩,[30, 40, 11, 64, 31, 63],⟨areaIndex (0,4,8),false,(211511/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,4,8),false,(211511/500000)⟩, ⟨areaIndex (0,2,8),false,(87589/125000)⟩, ⟨areaIndex (3,8,9),true,(19177/200000)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(322133/1000000)⟩, ⟨areaIndex (3,4,7),true,(174161/500000)⟩,
   ⟨areaIndex (2,4,8),true,(174161/500000)⟩, ⟨areaIndex (1,2,3),true,(322133/1000000)⟩, ⟨areaIndex (0,5,9),true,(382841/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(70137/200000)⟩, ⟨areaIndex (0,3,5),true,(345837/1000000)⟩, ⟨areaIndex (2,3,7),true,(136133/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,1,4, false⟩,[31, 41, 12, 65, 71, 27, 53],⟨areaIndex (1,4,8),false,(571579/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,4, false⟩,[32, 42, 13, 66, 68, 25, 16],⟨areaIndex (2,4,8),false,(103103/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,1,2, false⟩,[32, 38, 62, 16, 75, 6, 60],⟨areaIndex (1,2,7),true,(126637/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[32, 14, 58, 0, 72, 69, 68],⟨areaIndex (0,7,8),true,(3863/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[28, 47, 10, 20, 77, 76, 75],⟨areaIndex (0,1,8),true,(58139/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,4, true⟩,[29, 48, 11, 21, 72, 28],⟨areaIndex (0,4,8),true,(186237/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[30, 49, 12, 22, 25, 16, 70],⟨areaIndex (0,5,8),true,(206209/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,0,2, false⟩,[5, 20, 54, 56, 74, 73],⟨areaIndex (0,2,7),true,(59657/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,3,9, true⟩,[6, 21, 55, 57, 58, 50, 10],⟨areaIndex (3,7,9),true,(5083/40000)⟩⟩, .regular ⟨.polynomial 21,[1, 5, 56],⟨areaIndex (0,2,8),true,(183417/500000)⟩⟩,
   .regular ⟨.polynomial 0,[75, 4, 53],⟨areaIndex (0,3,4),true,(372237/1000000)⟩⟩, .regular ⟨.polynomial 1,[76, 4, 52],⟨areaIndex (0,3,5),true,(392209/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(392209/1000000)⟩, ⟨areaIndex (0,3,4),true,(372237/1000000)⟩, ⟨areaIndex (0,2,8),true,(183417/500000)⟩,
   ⟨areaIndex (3,7,9),true,(5083/40000)⟩, ⟨areaIndex (0,2,7),true,(59657/500000)⟩, ⟨areaIndex (0,5,8),true,(206209/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(186237/1000000)⟩, ⟨areaIndex (0,1,8),true,(58139/250000)⟩, ⟨areaIndex (0,7,8),true,(3863/25000)⟩,
   ⟨areaIndex (1,2,7),true,(126637/1000000)⟩, ⟨areaIndex (2,4,8),false,(103103/200000)⟩, ⟨areaIndex (1,4,8),false,(571579/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 22,[30, 72, 3],⟨areaIndex (0,3,9),true,(9619/25000)⟩⟩, .regular ⟨.polynomial 23,[56, 15, 50],⟨areaIndex (3,4,9),true,(56377/200000)⟩⟩,
   .regular ⟨.polynomial 24,[81, 61, 4, 63, 12],⟨areaIndex (0,2,7),true,(15637/125000)⟩⟩, .regular ⟨.polynomial 5,[87, 20, 4, 70, 42],⟨areaIndex (0,3,7),true,(99281/500000)⟩⟩,
   .regular ⟨.polynomial 25,[81, 2, 3, 59, 48],⟨areaIndex (3,8,9),true,(101513/1000000)⟩⟩, .regular ⟨.polynomial 26,[87, 68, 5, 21, 43],⟨areaIndex (0,2,5),true,(96727/500000)⟩⟩,
   .regular ⟨.polynomial 9,[54, 90, 78, 74, 26, 73, 43],⟨areaIndex (0,5,7),true,(210161/1000000)⟩⟩, .regular ⟨.polynomial 10,[68, 36, 66, 76, 25, 74, 48],⟨areaIndex (4,7,8),true,(10747/62500)⟩⟩,
   .regular ⟨.polynomial 11,[8, 26, 61, 87, 85, 35, 44],⟨areaIndex (0,5,8),true,(110909/500000)⟩⟩, .regular ⟨.polynomial 12,[78, 68, 64, 18, 38, 70, 20],⟨areaIndex (2,3,7),true,(41333/250000)⟩⟩,
   .regular ⟨.polynomial 27,[90, 60, 10, 28, 4, 65, 25],⟨areaIndex (0,4,8),true,(27829/125000)⟩⟩, .regular ⟨.polynomial 28,[75, 59, 68, 69, 38, 14, 26],⟨areaIndex (4,7,9),true,(102469/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(102469/1000000)⟩, ⟨areaIndex (0,4,8),true,(27829/125000)⟩, ⟨areaIndex (2,3,7),true,(41333/250000)⟩,
   ⟨areaIndex (0,5,8),true,(110909/500000)⟩, ⟨areaIndex (4,7,8),true,(10747/62500)⟩, ⟨areaIndex (0,5,7),true,(210161/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(96727/500000)⟩, ⟨areaIndex (3,8,9),true,(101513/1000000)⟩, ⟨areaIndex (0,3,7),true,(99281/500000)⟩,
   ⟨areaIndex (0,2,7),true,(15637/125000)⟩, ⟨areaIndex (3,4,9),true,(56377/200000)⟩, ⟨areaIndex (0,3,9),true,(9619/25000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 29,[9, 20, 71],⟨areaIndex (0,2,8),true,(46577/125000)⟩⟩, .regular ⟨.polynomial 30,[90, 2, 68],⟨areaIndex (0,3,4),true,(51079/125000)⟩⟩,
   .regular ⟨.polynomial 13,[91, 5, 67],⟨areaIndex (0,3,5),true,(203909/500000)⟩⟩, .regular ⟨.polynomial 14,[11, 87, 18],⟨areaIndex (0,3,9),true,(418637/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[9, 88, 64],⟨areaIndex (0,5,9),true,(396161/1000000)⟩⟩, .regular ⟨.polynomial 16,[26, 84, 7],⟨areaIndex (1,2,3),true,(384969/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[79, 77, 10],⟨areaIndex (2,4,8),true,(5593/15625)⟩⟩, .regular ⟨.polynomial 18,[74, 71, 11],⟨areaIndex (3,4,7),true,(5593/15625)⟩⟩,
   .regular ⟨.polynomial 31,[75, 15, 69],⟨areaIndex (3,4,9),true,(287513/1000000)⟩⟩, .regular ⟨.polynomial 19,[3],⟨areaIndex (1,2,5),true,(384969/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[35, 81, 30, 19, 6, 84, 17],⟨areaIndex (3,7,9),true,(137739/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,3,9, true⟩,[67, 78, 12, 100, 7, 2],⟨areaIndex (3,8,9),true,(13441/125000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(13441/125000)⟩, ⟨areaIndex (3,7,9),true,(137739/1000000)⟩, ⟨areaIndex (1,2,5),true,(384969/1000000)⟩,
   ⟨areaIndex (3,4,9),true,(287513/1000000)⟩, ⟨areaIndex (3,4,7),true,(5593/15625)⟩, ⟨areaIndex (2,4,8),true,(5593/15625)⟩,
   ⟨areaIndex (1,2,3),true,(384969/1000000)⟩, ⟨areaIndex (0,5,9),true,(396161/1000000)⟩, ⟨areaIndex (0,3,9),true,(418637/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(203909/500000)⟩, ⟨areaIndex (0,3,4),true,(51079/125000)⟩, ⟨areaIndex (0,2,8),true,(46577/125000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,5), 7,1,2, false⟩,[66, 72, 96, 17, 109, 2, 94],⟨areaIndex (1,2,7),true,(13561/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[66, 15, 92, 0, 108, 104, 11],⟨areaIndex (0,4,7),true,(27773/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[67, 16, 93, 1, 33, 13, 103],⟨areaIndex (0,7,8),true,(166307/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[63, 82, 8, 55, 112, 111, 110],⟨areaIndex (0,1,8),true,(3687/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[64, 83, 9, 56, 22, 13, 104],⟨areaIndex (0,5,8),true,(60547/250000)⟩⟩, .regular ⟨.polynomial 1,[106, 0, 82],⟨areaIndex (0,3,5),true,(107047/250000)⟩⟩,
   .regular ⟨.polynomial 22,[26, 102, 7],⟨areaIndex (0,3,9),true,(429301/1000000)⟩⟩, .regular ⟨.polynomial 32,[5, 103, 19],⟨areaIndex (0,4,9),true,(417653/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[87, 8, 81],⟨areaIndex (3,4,9),true,(36691/125000)⟩⟩, .regular ⟨.polynomial 5,[117, 13, 19, 100, 72],⟨areaIndex (0,3,7),true,(51721/250000)⟩⟩,
   .regular ⟨.polynomial 25,[111, 1, 3, 89, 78],⟨areaIndex (3,8,9),true,(27517/250000)⟩⟩, .regular ⟨.polynomial 33,[111, 84, 3, 85, 47],⟨areaIndex (4,5,9),true,(22453/200000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(22453/200000)⟩, ⟨areaIndex (3,8,9),true,(27517/250000)⟩, ⟨areaIndex (0,3,7),true,(51721/250000)⟩,
   ⟨areaIndex (3,4,9),true,(36691/125000)⟩, ⟨areaIndex (0,4,9),true,(417653/1000000)⟩, ⟨areaIndex (0,3,9),true,(429301/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(107047/250000)⟩, ⟨areaIndex (0,5,8),true,(60547/250000)⟩, ⟨areaIndex (0,1,8),true,(3687/15625)⟩,
   ⟨areaIndex (0,7,8),true,(166307/1000000)⟩, ⟨areaIndex (0,4,7),true,(27773/125000)⟩, ⟨areaIndex (1,2,7),true,(13561/100000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 26,[118, 99, 6, 14, 74],⟨areaIndex (0,2,5),true,(58117/250000)⟩⟩, .regular ⟨.polynomial 34,[87, 6, 86, 7, 1, 114, 81],⟨areaIndex (5,8,9),true,(36917/250000)⟩⟩,
   .regular ⟨.polynomial 9,[86, 122, 110, 106, 21, 105, 75],⟨areaIndex (0,5,7),true,(212011/1000000)⟩⟩, .regular ⟨.polynomial 10,[100, 68, 98, 108, 20, 106, 80],⟨areaIndex (4,7,8),true,(173289/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[124, 101, 26, 15, 123, 30, 79],⟨areaIndex (0,2,7),true,(134423/1000000)⟩⟩, .regular ⟨.polynomial 12,[110, 100, 96, 16, 70, 102, 52],⟨areaIndex (2,3,7),true,(20849/125000)⟩⟩,
   .regular ⟨.polynomial 27,[122, 92, 12, 23, 5, 97, 57],⟨areaIndex (0,4,8),true,(61249/250000)⟩⟩, .regular ⟨.polynomial 28,[107, 91, 100, 101, 70, 20, 58],⟨areaIndex (4,7,9),true,(13037/125000)⟩⟩,
   .regular ⟨.polynomial 29,[3, 17, 103],⟨areaIndex (0,2,8),true,(39373/100000)⟩⟩, .regular ⟨.polynomial 30,[122, 2, 100],⟨areaIndex (0,3,4),true,(107749/250000)⟩⟩,
   .regular ⟨.polynomial 14,[12, 118, 23],⟨areaIndex (0,3,9),true,(437623/1000000)⟩⟩, .regular ⟨.polynomial 15,[8, 119, 95],⟨areaIndex (0,5,9),true,(398011/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(398011/1000000)⟩, ⟨areaIndex (0,3,9),true,(437623/1000000)⟩, ⟨areaIndex (0,3,4),true,(107749/250000)⟩,
   ⟨areaIndex (0,2,8),true,(39373/100000)⟩, ⟨areaIndex (4,7,9),true,(13037/125000)⟩, ⟨areaIndex (0,4,8),true,(61249/250000)⟩,
   ⟨areaIndex (2,3,7),true,(20849/125000)⟩, ⟨areaIndex (0,2,7),true,(134423/1000000)⟩, ⟨areaIndex (4,7,8),true,(173289/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(212011/1000000)⟩, ⟨areaIndex (5,8,9),true,(36917/250000)⟩, ⟨areaIndex (0,2,5),true,(58117/250000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 16,[23, 115, 6],⟨areaIndex (1,2,3),true,(197701/500000)⟩⟩, .regular ⟨.polynomial 17,[110, 108, 9],⟨areaIndex (2,4,8),true,(359289/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[105, 102, 10],⟨areaIndex (3,4,7),true,(359289/1000000)⟩⟩, .regular ⟨.polynomial 36,[104, 16, 13],⟨areaIndex (3,5,9),true,(21921/62500)⟩⟩,
   .regular ⟨.polynomial 19,[3],⟨areaIndex (1,2,5),true,(197701/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[66, 112, 26, 12, 6, 115, 18],⟨areaIndex (3,7,9),true,(142013/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,3,9, true⟩,[97, 107, 25, 131, 7, 2],⟨areaIndex (3,8,9),true,(112583/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,1,2, false⟩,[97, 103, 127, 16, 140, 2, 125],⟨areaIndex (1,2,7),true,(1371/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[97, 14, 123, 0, 139, 135, 10],⟨areaIndex (0,4,7),true,(56839/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[98, 15, 124, 1, 29, 12, 134],⟨areaIndex (0,7,8),true,(34079/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[94, 113, 8, 86, 143, 142, 141],⟨areaIndex (0,1,8),true,(118221/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[95, 114, 9, 87, 22, 29, 135],⟨areaIndex (0,5,8),true,(51217/200000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(51217/200000)⟩, ⟨areaIndex (0,1,8),true,(118221/500000)⟩, ⟨areaIndex (0,7,8),true,(34079/200000)⟩,
   ⟨areaIndex (0,4,7),true,(56839/250000)⟩, ⟨areaIndex (1,2,7),true,(1371/10000)⟩, ⟨areaIndex (3,8,9),true,(112583/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(142013/1000000)⟩, ⟨areaIndex (1,2,5),true,(197701/500000)⟩, ⟨areaIndex (3,5,9),true,(21921/62500)⟩,
   ⟨areaIndex (3,4,7),true,(359289/1000000)⟩, ⟨areaIndex (2,4,8),true,(359289/1000000)⟩, ⟨areaIndex (1,2,3),true,(197701/500000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 1,[137, 0, 113],⟨areaIndex (0,3,5),true,(88417/200000)⟩⟩, .regular ⟨.polynomial 22,[27, 133, 7],⟨areaIndex (0,3,9),true,(441897/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[5, 134, 18],⟨areaIndex (0,4,9),true,(106163/250000)⟩⟩, .regular ⟨.polynomial 37,[7, 130, 21],⟨areaIndex (1,2,3),true,(99223/250000)⟩⟩,
   .regular ⟨.polynomial 38,[117, 9, 26],⟨areaIndex (3,5,9),true,(353251/1000000)⟩⟩, .regular ⟨.polynomial 39,[1, 92, 12, 129, 80],⟨areaIndex (1,2,4),true,(370551/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[150, 130, 20, 2, 105],⟨areaIndex (0,2,3),true,(51471/100000)⟩⟩, .regular ⟨.polynomial 5,[151, 16, 21, 134, 106],⟨areaIndex (0,3,7),true,(209917/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[145, 3, 6, 121, 111],⟨areaIndex (3,8,9),true,(7097/62500)⟩⟩, .regular ⟨.polynomial 33,[145, 118, 6, 119, 81],⟨areaIndex (4,5,9),true,(28451/250000)⟩⟩,
   .regular ⟨.polynomial 42,[4, 127, 135, 134, 109],⟨areaIndex (2,4,5),true,(155821/1000000)⟩⟩, .regular ⟨.polynomial 26,[153, 134, 10, 18, 109],⟨areaIndex (0,2,5),true,(60641/250000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(60641/250000)⟩, ⟨areaIndex (2,4,5),true,(155821/1000000)⟩, ⟨areaIndex (4,5,9),true,(28451/250000)⟩,
   ⟨areaIndex (3,8,9),true,(7097/62500)⟩, ⟨areaIndex (0,3,7),true,(209917/1000000)⟩, ⟨areaIndex (0,2,3),true,(51471/100000)⟩,
   ⟨areaIndex (1,2,4),true,(370551/1000000)⟩, ⟨areaIndex (3,5,9),true,(353251/1000000)⟩, ⟨areaIndex (1,2,3),true,(99223/250000)⟩,
   ⟨areaIndex (0,4,9),true,(106163/250000)⟩, ⟨areaIndex (0,3,9),true,(441897/1000000)⟩, ⟨areaIndex (0,3,5),true,(88417/200000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 34,[122, 10, 121, 11, 2, 149, 116],⟨areaIndex (5,8,9),true,(151937/1000000)⟩⟩, .regular ⟨.polynomial 9,[121, 157, 145, 141, 25, 140, 110],⟨areaIndex (0,5,7),true,(53067/250000)⟩⟩,
   .regular ⟨.polynomial 10,[135, 103, 133, 143, 24, 141, 115],⟨areaIndex (4,7,8),true,(6939/40000)⟩⟩, .regular ⟨.polynomial 35,[159, 136, 29, 19, 158, 33, 114],⟨areaIndex (0,2,7),true,(138953/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[145, 135, 131, 20, 105, 137, 87],⟨areaIndex (2,3,7),true,(83517/500000)⟩⟩, .regular ⟨.polynomial 27,[10, 127, 16, 27, 5, 132, 92],⟨areaIndex (0,4,8),true,(25277/100000)⟩⟩,
   .regular ⟨.polynomial 28,[142, 126, 135, 136, 7, 24, 93],⟨areaIndex (4,7,9),true,(105093/1000000)⟩⟩, .regular ⟨.polynomial 43,[3, 11, 2],⟨areaIndex (0,2,3),true,(8061/15625)⟩⟩,
   .regular ⟨.polynomial 29,[4, 22, 139],⟨areaIndex (0,2,8),true,(100587/250000)⟩⟩, .regular ⟨.polynomial 30,[158, 3, 136],⟨areaIndex (0,3,4),true,(43877/100000)⟩⟩,
   .regular ⟨.polynomial 14,[14, 154, 28],⟨areaIndex (0,3,9),true,(44493/100000)⟩⟩, .regular ⟨.polynomial 15,[9, 155, 131],⟨areaIndex (0,5,9),true,(99567/250000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(99567/250000)⟩, ⟨areaIndex (0,3,9),true,(44493/100000)⟩, ⟨areaIndex (0,3,4),true,(43877/100000)⟩,
   ⟨areaIndex (0,2,8),true,(100587/250000)⟩, ⟨areaIndex (0,2,3),true,(8061/15625)⟩, ⟨areaIndex (4,7,9),true,(105093/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(25277/100000)⟩, ⟨areaIndex (2,3,7),true,(83517/500000)⟩, ⟨areaIndex (0,2,7),true,(138953/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(6939/40000)⟩, ⟨areaIndex (0,5,7),true,(53067/250000)⟩, ⟨areaIndex (5,8,9),true,(151937/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 16,[28, 151, 7],⟨areaIndex (1,2,3),true,(198567/500000)⟩⟩, .regular ⟨.polynomial 17,[146, 144, 10],⟨areaIndex (2,4,8),true,(14379/40000)⟩⟩,
   .regular ⟨.polynomial 18,[141, 138, 11],⟨areaIndex (3,4,7),true,(14379/40000)⟩⟩, .regular ⟨.polynomial 36,[140, 18, 14],⟨areaIndex (3,5,9),true,(358489/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[3],⟨areaIndex (1,2,5),true,(198567/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[102, 148, 31, 13, 6, 151, 20],⟨areaIndex (3,7,9),true,(17973/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,2,3, false⟩,[134, 145, 12, 167, 10, 154],⟨areaIndex (2,3,8),true,(184237/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,3,9, true⟩,[134, 144, 31, 168, 8, 3],⟨areaIndex (3,8,9),true,(114733/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,1,2, false⟩,[134, 140, 164, 18, 177, 3, 162],⟨areaIndex (1,2,7),true,(137347/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[134, 16, 160, 0, 176, 172, 11],⟨areaIndex (0,4,7),true,(229057/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[135, 17, 161, 1, 35, 13, 171],⟨areaIndex (0,7,8),true,(85881/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[131, 150, 9, 4, 180, 179, 178],⟨areaIndex (0,1,8),true,(47313/200000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(47313/200000)⟩, ⟨areaIndex (0,7,8),true,(85881/500000)⟩, ⟨areaIndex (0,4,7),true,(229057/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(137347/1000000)⟩, ⟨areaIndex (3,8,9),true,(114733/1000000)⟩, ⟨areaIndex (2,3,8),true,(184237/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(17973/125000)⟩, ⟨areaIndex (1,2,5),true,(198567/500000)⟩, ⟨areaIndex (3,5,9),true,(358489/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(14379/40000)⟩, ⟨areaIndex (2,4,8),true,(14379/40000)⟩, ⟨areaIndex (1,2,3),true,(198567/500000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[132, 151, 10, 5, 24, 35, 172],⟨areaIndex (0,5,8),true,(263417/1000000)⟩⟩, .regular ⟨.polynomial 1,[174, 0, 150],⟨areaIndex (0,3,5),true,(449417/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[30, 170, 8],⟨areaIndex (0,3,9),true,(446701/1000000)⟩⟩, .regular ⟨.polynomial 32,[5, 171, 20],⟨areaIndex (0,4,9),true,(8543/20000)⟩⟩,
   .regular ⟨.polynomial 37,[7, 167, 23],⟨areaIndex (1,2,3),true,(397381/1000000)⟩⟩, .regular ⟨.polynomial 38,[154, 9, 28],⟨areaIndex (3,5,9),true,(35967/100000)⟩⟩,
   .regular ⟨.polynomial 39,[1, 31, 13, 166, 117],⟨areaIndex (1,2,4),true,(18607/50000)⟩⟩, .regular ⟨.polynomial 40,[187, 167, 21, 2, 142],⟨areaIndex (0,2,3),true,(3241/6250)⟩⟩,
   .regular ⟨.polynomial 5,[188, 17, 22, 171, 143],⟨areaIndex (0,3,7),true,(42169/200000)⟩⟩, .regular ⟨.polynomial 7,[1, 160, 182, 169, 149],⟨areaIndex (2,3,8),true,(92321/500000)⟩⟩,
   .regular ⟨.polynomial 41,[183, 4, 7, 159, 149],⟨areaIndex (3,8,9),true,(23031/200000)⟩⟩, .regular ⟨.polynomial 33,[183, 156, 7, 157, 119],⟨areaIndex (4,5,9),true,(114353/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(114353/1000000)⟩, ⟨areaIndex (3,8,9),true,(23031/200000)⟩, ⟨areaIndex (2,3,8),true,(92321/500000)⟩,
   ⟨areaIndex (0,3,7),true,(42169/200000)⟩, ⟨areaIndex (0,2,3),true,(3241/6250)⟩, ⟨areaIndex (1,2,4),true,(18607/50000)⟩,
   ⟨areaIndex (3,5,9),true,(35967/100000)⟩, ⟨areaIndex (1,2,3),true,(397381/1000000)⟩, ⟨areaIndex (0,4,9),true,(8543/20000)⟩,
   ⟨areaIndex (0,3,9),true,(446701/1000000)⟩, ⟨areaIndex (0,3,5),true,(449417/1000000)⟩, ⟨areaIndex (0,5,8),true,(263417/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 42,[5, 165, 173, 172, 147],⟨areaIndex (2,4,5),true,(77997/500000)⟩⟩, .regular ⟨.polynomial 26,[191, 172, 11, 20, 147],⟨areaIndex (0,2,5),true,(246291/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[160, 11, 159, 12, 2, 187, 154],⟨areaIndex (5,8,9),true,(153869/1000000)⟩⟩, .regular ⟨.polynomial 9,[159, 195, 183, 179, 27, 178, 148],⟨areaIndex (0,5,7),true,(13269/62500)⟩⟩,
   .regular ⟨.polynomial 10,[173, 141, 171, 181, 26, 179, 153],⟨areaIndex (4,7,8),true,(173501/1000000)⟩⟩, .regular ⟨.polynomial 35,[197, 174, 31, 20, 196, 36, 152],⟨areaIndex (0,2,7),true,(140363/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[183, 173, 169, 21, 143, 175, 125],⟨areaIndex (2,3,7),true,(83537/500000)⟩⟩, .regular ⟨.polynomial 27,[11, 165, 17, 29, 5, 170, 130],⟨areaIndex (0,4,8),true,(256543/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[180, 164, 173, 174, 7, 26, 131],⟨areaIndex (4,7,9),true,(6589/62500)⟩⟩, .regular ⟨.polynomial 29,[3, 22, 176],⟨areaIndex (0,2,8),true,(3241/8000)⟩⟩,
   .regular ⟨.polynomial 30,[195, 2, 173],⟨areaIndex (0,3,4),true,(442543/1000000)⟩⟩, .regular ⟨.polynomial 14,[14, 191, 29],⟨areaIndex (0,3,9),true,(447629/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(447629/1000000)⟩, ⟨areaIndex (0,3,4),true,(442543/1000000)⟩, ⟨areaIndex (0,2,8),true,(3241/8000)⟩,
   ⟨areaIndex (4,7,9),true,(6589/62500)⟩, ⟨areaIndex (0,4,8),true,(256543/1000000)⟩, ⟨areaIndex (2,3,7),true,(83537/500000)⟩,
   ⟨areaIndex (0,2,7),true,(140363/1000000)⟩, ⟨areaIndex (4,7,8),true,(173501/1000000)⟩, ⟨areaIndex (0,5,7),true,(13269/62500)⟩,
   ⟨areaIndex (5,8,9),true,(153869/1000000)⟩, ⟨areaIndex (0,2,5),true,(246291/1000000)⟩, ⟨areaIndex (2,4,5),true,(77997/500000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 15,[8, 192, 168],⟨areaIndex (0,5,9),true,(12447/31250)⟩⟩, .regular ⟨.polynomial 16,[28, 188, 6],⟨areaIndex (1,2,3),true,(397421/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[183, 181, 9],⟨areaIndex (2,4,8),true,(359501/1000000)⟩⟩, .regular ⟨.polynomial 18,[178, 175, 10],⟨areaIndex (3,4,7),true,(359501/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[177, 17, 13],⟨areaIndex (3,5,9),true,(45253/125000)⟩⟩, .regular ⟨.polynomial 19,[3],⟨areaIndex (1,2,5),true,(397421/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[139, 185, 31, 12, 6, 188, 19],⟨areaIndex (3,7,9),true,(28901/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,3,9, true⟩,[170, 180, 30, 204, 7, 2],⟨areaIndex (3,8,9),true,(14453/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,1,2, false⟩,[170, 176, 200, 16, 213, 2, 198],⟨areaIndex (1,2,7),true,(34347/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[170, 14, 196, 0, 212, 208, 10],⟨areaIndex (0,4,7),true,(229849/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[171, 15, 197, 1, 34, 12, 207],⟨areaIndex (0,7,8),true,(172187/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[167, 186, 8, 25, 216, 215, 214],⟨areaIndex (0,1,8),true,(59149/250000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(59149/250000)⟩, ⟨areaIndex (0,7,8),true,(172187/1000000)⟩, ⟨areaIndex (0,4,7),true,(229849/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(34347/250000)⟩, ⟨areaIndex (3,8,9),true,(14453/125000)⟩, ⟨areaIndex (3,7,9),true,(28901/200000)⟩,
   ⟨areaIndex (1,2,5),true,(397421/1000000)⟩, ⟨areaIndex (3,5,9),true,(45253/125000)⟩, ⟨areaIndex (3,4,7),true,(359501/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(359501/1000000)⟩, ⟨areaIndex (1,2,3),true,(397421/1000000)⟩, ⟨areaIndex (0,5,9),true,(12447/31250)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[168, 187, 9, 26, 22, 34, 208],⟨areaIndex (0,5,8),true,(133537/500000)⟩⟩, .regular ⟨.polynomial 1,[210, 0, 186],⟨areaIndex (0,3,5),true,(226537/500000)⟩⟩,
   .regular ⟨.polynomial 22,[29, 206, 7],⟨areaIndex (0,3,9),true,(8967/20000)⟩⟩, .regular ⟨.polynomial 32,[5, 207, 18],⟨areaIndex (0,4,9),true,(428273/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[7, 203, 21],⟨areaIndex (1,2,3),true,(198731/500000)⟩⟩, .regular ⟨.polynomial 38,[190, 9, 26],⟨areaIndex (3,5,9),true,(362493/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[1, 29, 12, 202, 153],⟨areaIndex (1,2,4),true,(372449/1000000)⟩⟩, .regular ⟨.polynomial 40,[223, 203, 20, 2, 178],⟨areaIndex (0,2,3),true,(520351/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[224, 16, 21, 207, 179],⟨areaIndex (0,3,7),true,(105633/500000)⟩⟩, .regular ⟨.polynomial 7,[1, 196, 218, 205, 185],⟨areaIndex (2,3,8),true,(92457/500000)⟩⟩,
   .regular ⟨.polynomial 41,[219, 4, 7, 195, 185],⟨areaIndex (3,8,9),true,(57897/500000)⟩⟩, .regular ⟨.polynomial 33,[219, 192, 7, 193, 155],⟨areaIndex (4,5,9),true,(573/5000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(573/5000)⟩, ⟨areaIndex (3,8,9),true,(57897/500000)⟩, ⟨areaIndex (2,3,8),true,(92457/500000)⟩,
   ⟨areaIndex (0,3,7),true,(105633/500000)⟩, ⟨areaIndex (0,2,3),true,(520351/1000000)⟩, ⟨areaIndex (1,2,4),true,(372449/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(362493/1000000)⟩, ⟨areaIndex (1,2,3),true,(198731/500000)⟩, ⟨areaIndex (0,4,9),true,(428273/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(8967/20000)⟩, ⟨areaIndex (0,3,5),true,(226537/500000)⟩, ⟨areaIndex (0,5,8),true,(133537/500000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 42,[5, 201, 209, 208, 183],⟨areaIndex (2,4,5),true,(156027/1000000)⟩⟩, .regular ⟨.polynomial 26,[227, 208, 11, 19, 183],⟨areaIndex (0,2,5),true,(49579/200000)⟩⟩,
   .regular ⟨.polynomial 34,[196, 11, 195, 12, 2, 223, 190],⟨areaIndex (5,8,9),true,(77357/500000)⟩⟩, .regular ⟨.polynomial 9,[195, 231, 219, 215, 26, 214, 184],⟨areaIndex (0,5,7),true,(212309/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[209, 177, 207, 217, 25, 215, 189],⟨areaIndex (4,7,8),true,(34701/200000)⟩⟩, .regular ⟨.polynomial 35,[233, 210, 30, 20, 232, 34, 188],⟨areaIndex (0,2,7),true,(28199/200000)⟩⟩,
   .regular ⟨.polynomial 12,[219, 209, 205, 21, 179, 211, 161],⟨areaIndex (2,3,7),true,(167081/1000000)⟩⟩, .regular ⟨.polynomial 27,[11, 201, 17, 28, 5, 206, 166],⟨areaIndex (0,4,8),true,(129177/500000)⟩⟩,
   .regular ⟨.polynomial 28,[216, 200, 209, 210, 7, 25, 167],⟨areaIndex (4,7,9),true,(52777/500000)⟩⟩, .regular ⟨.polynomial 29,[3, 22, 212],⟨areaIndex (0,2,8),true,(203091/500000)⟩⟩,
   .regular ⟨.polynomial 30,[231, 2, 209],⟨areaIndex (0,3,4),true,(222177/500000)⟩⟩, .regular ⟨.polynomial 14,[14, 227, 28],⟨areaIndex (0,3,9),true,(448771/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(448771/1000000)⟩, ⟨areaIndex (0,3,4),true,(222177/500000)⟩, ⟨areaIndex (0,2,8),true,(203091/500000)⟩,
   ⟨areaIndex (4,7,9),true,(52777/500000)⟩, ⟨areaIndex (0,4,8),true,(129177/500000)⟩, ⟨areaIndex (2,3,7),true,(167081/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(28199/200000)⟩, ⟨areaIndex (4,7,8),true,(34701/200000)⟩, ⟨areaIndex (0,5,7),true,(212309/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(77357/500000)⟩, ⟨areaIndex (0,2,5),true,(49579/200000)⟩, ⟨areaIndex (2,4,5),true,(156027/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 16,[27, 223, 5],⟨areaIndex (1,2,3),true,(397469/1000000)⟩⟩, .regular ⟨.polynomial 17,[218, 216, 8],⟨areaIndex (2,4,8),true,(71901/200000)⟩⟩,
   .regular ⟨.polynomial 18,[213, 210, 9],⟨areaIndex (3,4,7),true,(71901/200000)⟩⟩, .regular ⟨.polynomial 36,[212, 16, 12],⟨areaIndex (3,5,9),true,(90877/250000)⟩⟩,
   .regular ⟨.polynomial 19,[3],⟨areaIndex (1,2,5),true,(397469/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[174, 220, 30, 11, 5, 223, 18],⟨areaIndex (3,7,9),true,(28961/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,3,9, true⟩,[205, 215, 29, 239, 6, 2],⟨areaIndex (3,8,9),true,(115999/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,1,2, false⟩,[205, 211, 235, 15, 248, 2, 233],⟨areaIndex (1,2,7),true,(27479/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[205, 13, 231, 0, 247, 243, 9],⟨areaIndex (0,4,7),true,(14389/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[206, 14, 232, 1, 33, 11, 242],⟨areaIndex (0,7,8),true,(172343/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[202, 7, 227, 15, 251, 250, 249],⟨areaIndex (0,1,7),true,(141229/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[203, 222, 9, 25, 252, 251, 250],⟨areaIndex (0,1,8),true,(59153/250000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(59153/250000)⟩, ⟨areaIndex (0,1,7),true,(141229/1000000)⟩, ⟨areaIndex (0,7,8),true,(172343/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(14389/62500)⟩, ⟨areaIndex (1,2,7),true,(27479/200000)⟩, ⟨areaIndex (3,8,9),true,(115999/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(28961/200000)⟩, ⟨areaIndex (1,2,5),true,(397469/1000000)⟩, ⟨areaIndex (3,5,9),true,(90877/250000)⟩,
   ⟨areaIndex (3,4,7),true,(71901/200000)⟩, ⟨areaIndex (2,4,8),true,(71901/200000)⟩, ⟨areaIndex (1,2,3),true,(397469/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[204, 223, 10, 26, 22, 34, 244],⟨areaIndex (0,5,8),true,(53773/200000)⟩⟩, .regular ⟨.polynomial 1,[246, 0, 222],⟨areaIndex (0,3,5),true,(90973/200000)⟩⟩,
   .regular ⟨.polynomial 22,[29, 242, 8],⟨areaIndex (0,3,9),true,(449071/1000000)⟩⟩, .regular ⟨.polynomial 32,[6, 243, 18],⟨areaIndex (0,4,9),true,(214389/500000)⟩⟩,
   .regular ⟨.polynomial 37,[8, 239, 21],⟨areaIndex (1,2,3),true,(99369/250000)⟩⟩, .regular ⟨.polynomial 38,[226, 10, 26],⟨areaIndex (3,5,9),true,(363713/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[1, 29, 13, 238, 189],⟨areaIndex (1,2,4),true,(372503/1000000)⟩⟩, .regular ⟨.polynomial 40,[259, 239, 20, 2, 214],⟨areaIndex (0,2,3),true,(260599/500000)⟩⟩,
   .regular ⟨.polynomial 5,[260, 17, 21, 243, 215],⟨areaIndex (0,3,7),true,(42293/200000)⟩⟩, .regular ⟨.polynomial 7,[1, 232, 254, 241, 221],⟨areaIndex (2,3,8),true,(185043/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[255, 4, 7, 231, 221],⟨areaIndex (3,8,9),true,(116071/1000000)⟩⟩, .regular ⟨.polynomial 33,[255, 228, 7, 229, 191],⟨areaIndex (4,5,9),true,(114711/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(114711/1000000)⟩, ⟨areaIndex (3,8,9),true,(116071/1000000)⟩, ⟨areaIndex (2,3,8),true,(185043/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(42293/200000)⟩, ⟨areaIndex (0,2,3),true,(260599/500000)⟩, ⟨areaIndex (1,2,4),true,(372503/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(363713/1000000)⟩, ⟨areaIndex (1,2,3),true,(99369/250000)⟩, ⟨areaIndex (0,4,9),true,(214389/500000)⟩,
   ⟨areaIndex (0,3,9),true,(449071/1000000)⟩, ⟨areaIndex (0,3,5),true,(90973/200000)⟩, ⟨areaIndex (0,5,8),true,(53773/200000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 42,[5, 237, 245, 244, 219],⟨areaIndex (2,4,5),true,(156033/1000000)⟩⟩, .regular ⟨.polynomial 26,[263, 244, 11, 20, 219],⟨areaIndex (0,2,5),true,(124319/500000)⟩⟩,
   .regular ⟨.polynomial 34,[232, 11, 231, 12, 2, 259, 226],⟨areaIndex (5,8,9),true,(77557/500000)⟩⟩, .regular ⟨.polynomial 35,[267, 244, 28, 19, 266, 32, 222],⟨areaIndex (0,2,7),true,(141291/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[253, 243, 239, 20, 213, 245, 195],⟨areaIndex (2,3,7),true,(83541/500000)⟩⟩, .regular ⟨.polynomial 27,[9, 235, 15, 27, 3, 240, 200],⟨areaIndex (0,4,8),true,(259229/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[250, 234, 243, 244, 5, 24, 201],⟨areaIndex (4,7,9),true,(52803/500000)⟩⟩, .regular ⟨.polynomial 29,[3, 21, 246],⟨areaIndex (0,2,8),true,(203317/500000)⟩⟩,
   .regular ⟨.polynomial 30,[265, 2, 243],⟨areaIndex (0,3,4),true,(445229/1000000)⟩⟩, .regular ⟨.polynomial 14,[12, 261, 27],⟨areaIndex (0,3,9),true,(44927/100000)⟩⟩,
   .regular ⟨.polynomial 16,[26, 257, 5],⟨areaIndex (1,2,3),true,(397477/1000000)⟩⟩, .regular ⟨.polynomial 36,[244, 12, 8],⟨areaIndex (3,5,9),true,(72837/200000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(72837/200000)⟩, ⟨areaIndex (1,2,3),true,(397477/1000000)⟩, ⟨areaIndex (0,3,9),true,(44927/100000)⟩,
   ⟨areaIndex (0,3,4),true,(445229/1000000)⟩, ⟨areaIndex (0,2,8),true,(203317/500000)⟩, ⟨areaIndex (4,7,9),true,(52803/500000)⟩,
   ⟨areaIndex (0,4,8),true,(259229/1000000)⟩, ⟨areaIndex (2,3,7),true,(83541/500000)⟩, ⟨areaIndex (0,2,7),true,(141291/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(77557/500000)⟩, ⟨areaIndex (0,2,5),true,(124319/500000)⟩, ⟨areaIndex (2,4,5),true,(156033/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 19,[1],⟨areaIndex (1,2,5),true,(397477/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[206, 252, 27, 9, 3, 255, 14],⟨areaIndex (3,7,9),true,(18117/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,3,9, true⟩,[237, 247, 25, 271, 4, 2],⟨areaIndex (3,8,9),true,(116167/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,1,2, false⟩,[237, 243, 267, 47, 280, 2, 265],⟨areaIndex (1,2,7),true,(34349/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[237, 11, 263, 0, 279, 275, 7],⟨areaIndex (0,4,7),true,(57601/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[238, 12, 264, 1, 29, 9, 274],⟨areaIndex (0,7,8),true,(17241/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[234, 39, 259, 13, 5, 266, 263],⟨areaIndex (1,5,7),true,(322721/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[235, 254, 41, 21, 284, 283, 282],⟨areaIndex (0,1,8),true,(236619/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[236, 255, 42, 22, 18, 30, 276],⟨areaIndex (0,5,8),true,(269737/1000000)⟩⟩, .regular ⟨.polynomial 1,[278, 0, 254],⟨areaIndex (0,3,5),true,(455737/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[25, 274, 8],⟨areaIndex (0,3,9),true,(449401/1000000)⟩⟩, .regular ⟨.polynomial 32,[6, 275, 16],⟨areaIndex (0,4,9),true,(42901/100000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(42901/100000)⟩, ⟨areaIndex (0,3,9),true,(449401/1000000)⟩, ⟨areaIndex (0,3,5),true,(455737/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(269737/1000000)⟩, ⟨areaIndex (0,1,8),true,(236619/1000000)⟩, ⟨areaIndex (1,5,7),true,(322721/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(17241/100000)⟩, ⟨areaIndex (0,4,7),true,(57601/250000)⟩, ⟨areaIndex (1,2,7),true,(34349/250000)⟩,
   ⟨areaIndex (3,8,9),true,(116167/1000000)⟩, ⟨areaIndex (3,7,9),true,(18117/125000)⟩, ⟨areaIndex (1,2,5),true,(397477/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 37,[8, 271, 19],⟨areaIndex (1,2,3),true,(198739/500000)⟩⟩, .regular ⟨.polynomial 38,[258, 10, 22],⟨areaIndex (3,5,9),true,(364281/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[290, 270, 17, 1, 245],⟨areaIndex (0,2,3),true,(104321/200000)⟩⟩, .regular ⟨.polynomial 5,[291, 48, 18, 274, 246],⟨areaIndex (0,3,7),true,(5289/25000)⟩⟩,
   .regular ⟨.polynomial 7,[1, 263, 285, 272, 252],⟨areaIndex (2,3,8),true,(37021/200000)⟩⟩, .regular ⟨.polynomial 41,[286, 3, 6, 262, 252],⟨areaIndex (3,8,9),true,(116199/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[286, 259, 6, 260, 222],⟨areaIndex (4,5,9),true,(57381/500000)⟩⟩, .regular ⟨.polynomial 26,[293, 274, 9, 18, 249],⟨areaIndex (0,2,5),true,(248993/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[262, 9, 261, 10, 1, 289, 256],⟨areaIndex (5,8,9),true,(19413/125000)⟩⟩, .regular ⟨.polynomial 35,[297, 274, 24, 17, 296, 28, 252],⟨areaIndex (0,2,7),true,(141431/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[7, 264, 12, 56, 2, 269, 229],⟨areaIndex (0,4,8),true,(259653/1000000)⟩⟩, .regular ⟨.polynomial 29,[1, 17, 274],⟨areaIndex (0,2,8),true,(406841/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(406841/1000000)⟩, ⟨areaIndex (0,4,8),true,(259653/1000000)⟩, ⟨areaIndex (0,2,7),true,(141431/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(19413/125000)⟩, ⟨areaIndex (0,2,5),true,(248993/1000000)⟩, ⟨areaIndex (4,5,9),true,(57381/500000)⟩,
   ⟨areaIndex (3,8,9),true,(116199/1000000)⟩, ⟨areaIndex (2,3,8),true,(37021/200000)⟩, ⟨areaIndex (0,3,7),true,(5289/25000)⟩,
   ⟨areaIndex (0,2,3),true,(104321/200000)⟩, ⟨areaIndex (3,5,9),true,(364281/1000000)⟩, ⟨areaIndex (1,2,3),true,(198739/500000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 30,[293, 1, 271],⟨areaIndex (0,3,4),true,(445653/1000000)⟩⟩, .regular ⟨.polynomial 14,[9, 289, 23],⟨areaIndex (0,3,9),true,(56187/125000)⟩⟩,
   .regular ⟨.polynomial 36,[271, 8, 5],⟨areaIndex (3,5,9),true,(364503/1000000)⟩⟩, .regular ⟨.polynomial 19,[14],⟨areaIndex (1,2,5),true,(198739/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[233, 279, 22, 6, 2, 282, 10],⟨areaIndex (3,7,9),true,(144997/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[264, 274, 20, 298, 54, 288, 22],⟨areaIndex (1,7,8),true,(132693/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,3,9, true⟩,[265, 275, 21, 299, 4, 3],⟨areaIndex (3,8,9),true,(29061/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[264, 38, 290, 27, 23, 7, 300],⟨areaIndex (0,7,8),true,(4311/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[260, 279, 66, 15, 12, 22, 300],⟨areaIndex (0,5,8),true,(270161/1000000)⟩⟩, .regular ⟨.polynomial 1,[302, 0, 278],⟨areaIndex (0,3,5),true,(456161/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[18, 298, 5],⟨areaIndex (0,3,9),true,(449557/1000000)⟩⟩, .regular ⟨.polynomial 38,[280, 4, 14],⟨areaIndex (3,5,9),true,(91137/250000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(91137/250000)⟩, ⟨areaIndex (0,3,9),true,(449557/1000000)⟩, ⟨areaIndex (0,3,5),true,(456161/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(270161/1000000)⟩, ⟨areaIndex (0,7,8),true,(4311/25000)⟩, ⟨areaIndex (3,8,9),true,(29061/250000)⟩,
   ⟨areaIndex (1,7,8),true,(132693/1000000)⟩, ⟨areaIndex (3,7,9),true,(144997/1000000)⟩, ⟨areaIndex (1,2,5),true,(198739/500000)⟩,
   ⟨areaIndex (3,5,9),true,(364503/1000000)⟩, ⟨areaIndex (0,3,9),true,(56187/125000)⟩, ⟨areaIndex (0,3,4),true,(445653/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 40,[312, 292, 11, 23, 267],⟨areaIndex (0,2,3),true,(521801/1000000)⟩⟩, .regular ⟨.polynomial 5,[313, 70, 12, 296, 268],⟨areaIndex (0,3,7),true,(105803/500000)⟩⟩,
   .regular ⟨.polynomial 7,[1, 285, 307, 294, 274],⟨areaIndex (2,3,8),true,(37027/200000)⟩⟩, .regular ⟨.polynomial 41,[308, 3, 4, 284, 274],⟨areaIndex (3,8,9),true,(116259/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[314, 295, 6, 12, 270],⟨areaIndex (0,2,5),true,(49833/200000)⟩⟩, .regular ⟨.polynomial 35,[317, 294, 16, 37, 316, 48, 272],⟨areaIndex (0,2,7),true,(141499/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[5, 284, 8, 76, 1, 289, 249],⟨areaIndex (0,4,8),true,(129929/500000)⟩⟩, .regular ⟨.polynomial 30,[312, 0, 290],⟨areaIndex (0,3,4),true,(222929/500000)⟩⟩,
   .regular ⟨.polynomial 14,[6, 308, 15],⟨areaIndex (0,3,9),true,(449603/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[250, 296, 13, 3, 0, 299, 5],⟨areaIndex (3,7,9),true,(5801/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[274, 293, 80, 7, 5, 12, 314],⟨areaIndex (0,5,8),true,(270367/1000000)⟩⟩, .regular ⟨.polynomial 1,[316, 0, 292],⟨areaIndex (0,3,5),true,(456367/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(456367/1000000)⟩, ⟨areaIndex (0,5,8),true,(270367/1000000)⟩, ⟨areaIndex (3,7,9),true,(5801/40000)⟩,
   ⟨areaIndex (0,3,9),true,(449603/1000000)⟩, ⟨areaIndex (0,3,4),true,(222929/500000)⟩, ⟨areaIndex (0,4,8),true,(129929/500000)⟩,
   ⟨areaIndex (0,2,7),true,(141499/1000000)⟩, ⟨areaIndex (0,2,5),true,(49833/200000)⟩, ⟨areaIndex (3,8,9),true,(116259/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(37027/200000)⟩, ⟨areaIndex (0,3,7),true,(105803/500000)⟩, ⟨areaIndex (0,2,3),true,(521801/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 40,[324, 304, 4, 35, 279],⟨areaIndex (0,2,3),true,(65237/125000)⟩⟩, .regular ⟨.polynomial 5,[325, 82, 5, 308, 280],⟨areaIndex (0,3,7),true,(52907/250000)⟩⟩,
   .regular ⟨.polynomial 7,[1, 297, 319, 306, 286],⟨areaIndex (2,3,8),true,(3703/20000)⟩⟩, .regular ⟨.polynomial 26,[325, 306, 3, 23, 281],⟨areaIndex (0,2,5),true,(7789/31250)⟩⟩,
   .regular ⟨.polynomial 27,[3, 294, 4, 86, 0, 299, 259],⟨areaIndex (0,4,8),true,(129979/500000)⟩⟩, .regular ⟨.polynomial 30,[322, 0, 300],⟨areaIndex (0,3,4),true,(222979/500000)⟩⟩,
   .regular ⟨.polynomial 14,[4, 318, 8],⟨areaIndex (0,3,9),true,(449653/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(449653/1000000)⟩, ⟨areaIndex (0,3,4),true,(222979/500000)⟩, ⟨areaIndex (0,4,8),true,(129979/500000)⟩,
   ⟨areaIndex (0,2,5),true,(7789/31250)⟩, ⟨areaIndex (2,3,8),true,(3703/20000)⟩, ⟨areaIndex (0,3,7),true,(52907/250000)⟩,
   ⟨areaIndex (0,2,3),true,(65237/125000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(222979/500000)⟩, ⟨areaIndex (0,3,5),true,(456367/1000000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,9),true,(449653/1000000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(198739/500000)⟩,
   ⟨areaIndex (1,2,4),false,(184529/250000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,7,8),true,(132693/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(347/500)⟩, ⟨areaIndex (2,3,7),true,(83541/500000)⟩, ⟨areaIndex (2,3,8),true,(3703/20000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(71901/200000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(71901/200000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩]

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
  have hsub : exported.all (state23.contains) = true := by decide +kernel
  intro e he
  exact hb24 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmmpmmphStage1
