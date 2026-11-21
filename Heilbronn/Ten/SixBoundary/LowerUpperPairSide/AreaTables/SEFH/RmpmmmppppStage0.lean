module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage SE_FH/rmpmmmpppp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEFH.RmpmmmppppStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(44413/62500)), ((21139/200000),(201211/500000)), ((10163/20000),(881577/1000000)), ((147567/200000),(907/1000)), ((381769/1000000),(772319/1000000)), ((147567/200000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((260627/500000),(172317/200000)), ((252319/1000000),(632169/1000000)), ((95021/500000),(593901/1000000)), ((214729/500000),(177867/200000)), ((71/100),(1)), ((119863/1000000),(23997/100000))]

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
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true,
   Bracket.fact (5,7,9) false, Bracket.fact (5,8,9) false, Bracket.fact (0,2,7) true,
   Bracket.fact (0,7,9) false, Bracket.fact (1,7,9) false, Bracket.fact (1,5,7) false,
   Bracket.fact (0,2,8) true, Bracket.fact (0,8,9) false, Bracket.fact (1,8,9) false,
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true,
   Bracket.fact (0,4,8) false, Bracket.fact (1,3,7) false, Bracket.fact (2,4,7) false,
   Bracket.fact (2,4,8) true, Bracket.fact (3,5,8) true, Bracket.fact (1,4,8) true,
   Bracket.fact (4,7,9) true, Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false,
   Bracket.fact (3,5,7) true, Bracket.fact (1,3,8) true, Bracket.fact (4,8,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(184859129267/250000000000)⟩, ⟨areaIndex (3,5,9),false,(814107/1000000)⟩, ⟨areaIndex (3,4,5),false,(52433/200000)⟩,
   ⟨areaIndex (2,5,9),false,(1227581511/2000000000)⟩, ⟨areaIndex (2,4,9),false,(52217764857/100000000000)⟩, ⟨areaIndex (2,3,9),false,(7743066669/20000000000)⟩,
   ⟨areaIndex (2,3,5),false,(19054841/20000000)⟩, ⟨areaIndex (1,4,9),false,(430606971069/500000000000)⟩, ⟨areaIndex (1,4,5),false,(772319/1000000)⟩,
   ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,1,3),false,(49352528839/62500000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(279/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩,
   ⟨areaIndex (4,5,9),true,(347/500)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩,
   ⟨areaIndex (3,8,9),true,(279/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(347/500)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(279/1000)⟩, ⟨areaIndex (3,4,9),true,(22670880213/200000000000)⟩,
   ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,9),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(147567/200000)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩,
   ⟨areaIndex (1,5,9),true,(34397165227/125000000000)⟩, ⟨areaIndex (1,5,7),true,(94608562669/500000000000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(147567/200000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(347/500)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (184859129267/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (814107/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (52433/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (1227581511/2000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (52217764857/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,9) false false
      [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3])] (7743066669/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (19054841/20000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (430606971069/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (772319/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (49352528839/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (3,4,9) true true
      [((-1),[4, 13]), ((1),[3, 4]), ((1),[13]), ((1),[12]), ((-1),[]), ((-1),[3, 12])] (22670880213/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (147567/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,5,9) false true
      [((-1),[1, 13]), ((-1),[5, 12]), ((1),[1, 5])] (34397165227/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,7) false true
      [((-1),[1, 9]), ((-1),[5, 8]), ((1),[1, 5])] (94608562669/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (147567/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,4,9) 8

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .fan (3,5,9) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (4,5,9) 7

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (4,5,9) 8

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .fan (4,8,9) 7

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨3,2,5,7,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨4,0,5,8,9⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨5,1,3,7,8⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨5,2,3,4,9⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨5,4,7,8,9⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨7,3,5,8,9⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨7,4,5,8,9⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .plucker ⟨8,0,3,4,9⟩

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .plucker ⟨8,4,5,7,9⟩

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .plucker ⟨9,1,2,4,5⟩

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .plucker ⟨9,3,4,5,7⟩

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .plucker ⟨9,4,5,7,8⟩

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 5 7 0 4 8 9

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 5 9 1 2 3 7

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 7 9 1 2 3 5

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (0,3,4,8)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (1,2,3,7)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (3,5,7,8)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (3,5,7,9)

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .affine (3,7,8,9)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (4,5,7,8)

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (4,5,7,9)

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .affine (4,7,8,9)

def clause28 : Clause := [(relation28.index facts true).getD []]

def terms29 : SignedPoly := [((1),[(3,5,9),(4,5,9)]), ((-897/1000),[(3,5,9)]), ((897/1000),[(3,4,9)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := S.domain.quad_support hs (a := 9) (b := 5) (c := 4) (d := 3) (sg := false) (ps := [7, 8]) (i := 2) (by decide +kernel)
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,OneCorner.LowerCentralSidePair.supportRate] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms30 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms31 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause31 : Clause := [(terms31.index facts).getD []]

theorem clause31_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause31).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms31 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms31,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms32 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,4,9)]), ((-1),[(4,5,9)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms33 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms34 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms34 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms34,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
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

def relation37 : Relation := .fan (1,2,3) 7

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .fan (2,3,4) 7

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .fan (3,5,7) 8

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .plucker ⟨3,1,2,4,5⟩

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .plucker ⟨3,1,2,4,7⟩

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .plucker ⟨4,2,3,5,9⟩

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .six 2 7 3 4 5 9

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .six 3 7 2 4 5 9

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .six 5 9 2 3 4 7

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .affine (1,3,5,9)

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .affine (1,3,7,9)

def clause47 : Clause := [(relation47.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   clause29_holds S hs,
   clause30_holds S hbox hs,
   clause31_holds S hbox hs,
   clause32_holds S hbox hs,
   clause33_holds S hbox hs,
   clause34_holds S hs,
   clause35_holds S hs,
   clause36_holds S hs,
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[10, 45, 16],⟨areaIndex (0,8,9),false,(508137/1000000)⟩⟩, .regular ⟨.polynomial 1,[2, 23, 15],⟨areaIndex (3,5,7),false,(628107/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[2, 19, 16],⟨areaIndex (4,5,7),false,(553437/1000000)⟩⟩, .regular ⟨.polynomial 2,[3, 23, 20],⟨areaIndex (5,7,9),false,(367437/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[4, 23, 17],⟨areaIndex (4,8,9),false,(553437/1000000)⟩⟩, .regular ⟨.polynomial 3,[5, 24, 21],⟨areaIndex (5,8,9),false,(367437/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[1, 23, 18],⟨areaIndex (4,7,8),false,(367437/1000000)⟩⟩, .regular ⟨.polynomial 5,[56, 47, 55, 49, 18],⟨areaIndex (1,2,5),true,(119757/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[41, 31, 40, 33, 14],⟨areaIndex (3,7,9),true,(94977/1000000)⟩⟩, .regular ⟨.polynomial 7,[55, 25, 54, 27, 19],⟨areaIndex (4,5,8),true,(25703/250000)⟩⟩,
   .regular ⟨.polynomial 8,[50, 25, 47, 34, 8],⟨areaIndex (1,5,8),true,(68631/500000)⟩⟩, .regular ⟨.polynomial 9,[45, 29, 14, 13, 12],⟨areaIndex (2,4,5),true,(215661/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(215661/500000)⟩, ⟨areaIndex (1,5,8),true,(68631/500000)⟩, ⟨areaIndex (4,5,8),true,(25703/250000)⟩,
   ⟨areaIndex (3,7,9),true,(94977/1000000)⟩, ⟨areaIndex (1,2,5),true,(119757/1000000)⟩, ⟨areaIndex (4,7,8),false,(367437/1000000)⟩,
   ⟨areaIndex (5,8,9),false,(367437/1000000)⟩, ⟨areaIndex (4,8,9),false,(553437/1000000)⟩, ⟨areaIndex (5,7,9),false,(367437/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(553437/1000000)⟩, ⟨areaIndex (3,5,7),false,(628107/1000000)⟩, ⟨areaIndex (0,8,9),false,(508137/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 10,[2, 26, 30, 27, 9],⟨areaIndex (5,8,9),true,(16737/125000)⟩⟩, .regular ⟨.polynomial 11,[38, 25, 4, 28, 9],⟨areaIndex (3,7,8),true,(18931/200000)⟩⟩,
   .regular ⟨.polynomial 12,[34, 26, 31, 29, 7],⟨areaIndex (5,7,9),true,(47077/500000)⟩⟩, .regular ⟨.polynomial 13,[62, 31, 60, 36, 14],⟨areaIndex (3,4,8),true,(51063/500000)⟩⟩,
   .regular ⟨.polynomial 14,[6, 28, 32, 31, 10],⟨areaIndex (4,7,8),true,(48319/500000)⟩⟩, .regular ⟨.polynomial 15,[58, 35, 53, 47, 24],⟨areaIndex (2,5,9),true,(164089/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[44, 3, 41, 35, 18],⟨areaIndex (3,7,9),true,(101719/1000000)⟩⟩, .regular ⟨.polynomial 17,[37, 31, 36, 6, 14],⟨areaIndex (5,7,9),true,(1739/12500)⟩⟩,
   .regular ⟨.polynomial 18,[65, 0, 36, 63, 64, 35, 17],⟨areaIndex (0,8,9),true,(186881/1000000)⟩⟩, .regular ⟨.polynomial 19,[63, 1, 54, 57, 60, 3, 22],⟨areaIndex (1,2,7),true,(97857/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[64, 2, 62, 51, 14, 3, 28],⟨areaIndex (1,7,9),true,(125547/1000000)⟩⟩, .regular ⟨.polynomial 21,[70, 68, 7],⟨areaIndex (0,3,4),true,(144063/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(144063/500000)⟩, ⟨areaIndex (1,7,9),true,(125547/1000000)⟩, ⟨areaIndex (1,2,7),true,(97857/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(186881/1000000)⟩, ⟨areaIndex (5,7,9),true,(1739/12500)⟩, ⟨areaIndex (3,7,9),true,(101719/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(164089/1000000)⟩, ⟨areaIndex (4,7,8),true,(48319/500000)⟩, ⟨areaIndex (3,4,8),true,(51063/500000)⟩,
   ⟨areaIndex (5,7,9),true,(47077/500000)⟩, ⟨areaIndex (3,7,8),true,(18931/200000)⟩, ⟨areaIndex (5,8,9),true,(16737/125000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 22,[2, 63, 57],⟨areaIndex (1,2,3),true,(283857/1000000)⟩⟩, .regular ⟨.polynomial 23,[49, 11, 40],⟨areaIndex (3,5,7),true,(56131/200000)⟩⟩,
   .regular ⟨.polynomial 24,[27, 7, 6],⟨areaIndex (3,5,7),false,(143317/250000)⟩⟩, .regular ⟨.polynomial 25,[13, 8, 39],⟨areaIndex (3,8,9),true,(144687/500000)⟩⟩,
   .regular ⟨.polynomial 26,[18, 11, 43],⟨areaIndex (4,5,7),true,(5849/20000)⟩⟩, .regular ⟨.polynomial 27,[29, 46, 9],⟨areaIndex (4,5,7),false,(507317/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[13, 47, 42],⟨areaIndex (4,8,9),true,(141319/500000)⟩⟩, .support 29 ⟨areaIndex (3,5,9), areaIndex (4,5,9), areaIndex (3,4,9), (897/1000)⟩ [54, 31] ⟨areaIndex (3,4,9),true,(24381/200000)⟩,
   .regular ⟨.polynomial 30,[62],⟨areaIndex (2,4,5),false,(721/1000)⟩⟩, .regular ⟨.polynomial 31,[51],⟨areaIndex (2,5,9),false,(153/500)⟩⟩,
   .regular ⟨.polynomial 32,[52],⟨areaIndex (3,4,9),false,(186137/1000000)⟩⟩, .regular ⟨.polynomial 33,[63],⟨areaIndex (3,5,9),false,(787137/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(787137/1000000)⟩, ⟨areaIndex (3,4,9),false,(186137/1000000)⟩, ⟨areaIndex (2,5,9),false,(153/500)⟩,
   ⟨areaIndex (2,4,5),false,(721/1000)⟩, ⟨areaIndex (3,4,9),true,(24381/200000)⟩, ⟨areaIndex (4,8,9),true,(141319/500000)⟩,
   ⟨areaIndex (4,5,7),false,(507317/1000000)⟩, ⟨areaIndex (4,5,7),true,(5849/20000)⟩, ⟨areaIndex (3,8,9),true,(144687/500000)⟩,
   ⟨areaIndex (3,5,7),false,(143317/250000)⟩, ⟨areaIndex (3,5,7),true,(56131/200000)⟩, ⟨areaIndex (1,2,3),true,(283857/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 33,[59],⟨areaIndex (3,4,5),false,(186137/1000000)⟩⟩, .regular ⟨.polynomial 34,[12],⟨areaIndex (1,2,5),true,(283857/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[66],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 36,[27],⟨areaIndex (2,3,4),false,(284339/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,3,4, false⟩,[50, 9, 19, 85, 16, 8],⟨areaIndex (3,4,8),true,(52703/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,4,5, false⟩,[51, 10, 20, 86, 87, 59],⟨areaIndex (4,5,8),true,(25799/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[51, 23, 19, 81, 80, 1, 11],⟨areaIndex (4,7,8),true,(60133/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[51, 1, 32, 81, 82, 70, 17],⟨areaIndex (3,7,8),true,(28899/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[4, 71, 75, 77, 78, 32],⟨areaIndex (2,5,7),true,(239/1250)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, false⟩,[6, 19, 0, 78, 80, 73],⟨areaIndex (3,4,7),true,(95867/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,5,9, false⟩,[19, 61, 2, 70, 69, 26],⟨areaIndex (5,8,9),true,(27031/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[11, 27, 28, 21, 22, 9, 88],⟨areaIndex (1,2,7),true,(37849/250000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(37849/250000)⟩, ⟨areaIndex (5,8,9),true,(27031/200000)⟩, ⟨areaIndex (3,4,7),true,(95867/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(239/1250)⟩, ⟨areaIndex (3,7,8),true,(28899/250000)⟩, ⟨areaIndex (4,7,8),true,(60133/500000)⟩,
   ⟨areaIndex (4,5,8),true,(25799/250000)⟩, ⟨areaIndex (3,4,8),true,(52703/500000)⟩, ⟨areaIndex (2,3,4),false,(284339/500000)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(283857/1000000)⟩, ⟨areaIndex (3,4,5),false,(186137/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 7,2,9, true⟩,[12, 28, 29, 22, 53, 14],⟨areaIndex (2,7,9),false,(238627/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,3,4, true⟩,[13, 2, 21, 73, 12, 14],⟨areaIndex (3,4,8),false,(154177/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,3,9, false⟩,[14, 3, 22, 74, 14],⟨areaIndex (3,8,9),false,(279491/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,3,4, true⟩,[0, 63, 32, 7, 1, 16],⟨areaIndex (3,4,7),false,(149353/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,5,9, false⟩,[1, 64, 33, 8, 75, 5],⟨areaIndex (5,7,9),true,(140057/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,4, true⟩,[23, 68, 10, 11, 16, 1],⟨areaIndex (3,4,8),false,(144533/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,5,9, false⟩,[24, 69, 11, 12, 72, 1],⟨areaIndex (5,8,9),true,(155711/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,2,5, false⟩,[55, 2, 72, 26, 22, 21],⟨areaIndex (2,5,7),false,(93237/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,4,9, false⟩,[56, 1, 25, 14, 56],⟨areaIndex (4,8,9),false,(48053/100000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,3,4, true⟩,[0, 69, 74, 14, 3, 22],⟨areaIndex (3,4,7),false,(142061/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[10, 97, 91],⟨areaIndex (1,2,3),true,(84349/250000)⟩⟩, .regular ⟨.polynomial 38,[92, 90, 13],⟨areaIndex (2,3,4),true,(281867/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(281867/1000000)⟩, ⟨areaIndex (1,2,3),true,(84349/250000)⟩, ⟨areaIndex (3,4,7),false,(142061/1000000)⟩,
   ⟨areaIndex (4,8,9),false,(48053/100000)⟩, ⟨areaIndex (2,5,7),false,(93237/200000)⟩, ⟨areaIndex (5,8,9),true,(155711/1000000)⟩,
   ⟨areaIndex (3,4,8),false,(144533/1000000)⟩, ⟨areaIndex (5,7,9),true,(140057/1000000)⟩, ⟨areaIndex (3,4,7),false,(149353/1000000)⟩,
   ⟨areaIndex (3,8,9),false,(279491/500000)⟩, ⟨areaIndex (3,4,8),false,(154177/1000000)⟩, ⟨areaIndex (2,7,9),false,(238627/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 39,[84, 16, 75],⟨areaIndex (3,5,7),true,(75399/250000)⟩⟩, .regular ⟨.polynomial 40,[2, 89, 101, 1, 22],⟨areaIndex (1,3,4),true,(263891/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[0, 95, 101, 2, 4],⟨areaIndex (1,2,3),true,(357279/1000000)⟩⟩, .regular ⟨.polynomial 42,[30, 28, 67, 26, 81],⟨areaIndex (2,3,4),false,(41679/125000)⟩⟩,
   .regular ⟨.polynomial 42,[4, 82, 31, 29, 27],⟨areaIndex (2,4,9),true,(329923/1000000)⟩⟩, .regular ⟨.polynomial 9,[32, 29, 31, 28, 83],⟨areaIndex (2,3,5),false,(899833/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[73, 32, 107, 84, 1],⟨areaIndex (1,5,9),false,(30157/50000)⟩⟩, .regular ⟨.polynomial 43,[85, 100, 90, 98, 32, 11, 30],⟨areaIndex (2,7,9),true,(28413/125000)⟩⟩,
   .regular ⟨.polynomial 43,[31, 19, 33, 12, 86, 101, 99],⟨areaIndex (3,5,9),false,(716663/1000000)⟩⟩, .regular ⟨.polynomial 44,[87, 102, 4, 8, 35, 11, 36],⟨areaIndex (3,7,9),true,(2613/15625)⟩⟩,
   .regular ⟨.polynomial 45,[101, 93, 103, 88, 12, 36, 6],⟨areaIndex (5,7,9),true,(256763/1000000)⟩⟩, .regular ⟨.polynomial 20,[8, 0, 111, 3, 33, 1, 5],⟨areaIndex (1,7,9),true,(85271/250000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(85271/250000)⟩, ⟨areaIndex (5,7,9),true,(256763/1000000)⟩, ⟨areaIndex (3,7,9),true,(2613/15625)⟩,
   ⟨areaIndex (3,5,9),false,(716663/1000000)⟩, ⟨areaIndex (2,7,9),true,(28413/125000)⟩, ⟨areaIndex (1,5,9),false,(30157/50000)⟩,
   ⟨areaIndex (2,3,5),false,(899833/1000000)⟩, ⟨areaIndex (2,4,9),true,(329923/1000000)⟩, ⟨areaIndex (2,3,4),false,(41679/125000)⟩,
   ⟨areaIndex (1,2,3),true,(357279/1000000)⟩, ⟨areaIndex (1,3,4),true,(263891/1000000)⟩, ⟨areaIndex (3,5,7),true,(75399/250000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 46,[112, 5, 3],⟨areaIndex (1,3,9),false,(36373/62500)⟩⟩, .regular ⟨.polynomial 47,[0, 1, 3],⟨areaIndex (1,3,7),false,(18413/250000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,3,7),false,(18413/250000)⟩, ⟨areaIndex (1,3,9),false,(36373/62500)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

theorem excluded (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : False := by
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
  exact false_of_endpoints (l := 113) (u := 0)
    (index := areaIndex (1,3,7)) (low := (93/1000))
    (high := (18413/250000)) hb7
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEFH.RmpmmmppppStage0
