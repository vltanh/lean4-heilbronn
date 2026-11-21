module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage SE_FH/rmpmpmpppm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEFH.RmpmpmpppmStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(712649/1000000)), ((21139/200000),(494029/1000000)), ((493243/1000000),(881577/1000000)), ((147567/200000),(907/1000)), ((331587/1000000),(152899/200000)), ((147567/200000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((484349/1000000),(400099/500000)), ((240041/1000000),(630277/1000000)), ((30237/200000),(616897/1000000)), ((111549/250000),(892941/1000000)), ((71/100),(1)), ((119863/1000000),(23997/100000))]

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
   Bracket.fact (0,4,8) false, Bracket.fact (1,3,7) true, Bracket.fact (2,4,7) false,
   Bracket.fact (2,4,8) true, Bracket.fact (3,5,8) true, Bracket.fact (1,4,8) true,
   Bracket.fact (4,7,9) false, Bracket.fact (0,4,7) false, Bracket.fact (1,3,8) true,
   Bracket.fact (3,5,7) true, Bracket.fact (1,4,7) false, Bracket.fact (4,8,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (5,7,9),false,(220890268563/500000000000)⟩, ⟨areaIndex (4,5,7),false,(5903449327/10000000000)⟩, ⟨areaIndex (3,5,9),false,(814107/1000000)⟩,
   ⟨areaIndex (3,4,9),false,(553102603581/1000000000000)⟩, ⟨areaIndex (2,5,9),false,(62512052271/100000000000)⟩, ⟨areaIndex (2,3,9),false,(398887184709/1000000000000)⟩,
   ⟨areaIndex (2,3,5),false,(954128401/1000000000)⟩, ⟨areaIndex (2,3,4),false,(40836187/62500000)⟩, ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩,
   ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,3,4),false,(36381698809/50000000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩,
   ⟨areaIndex (0,1,3),false,(808664030179/1000000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,9),true,(279/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(347/500)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(279/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(331587/1000000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(147567/200000)⟩, ⟨areaIndex (1,5,9),true,(54641690203/250000000000)⟩, ⟨areaIndex (1,4,9),true,(7553363699/50000000000)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(147567/200000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,9),true,(360753421573/1000000000000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩,
   ⟨areaIndex (0,3,4),true,(279/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(279/1000)⟩,
   ⟨areaIndex (0,1,3),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (5,7,9) false false
      [((-1),[8, 13]), ((1),[5, 8]), ((1),[9, 12]), ((-1),[5, 12])] (220890268563/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (4,5,7) true false
      [((-1),[4, 9]), ((-1),[5, 8]), ((1),[4, 5]), ((1),[8])] (5903449327/10000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (3,4,9) true false
      [((1),[4, 13]), ((-1),[3, 4]), ((-1),[13]), ((-1),[12]), ((1),[]), ((1),[3, 12])] (553102603581/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (62512052271/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,9) false false
      [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3])] (398887184709/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (954128401/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (40836187/62500000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (198034073/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (36381698809/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (808664030179/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (331587/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (147567/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false true
      [((-1),[1, 13]), ((-1),[5, 12]), ((1),[1, 5])] (54641690203/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false true
      [((1),[4, 13]), ((-1),[1, 13]), ((-1),[12]), ((1),[1])] (7553363699/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (147567/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,9) false true
      [((1),[4, 13]), ((-1),[0, 4]), ((-1),[12]), ((1),[0, 12])] (360753421573/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (3,4,9) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (3,5,9) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨3,1,2,5,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨3,1,5,7,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨5,0,1,3,9⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨7,3,4,5,9⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨9,1,2,3,5⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 0 5 3 4 7 9

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 1 3 4 5 7 9

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 4 7 1 3 5 9

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 4 7 2 3 5 9

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 4 8 1 3 5 9

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 4 9 0 1 3 7

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 4 9 1 3 5 7

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 5 7 0 1 4 8

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 5 8 1 3 4 7

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 7 8 1 3 5 9

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .affine (0,1,3,7)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (0,1,4,8)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (1,3,4,7)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (1,3,7,8)

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .affine (1,4,5,8)

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (2,3,4,7)

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (3,4,7,9)

def clause28 : Clause := [(relation28.index facts false).getD []]

def terms29 : SignedPoly := [((1),[]), ((-1),[(0,1,4)]), ((-1),[(1,3,4)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms30 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,4,9)]), ((-1),[(4,5,9)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms31 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

def clause31 : Clause := [(terms31.index facts).getD []]

theorem clause31_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause31).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms31 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms31,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms32 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms33 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms34 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms34 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms34,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms35 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((-1),[(1,7,8)]), ((-1),[(5,7,8)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms36 : SignedPoly := [((-10137/20000),[]), ((1),[(3,5,9)]), ((-1),[(5,7,8)]), ((-1),[(7,8,9)])]

def clause36 : Clause := [(terms36.index facts).getD []]

theorem clause36_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause36).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms36 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 9 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms36,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation37 : Relation := .fan (0,1,4) 8

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .fan (0,3,4) 8

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .fan (1,3,4) 7

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .fan (3,5,7) 8

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .fan (4,5,9) 8

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .plucker ⟨4,0,1,3,8⟩

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .plucker ⟨5,1,3,7,8⟩

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .plucker ⟨5,3,7,8,9⟩

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .plucker ⟨9,2,4,5,7⟩

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .six 4 8 1 2 3 5

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .six 4 9 3 5 7 8

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .six 5 8 3 4 7 9

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .six 7 8 2 3 5 9

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .affine (0,3,4,8)

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .affine (2,3,5,9)

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .affine (2,3,7,8)

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .affine (2,4,5,8)

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .affine (3,5,7,8)

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .affine (3,5,8,9)

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .affine (4,5,8,9)

def clause56 : Clause := [(relation56.index facts false).getD []]

def terms57 : SignedPoly := [((1),[(1,3,8),(3,8,9)]), ((-1023/1000),[(1,3,8)]), ((-1023/1000),[(1,8,9)])]

def clause57 : Clause := [(terms57.index facts).getD []]

theorem clause57_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause57).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms57 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 8) (b := 1) (c := 2) (d := 9) (e := 3) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms57,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms58 : SignedPoly := [((1),[(2,5,9),(2,7,9)]), ((1979649/1000000),[(2,5,9)]), ((-1979649/1000000),[(2,5,7)])]

def clause58 : Clause := [(terms58.index facts).getD []]

theorem clause58_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause58).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms58 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 9) (b := 7)
        (c := 4) (d := 5) (e := 2) (by decide +kernel)
      have he0 := UpperPairSidePair.cost_seed S.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (4,7,9) false hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((38/125) : ℝ)^2 ≤ sarea (W 9) (W 7) (W 4) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (4,5,7) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((66/125) : ℝ)^2 ≤ sarea (W 7) (W 4) (W 5) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := box_seed hbox hs (2,4,5) true true
          [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (331587/1000000) (by decide) (by decide +kernel) (by decide +kernel)
          (by
            norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
            all_goals ring)
          (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (2,4,5) true hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((23/40) : ℝ)^2 ≤ sarea (W 4) (W 5) (W 2) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (38/125)) (v := (66/125))
        (w := (23/40)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms58,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms59 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((-1),[(2,7,8)]), ((-1),[(5,7,8)])]

def clause59 : Clause := [(terms59.index facts).getD []]

theorem clause59_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause59).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms59 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms59,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation60 : Relation := .fan (0,3,5) 8

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .fan (1,3,8) 7

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .fan (3,8,9) 7

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause63 : Clause := [(relation63.index facts false).getD []]

def relation64 : Relation := .plucker ⟨8,0,1,3,4⟩

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .plucker ⟨8,0,3,4,5⟩

def clause65 : Clause := [(relation65.index facts false).getD []]

def relation66 : Relation := .plucker ⟨8,3,5,7,9⟩

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .six 3 5 2 4 7 9

def clause67 : Clause := [(relation67.index facts false).getD []]

def relation68 : Relation := .six 3 7 1 2 5 9

def clause68 : Clause := [(relation68.index facts false).getD []]

def relation69 : Relation := .six 4 9 1 2 3 5

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .affine (0,3,5,8)

def clause70 : Clause := [(relation70.index facts true).getD []]

def relation71 : Relation := .affine (1,3,5,7)

def clause71 : Clause := [(relation71.index facts true).getD []]

def relation72 : Relation := .affine (3,5,7,9)

def clause72 : Clause := [(relation72.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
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
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   clause29_holds S hbox hs,
   clause30_holds S hbox hs,
   clause31_holds S hbox hs,
   clause32_holds S hs,
   clause33_holds S hs,
   clause34_holds S hs,
   clause35_holds S hs,
   clause36_holds S hs,
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   clause57_holds S hs,
   clause58_holds S hbox hs,
   clause59_holds S hs,
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[3, 21, 16],⟨areaIndex (3,4,7),false,(367103/1000000)⟩⟩, .regular ⟨.polynomial 1,[3, 22, 15],⟨areaIndex (3,5,7),false,(628107/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[54, 40, 51, 42, 14],⟨areaIndex (1,2,5),true,(95549/1000000)⟩⟩, .regular ⟨.polynomial 3,[0, 34, 42, 36, 7],⟨areaIndex (1,2,3),true,(123983/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[37, 33, 36, 34, 11],⟨areaIndex (2,5,7),true,(76109/500000)⟩⟩, .regular ⟨.polynomial 5,[1, 30, 42, 38, 14],⟨areaIndex (2,3,7),true,(52117/500000)⟩⟩,
   .regular ⟨.polynomial 6,[2, 29, 44, 37, 12],⟨areaIndex (1,3,9),true,(81049/500000)⟩⟩, .regular ⟨.polynomial 7,[44, 30, 0, 32, 16],⟨areaIndex (3,7,9),true,(110857/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[57, 31, 55, 42, 17],⟨areaIndex (0,5,9),true,(7923/62500)⟩⟩, .regular ⟨.polynomial 9,[42, 24, 4, 33, 7],⟨areaIndex (2,5,8),true,(16473/125000)⟩⟩,
   .regular ⟨.polynomial 10,[35, 26, 2, 30, 10],⟨areaIndex (3,4,7),true,(64371/500000)⟩⟩, .regular ⟨.polynomial 11,[50, 34, 45, 42, 19],⟨areaIndex (2,5,9),true,(60281/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(60281/500000)⟩, ⟨areaIndex (3,4,7),true,(64371/500000)⟩, ⟨areaIndex (2,5,8),true,(16473/125000)⟩,
   ⟨areaIndex (0,5,9),true,(7923/62500)⟩, ⟨areaIndex (3,7,9),true,(110857/1000000)⟩, ⟨areaIndex (1,3,9),true,(81049/500000)⟩,
   ⟨areaIndex (2,3,7),true,(52117/500000)⟩, ⟨areaIndex (2,5,7),true,(76109/500000)⟩, ⟨areaIndex (1,2,3),true,(123983/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(95549/1000000)⟩, ⟨areaIndex (3,5,7),false,(628107/1000000)⟩, ⟨areaIndex (3,4,7),false,(367103/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[1, 3, 28, 59, 4, 56, 15],⟨areaIndex (0,5,7),true,(47529/500000)⟩⟩, .regular ⟨.polynomial 13,[33, 6, 29, 51, 31, 50, 23],⟨areaIndex (5,7,9),true,(192117/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[34, 7, 30, 52, 32, 51, 14],⟨areaIndex (1,3,4),true,(158213/500000)⟩⟩, .regular ⟨.polynomial 14,[53, 31, 49, 4, 8, 35, 17],⟨areaIndex (1,4,7),true,(174403/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[49, 32, 4, 5, 47, 36, 18],⟨areaIndex (2,4,7),true,(16903/125000)⟩⟩, .regular ⟨.polynomial 16,[40, 53, 51, 43, 10, 36, 26],⟨areaIndex (4,8,9),true,(20187/200000)⟩⟩,
   .regular ⟨.polynomial 17,[69, 34, 55, 60, 64, 53, 21],⟨areaIndex (0,1,7),true,(13297/100000)⟩⟩, .regular ⟨.polynomial 18,[57, 35, 44, 54, 56, 37, 22],⟨areaIndex (1,5,7),true,(9887/40000)⟩⟩,
   .regular ⟨.polynomial 19,[70, 35, 56, 7, 63, 0, 21],⟨areaIndex (0,1,8),true,(19573/200000)⟩⟩, .regular ⟨.polynomial 20,[6, 36, 5, 45, 58, 40, 20],⟨areaIndex (1,5,8),true,(2311/15625)⟩⟩,
   .regular ⟨.polynomial 21,[60, 35, 56, 44, 15, 37, 24],⟨areaIndex (1,7,8),true,(31943/250000)⟩⟩, .regular ⟨.polynomial 22,[4, 69, 60],⟨areaIndex (0,1,3),true,(31897/100000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(31897/100000)⟩, ⟨areaIndex (1,7,8),true,(31943/250000)⟩, ⟨areaIndex (1,5,8),true,(2311/15625)⟩,
   ⟨areaIndex (0,1,8),true,(19573/200000)⟩, ⟨areaIndex (1,5,7),true,(9887/40000)⟩, ⟨areaIndex (0,1,7),true,(13297/100000)⟩,
   ⟨areaIndex (4,8,9),true,(20187/200000)⟩, ⟨areaIndex (2,4,7),true,(16903/125000)⟩, ⟨areaIndex (1,4,7),true,(174403/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(158213/500000)⟩, ⟨areaIndex (5,7,9),true,(192117/1000000)⟩, ⟨areaIndex (0,5,7),true,(47529/500000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[3, 67, 60],⟨areaIndex (0,1,4),true,(56773/200000)⟩⟩, .regular ⟨.polynomial 24,[62, 9, 14],⟨areaIndex (1,3,4),true,(79229/200000)⟩⟩,
   .regular ⟨.polynomial 25,[63, 3, 48],⟨areaIndex (1,3,8),true,(78443/250000)⟩⟩, .regular ⟨.polynomial 26,[63, 5, 46],⟨areaIndex (1,4,5),true,(20869/62500)⟩⟩,
   .regular ⟨.polynomial 27,[22, 11, 17],⟨areaIndex (2,3,4),true,(1841/5000)⟩⟩, .regular ⟨.polynomial 28,[18, 21, 45],⟨areaIndex (3,4,9),true,(332599/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[4],⟨areaIndex (0,1,4),false,(120771/200000)⟩⟩, .regular ⟨.polynomial 29,[6],⟨areaIndex (1,3,4),false,(143227/200000)⟩⟩,
   .regular ⟨.polynomial 30,[2],⟨areaIndex (4,5,9),false,(273769/500000)⟩⟩, .regular ⟨.polynomial 31,[60],⟨areaIndex (3,5,9),false,(787137/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[57],⟨areaIndex (3,4,5),false,(186137/1000000)⟩⟩, .regular ⟨.polynomial 32,[31],⟨areaIndex (1,2,5),true,(123983/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(123983/1000000)⟩, ⟨areaIndex (3,4,5),false,(186137/1000000)⟩, ⟨areaIndex (3,5,9),false,(787137/1000000)⟩,
   ⟨areaIndex (4,5,9),false,(273769/500000)⟩, ⟨areaIndex (1,3,4),false,(143227/200000)⟩, ⟨areaIndex (0,1,4),false,(120771/200000)⟩,
   ⟨areaIndex (3,4,9),true,(332599/1000000)⟩, ⟨areaIndex (2,3,4),true,(1841/5000)⟩, ⟨areaIndex (1,4,5),true,(20869/62500)⟩,
   ⟨areaIndex (1,3,8),true,(78443/250000)⟩, ⟨areaIndex (1,3,4),true,(79229/200000)⟩, ⟨areaIndex (0,1,4),true,(56773/200000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 33,[63],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 34,[8],⟨areaIndex (2,4,5),false,(3159/5000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,3,4, false⟩,[7, 74, 81, 17, 86, 12],⟨areaIndex (3,4,8),true,(103979/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,5,9, true⟩,[8, 75, 82, 18, 30, 73, 6],⟨areaIndex (5,8,9),false,(3257/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,2, false⟩,[51, 64, 81, 85, 92, 36, 4],⟨areaIndex (1,2,8),true,(99547/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[9, 30, 25, 78, 90, 88, 85],⟨areaIndex (0,5,7),true,(138297/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[51, 67, 22, 79, 81, 73, 30],⟨areaIndex (2,7,9),true,(23897/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[50, 32, 26, 37, 95, 19, 18],⟨areaIndex (0,1,7),true,(34043/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[51, 33, 27, 38, 3, 17, 80],⟨areaIndex (1,7,8),true,(139981/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[7, 64, 35, 73, 2, 61, 31],⟨areaIndex (7,8,9),true,(10797/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,1,5, true⟩,[49, 62, 38, 35, 84, 18, 80],⟨areaIndex (1,5,7),true,(164497/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[50, 63, 39, 36, 80, 77, 35],⟨areaIndex (2,5,7),true,(133323/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(133323/500000)⟩, ⟨areaIndex (1,5,7),true,(164497/500000)⟩, ⟨areaIndex (7,8,9),true,(10797/100000)⟩,
   ⟨areaIndex (1,7,8),true,(139981/1000000)⟩, ⟨areaIndex (0,1,7),true,(34043/200000)⟩, ⟨areaIndex (2,7,9),true,(23897/250000)⟩,
   ⟨areaIndex (0,5,7),true,(138297/1000000)⟩, ⟨areaIndex (1,2,8),true,(99547/1000000)⟩, ⟨areaIndex (5,8,9),false,(3257/10000)⟩,
   ⟨areaIndex (3,4,8),true,(103979/1000000)⟩, ⟨areaIndex (2,4,5),false,(3159/5000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 7,3,5, true⟩,[51, 64, 40, 37, 75, 14],⟨areaIndex (3,5,7),false,(478383/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,4,5, true⟩,[52, 65, 41, 38, 14, 16],⟨areaIndex (4,5,7),false,(37703/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[1, 65, 72, 74, 83, 2],⟨areaIndex (2,5,8),true,(48819/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,5,9, false⟩,[2, 66, 73, 75, 74, 37],⟨areaIndex (5,8,9),true,(34453/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,3,4, false⟩,[18, 38, 44, 77, 79, 22],⟨areaIndex (3,4,7),true,(130987/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[3, 68, 70, 72, 28, 102, 9],⟨areaIndex (0,1,8),true,(1273/8000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,7, true⟩,[4, 69, 71, 73, 1, 79],⟨areaIndex (3,7,8),true,(101129/1000000)⟩⟩, .regular ⟨.polynomial 35,[10, 70],⟨areaIndex (1,3,5),true,(739831/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[71, 10],⟨areaIndex (3,5,9),true,(35391/50000)⟩⟩, .regular ⟨.polynomial 37,[3, 100, 93],⟨areaIndex (0,1,4),true,(2761/8000)⟩⟩,
   .regular ⟨.polynomial 38,[103, 101, 19],⟨areaIndex (0,3,4),true,(289979/1000000)⟩⟩, .regular ⟨.polynomial 39,[96, 43, 6],⟨areaIndex (1,3,4),true,(39839/100000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(39839/100000)⟩, ⟨areaIndex (0,3,4),true,(289979/1000000)⟩, ⟨areaIndex (0,1,4),true,(2761/8000)⟩,
   ⟨areaIndex (3,5,9),true,(35391/50000)⟩, ⟨areaIndex (1,3,5),true,(739831/1000000)⟩, ⟨areaIndex (3,7,8),true,(101129/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(1273/8000)⟩, ⟨areaIndex (3,4,7),true,(130987/1000000)⟩, ⟨areaIndex (5,8,9),true,(34453/200000)⟩,
   ⟨areaIndex (2,5,8),true,(48819/250000)⟩, ⟨areaIndex (4,5,7),false,(37703/100000)⟩, ⟨areaIndex (3,5,7),false,(478383/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 0,[7, 52, 76],⟨areaIndex (3,4,9),true,(83711/250000)⟩⟩, .regular ⟨.polynomial 40,[85, 6, 76],⟨areaIndex (3,5,7),true,(287129/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[28, 0, 54],⟨areaIndex (5,7,9),false,(389151/1000000)⟩⟩, .regular ⟨.polynomial 41,[82, 45, 11],⟨areaIndex (4,5,9),true,(1831/5000)⟩⟩,
   .regular ⟨.polynomial 3,[28, 95, 103, 97, 68],⟨areaIndex (1,2,3),true,(128213/1000000)⟩⟩, .regular ⟨.polynomial 5,[0, 3, 102, 98, 74],⟨areaIndex (2,3,7),true,(53239/500000)⟩⟩,
   .regular ⟨.polynomial 6,[1, 9, 10, 97, 29],⟨areaIndex (1,3,9),true,(43979/250000)⟩⟩, .regular ⟨.polynomial 7,[104, 10, 0, 5, 76],⟨areaIndex (3,7,9),true,(29373/250000)⟩⟩,
   .regular ⟨.polynomial 42,[9, 104, 111, 8, 37],⟨areaIndex (3,4,8),true,(3313/31250)⟩⟩, .regular ⟨.polynomial 8,[118, 12, 116, 103, 78],⟨areaIndex (0,5,9),true,(64033/500000)⟩⟩,
   .regular ⟨.polynomial 43,[14, 85, 23, 94, 21],⟨areaIndex (1,5,8),true,(25973/125000)⟩⟩, .regular ⟨.polynomial 44,[95, 57, 14, 86, 22],⟨areaIndex (5,8,9),true,(21869/125000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(21869/125000)⟩, ⟨areaIndex (1,5,8),true,(25973/125000)⟩, ⟨areaIndex (0,5,9),true,(64033/500000)⟩,
   ⟨areaIndex (3,4,8),true,(3313/31250)⟩, ⟨areaIndex (3,7,9),true,(29373/250000)⟩, ⟨areaIndex (1,3,9),true,(43979/250000)⟩,
   ⟨areaIndex (2,3,7),true,(53239/500000)⟩, ⟨areaIndex (1,2,3),true,(128213/1000000)⟩, ⟨areaIndex (4,5,9),true,(1831/5000)⟩,
   ⟨areaIndex (5,7,9),false,(389151/1000000)⟩, ⟨areaIndex (3,5,7),true,(287129/1000000)⟩, ⟨areaIndex (3,4,9),true,(83711/250000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 10,[10, 88, 4, 92, 9],⟨areaIndex (3,4,7),true,(152853/1000000)⟩⟩, .regular ⟨.polynomial 11,[112, 16, 107, 104, 81],⟨areaIndex (2,5,9),true,(30597/250000)⟩⟩,
   .regular ⟨.polynomial 45,[0, 90, 31, 10, 11],⟨areaIndex (2,4,9),true,(59599/500000)⟩⟩, .regular ⟨.polynomial 13,[95, 8, 91, 19, 11, 112, 43],⟨areaIndex (5,7,9),true,(26521/125000)⟩⟩,
   .regular ⟨.polynomial 14,[20, 92, 110, 3, 9, 96, 42],⟨areaIndex (1,4,7),true,(192207/1000000)⟩⟩, .regular ⟨.polynomial 15,[110, 93, 3, 4, 108, 97, 43],⟨areaIndex (2,4,7),true,(28781/200000)⟩⟩,
   .regular ⟨.polynomial 46,[13, 97, 111, 114, 42, 9, 87],⟨areaIndex (2,4,8),true,(11827/125000)⟩⟩, .regular ⟨.polynomial 16,[22, 115, 113, 10, 12, 98, 88],⟨areaIndex (4,8,9),true,(26601/250000)⟩⟩,
   .regular ⟨.polynomial 47,[18, 0, 95, 19, 104, 96, 47],⟨areaIndex (3,7,8),true,(32117/250000)⟩⟩, .regular ⟨.polynomial 19,[23, 96, 117, 39, 124, 34, 31],⟨areaIndex (0,1,8),true,(100197/500000)⟩⟩,
   .regular ⟨.polynomial 48,[98, 106, 14, 101, 21, 97, 42],⟨areaIndex (3,4,7),true,(77857/500000)⟩⟩, .regular ⟨.polynomial 21,[27, 37, 117, 2, 16, 98, 49],⟨areaIndex (1,7,8),true,(157937/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(157937/1000000)⟩, ⟨areaIndex (3,4,7),true,(77857/500000)⟩, ⟨areaIndex (0,1,8),true,(100197/500000)⟩,
   ⟨areaIndex (3,7,8),true,(32117/250000)⟩, ⟨areaIndex (4,8,9),true,(26601/250000)⟩, ⟨areaIndex (2,4,8),true,(11827/125000)⟩,
   ⟨areaIndex (2,4,7),true,(28781/200000)⟩, ⟨areaIndex (1,4,7),true,(192207/1000000)⟩, ⟨areaIndex (5,7,9),true,(26521/125000)⟩,
   ⟨areaIndex (2,4,9),true,(59599/500000)⟩, ⟨areaIndex (2,5,9),true,(30597/250000)⟩, ⟨areaIndex (3,4,7),true,(152853/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 49,[117, 38, 10, 3, 115, 99, 50],⟨areaIndex (2,7,8),true,(13217/100000)⟩⟩, .regular ⟨.polynomial 23,[3, 128, 121],⟨areaIndex (0,1,4),true,(193197/500000)⟩⟩,
   .regular ⟨.polynomial 50,[131, 129, 17],⟨areaIndex (0,3,4),true,(18251/62500)⟩⟩, .regular ⟨.polynomial 24,[124, 10, 4],⟨areaIndex (1,3,4),true,(440921/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[125, 4, 7],⟨areaIndex (1,3,8),true,(75881/200000)⟩⟩, .regular ⟨.polynomial 27,[23, 11, 6],⟨areaIndex (2,3,4),true,(406097/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[53, 95, 33],⟨areaIndex (2,5,9),false,(149517/250000)⟩⟩, .regular ⟨.polynomial 52,[25, 6, 10],⟨areaIndex (2,3,8),true,(91779/250000)⟩⟩,
   .regular ⟨.polynomial 53,[13, 41, 111],⟨areaIndex (2,4,5),true,(95723/250000)⟩⟩, .regular ⟨.polynomial 28,[10, 25, 109],⟨areaIndex (3,4,9),true,(183103/500000)⟩⟩,
   .regular ⟨.polynomial 54,[118, 13, 109],⟨areaIndex (3,5,7),true,(78617/250000)⟩⟩, .regular ⟨.polynomial 55,[119, 61, 23],⟨areaIndex (3,8,9),false,(103837/200000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (3,8,9),false,(103837/200000)⟩, ⟨areaIndex (3,5,7),true,(78617/250000)⟩, ⟨areaIndex (3,4,9),true,(183103/500000)⟩,
   ⟨areaIndex (2,4,5),true,(95723/250000)⟩, ⟨areaIndex (2,3,8),true,(91779/250000)⟩, ⟨areaIndex (2,5,9),false,(149517/250000)⟩,
   ⟨areaIndex (2,3,4),true,(406097/1000000)⟩, ⟨areaIndex (1,3,8),true,(75881/200000)⟩, ⟨areaIndex (1,3,4),true,(440921/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(18251/62500)⟩, ⟨areaIndex (0,1,4),true,(193197/500000)⟩, ⟨areaIndex (2,7,8),true,(13217/100000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 56,[115, 16, 24],⟨areaIndex (4,5,9),true,(93589/250000)⟩⟩, .regular ⟨.polynomial 29,[9],⟨areaIndex (0,1,4),false,(559079/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[12],⟨areaIndex (1,3,4),false,(306803/500000)⟩⟩, .regular ⟨.polynomial 30,[2],⟨areaIndex (3,4,9),false,(505781/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[6],⟨areaIndex (4,5,9),false,(513931/1000000)⟩⟩, .regular ⟨.polynomial 31,[44],⟨areaIndex (3,4,5),false,(172317/1000000)⟩⟩,
   .support 57 ⟨areaIndex (1,3,8), areaIndex (3,8,9), areaIndex (1,8,9), (1023/1000)⟩ [13, 6] ⟨areaIndex (1,8,9),true,(46713/250000)⟩, .regular ⟨.polynomial 32,[38],⟨areaIndex (1,2,5),true,(128213/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[14],⟨areaIndex (2,4,5),false,(593903/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,4, false⟩,[7, 141, 148, 23, 18, 17],⟨areaIndex (3,4,8),true,(381/3125)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,5,9, true⟩,[8, 142, 149, 24, 36, 140, 5],⟨areaIndex (5,8,9),false,(285291/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[8, 24, 30, 144, 156, 154, 151],⟨areaIndex (0,5,7),true,(75631/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(75631/500000)⟩, ⟨areaIndex (5,8,9),false,(285291/1000000)⟩, ⟨areaIndex (3,4,8),true,(381/3125)⟩,
   ⟨areaIndex (2,4,5),false,(593903/1000000)⟩, ⟨areaIndex (1,2,5),true,(128213/1000000)⟩, ⟨areaIndex (1,8,9),true,(46713/250000)⟩,
   ⟨areaIndex (3,4,5),false,(172317/1000000)⟩, ⟨areaIndex (4,5,9),false,(513931/1000000)⟩, ⟨areaIndex (3,4,9),false,(505781/1000000)⟩,
   ⟨areaIndex (1,3,4),false,(306803/500000)⟩, ⟨areaIndex (0,1,4),false,(559079/1000000)⟩, ⟨areaIndex (4,5,9),true,(93589/250000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[9, 25, 31, 145, 147, 139, 33],⟨areaIndex (2,7,9),true,(9697/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,3, false⟩,[118, 14, 62, 146, 44, 142],⟨areaIndex (2,3,7),true,(55009/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,3,9, true⟩,[119, 15, 63, 147, 43, 53],⟨areaIndex (3,7,9),true,(122349/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[120, 135, 40, 22, 150, 142, 37],⟨areaIndex (2,8,9),true,(5213/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,5, false⟩,[75, 17, 64, 2, 75],⟨areaIndex (2,5,7),false,(241257/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[8, 132, 62, 34, 4, 129, 37],⟨areaIndex (7,8,9),true,(56303/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,1,8, true⟩,[14, 130, 3, 31, 25, 150, 11],⟨areaIndex (1,7,8),true,(43639/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[15, 131, 4, 32, 148, 22, 41],⟨areaIndex (2,5,7),true,(37321/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[16, 132, 5, 33, 24, 37, 4],⟨areaIndex (2,7,8),true,(14769/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,3,4, true⟩,[17, 133, 6, 34, 17],⟨areaIndex (3,4,7),false,(4538/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,3,5, true⟩,[18, 134, 7, 35, 145, 84],⟨areaIndex (3,5,7),false,(429497/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,4,5, true⟩,[19, 135, 8, 36, 17, 18],⟨areaIndex (4,5,7),false,(326797/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(326797/1000000)⟩, ⟨areaIndex (3,5,7),false,(429497/1000000)⟩, ⟨areaIndex (3,4,7),false,(4538/15625)⟩,
   ⟨areaIndex (2,7,8),true,(14769/100000)⟩, ⟨areaIndex (2,5,7),true,(37321/125000)⟩, ⟨areaIndex (1,7,8),true,(43639/250000)⟩,
   ⟨areaIndex (7,8,9),true,(56303/500000)⟩, ⟨areaIndex (2,5,7),false,(241257/500000)⟩, ⟨areaIndex (2,8,9),true,(5213/50000)⟩,
   ⟨areaIndex (3,7,9),true,(122349/1000000)⟩, ⟨areaIndex (2,3,7),true,(55009/500000)⟩, ⟨areaIndex (2,7,9),true,(9697/100000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 7,5,9, false⟩,[20, 136, 9, 37, 63, 23],⟨areaIndex (5,7,9),true,(110353/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,5, true⟩,[2, 136, 40, 145, 168, 13],⟨areaIndex (0,5,8),true,(18633/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,5,9, false⟩,[3, 137, 41, 146, 65, 1],⟨areaIndex (5,8,9),true,(40211/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,2,3, true⟩,[89, 2, 12, 28, 86, 154],⟨areaIndex (2,3,7),false,(253177/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,2,9, true⟩,[90, 3, 13, 29, 129, 33],⟨areaIndex (2,7,9),false,(303287/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,3,4, false⟩,[91, 4, 14, 30, 152, 31],⟨areaIndex (3,4,7),true,(160757/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,4, true⟩,[6, 141, 143, 145, 24, 8],⟨areaIndex (3,4,8),false,(21771/125000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,7, true⟩,[7, 142, 144, 146, 1, 32],⟨areaIndex (3,7,8),true,(135239/1000000)⟩⟩,
   .support 58 ⟨areaIndex (2,5,9), areaIndex (2,7,9), areaIndex (2,5,7), (1979649/1000000)⟩ [15, 3] ⟨areaIndex (2,5,9),false,(569811/1000000)⟩, .regular ⟨.polynomial 35,[14, 144],⟨areaIndex (1,3,5),true,(387203/500000)⟩⟩,
   .regular ⟨.polynomial 59,[13, 145],⟨areaIndex (2,3,5),true,(37377/50000)⟩⟩, .regular ⟨.polynomial 36,[146, 17],⟨areaIndex (3,5,9),true,(89057/125000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(89057/125000)⟩, ⟨areaIndex (2,3,5),true,(37377/50000)⟩, ⟨areaIndex (1,3,5),true,(387203/500000)⟩,
   ⟨areaIndex (2,5,9),false,(569811/1000000)⟩, ⟨areaIndex (3,7,8),true,(135239/1000000)⟩, ⟨areaIndex (3,4,8),false,(21771/125000)⟩,
   ⟨areaIndex (3,4,7),true,(160757/1000000)⟩, ⟨areaIndex (2,7,9),false,(303287/1000000)⟩, ⟨areaIndex (2,3,7),false,(253177/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(40211/200000)⟩, ⟨areaIndex (0,5,8),true,(18633/200000)⟩, ⟨areaIndex (5,7,9),true,(110353/500000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 38,[177, 175, 26],⟨areaIndex (0,3,4),true,(3849/12500)⟩⟩, .regular ⟨.polynomial 60,[178, 11, 157],⟨areaIndex (0,3,5),true,(55833/200000)⟩⟩,
   .regular ⟨.polynomial 39,[171, 57, 8],⟨areaIndex (1,3,4),true,(111491/250000)⟩⟩, .regular ⟨.polynomial 61,[172, 20, 7],⟨areaIndex (1,3,8),true,(80559/200000)⟩⟩,
   .regular ⟨.polynomial 0,[10, 25, 152],⟨areaIndex (3,4,9),true,(188053/500000)⟩⟩, .regular ⟨.polynomial 40,[161, 9, 152],⟨areaIndex (3,5,7),true,(321239/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[104, 0, 17],⟨areaIndex (3,7,9),false,(30649/125000)⟩⟩, .regular ⟨.polynomial 1,[105, 1, 28],⟨areaIndex (5,7,9),false,(343549/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[12, 29, 26],⟨areaIndex (3,8,9),true,(185097/500000)⟩⟩, .regular ⟨.polynomial 41,[160, 61, 18],⟨areaIndex (4,5,9),true,(400459/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[38, 173, 181, 11, 13],⟨areaIndex (1,2,3),true,(142933/1000000)⟩⟩, .regular ⟨.polynomial 5,[0, 5, 180, 12, 152],⟨areaIndex (2,3,7),true,(58291/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(58291/500000)⟩, ⟨areaIndex (1,2,3),true,(142933/1000000)⟩, ⟨areaIndex (4,5,9),true,(400459/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(185097/500000)⟩, ⟨areaIndex (5,7,9),false,(343549/1000000)⟩, ⟨areaIndex (3,7,9),false,(30649/125000)⟩,
   ⟨areaIndex (3,5,7),true,(321239/1000000)⟩, ⟨areaIndex (3,4,9),true,(188053/500000)⟩, ⟨areaIndex (1,3,8),true,(80559/200000)⟩,
   ⟨areaIndex (1,3,4),true,(111491/250000)⟩, ⟨areaIndex (0,3,5),true,(55833/200000)⟩, ⟨areaIndex (0,3,4),true,(3849/12500)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 6,[1, 12, 14, 175, 107],⟨areaIndex (1,3,9),true,(191679/1000000)⟩⟩, .regular ⟨.polynomial 7,[182, 13, 0, 7, 154],⟨areaIndex (3,7,9),true,(64551/500000)⟩⟩,
   .regular ⟨.polynomial 7,[155, 7, 183, 14, 8],⟨areaIndex (1,3,9),false,(549509/1000000)⟩⟩, .regular ⟨.polynomial 42,[14, 183, 190, 12, 49],⟨areaIndex (3,4,8),true,(31351/250000)⟩⟩,
   .regular ⟨.polynomial 63,[197, 17, 14, 44, 157],⟨areaIndex (0,2,5),true,(106359/1000000)⟩⟩, .regular ⟨.polynomial 9,[18, 164, 33, 173, 30],⟨areaIndex (2,5,8),true,(56629/250000)⟩⟩,
   .regular ⟨.polynomial 10,[12, 166, 4, 170, 10],⟨areaIndex (3,4,7),true,(38361/200000)⟩⟩, .regular ⟨.polynomial 64,[196, 187, 194, 15, 24],⟨areaIndex (0,1,8),true,(132369/500000)⟩⟩,
   .regular ⟨.polynomial 65,[197, 171, 195, 176, 25],⟨areaIndex (0,5,8),true,(99317/1000000)⟩⟩, .regular ⟨.polynomial 66,[177, 39, 12, 168, 46],⟨areaIndex (3,7,8),true,(19673/125000)⟩⟩,
   .regular ⟨.polynomial 11,[193, 22, 188, 185, 7],⟨areaIndex (2,5,9),true,(2462/15625)⟩⟩, .regular ⟨.polynomial 45,[0, 171, 46, 13, 15],⟨areaIndex (2,4,9),true,(155687/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(155687/1000000)⟩, ⟨areaIndex (2,5,9),true,(2462/15625)⟩, ⟨areaIndex (3,7,8),true,(19673/125000)⟩,
   ⟨areaIndex (0,5,8),true,(99317/1000000)⟩, ⟨areaIndex (0,1,8),true,(132369/500000)⟩, ⟨areaIndex (3,4,7),true,(38361/200000)⟩,
   ⟨areaIndex (2,5,8),true,(56629/250000)⟩, ⟨areaIndex (0,2,5),true,(106359/1000000)⟩, ⟨areaIndex (3,4,8),true,(31351/250000)⟩,
   ⟨areaIndex (1,3,9),false,(549509/1000000)⟩, ⟨areaIndex (3,7,9),true,(64551/500000)⟩, ⟨areaIndex (1,3,9),true,(191679/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 13,[176, 11, 172, 26, 14, 193, 57],⟨areaIndex (5,7,9),true,(13261/50000)⟩⟩, .regular ⟨.polynomial 13,[177, 12, 173, 27, 15, 194, 17],⟨areaIndex (1,3,4),true,(94741/200000)⟩⟩,
   .regular ⟨.polynomial 67,[174, 27, 49, 185, 2, 20, 124],⟨areaIndex (2,4,7),true,(40829/250000)⟩⟩, .regular ⟨.polynomial 68,[55, 13, 4, 196, 198, 21, 35],⟨areaIndex (1,5,9),true,(12063/50000)⟩⟩,
   .regular ⟨.polynomial 14,[30, 176, 0, 9, 15, 180, 126],⟨areaIndex (1,4,7),true,(8729/40000)⟩⟩, .regular ⟨.polynomial 46,[18, 180, 30, 197, 57, 13, 170],⟨areaIndex (2,4,8),true,(49937/500000)⟩⟩,
   .regular ⟨.polynomial 69,[19, 20, 32, 6, 58, 25, 125],⟨areaIndex (1,4,9),true,(249201/1000000)⟩⟩, .regular ⟨.polynomial 18,[33, 179, 25, 0, 200, 21, 63],⟨areaIndex (1,5,7),true,(374303/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[6, 179, 3, 188, 201, 183, 46],⟨areaIndex (1,5,8),true,(15709/62500)⟩⟩, .regular ⟨.polynomial 48,[181, 189, 19, 184, 28, 180, 58],⟨areaIndex (3,4,7),true,(39001/200000)⟩⟩,
   .regular ⟨.polynomial 23,[14, 209, 202],⟨areaIndex (0,1,4),true,(225369/500000)⟩⟩, .regular ⟨.polynomial 70,[212, 14, 191],⟨areaIndex (0,3,5),true,(285317/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(285317/1000000)⟩, ⟨areaIndex (0,1,4),true,(225369/500000)⟩, ⟨areaIndex (3,4,7),true,(39001/200000)⟩,
   ⟨areaIndex (1,5,8),true,(15709/62500)⟩, ⟨areaIndex (1,5,7),true,(374303/1000000)⟩, ⟨areaIndex (1,4,9),true,(249201/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(49937/500000)⟩, ⟨areaIndex (1,4,7),true,(8729/40000)⟩, ⟨areaIndex (1,5,9),true,(12063/50000)⟩,
   ⟨areaIndex (2,4,7),true,(40829/250000)⟩, ⟨areaIndex (1,3,4),true,(94741/200000)⟩, ⟨areaIndex (5,7,9),true,(13261/50000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 24,[205, 7, 2],⟨areaIndex (1,3,4),true,(50623/100000)⟩⟩, .regular ⟨.polynomial 71,[206, 5, 31],⟨areaIndex (1,3,5),true,(394271/500000)⟩⟩,
   .regular ⟨.polynomial 26,[206, 5, 189],⟨areaIndex (1,4,5),true,(13667/31250)⟩⟩, .regular ⟨.polynomial 27,[27, 12, 5],⟨areaIndex (2,3,4),true,(474903/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[10, 22, 191],⟨areaIndex (2,4,5),true,(41939/100000)⟩⟩, .regular ⟨.polynomial 54,[197, 19, 188],⟨areaIndex (3,5,7),true,(42923/125000)⟩⟩,
   .regular ⟨.polynomial 72,[0, 28, 17],⟨areaIndex (3,5,9),true,(368853/500000)⟩⟩, .regular ⟨.polynomial 29,[6],⟨areaIndex (0,1,4),false,(49377/100000)⟩⟩,
   .regular ⟨.polynomial 29,[9],⟨areaIndex (1,3,4),false,(274631/500000)⟩⟩, .regular ⟨.polynomial 31,[2],⟨areaIndex (3,4,5),false,(142431/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[35],⟨areaIndex (1,2,5),true,(142933/1000000)⟩⟩, .regular ⟨.polynomial 34,[7],⟨areaIndex (2,4,5),false,(525097/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(525097/1000000)⟩, ⟨areaIndex (1,2,5),true,(142933/1000000)⟩, ⟨areaIndex (3,4,5),false,(142431/1000000)⟩,
   ⟨areaIndex (1,3,4),false,(274631/500000)⟩, ⟨areaIndex (0,1,4),false,(49377/100000)⟩, ⟨areaIndex (3,5,9),true,(368853/500000)⟩,
   ⟨areaIndex (3,5,7),true,(42923/125000)⟩, ⟨areaIndex (2,4,5),true,(41939/100000)⟩, ⟨areaIndex (2,3,4),true,(474903/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(13667/31250)⟩, ⟨areaIndex (1,3,5),true,(394271/500000)⟩, ⟨areaIndex (1,3,4),true,(50623/100000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 34,[7],⟨areaIndex (2,3,4),false,(58061/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[5, 217, 224, 29, 32, 2, 1],⟨areaIndex (2,5,8),false,(280343/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,3,5, false⟩,[6, 218, 225, 30, 14, 12, 4],⟨areaIndex (3,5,8),true,(113479/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,4,5, false⟩,[7, 219, 226, 31, 227, 12],⟨areaIndex (4,5,8),true,(6243/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,3, false⟩,[7, 18, 23, 221, 41, 12],⟨areaIndex (2,3,7),true,(26231/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,5,8, false⟩,[4, 19, 26, 0, 3, 2, 1],⟨areaIndex (5,7,8),false,(83677/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (5,7,8),false,(83677/1000000)⟩, ⟨areaIndex (2,3,7),true,(26231/200000)⟩, ⟨areaIndex (4,5,8),true,(6243/62500)⟩,
   ⟨areaIndex (3,5,8),true,(113479/1000000)⟩, ⟨areaIndex (2,5,8),false,(280343/1000000)⟩, ⟨areaIndex (2,3,4),false,(58061/100000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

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
  have hb8 := replay_sound hs hx hr hb7 steps7_checked
  have hb9 := replay_sound hs hx hr hb8 steps8_checked
  have hb10 := replay_sound hs hx hr hb9 steps9_checked
  have hb11 := replay_sound hs hx hr hb10 steps10_checked
  have hb12 := replay_sound hs hx hr hb11 steps11_checked
  have hb13 := replay_sound hs hx hr hb12 steps12_checked
  have hb14 := replay_sound hs hx hr hb13 steps13_checked
  have hb15 := replay_sound hs hx hr hb14 steps14_checked
  have hb16 := replay_sound hs hx hr hb15 steps15_checked
  exact false_of_endpoints (l := 201) (u := 0)
    (index := areaIndex (5,7,8)) (low := (93/1000))
    (high := (83677/1000000)) hb16
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEFH.RmpmpmpppmStage0
