module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage CS_FH/rmpmmmppmp-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmmmppmpStage1

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(721/1000)), ((21139/200000),(201211/500000)), ((440777/1000000),(881577/1000000)), ((606061/1000000),(907/1000)), ((279209/1000000),(846101/1000000)), ((606061/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((428449/1000000),(881851/1000000)), ((151981/1000000),(651911/1000000)), ((21133/200000),(173149/250000)), ((108649/250000),(448587/500000)), ((71/100),(1)), ((119863/1000000),(297513/500000))]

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
   Bracket.fact (1,7,8) true, Bracket.fact (2,7,8) true, Bracket.fact (7,8,9) false,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true,
   Bracket.fact (4,7,9) true, Bracket.fact (4,8,9) true, Bracket.fact (0,2,7) true,
   Bracket.fact (1,5,7) false, Bracket.fact (0,2,8) true, Bracket.fact (1,5,8) false,
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (0,4,8) false,
   Bracket.fact (1,3,7) false, Bracket.fact (2,4,7) false, Bracket.fact (2,4,8) true,
   Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) false, Bracket.fact (1,4,8) true,
   Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false, Bracket.fact (3,5,7) true,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (1,7,9) false,
   Bracket.fact (0,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,4,9),false,(640000157/976562500)⟩, ⟨areaIndex (2,3,5),false,(959007739/1000000000)⟩, ⟨areaIndex (2,3,4),false,(88220647/125000000)⟩,
   ⟨areaIndex (1,4,9),false,(436753545709/500000000000)⟩, ⟨areaIndex (1,4,5),false,(846101/1000000)⟩, ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩,
   ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(372193071309/500000000000)⟩, ⟨areaIndex (0,2,9),false,(332736779101/500000000000)⟩, ⟨areaIndex (0,2,4),false,(219331185053/250000000000)⟩,
   ⟨areaIndex (0,1,4),false,(722314559/1000000000)⟩, ⟨areaIndex (0,1,3),false,(198962623/250000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,7),true,(279/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(279/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279209/1000000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,8,9),true,(279/1000)⟩,
   ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,5,8),true,(93/1000)⟩, ⟨areaIndex (1,4,9),true,(279/1000)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(606061/1000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩,
   ⟨areaIndex (0,8,9),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(347/500)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(279/1000)⟩,
   ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(40535809/125000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(279/1000)⟩, ⟨areaIndex (0,1,3),true,(17125169761/100000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (640000157/976562500) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (959007739/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (88220647/125000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (436753545709/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (846101/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (372193071309/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (332736779101/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (219331185053/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (722314559/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (198962623/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (279209/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (606061/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (40535809/125000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (17125169761/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,4,9) 8

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .fan (2,3,5) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨0,1,2,4,9⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨4,0,1,8,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨8,0,1,4,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨9,0,1,2,4⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨9,0,4,7,8⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 2 4 0 7 8 9

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 3 7 0 1 4 9

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 4 7 1 2 3 5

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 4 8 1 2 3 5

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (0,1,4,8)

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (0,7,8,9)

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .affine (1,4,7,9)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (2,4,5,8)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (2,4,7,9)

def clause18 : Clause := [(relation18.index facts true).getD []]

def terms19 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause19 : Clause := [(terms19.index facts).getD []]

theorem clause19_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause19).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms19 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms19,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms20 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause20 : Clause := [(terms20.index facts).getD []]

theorem clause20_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause20).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms20 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms20,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms21 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause21 : Clause := [(terms21.index facts).getD []]

theorem clause21_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause21).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms21 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms21,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms22 : SignedPoly := [((1),[(0,1,4),(0,3,4)]), ((-1156/625),[(0,1,4)]), ((1156/625),[(0,1,3)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 0) (b := 1)
        (c := 2) (d := 3) (e := 4) (by decide +kernel)
      have he0 := UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (0,1,2) true hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((38/125) : ℝ)^2 ≤ sarea (W 0) (W 1) (W 2) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (1,2,3) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((66/125) : ℝ)^2 ≤ sarea (W 1) (W 2) (W 3) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((66/125) : ℝ)^2 ≤ sarea (W 2) (W 3) (W 4) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (38/125)) (v := (66/125))
        (w := (66/125)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms23 : SignedPoly := [((-10137/20000),[]), ((-1),[(0,4,9)]), ((1),[(4,7,8)]), ((1),[(7,8,9)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 0 9 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms24 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((-1),[(2,7,8)]), ((-1),[(5,7,8)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation25 : Relation := .fan (0,1,4) 8

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .fan (0,8,9) 7

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .fan (1,2,3) 7

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .fan (1,4,5) 8

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .fan (1,4,9) 7

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .fan (2,3,4) 7

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .fan (2,4,5) 8

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .fan (2,4,9) 7

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .fan (3,5,7) 8

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .fan (4,5,7) 8

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .six 2 7 0 1 4 9

def clause35 : Clause := [(relation35.index facts true).getD []]

def terms36 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause36 : Clause := [(terms36.index facts).getD []]

theorem clause36_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause36).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms36 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms36,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation37 : Relation := .affine (0,3,7,9)

def clause37 : Clause := [(relation37.index facts true).getD []]

def terms38 : SignedPoly := [((1),[]), ((-1),[(0,1,4)]), ((-1),[(1,3,4)])]

def clause38 : Clause := [(terms38.index facts).getD []]

theorem clause38_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause38).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms38 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms38,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   clause19_holds S hbox hs,
   clause20_holds S hs,
   clause21_holds S hs,
   clause22_holds S hs,
   clause23_holds S hs,
   clause24_holds S hs,
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   clause36_holds S hs,
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   clause38_holds S hbox hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[7, 48, 16],⟨areaIndex (0,8,9),false,(694137/1000000)⟩⟩, .regular ⟨.polynomial 0,[8, 49, 46],⟨areaIndex (4,8,9),false,(508137/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[3, 34, 29],⟨areaIndex (3,5,7),false,(48313/62500)⟩⟩, .regular ⟨.polynomial 2,[59, 50, 57, 54, 14],⟨areaIndex (0,1,9),true,(103141/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[60, 46, 57, 48, 17],⟨areaIndex (1,2,5),true,(1616/15625)⟩⟩, .regular ⟨.polynomial 4,[38, 35, 37, 36, 7],⟨areaIndex (2,5,7),true,(128241/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[54, 44, 53, 45, 18],⟨areaIndex (4,8,9),true,(31319/250000)⟩⟩, .regular ⟨.polynomial 6,[40, 22, 1, 27, 4],⟨areaIndex (2,5,8),true,(98923/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[56, 43, 53, 47, 6],⟨areaIndex (0,1,8),true,(51063/500000)⟩⟩, .regular ⟨.polynomial 8,[5, 37, 56, 52, 12],⟨areaIndex (0,2,9),true,(106831/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[57, 24, 56, 3, 9],⟨areaIndex (4,7,9),true,(54883/500000)⟩⟩, .regular ⟨.polynomial 10,[25, 63, 56, 41, 57, 40, 11],⟨areaIndex (0,7,8),true,(98807/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(98807/1000000)⟩, ⟨areaIndex (4,7,9),true,(54883/500000)⟩, ⟨areaIndex (0,2,9),true,(106831/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(51063/500000)⟩, ⟨areaIndex (2,5,8),true,(98923/1000000)⟩, ⟨areaIndex (4,8,9),true,(31319/250000)⟩,
   ⟨areaIndex (2,5,7),true,(128241/1000000)⟩, ⟨areaIndex (1,2,5),true,(1616/15625)⟩, ⟨areaIndex (0,1,9),true,(103141/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(48313/62500)⟩, ⟨areaIndex (4,8,9),false,(508137/1000000)⟩, ⟨areaIndex (0,8,9),false,(694137/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[66, 31, 59, 53, 8, 36, 15],⟨areaIndex (0,3,7),true,(114573/1000000)⟩⟩, .regular ⟨.polynomial 12,[57, 31, 55, 43, 8, 37, 14],⟨areaIndex (1,4,7),true,(14997/100000)⟩⟩,
   .regular ⟨.polynomial 13,[58, 31, 47, 53, 9, 37, 20],⟨areaIndex (2,4,8),true,(101101/1000000)⟩⟩, .regular ⟨.polynomial 14,[6, 63, 54],⟨areaIndex (0,1,4),true,(144063/500000)⟩⟩,
   .regular ⟨.polynomial 15,[4, 62, 30],⟨areaIndex (0,8,9),true,(284807/1000000)⟩⟩, .regular ⟨.polynomial 16,[3, 53, 6],⟨areaIndex (1,4,9),true,(11023/31250)⟩⟩,
   .regular ⟨.polynomial 17,[3, 10, 35],⟨areaIndex (2,4,5),true,(9157/31250)⟩⟩, .regular ⟨.polynomial 18,[49, 45, 8],⟨areaIndex (2,4,9),true,(147883/500000)⟩⟩,
   .regular ⟨.polynomial 19,[0],⟨areaIndex (2,4,5),false,(352117/500000)⟩⟩, .regular ⟨.polynomial 20,[65],⟨areaIndex (1,2,5),true,(279/1000)⟩⟩,
   .regular ⟨.polynomial 21,[47],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 21,[56],⟨areaIndex (3,4,5),false,(153/500)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(279/1000)⟩,
   ⟨areaIndex (2,4,5),false,(352117/500000)⟩, ⟨areaIndex (2,4,9),true,(147883/500000)⟩, ⟨areaIndex (2,4,5),true,(9157/31250)⟩,
   ⟨areaIndex (1,4,9),true,(11023/31250)⟩, ⟨areaIndex (0,8,9),true,(284807/1000000)⟩, ⟨areaIndex (0,1,4),true,(144063/500000)⟩,
   ⟨areaIndex (2,4,8),true,(101101/1000000)⟩, ⟨areaIndex (1,4,7),true,(14997/100000)⟩, ⟨areaIndex (0,3,7),true,(114573/1000000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[36, 63, 72, 15, 20, 31],⟨areaIndex (0,8,9),false,(320109/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[37, 64, 73, 16, 72, 7],⟨areaIndex (4,8,9),true,(13477/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[34, 45, 72, 13, 82, 70, 69],⟨areaIndex (1,2,7),true,(4599/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,0,1, false⟩,[34, 1, 10, 75, 11, 23],⟨areaIndex (0,1,8),true,(52067/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,2,9, true⟩,[35, 2, 11, 76, 38, 28],⟨areaIndex (2,8,9),false,(147971/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[4, 43, 75, 17, 79, 52, 51],⟨areaIndex (3,4,7),true,(60009/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,4,9, true⟩,[5, 44, 76, 18, 77, 4],⟨areaIndex (4,7,9),true,(120389/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[36, 50, 67, 72, 3, 80, 14],⟨areaIndex (0,7,8),true,(119811/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[37, 51, 68, 73, 71, 55, 6],⟨areaIndex (4,7,8),true,(49259/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[37, 50, 70, 72, 6, 63, 27],⟨areaIndex (2,7,8),true,(12411/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[38, 51, 71, 73, 75, 4, 55],⟨areaIndex (3,7,8),true,(58207/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[37, 5, 65, 67, 91, 90, 19],⟨areaIndex (0,1,7),true,(129023/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(129023/1000000)⟩, ⟨areaIndex (3,7,8),true,(58207/500000)⟩, ⟨areaIndex (2,7,8),true,(12411/125000)⟩,
   ⟨areaIndex (4,7,8),true,(49259/500000)⟩, ⟨areaIndex (0,7,8),true,(119811/1000000)⟩, ⟨areaIndex (4,7,9),true,(120389/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(60009/500000)⟩, ⟨areaIndex (2,8,9),false,(147971/250000)⟩, ⟨areaIndex (0,1,8),true,(52067/500000)⟩,
   ⟨areaIndex (1,2,7),true,(4599/40000)⟩, ⟨areaIndex (4,8,9),true,(13477/100000)⟩, ⟨areaIndex (0,8,9),false,(320109/500000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[38, 6, 66, 68, 14, 78, 76],⟨areaIndex (1,5,7),true,(322097/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[39, 7, 67, 69, 70, 18],⟨areaIndex (2,5,7),true,(65031/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[40, 8, 68, 70, 15, 63],⟨areaIndex (3,5,7),false,(20491/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[41, 9, 69, 71, 18, 15],⟨areaIndex (4,5,7),false,(6987/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[11, 54, 66, 6, 74, 63, 62],⟨areaIndex (3,4,7),true,(4889/40000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[2, 56, 6, 61, 83, 4],⟨areaIndex (1,5,8),true,(131641/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[3, 57, 7, 62, 75, 4],⟨areaIndex (2,5,8),true,(116877/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[3, 58, 10, 60, 27, 96, 7],⟨areaIndex (0,1,8),true,(65729/500000)⟩⟩,
   .support 22 ⟨areaIndex (0,1,4), areaIndex (0,3,4), areaIndex (0,1,3), (1156/625)⟩ [28, 53] ⟨areaIndex (0,1,3),true,(172167/1000000)⟩, .regular ⟨.polynomial 23,[12, 59],⟨areaIndex (0,4,9),true,(10912/15625)⟩⟩,
   .regular ⟨.polynomial 24,[12, 61],⟨areaIndex (2,3,5),true,(349569/500000)⟩⟩, .regular ⟨.polynomial 25,[3, 95, 86],⟨areaIndex (0,1,4),true,(158729/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(158729/500000)⟩, ⟨areaIndex (2,3,5),true,(349569/500000)⟩, ⟨areaIndex (0,4,9),true,(10912/15625)⟩,
   ⟨areaIndex (0,1,3),true,(172167/1000000)⟩, ⟨areaIndex (0,1,8),true,(65729/500000)⟩, ⟨areaIndex (2,5,8),true,(116877/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(131641/1000000)⟩, ⟨areaIndex (3,4,7),true,(4889/40000)⟩, ⟨areaIndex (4,5,7),false,(6987/12500)⟩,
   ⟨areaIndex (3,5,7),false,(20491/31250)⟩, ⟨areaIndex (2,5,7),true,(65031/500000)⟩, ⟨areaIndex (1,5,7),true,(322097/1000000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 26,[16, 94, 62],⟨areaIndex (0,8,9),true,(305811/1000000)⟩⟩, .regular ⟨.polynomial 27,[22, 90, 81],⟨areaIndex (1,2,3),true,(12039/40000)⟩⟩,
   .regular ⟨.polynomial 28,[89, 8, 67],⟨areaIndex (1,4,5),true,(317641/1000000)⟩⟩, .regular ⟨.polynomial 29,[37, 87, 20],⟨areaIndex (1,4,9),true,(363359/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[84, 82, 11],⟨areaIndex (2,3,4),true,(12329/40000)⟩⟩, .regular ⟨.polynomial 31,[38, 10, 70],⟨areaIndex (2,4,5),true,(155489/500000)⟩⟩,
   .regular ⟨.polynomial 32,[84, 80, 23],⟨areaIndex (2,4,9),true,(306389/1000000)⟩⟩, .regular ⟨.polynomial 33,[75, 20, 70],⟨areaIndex (3,5,7),true,(151207/500000)⟩⟩,
   .regular ⟨.polynomial 34,[73, 23, 71],⟨areaIndex (4,5,7),true,(142259/500000)⟩⟩, .regular ⟨.polynomial 2,[113, 11, 9, 47, 68],⟨areaIndex (0,1,9),true,(56343/500000)⟩⟩,
   .regular ⟨.polynomial 4,[11, 88, 90, 4, 60],⟨areaIndex (2,5,7),true,(8319/62500)⟩⟩, .regular ⟨.polynomial 5,[107, 7, 13, 98, 71],⟨areaIndex (4,8,9),true,(1367/10000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(1367/10000)⟩, ⟨areaIndex (2,5,7),true,(8319/62500)⟩, ⟨areaIndex (0,1,9),true,(56343/500000)⟩,
   ⟨areaIndex (4,5,7),true,(142259/500000)⟩, ⟨areaIndex (3,5,7),true,(151207/500000)⟩, ⟨areaIndex (2,4,9),true,(306389/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(155489/500000)⟩, ⟨areaIndex (2,3,4),true,(12329/40000)⟩, ⟨areaIndex (1,4,9),true,(363359/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(317641/1000000)⟩, ⟨areaIndex (1,2,3),true,(12039/40000)⟩, ⟨areaIndex (0,8,9),true,(305811/1000000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 6,[13, 75, 1, 80, 21],⟨areaIndex (2,5,8),true,(118037/1000000)⟩⟩, .regular ⟨.polynomial 8,[3, 6, 15, 104, 64],⟨areaIndex (0,2,9),true,(56939/500000)⟩⟩,
   .regular ⟨.polynomial 9,[16, 76, 108, 2, 37],⟨areaIndex (4,7,9),true,(15163/125000)⟩⟩, .regular ⟨.polynomial 35,[15, 89, 17, 36, 5, 93, 66],⟨areaIndex (0,2,7),true,(68859/500000)⟩⟩,
   .regular ⟨.polynomial 11,[16, 83, 18, 105, 6, 23, 67],⟨areaIndex (0,3,7),true,(123919/1000000)⟩⟩, .regular ⟨.polynomial 12,[15, 8, 107, 95, 43, 24, 42],⟨areaIndex (1,4,7),true,(194153/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[16, 83, 19, 105, 44, 89, 72],⟨areaIndex (2,4,8),true,(60069/500000)⟩⟩, .regular ⟨.polynomial 16,[1, 103, 4],⟨areaIndex (1,4,9),true,(408457/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[1, 7, 85],⟨areaIndex (2,4,5),true,(13247/40000)⟩⟩, .regular ⟨.polynomial 20,[19],⟨areaIndex (1,2,5),true,(12039/40000)⟩⟩,
   .regular ⟨.polynomial 21,[23],⟨areaIndex (3,4,5),false,(150431/500000)⟩⟩, .regular ⟨.polynomial 36,[18],⟨areaIndex (2,4,5),false,(27671/40000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(27671/40000)⟩, ⟨areaIndex (3,4,5),false,(150431/500000)⟩, ⟨areaIndex (1,2,5),true,(12039/40000)⟩,
   ⟨areaIndex (2,4,5),true,(13247/40000)⟩, ⟨areaIndex (1,4,9),true,(408457/1000000)⟩, ⟨areaIndex (2,4,8),true,(60069/500000)⟩,
   ⟨areaIndex (1,4,7),true,(194153/1000000)⟩, ⟨areaIndex (0,3,7),true,(123919/1000000)⟩, ⟨areaIndex (0,2,7),true,(68859/500000)⟩,
   ⟨areaIndex (4,7,9),true,(15163/125000)⟩, ⟨areaIndex (0,2,9),true,(56939/500000)⟩, ⟨areaIndex (2,5,8),true,(118037/1000000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 36,[3],⟨areaIndex (2,3,4),false,(26753/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[85, 112, 121, 29, 15, 80],⟨areaIndex (0,8,9),false,(638989/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,7, false⟩,[86, 113, 122, 30, 10, 47, 104],⟨areaIndex (2,7,8),true,(50793/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[87, 114, 123, 31, 29, 7],⟨areaIndex (4,8,9),true,(71253/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[84, 95, 122, 11, 132, 26, 119],⟨areaIndex (1,2,7),true,(29393/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,2,9, true⟩,[84, 1, 28, 125, 87, 77],⟨areaIndex (2,8,9),false,(591643/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,4,9, true⟩,[4, 92, 124, 46, 32, 2],⟨areaIndex (4,7,9),true,(61191/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[84, 98, 115, 120, 35, 128, 30],⟨areaIndex (0,7,8),true,(31549/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[85, 99, 116, 121, 119, 103, 4],⟨areaIndex (4,7,8),true,(4977/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[85, 98, 39, 120, 122, 40, 25],⟨areaIndex (3,7,8),true,(30141/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[9, 41, 112, 114, 138, 37, 34],⟨areaIndex (0,1,7),true,(135219/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[10, 42, 113, 115, 13, 125, 32],⟨areaIndex (1,5,7),true,(172857/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(172857/500000)⟩, ⟨areaIndex (0,1,7),true,(135219/1000000)⟩, ⟨areaIndex (3,7,8),true,(30141/250000)⟩,
   ⟨areaIndex (4,7,8),true,(4977/50000)⟩, ⟨areaIndex (0,7,8),true,(31549/250000)⟩, ⟨areaIndex (4,7,9),true,(61191/500000)⟩,
   ⟨areaIndex (2,8,9),false,(591643/1000000)⟩, ⟨areaIndex (1,2,7),true,(29393/250000)⟩, ⟨areaIndex (4,8,9),true,(71253/500000)⟩,
   ⟨areaIndex (2,7,8),true,(50793/500000)⟩, ⟨areaIndex (0,8,9),false,(638989/1000000)⟩, ⟨areaIndex (2,3,4),false,(26753/40000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[11, 43, 114, 116, 37, 15],⟨areaIndex (2,5,7),true,(4477/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[12, 44, 115, 117, 62, 110],⟨areaIndex (3,5,7),false,(80229/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[13, 45, 116, 118, 14, 15],⟨areaIndex (4,5,7),false,(135307/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[9, 101, 113, 12, 34, 110, 109],⟨areaIndex (3,4,7),true,(126831/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[2, 103, 6, 108, 130, 4],⟨areaIndex (1,5,8),true,(13791/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[3, 104, 7, 109, 42, 4],⟨areaIndex (2,5,8),true,(61031/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[3, 105, 9, 107, 42, 143, 7],⟨areaIndex (0,1,8),true,(138823/1000000)⟩⟩, .support 22 ⟨areaIndex (0,1,4), areaIndex (0,3,4), areaIndex (0,1,3), (1156/625)⟩ [43, 100] ⟨areaIndex (0,1,3),true,(94847/500000)⟩,
   .regular ⟨.polynomial 23,[11, 106],⟨areaIndex (0,4,9),true,(69939/100000)⟩⟩, .regular ⟨.polynomial 24,[18, 108],⟨areaIndex (2,3,5),true,(175359/250000)⟩⟩,
   .regular ⟨.polynomial 25,[3, 142, 133],⟨areaIndex (0,1,4),true,(324823/1000000)⟩⟩, .regular ⟨.polynomial 26,[15, 141, 109],⟨areaIndex (0,8,9),true,(78049/250000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(78049/250000)⟩, ⟨areaIndex (0,1,4),true,(324823/1000000)⟩, ⟨areaIndex (2,3,5),true,(175359/250000)⟩,
   ⟨areaIndex (0,4,9),true,(69939/100000)⟩, ⟨areaIndex (0,1,3),true,(94847/500000)⟩, ⟨areaIndex (0,1,8),true,(138823/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(61031/500000)⟩, ⟨areaIndex (1,5,8),true,(13791/100000)⟩, ⟨areaIndex (3,4,7),true,(126831/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(135307/250000)⟩, ⟨areaIndex (3,5,7),false,(80229/125000)⟩, ⟨areaIndex (2,5,7),true,(4477/31250)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 27,[19, 137, 128],⟨areaIndex (1,2,3),true,(75893/250000)⟩⟩, .regular ⟨.polynomial 28,[136, 8, 114],⟨areaIndex (1,4,5),true,(32391/100000)⟩⟩,
   .regular ⟨.polynomial 29,[32, 134, 19],⟨areaIndex (1,4,9),true,(81907/200000)⟩⟩, .regular ⟨.polynomial 30,[131, 129, 11],⟨areaIndex (2,3,4),true,(312831/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[33, 10, 117],⟨areaIndex (2,4,5),true,(419/1250)⟩⟩, .regular ⟨.polynomial 32,[131, 127, 22],⟨areaIndex (2,4,9),true,(154191/500000)⟩⟩,
   .regular ⟨.polynomial 33,[122, 20, 117],⟨areaIndex (3,5,7),true,(76641/250000)⟩⟩, .regular ⟨.polynomial 34,[120, 22, 118],⟨areaIndex (4,5,7),true,(14277/50000)⟩⟩,
   .regular ⟨.polynomial 2,[160, 11, 9, 42, 115],⟨areaIndex (0,1,9),true,(1163/10000)⟩⟩, .regular ⟨.polynomial 4,[11, 135, 137, 4, 32],⟨areaIndex (2,5,7),true,(9009/62500)⟩⟩,
   .regular ⟨.polynomial 5,[154, 7, 13, 145, 118],⟨areaIndex (4,8,9),true,(142777/1000000)⟩⟩, .regular ⟨.polynomial 6,[13, 122, 1, 127, 21],⟨areaIndex (2,5,8),true,(61261/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(61261/500000)⟩, ⟨areaIndex (4,8,9),true,(142777/1000000)⟩, ⟨areaIndex (2,5,7),true,(9009/62500)⟩,
   ⟨areaIndex (0,1,9),true,(1163/10000)⟩, ⟨areaIndex (4,5,7),true,(14277/50000)⟩, ⟨areaIndex (3,5,7),true,(76641/250000)⟩,
   ⟨areaIndex (2,4,9),true,(154191/500000)⟩, ⟨areaIndex (2,4,5),true,(419/1250)⟩, ⟨areaIndex (2,3,4),true,(312831/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(81907/200000)⟩, ⟨areaIndex (1,4,5),true,(32391/100000)⟩, ⟨areaIndex (1,2,3),true,(75893/250000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 8,[3, 6, 15, 151, 111],⟨areaIndex (0,2,9),true,(361/3125)⟩⟩, .regular ⟨.polynomial 9,[16, 123, 155, 2, 35],⟨areaIndex (4,7,9),true,(122571/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[15, 136, 17, 33, 5, 140, 113],⟨areaIndex (0,2,7),true,(141101/1000000)⟩⟩, .regular ⟨.polynomial 11,[16, 130, 18, 152, 6, 23, 114],⟨areaIndex (0,3,7),true,(125931/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[15, 8, 154, 142, 42, 24, 89],⟨areaIndex (1,4,7),true,(199799/1000000)⟩⟩, .regular ⟨.polynomial 13,[16, 130, 19, 152, 43, 136, 119],⟨areaIndex (2,4,8),true,(61331/500000)⟩⟩,
   .regular ⟨.polynomial 16,[1, 150, 4],⟨areaIndex (1,4,9),true,(41537/100000)⟩⟩, .regular ⟨.polynomial 17,[1, 7, 132],⟨areaIndex (2,4,5),true,(42273/125000)⟩⟩,
   .regular ⟨.polynomial 20,[19],⟨areaIndex (1,2,5),true,(75893/250000)⟩⟩, .regular ⟨.polynomial 21,[23],⟨areaIndex (3,4,5),false,(74641/250000)⟩⟩,
   .regular ⟨.polynomial 36,[18],⟨areaIndex (2,4,5),false,(687169/1000000)⟩⟩, .regular ⟨.polynomial 36,[3],⟨areaIndex (2,3,4),false,(82727/125000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(82727/125000)⟩, ⟨areaIndex (2,4,5),false,(687169/1000000)⟩, ⟨areaIndex (3,4,5),false,(74641/250000)⟩,
   ⟨areaIndex (1,2,5),true,(75893/250000)⟩, ⟨areaIndex (2,4,5),true,(42273/125000)⟩, ⟨areaIndex (1,4,9),true,(41537/100000)⟩,
   ⟨areaIndex (2,4,8),true,(61331/500000)⟩, ⟨areaIndex (1,4,7),true,(199799/1000000)⟩, ⟨areaIndex (0,3,7),true,(125931/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(141101/1000000)⟩, ⟨areaIndex (4,7,9),true,(122571/1000000)⟩, ⟨areaIndex (0,2,9),true,(361/3125)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[132, 159, 168, 29, 15, 127],⟨areaIndex (0,8,9),false,(638523/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,7, false⟩,[133, 160, 169, 30, 10, 44, 151],⟨areaIndex (2,7,8),true,(25589/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[134, 161, 170, 31, 29, 7],⟨areaIndex (4,8,9),true,(17941/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[131, 142, 169, 11, 179, 26, 166],⟨areaIndex (1,2,7),true,(117879/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,2,9, true⟩,[131, 1, 28, 172, 134, 124],⟨areaIndex (2,8,9),false,(591569/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,4,9, true⟩,[4, 139, 171, 45, 32, 2],⟨areaIndex (4,7,9),true,(122769/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[131, 145, 162, 167, 35, 175, 30],⟨areaIndex (0,7,8),true,(32003/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[132, 146, 163, 168, 166, 150, 4],⟨areaIndex (4,7,8),true,(3987/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[132, 145, 39, 167, 169, 40, 25],⟨areaIndex (3,7,8),true,(30497/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[9, 41, 159, 161, 185, 37, 34],⟨areaIndex (0,1,7),true,(34791/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[10, 42, 160, 162, 13, 172, 32],⟨areaIndex (1,5,7),true,(43617/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[11, 43, 161, 163, 37, 15],⟨areaIndex (2,5,7),true,(146089/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(146089/1000000)⟩, ⟨areaIndex (1,5,7),true,(43617/125000)⟩, ⟨areaIndex (0,1,7),true,(34791/250000)⟩,
   ⟨areaIndex (3,7,8),true,(30497/250000)⟩, ⟨areaIndex (4,7,8),true,(3987/40000)⟩, ⟨areaIndex (0,7,8),true,(32003/250000)⟩,
   ⟨areaIndex (4,7,9),true,(122769/1000000)⟩, ⟨areaIndex (2,8,9),false,(591569/1000000)⟩, ⟨areaIndex (1,2,7),true,(117879/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(17941/125000)⟩, ⟨areaIndex (2,7,8),true,(25589/250000)⟩, ⟨areaIndex (0,8,9),false,(638523/1000000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[12, 44, 162, 164, 109, 157],⟨areaIndex (3,5,7),false,(39939/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[13, 45, 163, 165, 14, 15],⟨areaIndex (4,5,7),false,(535999/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[9, 148, 160, 12, 34, 157, 156],⟨areaIndex (3,4,7),true,(127559/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[2, 150, 6, 155, 177, 4],⟨areaIndex (1,5,8),true,(17373/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[3, 151, 7, 156, 42, 4],⟨areaIndex (2,5,8),true,(7709/62500)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[3, 152, 9, 154, 42, 190, 7],⟨areaIndex (0,1,8),true,(8827/62500)⟩⟩,
   .support 22 ⟨areaIndex (0,1,4), areaIndex (0,3,4), areaIndex (0,1,3), (1156/625)⟩ [43, 147] ⟨areaIndex (0,1,3),true,(38819/200000)⟩, .regular ⟨.polynomial 23,[11, 153],⟨areaIndex (0,4,9),true,(27981/40000)⟩⟩,
   .regular ⟨.polynomial 24,[18, 155],⟨areaIndex (2,3,5),true,(351103/500000)⟩⟩, .regular ⟨.polynomial 25,[3, 189, 180],⟨areaIndex (0,1,4),true,(5113/15625)⟩⟩,
   .regular ⟨.polynomial 26,[15, 188, 156],⟨areaIndex (0,8,9),true,(78503/250000)⟩⟩, .regular ⟨.polynomial 27,[19, 184, 175],⟨areaIndex (1,2,3),true,(303879/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(303879/1000000)⟩, ⟨areaIndex (0,8,9),true,(78503/250000)⟩, ⟨areaIndex (0,1,4),true,(5113/15625)⟩,
   ⟨areaIndex (2,3,5),true,(351103/500000)⟩, ⟨areaIndex (0,4,9),true,(27981/40000)⟩, ⟨areaIndex (0,1,3),true,(38819/200000)⟩,
   ⟨areaIndex (0,1,8),true,(8827/62500)⟩, ⟨areaIndex (2,5,8),true,(7709/62500)⟩, ⟨areaIndex (1,5,8),true,(17373/125000)⟩,
   ⟨areaIndex (3,4,7),true,(127559/1000000)⟩, ⟨areaIndex (4,5,7),false,(535999/1000000)⟩, ⟨areaIndex (3,5,7),false,(39939/62500)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 28,[183, 8, 161],⟨areaIndex (1,4,5),true,(40623/125000)⟩⟩, .regular ⟨.polynomial 29,[32, 181, 19],⟨areaIndex (1,4,9),true,(25973/62500)⟩⟩,
   .regular ⟨.polynomial 30,[178, 176, 11],⟨areaIndex (2,3,4),true,(313559/1000000)⟩⟩, .regular ⟨.polynomial 31,[33, 10, 164],⟨areaIndex (2,4,5),true,(169503/500000)⟩⟩,
   .regular ⟨.polynomial 32,[178, 174, 22],⟨areaIndex (2,4,9),true,(308769/1000000)⟩⟩, .regular ⟨.polynomial 33,[169, 20, 164],⟨areaIndex (3,5,7),true,(76997/250000)⟩⟩,
   .regular ⟨.polynomial 34,[167, 22, 165],⟨areaIndex (4,5,7),true,(11427/40000)⟩⟩, .regular ⟨.polynomial 2,[207, 11, 9, 42, 162],⟨areaIndex (0,1,9),true,(2931/25000)⟩⟩,
   .regular ⟨.polynomial 4,[11, 182, 184, 4, 32],⟨areaIndex (2,5,7),true,(146313/1000000)⟩⟩, .regular ⟨.polynomial 5,[201, 7, 13, 192, 165],⟨areaIndex (4,8,9),true,(143571/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[13, 169, 1, 174, 21],⟨areaIndex (2,5,8),true,(3859/31250)⟩⟩, .regular ⟨.polynomial 8,[3, 6, 15, 198, 158],⟨areaIndex (0,2,9),true,(57959/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(57959/500000)⟩, ⟨areaIndex (2,5,8),true,(3859/31250)⟩, ⟨areaIndex (4,8,9),true,(143571/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(146313/1000000)⟩, ⟨areaIndex (0,1,9),true,(2931/25000)⟩, ⟨areaIndex (4,5,7),true,(11427/40000)⟩,
   ⟨areaIndex (3,5,7),true,(76997/250000)⟩, ⟨areaIndex (2,4,9),true,(308769/1000000)⟩, ⟨areaIndex (2,4,5),true,(169503/500000)⟩,
   ⟨areaIndex (2,3,4),true,(313559/1000000)⟩, ⟨areaIndex (1,4,9),true,(25973/62500)⟩, ⟨areaIndex (1,4,5),true,(40623/125000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 9,[16, 170, 202, 2, 35],⟨areaIndex (4,7,9),true,(24559/200000)⟩⟩, .regular ⟨.polynomial 35,[15, 183, 17, 33, 5, 187, 160],⟨areaIndex (0,2,7),true,(70861/500000)⟩⟩,
   .regular ⟨.polynomial 11,[16, 177, 18, 199, 6, 23, 161],⟨areaIndex (0,3,7),true,(31609/250000)⟩⟩, .regular ⟨.polynomial 12,[15, 8, 201, 189, 42, 24, 136],⟨areaIndex (1,4,7),true,(50137/250000)⟩⟩,
   .regular ⟨.polynomial 13,[16, 177, 19, 199, 43, 183, 166],⟨areaIndex (2,4,8),true,(123007/1000000)⟩⟩, .regular ⟨.polynomial 16,[1, 197, 4],⟨areaIndex (1,4,9),true,(416343/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[1, 7, 179],⟨areaIndex (2,4,5),true,(67899/200000)⟩⟩, .regular ⟨.polynomial 20,[19],⟨areaIndex (1,2,5),true,(303879/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[23],⟨areaIndex (3,4,5),false,(148897/500000)⟩⟩, .regular ⟨.polynomial 36,[18],⟨areaIndex (2,4,5),false,(686441/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[3],⟨areaIndex (2,3,4),false,(132101/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[179, 206, 215, 29, 15, 174],⟨areaIndex (0,8,9),false,(319201/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,8,9),false,(319201/500000)⟩, ⟨areaIndex (2,3,4),false,(132101/200000)⟩, ⟨areaIndex (2,4,5),false,(686441/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(148897/500000)⟩, ⟨areaIndex (1,2,5),true,(303879/1000000)⟩, ⟨areaIndex (2,4,5),true,(67899/200000)⟩,
   ⟨areaIndex (1,4,9),true,(416343/1000000)⟩, ⟨areaIndex (2,4,8),true,(123007/1000000)⟩, ⟨areaIndex (1,4,7),true,(50137/250000)⟩,
   ⟨areaIndex (0,3,7),true,(31609/250000)⟩, ⟨areaIndex (0,2,7),true,(70861/500000)⟩, ⟨areaIndex (4,7,9),true,(24559/200000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 8,2,7, false⟩,[180, 207, 216, 30, 10, 44, 198],⟨areaIndex (2,7,8),true,(25619/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[181, 208, 217, 31, 29, 7],⟨areaIndex (4,8,9),true,(143671/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[178, 189, 216, 11, 226, 26, 213],⟨areaIndex (1,2,7),true,(23583/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,2,9, true⟩,[178, 1, 28, 219, 181, 171],⟨areaIndex (2,8,9),false,(147887/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,4,9, true⟩,[4, 186, 218, 45, 32, 2],⟨areaIndex (4,7,9),true,(122833/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[178, 192, 209, 214, 35, 222, 30],⟨areaIndex (0,7,8),true,(12857/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[179, 193, 210, 215, 213, 197, 4],⟨areaIndex (4,7,8),true,(49847/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[179, 192, 39, 214, 216, 40, 25],⟨areaIndex (3,7,8),true,(122307/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[9, 41, 206, 208, 232, 37, 34],⟨areaIndex (0,1,7),true,(70107/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[10, 42, 207, 209, 13, 219, 32],⟨areaIndex (1,5,7),true,(174699/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[11, 43, 208, 210, 37, 15],⟨areaIndex (2,5,7),true,(9167/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[12, 44, 209, 211, 156, 204],⟨areaIndex (3,5,7),false,(159623/250000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(159623/250000)⟩, ⟨areaIndex (2,5,7),true,(9167/62500)⟩, ⟨areaIndex (1,5,7),true,(174699/500000)⟩,
   ⟨areaIndex (0,1,7),true,(70107/500000)⟩, ⟨areaIndex (3,7,8),true,(122307/1000000)⟩, ⟨areaIndex (4,7,8),true,(49847/500000)⟩,
   ⟨areaIndex (0,7,8),true,(12857/100000)⟩, ⟨areaIndex (4,7,9),true,(122833/1000000)⟩, ⟨areaIndex (2,8,9),false,(147887/250000)⟩,
   ⟨areaIndex (1,2,7),true,(23583/200000)⟩, ⟨areaIndex (4,8,9),true,(143671/1000000)⟩, ⟨areaIndex (2,7,8),true,(25619/250000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[13, 45, 210, 212, 14, 15],⟨areaIndex (4,5,7),false,(133767/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[9, 195, 207, 12, 34, 204, 203],⟨areaIndex (3,4,7),true,(5107/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[2, 197, 6, 202, 224, 4],⟨areaIndex (1,5,8),true,(4349/31250)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[3, 198, 7, 203, 42, 4],⟨areaIndex (2,5,8),true,(123643/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[3, 199, 9, 201, 42, 237, 7],⟨areaIndex (0,1,8),true,(70959/500000)⟩⟩, .support 22 ⟨areaIndex (0,1,4), areaIndex (0,3,4), areaIndex (0,1,3), (1156/625)⟩ [43, 194] ⟨areaIndex (0,1,3),true,(97767/500000)⟩,
   .regular ⟨.polynomial 23,[11, 200],⟨areaIndex (0,4,9),true,(87443/125000)⟩⟩, .regular ⟨.polynomial 24,[18, 202],⟨areaIndex (2,3,5),true,(351163/500000)⟩⟩,
   .regular ⟨.polynomial 25,[3, 236, 227],⟨areaIndex (0,1,4),true,(163959/500000)⟩⟩, .regular ⟨.polynomial 26,[15, 235, 203],⟨areaIndex (0,8,9),true,(31457/100000)⟩⟩,
   .regular ⟨.polynomial 27,[19, 231, 222],⟨areaIndex (1,2,3),true,(60783/200000)⟩⟩, .regular ⟨.polynomial 28,[230, 8, 208],⟨areaIndex (1,4,5),true,(20323/62500)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(20323/62500)⟩, ⟨areaIndex (1,2,3),true,(60783/200000)⟩, ⟨areaIndex (0,8,9),true,(31457/100000)⟩,
   ⟨areaIndex (0,1,4),true,(163959/500000)⟩, ⟨areaIndex (2,3,5),true,(351163/500000)⟩, ⟨areaIndex (0,4,9),true,(87443/125000)⟩,
   ⟨areaIndex (0,1,3),true,(97767/500000)⟩, ⟨areaIndex (0,1,8),true,(70959/500000)⟩, ⟨areaIndex (2,5,8),true,(123643/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(4349/31250)⟩, ⟨areaIndex (3,4,7),true,(5107/40000)⟩, ⟨areaIndex (4,5,7),false,(133767/250000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 29,[32, 228, 19],⟨areaIndex (1,4,9),true,(416381/1000000)⟩⟩, .regular ⟨.polynomial 30,[225, 223, 11],⟨areaIndex (2,3,4),true,(12547/40000)⟩⟩,
   .regular ⟨.polynomial 31,[33, 10, 211],⟨areaIndex (2,4,5),true,(6793/20000)⟩⟩, .regular ⟨.polynomial 32,[225, 221, 22],⟨areaIndex (2,4,9),true,(308833/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[216, 20, 211],⟨areaIndex (3,5,7),true,(308307/1000000)⟩⟩, .regular ⟨.polynomial 34,[214, 22, 212],⟨areaIndex (4,5,7),true,(142847/500000)⟩⟩,
   .regular ⟨.polynomial 2,[254, 11, 9, 42, 209],⟨areaIndex (0,1,9),true,(117481/1000000)⟩⟩, .regular ⟨.polynomial 4,[11, 229, 231, 4, 32],⟨areaIndex (2,5,7),true,(146711/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[248, 7, 13, 239, 212],⟨areaIndex (4,8,9),true,(71839/500000)⟩⟩, .regular ⟨.polynomial 6,[13, 216, 1, 221, 21],⟨areaIndex (2,5,8),true,(123667/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[3, 6, 15, 245, 205],⟨areaIndex (0,2,9),true,(58007/500000)⟩⟩, .regular ⟨.polynomial 9,[16, 217, 249, 2, 35],⟨areaIndex (4,7,9),true,(122837/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(122837/1000000)⟩, ⟨areaIndex (0,2,9),true,(58007/500000)⟩, ⟨areaIndex (2,5,8),true,(123667/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(71839/500000)⟩, ⟨areaIndex (2,5,7),true,(146711/1000000)⟩, ⟨areaIndex (0,1,9),true,(117481/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(142847/500000)⟩, ⟨areaIndex (3,5,7),true,(308307/1000000)⟩, ⟨areaIndex (2,4,9),true,(308833/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(6793/20000)⟩, ⟨areaIndex (2,3,4),true,(12547/40000)⟩, ⟨areaIndex (1,4,9),true,(416381/1000000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 35,[15, 230, 17, 33, 5, 234, 207],⟨areaIndex (0,2,7),true,(35463/250000)⟩⟩, .regular ⟨.polynomial 11,[16, 224, 18, 246, 6, 23, 208],⟨areaIndex (0,3,7),true,(63281/500000)⟩⟩,
   .regular ⟨.polynomial 12,[15, 8, 248, 236, 42, 24, 183],⟨areaIndex (1,4,7),true,(25081/125000)⟩⟩, .regular ⟨.polynomial 13,[16, 224, 19, 246, 43, 230, 213],⟨areaIndex (2,4,8),true,(2461/20000)⟩⟩,
   .regular ⟨.polynomial 16,[1, 244, 4],⟨areaIndex (1,4,9),true,(83297/200000)⟩⟩, .regular ⟨.polynomial 17,[1, 7, 226],⟨areaIndex (2,4,5),true,(339717/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[19],⟨areaIndex (1,2,5),true,(60783/200000)⟩⟩, .regular ⟨.polynomial 21,[23],⟨areaIndex (3,4,5),false,(148837/500000)⟩⟩,
   .regular ⟨.polynomial 36,[18],⟨areaIndex (2,4,5),false,(27453/40000)⟩⟩, .regular ⟨.polynomial 36,[3],⟨areaIndex (2,3,4),false,(660283/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[226, 253, 262, 29, 15, 221],⟨areaIndex (0,8,9),false,(638371/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,7, false⟩,[227, 254, 263, 30, 10, 44, 245],⟨areaIndex (2,7,8),true,(102497/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(102497/1000000)⟩, ⟨areaIndex (0,8,9),false,(638371/1000000)⟩, ⟨areaIndex (2,3,4),false,(660283/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(27453/40000)⟩, ⟨areaIndex (3,4,5),false,(148837/500000)⟩, ⟨areaIndex (1,2,5),true,(60783/200000)⟩,
   ⟨areaIndex (2,4,5),true,(339717/1000000)⟩, ⟨areaIndex (1,4,9),true,(83297/200000)⟩, ⟨areaIndex (2,4,8),true,(2461/20000)⟩,
   ⟨areaIndex (1,4,7),true,(25081/125000)⟩, ⟨areaIndex (0,3,7),true,(63281/500000)⟩, ⟨areaIndex (0,2,7),true,(35463/250000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[228, 255, 264, 31, 29, 7],⟨areaIndex (4,8,9),true,(143691/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[225, 236, 263, 11, 273, 26, 260],⟨areaIndex (1,2,7),true,(117919/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,2,9, true⟩,[225, 1, 28, 266, 228, 218],⟨areaIndex (2,8,9),false,(295771/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,4,9, true⟩,[4, 233, 265, 45, 32, 2],⟨areaIndex (4,7,9),true,(24569/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[225, 239, 256, 261, 35, 269, 30],⟨areaIndex (0,7,8),true,(25747/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[226, 240, 257, 262, 260, 244, 4],⟨areaIndex (4,7,8),true,(6231/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[226, 239, 39, 261, 263, 40, 25],⟨areaIndex (3,7,8),true,(122369/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[9, 41, 253, 255, 279, 37, 34],⟨areaIndex (0,1,7),true,(140529/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[10, 42, 254, 256, 13, 266, 32],⟨areaIndex (1,5,7),true,(69893/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[11, 43, 255, 257, 37, 15],⟨areaIndex (2,5,7),true,(14677/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[12, 44, 256, 258, 203, 251],⟨areaIndex (3,5,7),false,(319201/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[13, 45, 257, 259, 14, 15],⟨areaIndex (4,5,7),false,(534917/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(534917/1000000)⟩, ⟨areaIndex (3,5,7),false,(319201/500000)⟩, ⟨areaIndex (2,5,7),true,(14677/100000)⟩,
   ⟨areaIndex (1,5,7),true,(69893/200000)⟩, ⟨areaIndex (0,1,7),true,(140529/1000000)⟩, ⟨areaIndex (3,7,8),true,(122369/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(6231/62500)⟩, ⟨areaIndex (0,7,8),true,(25747/200000)⟩, ⟨areaIndex (4,7,9),true,(24569/200000)⟩,
   ⟨areaIndex (2,8,9),false,(295771/500000)⟩, ⟨areaIndex (1,2,7),true,(117919/1000000)⟩, ⟨areaIndex (4,8,9),true,(143691/1000000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[9, 242, 254, 12, 34, 251, 250],⟨areaIndex (3,4,7),true,(127693/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[2, 244, 6, 249, 271, 4],⟨areaIndex (1,5,8),true,(139197/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[3, 245, 7, 250, 42, 4],⟨areaIndex (2,5,8),true,(123693/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[3, 246, 9, 248, 42, 284, 7],⟨areaIndex (0,1,8),true,(28421/200000)⟩⟩,
   .support 22 ⟨areaIndex (0,1,4), areaIndex (0,3,4), areaIndex (0,1,3), (1156/625)⟩ [43, 241] ⟨areaIndex (0,1,3),true,(24493/125000)⟩, .regular ⟨.polynomial 23,[11, 247],⟨areaIndex (0,4,9),true,(349773/500000)⟩⟩,
   .regular ⟨.polynomial 24,[18, 249],⟨areaIndex (2,3,5),true,(702347/1000000)⟩⟩, .regular ⟨.polynomial 25,[3, 283, 274],⟨areaIndex (0,1,4),true,(65621/200000)⟩⟩,
   .regular ⟨.polynomial 26,[15, 282, 250],⟨areaIndex (0,8,9),true,(62947/200000)⟩⟩, .regular ⟨.polynomial 27,[19, 278, 269],⟨areaIndex (1,2,3),true,(303919/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[277, 8, 255],⟨areaIndex (1,4,5),true,(325197/1000000)⟩⟩, .regular ⟨.polynomial 30,[271, 269, 10],⟨areaIndex (2,3,4),true,(313693/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(313693/1000000)⟩, ⟨areaIndex (1,4,5),true,(325197/1000000)⟩, ⟨areaIndex (1,2,3),true,(303919/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(62947/200000)⟩, ⟨areaIndex (0,1,4),true,(65621/200000)⟩, ⟨areaIndex (2,3,5),true,(702347/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(349773/500000)⟩, ⟨areaIndex (0,1,3),true,(24493/125000)⟩, ⟨areaIndex (0,1,8),true,(28421/200000)⟩,
   ⟨areaIndex (2,5,8),true,(123693/1000000)⟩, ⟨areaIndex (1,5,8),true,(139197/1000000)⟩, ⟨areaIndex (3,4,7),true,(127693/1000000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 31,[32, 9, 257],⟨areaIndex (2,4,5),true,(339743/1000000)⟩⟩, .regular ⟨.polynomial 32,[271, 267, 21],⟨areaIndex (2,4,9),true,(61769/200000)⟩⟩,
   .regular ⟨.polynomial 33,[262, 19, 257],⟨areaIndex (3,5,7),true,(308369/1000000)⟩⟩, .regular ⟨.polynomial 34,[260, 21, 258],⟨areaIndex (4,5,7),true,(4464/15625)⟩⟩,
   .regular ⟨.polynomial 2,[300, 10, 8, 41, 255],⟨areaIndex (0,1,9),true,(58771/500000)⟩⟩, .regular ⟨.polynomial 4,[10, 275, 277, 4, 31],⟨areaIndex (2,5,7),true,(146777/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[11, 261, 0, 266, 19],⟨areaIndex (2,5,8),true,(123697/1000000)⟩⟩, .regular ⟨.polynomial 8,[2, 5, 13, 290, 250],⟨areaIndex (0,2,9),true,(58019/500000)⟩⟩,
   .regular ⟨.polynomial 35,[12, 274, 14, 30, 3, 278, 251],⟨areaIndex (0,2,7),true,(70941/500000)⟩⟩, .regular ⟨.polynomial 11,[13, 268, 15, 290, 4, 20, 252],⟨areaIndex (0,3,7),true,(63297/500000)⟩⟩,
   .regular ⟨.polynomial 12,[12, 6, 292, 280, 39, 21, 227],⟨areaIndex (1,4,7),true,(200661/1000000)⟩⟩, .regular ⟨.polynomial 13,[13, 268, 16, 290, 40, 274, 257],⟨areaIndex (2,4,8),true,(7691/62500)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(7691/62500)⟩, ⟨areaIndex (1,4,7),true,(200661/1000000)⟩, ⟨areaIndex (0,3,7),true,(63297/500000)⟩,
   ⟨areaIndex (0,2,7),true,(70941/500000)⟩, ⟨areaIndex (0,2,9),true,(58019/500000)⟩, ⟨areaIndex (2,5,8),true,(123697/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(146777/1000000)⟩, ⟨areaIndex (0,1,9),true,(58771/500000)⟩, ⟨areaIndex (4,5,7),true,(4464/15625)⟩,
   ⟨areaIndex (3,5,7),true,(308369/1000000)⟩, ⟨areaIndex (2,4,9),true,(61769/200000)⟩, ⟨areaIndex (2,4,5),true,(339743/1000000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 16,[1, 288, 32],⟨areaIndex (1,4,9),true,(208253/500000)⟩⟩, .regular ⟨.polynomial 17,[1, 6, 270],⟨areaIndex (2,4,5),true,(339753/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[16],⟨areaIndex (1,2,5),true,(303919/1000000)⟩⟩, .regular ⟨.polynomial 21,[20],⟨areaIndex (3,4,5),false,(297653/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[16],⟨areaIndex (2,4,5),false,(686307/1000000)⟩⟩, .regular ⟨.polynomial 36,[3],⟨areaIndex (2,3,4),false,(660247/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[270, 297, 306, 26, 13, 265],⟨areaIndex (0,8,9),false,(638363/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,7, false⟩,[271, 298, 307, 27, 10, 41, 289],⟨areaIndex (2,7,8),true,(51251/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[272, 299, 308, 28, 26, 7],⟨areaIndex (4,8,9),true,(71847/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[269, 280, 307, 11, 317, 23, 304],⟨areaIndex (1,2,7),true,(737/6250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,2,9, true⟩,[269, 1, 25, 310, 272, 262],⟨areaIndex (2,8,9),false,(29577/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,4,9, true⟩,[4, 277, 309, 42, 29, 2],⟨areaIndex (4,7,9),true,(122847/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(122847/1000000)⟩, ⟨areaIndex (2,8,9),false,(29577/50000)⟩, ⟨areaIndex (1,2,7),true,(737/6250)⟩,
   ⟨areaIndex (4,8,9),true,(71847/500000)⟩, ⟨areaIndex (2,7,8),true,(51251/500000)⟩, ⟨areaIndex (0,8,9),false,(638363/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(660247/1000000)⟩, ⟨areaIndex (2,4,5),false,(686307/1000000)⟩, ⟨areaIndex (3,4,5),false,(297653/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(303919/1000000)⟩, ⟨areaIndex (2,4,5),true,(339753/1000000)⟩, ⟨areaIndex (1,4,9),true,(208253/500000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[269, 283, 300, 305, 32, 313, 27],⟨areaIndex (0,7,8),true,(128781/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[270, 284, 301, 306, 304, 288, 4],⟨areaIndex (4,7,8),true,(99697/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[270, 283, 36, 305, 307, 37, 23],⟨areaIndex (3,7,8),true,(6119/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[9, 38, 297, 299, 323, 34, 31],⟨areaIndex (0,1,7),true,(17577/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[10, 39, 298, 300, 13, 310, 29],⟨areaIndex (1,5,7),true,(174737/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[11, 40, 299, 301, 34, 15],⟨areaIndex (2,5,7),true,(73393/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[12, 41, 300, 302, 247, 295],⟨areaIndex (3,5,7),false,(638387/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[13, 42, 301, 303, 14, 15],⟨areaIndex (4,5,7),false,(133723/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[9, 286, 298, 12, 32, 295, 294],⟨areaIndex (3,4,7),true,(7981/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[2, 288, 6, 293, 315, 4],⟨areaIndex (1,5,8),true,(69601/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[3, 289, 7, 294, 39, 4],⟨areaIndex (2,5,8),true,(123701/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[3, 290, 9, 292, 39, 328, 7],⟨areaIndex (0,1,8),true,(28431/200000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(28431/200000)⟩, ⟨areaIndex (2,5,8),true,(123701/1000000)⟩, ⟨areaIndex (1,5,8),true,(69601/500000)⟩,
   ⟨areaIndex (3,4,7),true,(7981/62500)⟩, ⟨areaIndex (4,5,7),false,(133723/250000)⟩, ⟨areaIndex (3,5,7),false,(638387/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(73393/500000)⟩, ⟨areaIndex (1,5,7),true,(174737/500000)⟩, ⟨areaIndex (0,1,7),true,(17577/125000)⟩,
   ⟨areaIndex (3,7,8),true,(6119/50000)⟩, ⟨areaIndex (4,7,8),true,(99697/1000000)⟩, ⟨areaIndex (0,7,8),true,(128781/1000000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.support 22 ⟨areaIndex (0,1,4), areaIndex (0,3,4), areaIndex (0,1,3), (1156/625)⟩ [40, 285] ⟨areaIndex (0,1,3),true,(24507/125000)⟩, .regular ⟨.polynomial 23,[11, 291],⟨areaIndex (0,4,9),true,(699547/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[18, 293],⟨areaIndex (2,3,5),true,(43897/62500)⟩⟩, .regular ⟨.polynomial 25,[3, 327, 318],⟨areaIndex (0,1,4),true,(65631/200000)⟩⟩,
   .regular ⟨.polynomial 26,[15, 326, 294],⟨areaIndex (0,8,9),true,(314781/1000000)⟩⟩, .regular ⟨.polynomial 27,[19, 322, 313],⟨areaIndex (1,2,3),true,(3799/12500)⟩⟩,
   .regular ⟨.polynomial 29,[31, 318, 18],⟨areaIndex (1,4,9),true,(104127/250000)⟩⟩, .regular ⟨.polynomial 30,[315, 313, 10],⟨areaIndex (2,3,4),true,(9803/31250)⟩⟩,
   .regular ⟨.polynomial 31,[32, 9, 301],⟨areaIndex (2,4,5),true,(339757/1000000)⟩⟩, .regular ⟨.polynomial 32,[315, 311, 21],⟨areaIndex (2,4,9),true,(308847/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[306, 19, 301],⟨areaIndex (3,5,7),true,(15419/50000)⟩⟩, .regular ⟨.polynomial 2,[343, 9, 7, 39, 298],⟨areaIndex (0,1,9),true,(117557/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(117557/1000000)⟩, ⟨areaIndex (3,5,7),true,(15419/50000)⟩, ⟨areaIndex (2,4,9),true,(308847/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(339757/1000000)⟩, ⟨areaIndex (2,3,4),true,(9803/31250)⟩, ⟨areaIndex (1,4,9),true,(104127/250000)⟩,
   ⟨areaIndex (1,2,3),true,(3799/12500)⟩, ⟨areaIndex (0,8,9),true,(314781/1000000)⟩, ⟨areaIndex (0,1,4),true,(65631/200000)⟩,
   ⟨areaIndex (2,3,5),true,(43897/62500)⟩, ⟨areaIndex (0,4,9),true,(699547/1000000)⟩, ⟨areaIndex (0,1,3),true,(24507/125000)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 4,[9, 318, 320, 3, 30],⟨areaIndex (2,5,7),true,(146787/1000000)⟩⟩, .regular ⟨.polynomial 5,[337, 6, 11, 328, 301],⟨areaIndex (4,8,9),true,(28739/200000)⟩⟩,
   .regular ⟨.polynomial 6,[11, 305, 1, 310, 19],⟨areaIndex (2,5,8),true,(61851/500000)⟩⟩, .regular ⟨.polynomial 8,[3, 5, 13, 334, 294],⟨areaIndex (0,2,9),true,(116043/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[12, 318, 14, 30, 4, 322, 295],⟨areaIndex (0,2,7),true,(141889/1000000)⟩⟩, .regular ⟨.polynomial 13,[11, 310, 14, 332, 38, 316, 299],⟨areaIndex (2,4,8),true,(123057/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[0, 3, 311],⟨areaIndex (2,4,5),true,(339759/1000000)⟩⟩, .regular ⟨.polynomial 21,[16],⟨areaIndex (3,4,5),false,(18603/62500)⟩⟩,
   .regular ⟨.polynomial 36,[12],⟨areaIndex (2,4,5),false,(21447/31250)⟩⟩, .regular ⟨.polynomial 36,[2],⟨areaIndex (2,3,4),false,(660241/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,7, false⟩,[310, 337, 346, 22, 5, 36, 328],⟨areaIndex (2,7,8),true,(102503/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,2,9, true⟩,[306, 9, 18, 347, 309, 299],⟨areaIndex (2,8,9),false,(591539/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (2,8,9),false,(591539/1000000)⟩, ⟨areaIndex (2,7,8),true,(102503/1000000)⟩, ⟨areaIndex (2,3,4),false,(660241/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(21447/31250)⟩, ⟨areaIndex (3,4,5),false,(18603/62500)⟩, ⟨areaIndex (2,4,5),true,(339759/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(123057/1000000)⟩, ⟨areaIndex (0,2,7),true,(141889/1000000)⟩, ⟨areaIndex (0,2,9),true,(116043/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(61851/500000)⟩, ⟨areaIndex (4,8,9),true,(28739/200000)⟩, ⟨areaIndex (2,5,7),true,(146787/1000000)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[305, 319, 336, 341, 24, 349, 19],⟨areaIndex (0,7,8),true,(64397/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[305, 318, 27, 340, 19, 17, 22],⟨areaIndex (2,3,8),true,(174661/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[306, 319, 28, 341, 343, 29, 15],⟨areaIndex (3,7,8),true,(122381/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[5, 30, 333, 335, 359, 26, 23],⟨areaIndex (0,1,7),true,(140639/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[6, 31, 334, 336, 25, 9],⟨areaIndex (2,5,7),true,(146789/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[7, 32, 335, 337, 282, 330],⟨areaIndex (3,5,7),false,(127677/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[8, 33, 336, 338, 9, 10],⟨areaIndex (4,5,7),false,(66861/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[7, 321, 333, 8, 23, 330, 329],⟨areaIndex (3,4,7),true,(127697/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[1, 323, 42, 325, 28, 361, 4],⟨areaIndex (0,1,8),true,(17771/125000)⟩⟩, .support 22 ⟨areaIndex (0,1,4), areaIndex (0,3,4), areaIndex (0,1,3), (1156/625)⟩ [29, 318] ⟨areaIndex (0,1,3),true,(98043/500000)⟩,
   .regular ⟨.polynomial 24,[11, 325],⟨areaIndex (2,3,5),true,(702353/1000000)⟩⟩, .regular ⟨.polynomial 25,[2, 359, 350],⟨areaIndex (0,1,4),true,(41021/125000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(41021/125000)⟩, ⟨areaIndex (2,3,5),true,(702353/1000000)⟩, ⟨areaIndex (0,1,3),true,(98043/500000)⟩,
   ⟨areaIndex (0,1,8),true,(17771/125000)⟩, ⟨areaIndex (3,4,7),true,(127697/1000000)⟩, ⟨areaIndex (4,5,7),false,(66861/125000)⟩,
   ⟨areaIndex (3,5,7),false,(127677/200000)⟩, ⟨areaIndex (2,5,7),true,(146789/1000000)⟩, ⟨areaIndex (0,1,7),true,(140639/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(122381/1000000)⟩, ⟨areaIndex (2,3,8),true,(174661/500000)⟩, ⟨areaIndex (0,7,8),true,(64397/500000)⟩] ++ state24

theorem steps25_checked : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 26,[11, 358, 326],⟨areaIndex (0,8,9),true,(157397/500000)⟩⟩, .regular ⟨.polynomial 30,[345, 343, 5],⟨areaIndex (2,3,4),true,(313697/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[334, 11, 329],⟨areaIndex (3,5,7),true,(308381/1000000)⟩⟩, .regular ⟨.polynomial 2,[371, 37, 3, 23, 326],⟨areaIndex (0,1,9),true,(117561/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[5, 331, 11, 336, 10],⟨areaIndex (2,5,8),true,(123703/1000000)⟩⟩, .regular ⟨.polynomial 11,[5, 336, 39, 358, 1, 9, 320],⟨areaIndex (0,3,7),true,(31651/250000)⟩⟩,
   .regular ⟨.polynomial 37,[0, 364, 337],⟨areaIndex (0,3,9),true,(78151/250000)⟩⟩, .regular ⟨.polynomial 17,[25, 2, 336],⟨areaIndex (2,4,5),true,(4247/12500)⟩⟩,
   .regular ⟨.polynomial 21,[9],⟨areaIndex (3,4,5),false,(297647/1000000)⟩⟩, .regular ⟨.polynomial 36,[7],⟨areaIndex (2,4,5),false,(686303/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[2],⟨areaIndex (2,3,4),false,(8253/12500)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[328, 342, 359, 364, 14, 372, 10],⟨areaIndex (0,7,8),true,(128797/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(128797/1000000)⟩, ⟨areaIndex (2,3,4),false,(8253/12500)⟩, ⟨areaIndex (2,4,5),false,(686303/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(297647/1000000)⟩, ⟨areaIndex (2,4,5),true,(4247/12500)⟩, ⟨areaIndex (0,3,9),true,(78151/250000)⟩,
   ⟨areaIndex (0,3,7),true,(31651/250000)⟩, ⟨areaIndex (2,5,8),true,(123703/1000000)⟩, ⟨areaIndex (0,1,9),true,(117561/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(308381/1000000)⟩, ⟨areaIndex (2,3,4),true,(313697/1000000)⟩, ⟨areaIndex (0,8,9),true,(157397/500000)⟩] ++ state25

theorem steps26_checked : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[328, 341, 50, 363, 365, 16, 9],⟨areaIndex (3,7,8),true,(61191/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[2, 17, 355, 357, 381, 15, 13],⟨areaIndex (0,1,7),true,(28129/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[3, 18, 356, 358, 4, 5],⟨areaIndex (4,5,7),false,(534887/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[0, 342, 61, 344, 15, 380, 1],⟨areaIndex (0,1,8),true,(35543/250000)⟩⟩,
   .support 22 ⟨areaIndex (0,1,4), areaIndex (0,3,4), areaIndex (0,1,3), (1156/625)⟩ [16, 337] ⟨areaIndex (0,1,3),true,(98047/500000)⟩, .regular ⟨.polynomial 25,[1, 377, 368],⟨areaIndex (0,1,4),true,(82043/250000)⟩⟩,
   .regular ⟨.polynomial 26,[6, 376, 344],⟨areaIndex (0,8,9),true,(314797/1000000)⟩⟩, .regular ⟨.polynomial 33,[351, 6, 346],⟨areaIndex (3,5,7),true,(154191/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[337, 351, 368, 373, 4, 381, 1],⟨areaIndex (0,7,8),true,(64399/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[10, 25, 363, 365, 389, 4, 3],⟨areaIndex (0,1,7),true,(140647/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[7, 349, 68, 351, 4, 387, 0],⟨areaIndex (0,1,8),true,(142173/1000000)⟩⟩, .regular ⟨.polynomial 25,[0, 383, 374],⟨areaIndex (0,1,4),true,(328173/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(328173/1000000)⟩, ⟨areaIndex (0,1,8),true,(142173/1000000)⟩, ⟨areaIndex (0,1,7),true,(140647/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(64399/500000)⟩, ⟨areaIndex (3,5,7),true,(154191/500000)⟩, ⟨areaIndex (0,8,9),true,(314797/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(82043/250000)⟩, ⟨areaIndex (0,1,3),true,(98047/500000)⟩, ⟨areaIndex (0,1,8),true,(35543/250000)⟩,
   ⟨areaIndex (4,5,7),false,(534887/1000000)⟩, ⟨areaIndex (0,1,7),true,(28129/200000)⟩, ⟨areaIndex (3,7,8),true,(61191/500000)⟩] ++ state26

theorem steps27_checked : replayFast facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 26,[3, 382, 350],⟨areaIndex (0,8,9),true,(157399/500000)⟩⟩, .regular ⟨.polynomial 38,[1],⟨areaIndex (1,3,4),false,(671827/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (1,3,4),false,(671827/1000000)⟩, ⟨areaIndex (0,8,9),true,(157399/500000)⟩] ++ state27

theorem steps28_checked : replayFast facts clauses state27 steps28 = some state28 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(78151/250000)⟩, ⟨areaIndex (0,8,9),true,(157399/500000)⟩, ⟨areaIndex (1,3,4),false,(671827/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(313697/1000000)⟩, ⟨areaIndex (2,3,8),true,(174661/500000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (3,5,7),true,(154191/500000)⟩]

theorem exported_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : ∀ e ∈ exported, e.Holds (areaVars W) := by
  have hx := S.domain.area_vars
  have hr := clauses_hold S hbox hs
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
  have hb12 := replayFast_sound hs hx hr hb11 steps11_checked
  have hb13 := replayFast_sound hs hx hr hb12 steps12_checked
  have hb14 := replayFast_sound hs hx hr hb13 steps13_checked
  have hb15 := replayFast_sound hs hx hr hb14 steps14_checked
  have hb16 := replayFast_sound hs hx hr hb15 steps15_checked
  have hb17 := replayFast_sound hs hx hr hb16 steps16_checked
  have hb18 := replayFast_sound hs hx hr hb17 steps17_checked
  have hb19 := replayFast_sound hs hx hr hb18 steps18_checked
  have hb20 := replayFast_sound hs hx hr hb19 steps19_checked
  have hb21 := replayFast_sound hs hx hr hb20 steps20_checked
  have hb22 := replayFast_sound hs hx hr hb21 steps21_checked
  have hb23 := replayFast_sound hs hx hr hb22 steps22_checked
  have hb24 := replayFast_sound hs hx hr hb23 steps23_checked
  have hb25 := replayFast_sound hs hx hr hb24 steps24_checked
  have hb26 := replayFast_sound hs hx hr hb25 steps25_checked
  have hb27 := replayFast_sound hs hx hr hb26 steps26_checked
  have hb28 := replayFast_sound hs hx hr hb27 steps27_checked
  have hb29 := replayFast_sound hs hx hr hb28 steps28_checked
  have hsub : exported.all (state28.contains) = true := by decide +kernel
  intro e he
  exact hb29 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmmmppmpStage1
