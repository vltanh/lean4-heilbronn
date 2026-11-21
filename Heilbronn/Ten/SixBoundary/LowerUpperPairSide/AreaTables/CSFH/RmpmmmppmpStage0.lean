module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage CS_FH/rmpmmmppmp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmmmppmpStage0

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(721/1000)), ((21139/200000),(201211/500000)), ((440777/1000000),(881577/1000000)), ((606061/1000000),(907/1000)), ((21139/200000),(848847/1000000)), ((606061/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((89521/250000),(881851/1000000)), ((151981/1000000),(683183/1000000)), ((21133/200000),(193633/250000)), ((429139/1000000),(448587/500000)), ((71/100),(1)), ((119863/1000000),(297513/500000))]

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
  [⟨areaIndex (2,3,5),false,(959007739/1000000000)⟩, ⟨areaIndex (2,3,4),false,(431571187/500000000)⟩, ⟨areaIndex (1,4,9),false,(178861/200000)⟩,
   ⟨areaIndex (1,4,5),false,(848847/1000000)⟩, ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,3,4),false,(82874830239/100000000000)⟩,
   ⟨areaIndex (0,2,9),false,(332736779101/500000000000)⟩, ⟨areaIndex (0,2,4),false,(87765388401/100000000000)⟩, ⟨areaIndex (0,1,4),false,(28971777/40000000)⟩,
   ⟨areaIndex (0,1,3),false,(198962623/250000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(279/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,9),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩,
   ⟨areaIndex (1,8,9),true,(279/1000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,5,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,9),true,(279/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(279/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(606061/1000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,8,9),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(347/500)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(279/1000)⟩,
   ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(279/1000)⟩,
   ⟨areaIndex (0,1,3),true,(17125169761/100000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (959007739/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (431571187/500000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (848847/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (82874830239/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (87765388401/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (28971777/40000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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

def relation10 : Relation := .six 3 7 0 1 4 9

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 4 7 1 2 3 5

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 4 8 1 2 3 5

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .affine (0,1,4,8)

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (1,4,7,9)

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (2,4,5,8)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (2,4,7,9)

def clause16 : Clause := [(relation16.index facts true).getD []]

def terms17 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause17 : Clause := [(terms17.index facts).getD []]

theorem clause17_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause17).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms17 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms17,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms18 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause18 : Clause := [(terms18.index facts).getD []]

theorem clause18_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause18).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms18 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms18,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms19 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause19 : Clause := [(terms19.index facts).getD []]

theorem clause19_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause19).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms19 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms19,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms20 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause20 : Clause := [(terms20.index facts).getD []]

theorem clause20_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause20).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms20 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms20,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms21 : SignedPoly := [((-10137/20000),[]), ((-1),[(0,4,9)]), ((1),[(4,7,8)]), ((1),[(7,8,9)])]

def clause21 : Clause := [(terms21.index facts).getD []]

theorem clause21_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause21).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms21 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 0 9 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms21,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms22 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((-1),[(2,7,8)]), ((-1),[(5,7,8)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation23 : Relation := .fan (0,1,4) 8

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .fan (0,8,9) 7

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .fan (1,2,3) 7

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .fan (1,4,5) 8

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .fan (1,4,9) 7

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .fan (2,3,4) 7

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .fan (2,4,5) 8

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .fan (2,4,9) 7

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .fan (3,5,7) 8

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .fan (4,5,7) 8

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .six 0 8 1 2 3 5

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .six 2 7 0 1 4 9

def clause34 : Clause := [(relation34.index facts true).getD []]

def terms35 : SignedPoly := [((1),[(0,1,4),(0,3,4)]), ((-1156/625),[(0,1,4)]), ((1156/625),[(0,1,3)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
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
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms36 : SignedPoly := [((1),[]), ((-1),[(0,1,3)]), ((-1),[(0,3,4)])]

def clause36 : Clause := [(terms36.index facts).getD []]

theorem clause36_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause36).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms36 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms36,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms37 : SignedPoly := [((1),[]), ((-1),[(0,1,4)]), ((-1),[(1,3,4)])]

def clause37 : Clause := [(terms37.index facts).getD []]

theorem clause37_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause37).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms37 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms37,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37]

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
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   clause17_holds S hbox hs,
   clause18_holds S hs,
   clause19_holds S hs,
   clause20_holds S hs,
   clause21_holds S hs,
   clause22_holds S hs,
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   clause35_holds S hs,
   clause36_holds S hbox hs,
   clause37_holds S hbox hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[6, 48, 15],⟨areaIndex (0,8,9),false,(694137/1000000)⟩⟩, .regular ⟨.polynomial 0,[7, 49, 44],⟨areaIndex (4,8,9),false,(508137/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[2, 32, 28],⟨areaIndex (3,5,7),false,(48313/62500)⟩⟩, .regular ⟨.polynomial 2,[58, 50, 56, 54, 13],⟨areaIndex (0,1,9),true,(103103/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[59, 44, 56, 46, 16],⟨areaIndex (1,2,5),true,(1616/15625)⟩⟩, .regular ⟨.polynomial 4,[36, 33, 35, 34, 6],⟨areaIndex (2,5,7),true,(26209/250000)⟩⟩,
   .regular ⟨.polynomial 5,[54, 42, 53, 43, 17],⟨areaIndex (4,8,9),true,(62467/500000)⟩⟩, .regular ⟨.polynomial 6,[38, 21, 1, 26, 4],⟨areaIndex (2,5,8),true,(96107/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[56, 41, 51, 45, 6],⟨areaIndex (0,1,8),true,(51063/500000)⟩⟩, .regular ⟨.polynomial 8,[5, 36, 56, 50, 11],⟨areaIndex (0,2,9),true,(20867/200000)⟩⟩,
   .regular ⟨.polynomial 9,[57, 23, 54, 3, 9],⟨areaIndex (4,7,9),true,(2743/25000)⟩⟩, .regular ⟨.polynomial 10,[64, 29, 58, 50, 7, 34, 13],⟨areaIndex (0,3,7),true,(22381/200000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(22381/200000)⟩, ⟨areaIndex (4,7,9),true,(2743/25000)⟩, ⟨areaIndex (0,2,9),true,(20867/200000)⟩,
   ⟨areaIndex (0,1,8),true,(51063/500000)⟩, ⟨areaIndex (2,5,8),true,(96107/1000000)⟩, ⟨areaIndex (4,8,9),true,(62467/500000)⟩,
   ⟨areaIndex (2,5,7),true,(26209/250000)⟩, ⟨areaIndex (1,2,5),true,(1616/15625)⟩, ⟨areaIndex (0,1,9),true,(103103/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(48313/62500)⟩, ⟨areaIndex (4,8,9),false,(508137/1000000)⟩, ⟨areaIndex (0,8,9),false,(694137/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[54, 29, 52, 40, 7, 35, 12],⟨areaIndex (1,4,7),true,(14997/100000)⟩⟩, .regular ⟨.polynomial 12,[55, 29, 44, 50, 8, 35, 18],⟨areaIndex (2,4,8),true,(101101/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[5, 62, 51],⟨areaIndex (0,1,4),true,(144063/500000)⟩⟩, .regular ⟨.polynomial 14,[2, 49, 4],⟨areaIndex (1,4,9),true,(35269/100000)⟩⟩,
   .regular ⟨.polynomial 15,[2, 8, 32],⟨areaIndex (2,4,5),true,(9069/31250)⟩⟩, .regular ⟨.polynomial 16,[45, 42, 6],⟨areaIndex (2,4,9),true,(7393/25000)⟩⟩,
   .regular ⟨.polynomial 17,[1],⟨areaIndex (2,4,9),false,(22181/31250)⟩⟩, .regular ⟨.polynomial 17,[1],⟨areaIndex (2,4,5),false,(17607/25000)⟩⟩,
   .regular ⟨.polynomial 18,[62],⟨areaIndex (1,2,5),true,(279/1000)⟩⟩, .regular ⟨.polynomial 19,[45],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 19,[53],⟨areaIndex (3,4,5),false,(153/500)⟩⟩, .regular ⟨.polynomial 20,[6],⟨areaIndex (2,3,4),false,(22181/31250)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(22181/31250)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (1,2,5),true,(279/1000)⟩, ⟨areaIndex (2,4,5),false,(17607/25000)⟩, ⟨areaIndex (2,4,9),false,(22181/31250)⟩,
   ⟨areaIndex (2,4,9),true,(7393/25000)⟩, ⟨areaIndex (2,4,5),true,(9069/31250)⟩, ⟨areaIndex (1,4,9),true,(35269/100000)⟩,
   ⟨areaIndex (0,1,4),true,(144063/500000)⟩, ⟨areaIndex (2,4,8),true,(101101/1000000)⟩, ⟨areaIndex (1,4,7),true,(14997/100000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[35, 61, 72, 15, 20, 30],⟨areaIndex (0,8,9),false,(320439/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[36, 62, 73, 16, 72, 9],⟨areaIndex (4,8,9),true,(26879/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[33, 44, 70, 14, 81, 68, 67],⟨areaIndex (1,2,7),true,(4599/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,0,1, false⟩,[33, 1, 70, 75, 12, 23],⟨areaIndex (0,1,8),true,(102229/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,2,9, true⟩,[34, 2, 71, 76, 37, 9],⟨areaIndex (2,8,9),false,(25121/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[4, 42, 73, 74, 79, 51, 50],⟨areaIndex (3,4,7),true,(119991/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,4,9, true⟩,[5, 43, 74, 75, 77, 4],⟨areaIndex (4,7,9),true,(120211/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[35, 49, 65, 70, 3, 80, 74],⟨areaIndex (0,7,8),true,(14849/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[36, 50, 66, 71, 69, 54, 6],⟨areaIndex (4,7,8),true,(24617/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[36, 49, 68, 70, 6, 61, 27],⟨areaIndex (2,7,8),true,(1511/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[37, 50, 69, 71, 73, 4, 54],⟨areaIndex (3,7,8),true,(23267/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[11, 5, 63, 65, 90, 89, 20],⟨areaIndex (0,1,7),true,(128819/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(128819/1000000)⟩, ⟨areaIndex (3,7,8),true,(23267/200000)⟩, ⟨areaIndex (2,7,8),true,(1511/15625)⟩,
   ⟨areaIndex (4,7,8),true,(24617/250000)⟩, ⟨areaIndex (0,7,8),true,(14849/125000)⟩, ⟨areaIndex (4,7,9),true,(120211/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(119991/1000000)⟩, ⟨areaIndex (2,8,9),false,(25121/40000)⟩, ⟨areaIndex (0,1,8),true,(102229/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(4599/40000)⟩, ⟨areaIndex (4,8,9),true,(26879/200000)⟩, ⟨areaIndex (0,8,9),false,(320439/500000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[12, 6, 64, 66, 15, 76, 74],⟨areaIndex (1,5,7),true,(80463/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[13, 7, 65, 67, 68, 20],⟨areaIndex (2,5,7),true,(25791/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[14, 8, 66, 68, 16, 62],⟨areaIndex (3,5,7),false,(657137/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[15, 9, 67, 69, 19, 16],⟨areaIndex (4,5,7),false,(279909/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[11, 53, 65, 6, 72, 62, 61],⟨areaIndex (3,4,7),true,(120543/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[2, 55, 6, 60, 81, 4],⟨areaIndex (1,5,8),true,(131321/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[3, 56, 7, 61, 73, 4],⟨areaIndex (2,5,8),true,(116467/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[3, 57, 10, 59, 28, 95, 7],⟨areaIndex (0,1,8),true,(26273/200000)⟩⟩,
   .regular ⟨.polynomial 21,[11, 57],⟨areaIndex (0,4,9),true,(349159/500000)⟩⟩, .regular ⟨.polynomial 22,[11, 59],⟨areaIndex (2,3,5),true,(348277/500000)⟩⟩,
   .regular ⟨.polynomial 23,[2, 94, 83],⟨areaIndex (0,1,4),true,(63473/200000)⟩⟩, .regular ⟨.polynomial 24,[15, 91, 60],⟨areaIndex (0,8,9),true,(38099/125000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(38099/125000)⟩, ⟨areaIndex (0,1,4),true,(63473/200000)⟩, ⟨areaIndex (2,3,5),true,(348277/500000)⟩,
   ⟨areaIndex (0,4,9),true,(349159/500000)⟩, ⟨areaIndex (0,1,8),true,(26273/200000)⟩, ⟨areaIndex (2,5,8),true,(116467/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(131321/1000000)⟩, ⟨areaIndex (3,4,7),true,(120543/1000000)⟩, ⟨areaIndex (4,5,7),false,(279909/500000)⟩,
   ⟨areaIndex (3,5,7),false,(657137/1000000)⟩, ⟨areaIndex (2,5,7),true,(25791/200000)⟩, ⟨areaIndex (1,5,7),true,(80463/250000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 25,[21, 87, 78],⟨areaIndex (1,2,3),true,(12039/40000)⟩⟩, .regular ⟨.polynomial 26,[86, 7, 65],⟨areaIndex (1,4,5),true,(317321/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[37, 84, 19],⟨areaIndex (1,4,9),true,(363181/1000000)⟩⟩, .regular ⟨.polynomial 28,[81, 79, 10],⟨areaIndex (2,3,4),true,(306543/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[38, 9, 68],⟨areaIndex (2,4,5),true,(38821/125000)⟩⟩, .regular ⟨.polynomial 30,[81, 78, 22],⟨areaIndex (2,4,9),true,(306211/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[73, 19, 68],⟨areaIndex (3,5,7),true,(60467/200000)⟩⟩, .regular ⟨.polynomial 32,[71, 22, 69],⟨areaIndex (4,5,7),true,(71117/250000)⟩⟩,
   .regular ⟨.polynomial 2,[111, 11, 9, 46, 66],⟨areaIndex (0,1,9),true,(27931/250000)⟩⟩, .regular ⟨.polynomial 4,[11, 85, 87, 4, 33],⟨areaIndex (2,5,7),true,(131957/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[106, 7, 13, 95, 69],⟨areaIndex (4,8,9),true,(136297/1000000)⟩⟩, .regular ⟨.polynomial 6,[13, 73, 1, 78, 20],⟨areaIndex (2,5,8),true,(117253/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(117253/1000000)⟩, ⟨areaIndex (4,8,9),true,(136297/1000000)⟩, ⟨areaIndex (2,5,7),true,(131957/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(27931/250000)⟩, ⟨areaIndex (4,5,7),true,(71117/250000)⟩, ⟨areaIndex (3,5,7),true,(60467/200000)⟩,
   ⟨areaIndex (2,4,9),true,(306211/1000000)⟩, ⟨areaIndex (2,4,5),true,(38821/125000)⟩, ⟨areaIndex (2,3,4),true,(306543/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(363181/1000000)⟩, ⟨areaIndex (1,4,5),true,(317321/1000000)⟩, ⟨areaIndex (1,2,3),true,(12039/40000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 8,[3, 6, 15, 101, 62],⟨areaIndex (0,2,9),true,(110873/1000000)⟩⟩, .regular ⟨.polynomial 9,[16, 74, 105, 2, 36],⟨areaIndex (4,7,9),true,(121113/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[13, 108, 16, 18, 41, 111, 67],⟨areaIndex (0,2,8),true,(36721/250000)⟩⟩, .regular ⟨.polynomial 34,[16, 88, 18, 36, 6, 91, 65],⟨areaIndex (0,2,7),true,(134399/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[17, 82, 19, 103, 7, 23, 66],⟨areaIndex (0,3,7),true,(120681/1000000)⟩⟩, .regular ⟨.polynomial 11,[16, 9, 105, 93, 44, 24, 43],⟨areaIndex (1,4,7),true,(193619/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[17, 82, 20, 103, 45, 88, 71],⟨areaIndex (2,4,8),true,(23979/200000)⟩⟩, .regular ⟨.polynomial 14,[1, 101, 5],⟨areaIndex (1,4,9),true,(101933/250000)⟩⟩,
   .regular ⟨.polynomial 15,[1, 8, 84],⟨areaIndex (2,4,5),true,(82537/250000)⟩⟩, .regular ⟨.polynomial 16,[97, 94, 7],⟨areaIndex (2,4,9),true,(307113/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[1],⟨areaIndex (2,4,9),false,(167463/250000)⟩⟩, .regular ⟨.polynomial 17,[1],⟨areaIndex (2,4,5),false,(692887/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(692887/1000000)⟩, ⟨areaIndex (2,4,9),false,(167463/250000)⟩, ⟨areaIndex (2,4,9),true,(307113/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(82537/250000)⟩, ⟨areaIndex (1,4,9),true,(101933/250000)⟩, ⟨areaIndex (2,4,8),true,(23979/200000)⟩,
   ⟨areaIndex (1,4,7),true,(193619/1000000)⟩, ⟨areaIndex (0,3,7),true,(120681/1000000)⟩, ⟨areaIndex (0,2,7),true,(134399/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(36721/250000)⟩, ⟨areaIndex (4,7,9),true,(121113/1000000)⟩, ⟨areaIndex (0,2,9),true,(110873/1000000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 18,[23],⟨areaIndex (1,2,5),true,(12039/40000)⟩⟩, .regular ⟨.polynomial 19,[27],⟨areaIndex (3,4,5),false,(151723/500000)⟩⟩,
   .regular ⟨.polynomial 20,[5],⟨areaIndex (2,3,4),false,(167463/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[86, 112, 123, 31, 18, 81],⟨areaIndex (0,8,9),false,(639771/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,7, false⟩,[87, 113, 124, 32, 12, 49, 104],⟨areaIndex (2,7,8),true,(101137/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[88, 114, 125, 33, 32, 9],⟨areaIndex (4,8,9),true,(142017/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,2,9, true⟩,[88, 11, 126, 15, 87, 7],⟨areaIndex (2,8,9),false,(299137/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[86, 97, 123, 14, 134, 30, 120],⟨areaIndex (1,2,7),true,(29393/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,4,9, true⟩,[4, 93, 124, 48, 35, 2],⟨areaIndex (4,7,9),true,(61077/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[85, 99, 115, 120, 37, 130, 33],⟨areaIndex (0,7,8),true,(126049/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[86, 100, 116, 121, 119, 104, 4],⟨areaIndex (4,7,8),true,(3979/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[86, 99, 41, 120, 122, 42, 28],⟨areaIndex (3,7,8),true,(24039/200000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(24039/200000)⟩, ⟨areaIndex (4,7,8),true,(3979/40000)⟩, ⟨areaIndex (0,7,8),true,(126049/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(61077/500000)⟩, ⟨areaIndex (1,2,7),true,(29393/250000)⟩, ⟨areaIndex (2,8,9),false,(299137/500000)⟩,
   ⟨areaIndex (4,8,9),true,(142017/1000000)⟩, ⟨areaIndex (2,7,8),true,(101137/1000000)⟩, ⟨areaIndex (0,8,9),false,(639771/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(167463/250000)⟩, ⟨areaIndex (3,4,5),false,(151723/500000)⟩, ⟨areaIndex (1,2,5),true,(12039/40000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[9, 43, 112, 114, 139, 138, 37],⟨areaIndex (0,1,7),true,(67507/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[10, 44, 113, 115, 12, 125, 35],⟨areaIndex (1,5,7),true,(345601/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[11, 45, 114, 116, 40, 17],⟨areaIndex (2,5,7),true,(142543/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[12, 46, 115, 117, 65, 111],⟨areaIndex (3,5,7),false,(642239/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[13, 47, 116, 118, 16, 14],⟨areaIndex (4,5,7),false,(542621/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[10, 102, 114, 12, 37, 111, 110],⟨areaIndex (3,4,7),true,(63097/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[2, 104, 6, 109, 130, 4],⟨areaIndex (1,5,8),true,(68903/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[3, 105, 7, 110, 45, 4],⟨areaIndex (2,5,8),true,(60753/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[3, 106, 9, 108, 45, 144, 7],⟨areaIndex (0,1,8),true,(69327/500000)⟩⟩, .support 35 ⟨areaIndex (0,1,4), areaIndex (0,3,4), areaIndex (0,1,3), (1156/625)⟩ [46, 101] ⟨areaIndex (0,1,3),true,(175163/1000000)⟩,
   .regular ⟨.polynomial 21,[11, 107],⟨areaIndex (0,4,9),true,(27973/40000)⟩⟩, .regular ⟨.polynomial 22,[18, 109],⟨areaIndex (2,3,5),true,(700987/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(700987/1000000)⟩, ⟨areaIndex (0,4,9),true,(27973/40000)⟩, ⟨areaIndex (0,1,3),true,(175163/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(69327/500000)⟩, ⟨areaIndex (2,5,8),true,(60753/500000)⟩, ⟨areaIndex (1,5,8),true,(68903/500000)⟩,
   ⟨areaIndex (3,4,7),true,(63097/500000)⟩, ⟨areaIndex (4,5,7),false,(542621/1000000)⟩, ⟨areaIndex (3,5,7),false,(642239/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(142543/1000000)⟩, ⟨areaIndex (1,5,7),true,(345601/1000000)⟩, ⟨areaIndex (0,1,7),true,(67507/500000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 23,[3, 144, 133],⟨areaIndex (0,1,4),true,(162327/500000)⟩⟩, .regular ⟨.polynomial 24,[15, 141, 110],⟨areaIndex (0,8,9),true,(312049/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[18, 137, 128],⟨areaIndex (1,2,3),true,(75893/250000)⟩⟩, .regular ⟨.polynomial 26,[136, 8, 115],⟨areaIndex (1,4,5),true,(161903/500000)⟩⟩,
   .regular ⟨.polynomial 27,[34, 134, 19],⟨areaIndex (1,4,9),true,(408773/1000000)⟩⟩, .regular ⟨.polynomial 28,[131, 129, 11],⟨areaIndex (2,3,4),true,(156097/500000)⟩⟩,
   .regular ⟨.polynomial 29,[35, 10, 118],⟨areaIndex (2,4,5),true,(334401/1000000)⟩⟩, .regular ⟨.polynomial 30,[131, 128, 22],⟨areaIndex (2,4,9),true,(154077/500000)⟩⟩,
   .regular ⟨.polynomial 31,[123, 20, 118],⟨areaIndex (3,5,7),true,(61239/200000)⟩⟩, .regular ⟨.polynomial 32,[121, 22, 119],⟨areaIndex (4,5,7),true,(11419/40000)⟩⟩,
   .regular ⟨.polynomial 2,[161, 11, 9, 45, 116],⟨areaIndex (0,1,9),true,(28779/250000)⟩⟩, .regular ⟨.polynomial 4,[11, 135, 137, 4, 32],⟨areaIndex (2,5,7),true,(143749/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(143749/1000000)⟩, ⟨areaIndex (0,1,9),true,(28779/250000)⟩, ⟨areaIndex (4,5,7),true,(11419/40000)⟩,
   ⟨areaIndex (3,5,7),true,(61239/200000)⟩, ⟨areaIndex (2,4,9),true,(154077/500000)⟩, ⟨areaIndex (2,4,5),true,(334401/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(156097/500000)⟩, ⟨areaIndex (1,4,9),true,(408773/1000000)⟩, ⟨areaIndex (1,4,5),true,(161903/500000)⟩,
   ⟨areaIndex (1,2,3),true,(75893/250000)⟩, ⟨areaIndex (0,8,9),true,(312049/1000000)⟩, ⟨areaIndex (0,1,4),true,(162327/500000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 5,[156, 7, 13, 145, 119],⟨areaIndex (4,8,9),true,(3557/25000)⟩⟩, .regular ⟨.polynomial 6,[13, 123, 1, 128, 21],⟨areaIndex (2,5,8),true,(61161/500000)⟩⟩,
   .regular ⟨.polynomial 8,[3, 6, 15, 151, 112],⟨areaIndex (0,2,9),true,(112389/1000000)⟩⟩, .regular ⟨.polynomial 9,[16, 124, 155, 2, 35],⟨areaIndex (4,7,9),true,(122339/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[15, 137, 17, 32, 5, 140, 114],⟨areaIndex (0,2,7),true,(13767/100000)⟩⟩, .regular ⟨.polynomial 10,[16, 131, 18, 152, 6, 23, 115],⟨areaIndex (0,3,7),true,(15341/125000)⟩⟩,
   .regular ⟨.polynomial 11,[15, 8, 154, 142, 41, 24, 92],⟨areaIndex (1,4,7),true,(99783/500000)⟩⟩, .regular ⟨.polynomial 12,[16, 131, 19, 152, 42, 137, 120],⟨areaIndex (2,4,8),true,(122619/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[1, 150, 4],⟨areaIndex (1,4,9),true,(82981/200000)⟩⟩, .regular ⟨.polynomial 15,[1, 7, 133],⟨areaIndex (2,4,5),true,(337941/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[24],⟨areaIndex (0,3,4),false,(824837/1000000)⟩⟩, .regular ⟨.polynomial 17,[1],⟨areaIndex (2,4,9),false,(662059/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,4,9),false,(662059/1000000)⟩, ⟨areaIndex (0,3,4),false,(824837/1000000)⟩, ⟨areaIndex (2,4,5),true,(337941/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(82981/200000)⟩, ⟨areaIndex (2,4,8),true,(122619/1000000)⟩, ⟨areaIndex (1,4,7),true,(99783/500000)⟩,
   ⟨areaIndex (0,3,7),true,(15341/125000)⟩, ⟨areaIndex (0,2,7),true,(13767/100000)⟩, ⟨areaIndex (4,7,9),true,(122339/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(112389/1000000)⟩, ⟨areaIndex (2,5,8),true,(61161/500000)⟩, ⟨areaIndex (4,8,9),true,(3557/25000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 18,[21],⟨areaIndex (1,2,5),true,(75893/250000)⟩⟩, .regular ⟨.polynomial 19,[25],⟨areaIndex (3,4,5),false,(299013/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[20],⟨areaIndex (2,4,5),false,(343903/500000)⟩⟩, .regular ⟨.polynomial 20,[5],⟨areaIndex (2,3,4),false,(662059/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[135, 161, 172, 31, 17, 130],⟨areaIndex (0,8,9),false,(79917/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,7, false⟩,[136, 162, 173, 32, 12, 45, 153],⟨areaIndex (2,7,8),true,(10189/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[137, 163, 174, 33, 31, 9],⟨areaIndex (4,8,9),true,(35767/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[134, 145, 171, 13, 182, 28, 168],⟨areaIndex (1,2,7),true,(117879/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,2,9, true⟩,[134, 1, 30, 176, 137, 8],⟨areaIndex (2,8,9),false,(296973/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,4,9, true⟩,[4, 142, 173, 47, 34, 2],⟨areaIndex (4,7,9),true,(122537/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[134, 148, 164, 169, 37, 179, 32],⟨areaIndex (0,7,8),true,(12797/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[135, 149, 165, 170, 168, 153, 4],⟨areaIndex (4,7,8),true,(49807/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(49807/500000)⟩, ⟨areaIndex (0,7,8),true,(12797/100000)⟩, ⟨areaIndex (4,7,9),true,(122537/1000000)⟩,
   ⟨areaIndex (2,8,9),false,(296973/500000)⟩, ⟨areaIndex (1,2,7),true,(117879/1000000)⟩, ⟨areaIndex (4,8,9),true,(35767/250000)⟩,
   ⟨areaIndex (2,7,8),true,(10189/100000)⟩, ⟨areaIndex (0,8,9),false,(79917/125000)⟩, ⟨areaIndex (2,3,4),false,(662059/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(343903/500000)⟩, ⟨areaIndex (3,4,5),false,(299013/1000000)⟩, ⟨areaIndex (1,2,5),true,(75893/250000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[135, 148, 41, 169, 171, 42, 27],⟨areaIndex (3,7,8),true,(60873/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[9, 43, 161, 163, 188, 39, 36],⟨areaIndex (0,1,7),true,(68541/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[10, 44, 162, 164, 13, 174, 34],⟨areaIndex (1,5,7),true,(69781/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[11, 45, 163, 165, 39, 17],⟨areaIndex (2,5,7),true,(145939/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[12, 46, 164, 166, 114, 160],⟨areaIndex (3,5,7),false,(639123/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[13, 47, 165, 167, 14, 15],⟨areaIndex (4,5,7),false,(8384/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[9, 151, 163, 12, 36, 160, 159],⟨areaIndex (3,4,7),true,(127321/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[2, 153, 6, 158, 179, 4],⟨areaIndex (1,5,8),true,(69479/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[3, 154, 7, 159, 44, 4],⟨areaIndex (2,5,8),true,(123237/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[3, 155, 9, 157, 44, 193, 7],⟨areaIndex (0,1,8),true,(14079/100000)⟩⟩,
   .support 35 ⟨areaIndex (0,1,4), areaIndex (0,3,4), areaIndex (0,1,3), (1156/625)⟩ [45, 23] ⟨areaIndex (0,1,3),true,(179873/1000000)⟩, .regular ⟨.polynomial 21,[11, 156],⟨areaIndex (0,4,9),true,(87433/125000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(87433/125000)⟩, ⟨areaIndex (0,1,3),true,(179873/1000000)⟩, ⟨areaIndex (0,1,8),true,(14079/100000)⟩,
   ⟨areaIndex (2,5,8),true,(123237/1000000)⟩, ⟨areaIndex (1,5,8),true,(69479/500000)⟩, ⟨areaIndex (3,4,7),true,(127321/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(8384/15625)⟩, ⟨areaIndex (3,5,7),false,(639123/1000000)⟩, ⟨areaIndex (2,5,7),true,(145939/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(69781/200000)⟩, ⟨areaIndex (0,1,7),true,(68541/500000)⟩, ⟨areaIndex (3,7,8),true,(60873/500000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 22,[18, 158],⟨areaIndex (2,3,5),true,(35087/50000)⟩⟩, .regular ⟨.polynomial 23,[3, 193, 182],⟨areaIndex (0,1,4),true,(32679/100000)⟩⟩,
   .regular ⟨.polynomial 24,[15, 190, 159],⟨areaIndex (0,8,9),true,(31397/100000)⟩⟩, .regular ⟨.polynomial 25,[19, 186, 177],⟨areaIndex (1,2,3),true,(303879/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[185, 8, 164],⟨areaIndex (1,4,5),true,(162479/500000)⟩⟩, .regular ⟨.polynomial 27,[34, 183, 19],⟨areaIndex (1,4,9),true,(415103/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[180, 178, 11],⟨areaIndex (2,3,4),true,(313321/1000000)⟩⟩, .regular ⟨.polynomial 29,[35, 10, 167],⟨areaIndex (2,4,5),true,(42357/125000)⟩⟩,
   .regular ⟨.polynomial 30,[180, 177, 22],⟨areaIndex (2,4,9),true,(308537/1000000)⟩⟩, .regular ⟨.polynomial 31,[172, 20, 167],⟨areaIndex (3,5,7),true,(153873/500000)⟩⟩,
   .regular ⟨.polynomial 32,[170, 22, 168],⟨areaIndex (4,5,7),true,(142807/500000)⟩⟩, .regular ⟨.polynomial 2,[210, 11, 9, 44, 165],⟨areaIndex (0,1,9),true,(23193/200000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(23193/200000)⟩, ⟨areaIndex (4,5,7),true,(142807/500000)⟩, ⟨areaIndex (3,5,7),true,(153873/500000)⟩,
   ⟨areaIndex (2,4,9),true,(308537/1000000)⟩, ⟨areaIndex (2,4,5),true,(42357/125000)⟩, ⟨areaIndex (2,3,4),true,(313321/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(415103/1000000)⟩, ⟨areaIndex (1,4,5),true,(162479/500000)⟩, ⟨areaIndex (1,2,3),true,(303879/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(31397/100000)⟩, ⟨areaIndex (0,1,4),true,(32679/100000)⟩, ⟨areaIndex (2,3,5),true,(35087/50000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 4,[11, 184, 186, 4, 32],⟨areaIndex (2,5,7),true,(146173/1000000)⟩⟩, .regular ⟨.polynomial 5,[205, 7, 13, 194, 168],⟨areaIndex (4,8,9),true,(143111/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[13, 172, 1, 177, 21],⟨areaIndex (2,5,8),true,(123381/1000000)⟩⟩, .regular ⟨.polynomial 8,[3, 6, 15, 200, 161],⟨areaIndex (0,2,9),true,(56373/500000)⟩⟩,
   .regular ⟨.polynomial 9,[16, 173, 204, 2, 35],⟨areaIndex (4,7,9),true,(122563/1000000)⟩⟩, .regular ⟨.polynomial 34,[15, 186, 17, 33, 5, 189, 163],⟨areaIndex (0,2,7),true,(138239/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[16, 180, 18, 201, 6, 23, 164],⟨areaIndex (0,3,7),true,(123231/1000000)⟩⟩, .regular ⟨.polynomial 11,[15, 8, 203, 191, 42, 24, 141],⟨areaIndex (1,4,7),true,(3132/15625)⟩⟩,
   .regular ⟨.polynomial 12,[16, 180, 19, 201, 43, 186, 169],⟨areaIndex (2,4,8),true,(122963/1000000)⟩⟩, .regular ⟨.polynomial 14,[1, 199, 4],⟨areaIndex (1,4,9),true,(416011/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[1, 7, 182],⟨areaIndex (2,4,5),true,(21209/62500)⟩⟩, .regular ⟨.polynomial 36,[24],⟨areaIndex (0,3,4),false,(820127/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,3,4),false,(820127/1000000)⟩, ⟨areaIndex (2,4,5),true,(21209/62500)⟩, ⟨areaIndex (1,4,9),true,(416011/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(122963/1000000)⟩, ⟨areaIndex (1,4,7),true,(3132/15625)⟩, ⟨areaIndex (0,3,7),true,(123231/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(138239/1000000)⟩, ⟨areaIndex (4,7,9),true,(122563/1000000)⟩, ⟨areaIndex (0,2,9),true,(56373/500000)⟩,
   ⟨areaIndex (2,5,8),true,(123381/1000000)⟩, ⟨areaIndex (4,8,9),true,(143111/1000000)⟩, ⟨areaIndex (2,5,7),true,(146173/1000000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 17,[1],⟨areaIndex (2,4,9),false,(41291/62500)⟩⟩, .regular ⟨.polynomial 18,[21],⟨areaIndex (1,2,5),true,(303879/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[25],⟨areaIndex (3,4,5),false,(14913/50000)⟩⟩, .regular ⟨.polynomial 20,[20],⟨areaIndex (2,4,5),false,(686679/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[5],⟨areaIndex (2,3,4),false,(41291/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[184, 210, 221, 31, 17, 179],⟨areaIndex (0,8,9),false,(639227/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,7, false⟩,[185, 211, 222, 32, 12, 46, 202],⟨areaIndex (2,7,8),true,(102003/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[186, 212, 223, 33, 31, 9],⟨areaIndex (4,8,9),true,(143227/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[183, 194, 220, 13, 231, 28, 217],⟨areaIndex (1,2,7),true,(23583/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,2,9, true⟩,[183, 1, 30, 225, 186, 8],⟨areaIndex (2,8,9),false,(296719/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,4,9, true⟩,[4, 191, 222, 47, 34, 2],⟨areaIndex (4,7,9),true,(122601/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[183, 197, 213, 218, 37, 228, 32],⟨areaIndex (0,7,8),true,(64253/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(64253/500000)⟩, ⟨areaIndex (4,7,9),true,(122601/1000000)⟩, ⟨areaIndex (2,8,9),false,(296719/500000)⟩,
   ⟨areaIndex (1,2,7),true,(23583/200000)⟩, ⟨areaIndex (4,8,9),true,(143227/1000000)⟩, ⟨areaIndex (2,7,8),true,(102003/1000000)⟩,
   ⟨areaIndex (0,8,9),false,(639227/1000000)⟩, ⟨areaIndex (2,3,4),false,(41291/62500)⟩, ⟨areaIndex (2,4,5),false,(686679/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(14913/50000)⟩, ⟨areaIndex (1,2,5),true,(303879/1000000)⟩, ⟨areaIndex (2,4,9),false,(41291/62500)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[184, 198, 214, 219, 217, 202, 4],⟨areaIndex (4,7,8),true,(19927/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[184, 197, 41, 218, 220, 42, 27],⟨areaIndex (3,7,8),true,(61073/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[9, 43, 210, 212, 237, 39, 36],⟨areaIndex (0,1,7),true,(138139/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[10, 44, 211, 213, 13, 223, 34],⟨areaIndex (1,5,7),true,(43673/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[11, 45, 212, 214, 39, 17],⟨areaIndex (2,5,7),true,(18319/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[12, 46, 213, 215, 163, 209],⟨areaIndex (3,5,7),false,(319277/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[13, 47, 214, 216, 14, 15],⟨areaIndex (4,5,7),false,(535339/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[9, 200, 212, 12, 36, 209, 208],⟨areaIndex (3,4,7),true,(127527/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[2, 202, 6, 207, 228, 4],⟨areaIndex (1,5,8),true,(8697/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[3, 203, 7, 208, 44, 4],⟨areaIndex (2,5,8),true,(61773/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[3, 204, 9, 206, 44, 242, 7],⟨areaIndex (0,1,8),true,(8841/62500)⟩⟩, .support 35 ⟨areaIndex (0,1,4), areaIndex (0,3,4), areaIndex (0,1,3), (1156/625)⟩ [45, 23] ⟨areaIndex (0,1,3),true,(2842/15625)⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(2842/15625)⟩, ⟨areaIndex (0,1,8),true,(8841/62500)⟩, ⟨areaIndex (2,5,8),true,(61773/500000)⟩,
   ⟨areaIndex (1,5,8),true,(8697/62500)⟩, ⟨areaIndex (3,4,7),true,(127527/1000000)⟩, ⟨areaIndex (4,5,7),false,(535339/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(319277/500000)⟩, ⟨areaIndex (2,5,7),true,(18319/125000)⟩, ⟨areaIndex (1,5,7),true,(43673/125000)⟩,
   ⟨areaIndex (0,1,7),true,(138139/1000000)⟩, ⟨areaIndex (3,7,8),true,(61073/500000)⟩, ⟨areaIndex (4,7,8),true,(19927/200000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 21,[11, 205],⟨areaIndex (0,4,9),true,(139897/200000)⟩⟩, .regular ⟨.polynomial 22,[18, 207],⟨areaIndex (2,3,5),true,(701853/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[3, 242, 231],⟨areaIndex (0,1,4),true,(10233/31250)⟩⟩, .regular ⟨.polynomial 24,[15, 239, 208],⟨areaIndex (0,8,9),true,(157253/500000)⟩⟩,
   .regular ⟨.polynomial 25,[19, 235, 226],⟨areaIndex (1,2,3),true,(60783/200000)⟩⟩, .regular ⟨.polynomial 26,[234, 8, 213],⟨areaIndex (1,4,5),true,(10161/31250)⟩⟩,
   .regular ⟨.polynomial 27,[34, 232, 19],⟨areaIndex (1,4,9),true,(416049/1000000)⟩⟩, .regular ⟨.polynomial 28,[229, 227, 11],⟨areaIndex (2,3,4),true,(313527/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[35, 10, 216],⟨areaIndex (2,4,5),true,(339509/1000000)⟩⟩, .regular ⟨.polynomial 30,[229, 226, 22],⟨areaIndex (2,4,9),true,(308601/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[221, 20, 216],⟨areaIndex (3,5,7),true,(154073/500000)⟩⟩, .regular ⟨.polynomial 32,[219, 22, 217],⟨areaIndex (4,5,7),true,(57127/200000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(57127/200000)⟩, ⟨areaIndex (3,5,7),true,(154073/500000)⟩, ⟨areaIndex (2,4,9),true,(308601/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(339509/1000000)⟩, ⟨areaIndex (2,3,4),true,(313527/1000000)⟩, ⟨areaIndex (1,4,9),true,(416049/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(10161/31250)⟩, ⟨areaIndex (1,2,3),true,(60783/200000)⟩, ⟨areaIndex (0,8,9),true,(157253/500000)⟩,
   ⟨areaIndex (0,1,4),true,(10233/31250)⟩, ⟨areaIndex (2,3,5),true,(701853/1000000)⟩, ⟨areaIndex (0,4,9),true,(139897/200000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 2,[259, 11, 9, 44, 214],⟨areaIndex (0,1,9),true,(58093/500000)⟩⟩, .regular ⟨.polynomial 4,[11, 233, 235, 4, 32],⟨areaIndex (2,5,7),true,(146591/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[254, 7, 13, 243, 217],⟨areaIndex (4,8,9),true,(28647/200000)⟩⟩, .regular ⟨.polynomial 6,[13, 221, 1, 226, 21],⟨areaIndex (2,5,8),true,(7723/62500)⟩⟩,
   .regular ⟨.polynomial 8,[3, 6, 15, 249, 210],⟨areaIndex (0,2,9),true,(112833/1000000)⟩⟩, .regular ⟨.polynomial 9,[16, 222, 253, 2, 35],⟨areaIndex (4,7,9),true,(24521/200000)⟩⟩,
   .regular ⟨.polynomial 34,[15, 235, 17, 33, 5, 238, 212],⟨areaIndex (0,2,7),true,(69181/500000)⟩⟩, .regular ⟨.polynomial 10,[16, 229, 18, 250, 6, 23, 213],⟨areaIndex (0,3,7),true,(123361/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[15, 8, 252, 240, 42, 24, 190],⟨areaIndex (1,4,7),true,(200579/1000000)⟩⟩, .regular ⟨.polynomial 12,[16, 229, 19, 250, 43, 235, 218],⟨areaIndex (2,4,8),true,(61503/500000)⟩⟩,
   .regular ⟨.polynomial 14,[1, 248, 4],⟨areaIndex (1,4,9),true,(52023/125000)⟩⟩, .regular ⟨.polynomial 15,[1, 7, 231],⟨areaIndex (2,4,5),true,(169787/500000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(169787/500000)⟩, ⟨areaIndex (1,4,9),true,(52023/125000)⟩, ⟨areaIndex (2,4,8),true,(61503/500000)⟩,
   ⟨areaIndex (1,4,7),true,(200579/1000000)⟩, ⟨areaIndex (0,3,7),true,(123361/1000000)⟩, ⟨areaIndex (0,2,7),true,(69181/500000)⟩,
   ⟨areaIndex (4,7,9),true,(24521/200000)⟩, ⟨areaIndex (0,2,9),true,(112833/1000000)⟩, ⟨areaIndex (2,5,8),true,(7723/62500)⟩,
   ⟨areaIndex (4,8,9),true,(28647/200000)⟩, ⟨areaIndex (2,5,7),true,(146591/1000000)⟩, ⟨areaIndex (0,1,9),true,(58093/500000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 36,[24],⟨areaIndex (0,3,4),false,(12783/15625)⟩⟩, .regular ⟨.polynomial 17,[1],⟨areaIndex (2,4,9),false,(330213/500000)⟩⟩,
   .regular ⟨.polynomial 18,[21],⟨areaIndex (1,2,5),true,(60783/200000)⟩⟩, .regular ⟨.polynomial 19,[25],⟨areaIndex (3,4,5),false,(298147/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[20],⟨areaIndex (2,4,5),false,(686473/1000000)⟩⟩, .regular ⟨.polynomial 20,[5],⟨areaIndex (2,3,4),false,(330213/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[233, 259, 270, 31, 17, 228],⟨areaIndex (0,8,9),false,(319599/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,7, false⟩,[234, 260, 271, 32, 12, 46, 251],⟨areaIndex (2,7,8),true,(102023/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[235, 261, 272, 33, 31, 9],⟨areaIndex (4,8,9),true,(35813/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[232, 243, 269, 13, 280, 28, 266],⟨areaIndex (1,2,7),true,(117919/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,2,9, true⟩,[232, 1, 30, 274, 235, 8],⟨areaIndex (2,8,9),false,(593353/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,4,9, true⟩,[4, 240, 271, 47, 34, 2],⟨areaIndex (4,7,9),true,(122613/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(122613/1000000)⟩, ⟨areaIndex (2,8,9),false,(593353/1000000)⟩, ⟨areaIndex (1,2,7),true,(117919/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(35813/250000)⟩, ⟨areaIndex (2,7,8),true,(102023/1000000)⟩, ⟨areaIndex (0,8,9),false,(319599/500000)⟩,
   ⟨areaIndex (2,3,4),false,(330213/500000)⟩, ⟨areaIndex (2,4,5),false,(686473/1000000)⟩, ⟨areaIndex (3,4,5),false,(298147/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(60783/200000)⟩, ⟨areaIndex (2,4,9),false,(330213/500000)⟩, ⟨areaIndex (0,3,4),false,(12783/15625)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[232, 246, 262, 267, 37, 277, 32],⟨areaIndex (0,7,8),true,(25733/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[233, 247, 263, 268, 266, 251, 4],⟨areaIndex (4,7,8),true,(49819/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[233, 246, 41, 267, 269, 42, 27],⟨areaIndex (3,7,8),true,(122231/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[9, 43, 259, 261, 286, 39, 36],⟨areaIndex (0,1,7),true,(34633/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[10, 44, 260, 262, 13, 272, 34],⟨areaIndex (1,5,7),true,(349453/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[11, 45, 261, 263, 39, 17],⟨areaIndex (2,5,7),true,(146651/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[12, 46, 262, 264, 212, 258],⟨areaIndex (3,5,7),false,(31923/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[13, 47, 263, 265, 14, 15],⟨areaIndex (4,5,7),false,(267561/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[9, 249, 261, 12, 36, 258, 257],⟨areaIndex (3,4,7),true,(31891/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[2, 251, 6, 256, 277, 4],⟨areaIndex (1,5,8),true,(139183/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[3, 252, 7, 257, 44, 4],⟨areaIndex (2,5,8),true,(24719/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[3, 253, 9, 255, 44, 291, 7],⟨areaIndex (0,1,8),true,(141659/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(141659/1000000)⟩, ⟨areaIndex (2,5,8),true,(24719/200000)⟩, ⟨areaIndex (1,5,8),true,(139183/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(31891/250000)⟩, ⟨areaIndex (4,5,7),false,(267561/500000)⟩, ⟨areaIndex (3,5,7),false,(31923/50000)⟩,
   ⟨areaIndex (2,5,7),true,(146651/1000000)⟩, ⟨areaIndex (1,5,7),true,(349453/1000000)⟩, ⟨areaIndex (0,1,7),true,(34633/250000)⟩,
   ⟨areaIndex (3,7,8),true,(122231/1000000)⟩, ⟨areaIndex (4,7,8),true,(49819/500000)⟩, ⟨areaIndex (0,7,8),true,(25733/200000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.support 35 ⟨areaIndex (0,1,4), areaIndex (0,3,4), areaIndex (0,1,3), (1156/625)⟩ [45, 23] ⟨areaIndex (0,1,3),true,(22827/125000)⟩, .regular ⟨.polynomial 21,[11, 254],⟨areaIndex (0,4,9),true,(21859/31250)⟩⟩,
   .regular ⟨.polynomial 22,[18, 256],⟨areaIndex (2,3,5),true,(701873/1000000)⟩⟩, .regular ⟨.polynomial 23,[3, 291, 280],⟨areaIndex (0,1,4),true,(327659/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[15, 288, 257],⟨areaIndex (0,8,9),true,(62933/200000)⟩⟩, .regular ⟨.polynomial 25,[19, 284, 275],⟨areaIndex (1,2,3),true,(303919/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[283, 8, 262],⟨areaIndex (1,4,5),true,(325183/1000000)⟩⟩, .regular ⟨.polynomial 27,[34, 281, 19],⟨areaIndex (1,4,9),true,(6503/15625)⟩⟩,
   .regular ⟨.polynomial 28,[278, 276, 11],⟨areaIndex (2,3,4),true,(78391/250000)⟩⟩, .regular ⟨.polynomial 29,[35, 10, 265],⟨areaIndex (2,4,5),true,(339601/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[278, 275, 22],⟨areaIndex (2,4,9),true,(308613/1000000)⟩⟩, .regular ⟨.polynomial 31,[270, 20, 265],⟨areaIndex (3,5,7),true,(308231/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(308231/1000000)⟩, ⟨areaIndex (2,4,9),true,(308613/1000000)⟩, ⟨areaIndex (2,4,5),true,(339601/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(78391/250000)⟩, ⟨areaIndex (1,4,9),true,(6503/15625)⟩, ⟨areaIndex (1,4,5),true,(325183/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(303919/1000000)⟩, ⟨areaIndex (0,8,9),true,(62933/200000)⟩, ⟨areaIndex (0,1,4),true,(327659/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(701873/1000000)⟩, ⟨areaIndex (0,4,9),true,(21859/31250)⟩, ⟨areaIndex (0,1,3),true,(22827/125000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 32,[268, 22, 266],⟨areaIndex (4,5,7),true,(142819/500000)⟩⟩, .regular ⟨.polynomial 2,[308, 11, 9, 44, 263],⟨areaIndex (0,1,9),true,(23249/200000)⟩⟩,
   .regular ⟨.polynomial 4,[11, 282, 284, 4, 32],⟨areaIndex (2,5,7),true,(73329/500000)⟩⟩, .regular ⟨.polynomial 5,[303, 7, 13, 292, 266],⟨areaIndex (4,8,9),true,(71627/500000)⟩⟩,
   .regular ⟨.polynomial 6,[13, 270, 1, 275, 21],⟨areaIndex (2,5,8),true,(123599/1000000)⟩⟩, .regular ⟨.polynomial 8,[3, 6, 15, 298, 259],⟨areaIndex (0,2,9),true,(22571/200000)⟩⟩,
   .regular ⟨.polynomial 9,[16, 271, 302, 2, 35],⟨areaIndex (4,7,9),true,(61307/500000)⟩⟩, .regular ⟨.polynomial 34,[15, 284, 17, 33, 5, 287, 261],⟨areaIndex (0,2,7),true,(138393/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[16, 278, 18, 299, 6, 23, 262],⟨areaIndex (0,3,7),true,(24679/200000)⟩⟩, .regular ⟨.polynomial 11,[15, 8, 301, 289, 42, 24, 239],⟨areaIndex (1,4,7),true,(100299/500000)⟩⟩,
   .regular ⟨.polynomial 12,[16, 278, 19, 299, 43, 284, 267],⟨areaIndex (2,4,8),true,(123011/1000000)⟩⟩, .regular ⟨.polynomial 14,[1, 297, 4],⟨areaIndex (1,4,9),true,(104053/250000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(104053/250000)⟩, ⟨areaIndex (2,4,8),true,(123011/1000000)⟩, ⟨areaIndex (1,4,7),true,(100299/500000)⟩,
   ⟨areaIndex (0,3,7),true,(24679/200000)⟩, ⟨areaIndex (0,2,7),true,(138393/1000000)⟩, ⟨areaIndex (4,7,9),true,(61307/500000)⟩,
   ⟨areaIndex (0,2,9),true,(22571/200000)⟩, ⟨areaIndex (2,5,8),true,(123599/1000000)⟩, ⟨areaIndex (4,8,9),true,(71627/500000)⟩,
   ⟨areaIndex (2,5,7),true,(73329/500000)⟩, ⟨areaIndex (0,1,9),true,(23249/200000)⟩, ⟨areaIndex (4,5,7),true,(142819/500000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 15,[1, 7, 280],⟨areaIndex (2,4,5),true,(33961/100000)⟩⟩, .regular ⟨.polynomial 36,[24],⟨areaIndex (0,3,4),false,(102173/125000)⟩⟩,
   .regular ⟨.polynomial 17,[1],⟨areaIndex (2,4,9),false,(66039/100000)⟩⟩, .regular ⟨.polynomial 18,[21],⟨areaIndex (1,2,5),true,(303919/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[25],⟨areaIndex (3,4,5),false,(298127/1000000)⟩⟩, .regular ⟨.polynomial 20,[20],⟨areaIndex (2,4,5),false,(171609/250000)⟩⟩,
   .regular ⟨.polynomial 20,[5],⟨areaIndex (2,3,4),false,(66039/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[282, 308, 319, 31, 17, 277],⟨areaIndex (0,8,9),false,(639191/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,7, false⟩,[283, 309, 320, 32, 12, 46, 300],⟨areaIndex (2,7,8),true,(25507/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[284, 310, 321, 33, 31, 9],⟨areaIndex (4,8,9),true,(17907/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[281, 292, 318, 13, 329, 28, 315],⟨areaIndex (1,2,7),true,(737/6250)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,2,9, true⟩,[281, 1, 30, 323, 284, 8],⟨areaIndex (2,8,9),false,(593339/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,8,9),false,(593339/1000000)⟩, ⟨areaIndex (1,2,7),true,(737/6250)⟩, ⟨areaIndex (4,8,9),true,(17907/125000)⟩,
   ⟨areaIndex (2,7,8),true,(25507/250000)⟩, ⟨areaIndex (0,8,9),false,(639191/1000000)⟩, ⟨areaIndex (2,3,4),false,(66039/100000)⟩,
   ⟨areaIndex (2,4,5),false,(171609/250000)⟩, ⟨areaIndex (3,4,5),false,(298127/1000000)⟩, ⟨areaIndex (1,2,5),true,(303919/1000000)⟩,
   ⟨areaIndex (2,4,9),false,(66039/100000)⟩, ⟨areaIndex (0,3,4),false,(102173/125000)⟩, ⟨areaIndex (2,4,5),true,(33961/100000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,8), 7,4,9, true⟩,[4, 289, 320, 47, 34, 2],⟨areaIndex (4,7,9),true,(15327/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[281, 295, 311, 316, 37, 326, 32],⟨areaIndex (0,7,8),true,(128713/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[282, 296, 312, 317, 315, 300, 4],⟨areaIndex (4,7,8),true,(99639/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[282, 295, 41, 316, 318, 42, 27],⟨areaIndex (3,7,8),true,(15281/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[9, 43, 308, 310, 335, 39, 36],⟨areaIndex (0,1,7),true,(69333/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[10, 44, 309, 311, 13, 321, 34],⟨areaIndex (1,5,7),true,(174731/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[11, 45, 310, 312, 39, 17],⟨areaIndex (2,5,7),true,(146667/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[12, 46, 311, 313, 261, 307],⟨areaIndex (3,5,7),false,(319223/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[13, 47, 312, 314, 14, 15],⟨areaIndex (4,5,7),false,(107017/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[9, 298, 310, 12, 36, 307, 306],⟨areaIndex (3,4,7),true,(127571/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[2, 300, 6, 305, 326, 4],⟨areaIndex (1,5,8),true,(139187/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[3, 301, 7, 306, 44, 4],⟨areaIndex (2,5,8),true,(123603/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(123603/1000000)⟩, ⟨areaIndex (1,5,8),true,(139187/1000000)⟩, ⟨areaIndex (3,4,7),true,(127571/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(107017/200000)⟩, ⟨areaIndex (3,5,7),false,(319223/500000)⟩, ⟨areaIndex (2,5,7),true,(146667/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(174731/500000)⟩, ⟨areaIndex (0,1,7),true,(69333/500000)⟩, ⟨areaIndex (3,7,8),true,(15281/125000)⟩,
   ⟨areaIndex (4,7,8),true,(99639/1000000)⟩, ⟨areaIndex (0,7,8),true,(128713/1000000)⟩, ⟨areaIndex (4,7,9),true,(15327/125000)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[3, 302, 9, 304, 44, 340, 7],⟨areaIndex (0,1,8),true,(141721/1000000)⟩⟩, .support 35 ⟨areaIndex (0,1,4), areaIndex (0,3,4), areaIndex (0,1,3), (1156/625)⟩ [45, 23] ⟨areaIndex (0,1,3),true,(91429/500000)⟩,
   .regular ⟨.polynomial 21,[11, 303],⟨areaIndex (0,4,9),true,(699489/1000000)⟩⟩, .regular ⟨.polynomial 22,[18, 305],⟨areaIndex (2,3,5),true,(350939/500000)⟩⟩,
   .regular ⟨.polynomial 23,[3, 340, 329],⟨areaIndex (0,1,4),true,(327721/1000000)⟩⟩, .regular ⟨.polynomial 24,[15, 337, 306],⟨areaIndex (0,8,9),true,(314713/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[19, 333, 324],⟨areaIndex (1,2,3),true,(3799/12500)⟩⟩, .regular ⟨.polynomial 26,[332, 8, 311],⟨areaIndex (1,4,5),true,(325187/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[34, 330, 19],⟨areaIndex (1,4,9),true,(208107/500000)⟩⟩, .regular ⟨.polynomial 28,[327, 325, 11],⟨areaIndex (2,3,4),true,(313571/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[35, 10, 314],⟨areaIndex (2,4,5),true,(169807/500000)⟩⟩, .regular ⟨.polynomial 31,[318, 19, 313],⟨areaIndex (3,5,7),true,(38531/125000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(38531/125000)⟩, ⟨areaIndex (2,4,5),true,(169807/500000)⟩, ⟨areaIndex (2,3,4),true,(313571/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(208107/500000)⟩, ⟨areaIndex (1,4,5),true,(325187/1000000)⟩, ⟨areaIndex (1,2,3),true,(3799/12500)⟩,
   ⟨areaIndex (0,8,9),true,(314713/1000000)⟩, ⟨areaIndex (0,1,4),true,(327721/1000000)⟩, ⟨areaIndex (2,3,5),true,(350939/500000)⟩,
   ⟨areaIndex (0,4,9),true,(699489/1000000)⟩, ⟨areaIndex (0,1,3),true,(91429/500000)⟩, ⟨areaIndex (0,1,8),true,(141721/1000000)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 2,[355, 9, 7, 42, 310],⟨areaIndex (0,1,9),true,(116261/1000000)⟩⟩, .regular ⟨.polynomial 4,[9, 329, 331, 2, 30],⟨areaIndex (2,5,7),true,(146669/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[350, 5, 11, 339, 313],⟨areaIndex (4,8,9),true,(143257/1000000)⟩⟩, .regular ⟨.polynomial 6,[11, 317, 1, 322, 19],⟨areaIndex (2,5,8),true,(30901/250000)⟩⟩,
   .regular ⟨.polynomial 34,[11, 329, 13, 29, 3, 332, 306],⟨areaIndex (0,2,7),true,(69201/500000)⟩⟩, .regular ⟨.polynomial 12,[10, 321, 13, 342, 37, 327, 310],⟨areaIndex (2,4,8),true,(30753/250000)⟩⟩,
   .regular ⟨.polynomial 15,[0, 2, 322],⟨areaIndex (2,4,5),true,(10613/31250)⟩⟩, .regular ⟨.polynomial 36,[17],⟨areaIndex (0,3,4),false,(408571/500000)⟩⟩,
   .regular ⟨.polynomial 17,[1],⟨areaIndex (2,4,9),false,(20637/31250)⟩⟩, .regular ⟨.polynomial 18,[14],⟨areaIndex (1,2,5),true,(3799/12500)⟩⟩,
   .regular ⟨.polynomial 19,[18],⟨areaIndex (3,4,5),false,(149061/500000)⟩⟩, .regular ⟨.polynomial 20,[13],⟨areaIndex (2,4,5),false,(686429/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(686429/1000000)⟩, ⟨areaIndex (3,4,5),false,(149061/500000)⟩, ⟨areaIndex (1,2,5),true,(3799/12500)⟩,
   ⟨areaIndex (2,4,9),false,(20637/31250)⟩, ⟨areaIndex (0,3,4),false,(408571/500000)⟩, ⟨areaIndex (2,4,5),true,(10613/31250)⟩,
   ⟨areaIndex (2,4,8),true,(30753/250000)⟩, ⟨areaIndex (0,2,7),true,(69201/500000)⟩, ⟨areaIndex (2,5,8),true,(30901/250000)⟩,
   ⟨areaIndex (4,8,9),true,(143257/1000000)⟩, ⟨areaIndex (2,5,7),true,(146669/1000000)⟩, ⟨areaIndex (0,1,9),true,(116261/1000000)⟩] ++ state24

theorem steps25_checked : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 20,[5],⟨areaIndex (2,3,4),false,(20637/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,7, false⟩,[324, 350, 361, 24, 8, 38, 341],⟨areaIndex (2,7,8),true,(102029/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,2,9, true⟩,[320, 11, 20, 362, 323, 5],⟨areaIndex (2,8,9),false,(593337/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[319, 333, 349, 354, 26, 364, 21],⟨areaIndex (0,7,8),true,(128727/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[319, 332, 29, 353, 355, 30, 16],⟨areaIndex (3,7,8),true,(122251/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[4, 31, 345, 347, 372, 27, 24],⟨areaIndex (0,1,7),true,(138709/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[5, 32, 346, 348, 8, 358, 22],⟨areaIndex (1,5,7),true,(43683/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[6, 33, 347, 349, 27, 12],⟨areaIndex (2,5,7),true,(14667/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[7, 34, 348, 350, 298, 344],⟨areaIndex (3,5,7),false,(638443/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[8, 35, 349, 351, 9, 10],⟨areaIndex (4,5,7),false,(535077/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[7, 335, 347, 8, 24, 344, 343],⟨areaIndex (3,4,7),true,(31893/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[2, 337, 6, 342, 363, 4],⟨areaIndex (1,5,8),true,(34797/250000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(34797/250000)⟩, ⟨areaIndex (3,4,7),true,(31893/250000)⟩, ⟨areaIndex (4,5,7),false,(535077/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(638443/1000000)⟩, ⟨areaIndex (2,5,7),true,(14667/100000)⟩, ⟨areaIndex (1,5,7),true,(43683/125000)⟩,
   ⟨areaIndex (0,1,7),true,(138709/1000000)⟩, ⟨areaIndex (3,7,8),true,(122251/1000000)⟩, ⟨areaIndex (0,7,8),true,(128727/1000000)⟩,
   ⟨areaIndex (2,8,9),false,(593337/1000000)⟩, ⟨areaIndex (2,7,8),true,(102029/1000000)⟩, ⟨areaIndex (2,3,4),false,(20637/31250)⟩] ++ state25

theorem steps26_checked : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[3, 338, 7, 343, 32, 4],⟨areaIndex (2,5,8),true,(24721/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[3, 339, 46, 341, 32, 377, 7],⟨areaIndex (0,1,8),true,(7087/50000)⟩⟩,
   .support 35 ⟨areaIndex (0,1,4), areaIndex (0,3,4), areaIndex (0,1,3), (1156/625)⟩ [33, 18] ⟨areaIndex (0,1,3),true,(36587/200000)⟩, .regular ⟨.polynomial 22,[13, 341],⟨areaIndex (2,3,5),true,(701879/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[2, 376, 365],⟨areaIndex (0,1,4),true,(16387/50000)⟩⟩, .regular ⟨.polynomial 24,[13, 373, 342],⟨areaIndex (0,8,9),true,(314727/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[360, 358, 7],⟨areaIndex (2,3,4),true,(78393/250000)⟩⟩, .regular ⟨.polynomial 31,[350, 14, 345],⟨areaIndex (3,5,7),true,(308251/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[37, 348, 4, 369, 22, 354, 337],⟨areaIndex (2,4,8),true,(123013/1000000)⟩⟩, .regular ⟨.polynomial 15,[0, 8, 349],⟨areaIndex (2,4,5),true,(169809/500000)⟩⟩,
   .regular ⟨.polynomial 36,[7],⟨areaIndex (0,3,4),false,(163413/200000)⟩⟩, .regular ⟨.polynomial 19,[7],⟨areaIndex (3,4,5),false,(298121/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(298121/1000000)⟩, ⟨areaIndex (0,3,4),false,(163413/200000)⟩, ⟨areaIndex (2,4,5),true,(169809/500000)⟩,
   ⟨areaIndex (2,4,8),true,(123013/1000000)⟩, ⟨areaIndex (3,5,7),true,(308251/1000000)⟩, ⟨areaIndex (2,3,4),true,(78393/250000)⟩,
   ⟨areaIndex (0,8,9),true,(314727/1000000)⟩, ⟨areaIndex (0,1,4),true,(16387/50000)⟩, ⟨areaIndex (2,3,5),true,(701879/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(36587/200000)⟩, ⟨areaIndex (0,1,8),true,(7087/50000)⟩, ⟨areaIndex (2,5,8),true,(24721/200000)⟩] ++ state26

theorem steps27_checked : replayFast facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 20,[5],⟨areaIndex (2,4,5),false,(171607/250000)⟩⟩, .regular ⟨.polynomial 20,[3],⟨areaIndex (2,3,4),false,(330191/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[342, 356, 372, 377, 12, 387, 8],⟨areaIndex (0,7,8),true,(32183/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[342, 355, 15, 376, 44, 8, 11],⟨areaIndex (2,3,8),true,(349103/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[2, 17, 368, 370, 395, 13, 11],⟨areaIndex (0,1,7),true,(138723/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[3, 18, 369, 371, 4, 5],⟨areaIndex (4,5,7),false,(133769/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[0, 356, 63, 358, 13, 394, 1],⟨areaIndex (0,1,8),true,(70873/500000)⟩⟩, .support 35 ⟨areaIndex (0,1,4), areaIndex (0,3,4), areaIndex (0,1,3), (1156/625)⟩ [14, 8] ⟨areaIndex (0,1,3),true,(2287/12500)⟩,
   .regular ⟨.polynomial 23,[1, 392, 381],⟨areaIndex (0,1,4),true,(163873/500000)⟩⟩, .regular ⟨.polynomial 24,[6, 389, 358],⟨areaIndex (0,8,9),true,(78683/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[350, 364, 380, 385, 3, 395, 0],⟨areaIndex (0,7,8),true,(128733/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[9, 24, 375, 377, 402, 3, 2],⟨areaIndex (0,1,7),true,(138727/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(138727/1000000)⟩, ⟨areaIndex (0,7,8),true,(128733/1000000)⟩, ⟨areaIndex (0,8,9),true,(78683/250000)⟩,
   ⟨areaIndex (0,1,4),true,(163873/500000)⟩, ⟨areaIndex (0,1,3),true,(2287/12500)⟩, ⟨areaIndex (0,1,8),true,(70873/500000)⟩,
   ⟨areaIndex (4,5,7),false,(133769/250000)⟩, ⟨areaIndex (0,1,7),true,(138723/1000000)⟩, ⟨areaIndex (2,3,8),true,(349103/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(32183/250000)⟩, ⟨areaIndex (2,3,4),false,(330191/500000)⟩, ⟨areaIndex (2,4,5),false,(171607/250000)⟩] ++ state27

theorem steps28_checked : replayFast facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[6, 362, 69, 364, 3, 400, 0],⟨areaIndex (0,1,8),true,(35437/250000)⟩⟩, .regular ⟨.polynomial 23,[0, 397, 386],⟨areaIndex (0,1,4),true,(81937/250000)⟩⟩,
   .regular ⟨.polynomial 24,[3, 394, 363],⟨areaIndex (0,8,9),true,(314733/1000000)⟩⟩, .regular ⟨.polynomial 37,[1],⟨areaIndex (1,3,4),false,(168063/250000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (1,3,4),false,(168063/250000)⟩, ⟨areaIndex (0,8,9),true,(314733/1000000)⟩, ⟨areaIndex (0,1,4),true,(81937/250000)⟩,
   ⟨areaIndex (0,1,8),true,(35437/250000)⟩] ++ state28

theorem steps29_checked : replayFast facts clauses state28 steps29 = some state29 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(314733/1000000)⟩, ⟨areaIndex (1,3,4),false,(168063/250000)⟩, ⟨areaIndex (1,5,7),true,(43683/125000)⟩,
   ⟨areaIndex (2,3,4),true,(78393/250000)⟩, ⟨areaIndex (2,3,8),true,(349103/1000000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (3,5,7),true,(308251/1000000)⟩]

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
  have hb30 := replayFast_sound hs hx hr hb29 steps29_checked
  have hsub : exported.all (state29.contains) = true := by decide +kernel
  intro e he
  exact hb30 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmmmppmpStage0
