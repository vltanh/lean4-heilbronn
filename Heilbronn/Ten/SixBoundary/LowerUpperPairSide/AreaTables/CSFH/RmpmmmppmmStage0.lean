module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage CS_FH/rmpmmmppmm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmmmppmmStage0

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
   Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) false, Bracket.fact (1,4,8) false,
   Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false, Bracket.fact (3,5,7) true,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (1,7,9) false,
   Bracket.fact (0,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(959007739/1000000000)⟩, ⟨areaIndex (2,3,4),false,(431571187/500000000)⟩, ⟨areaIndex (1,4,9),false,(178861/200000)⟩,
   ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩, ⟨areaIndex (1,3,4),false,(178861/200000)⟩, ⟨areaIndex (1,2,9),false,(115417490733/250000000000)⟩,
   ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩,
   ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,3,4),false,(82874830239/100000000000)⟩, ⟨areaIndex (0,1,3),false,(198962623/250000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(279/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,9),true,(279/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,8),true,(279/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,4,9),true,(347/500)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(606061/1000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩,
   ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,8,9),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,1,8),true,(93/1000)⟩,
   ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(21139/200000)⟩,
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
   box_seed hbox hs (1,3,9) false false
      [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3])] (140788110957/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[2, 13]), ((-1),[1, 13])] (115417490733/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cap_seed hs (1,2,3) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.1
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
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
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (198962623/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (606061/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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

def relation1 : Relation := .fan (2,3,5) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨1,0,2,4,9⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨4,1,2,8,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨9,0,1,2,4⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨9,0,4,7,8⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .six 1 2 0 4 8 9

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 4 9 0 1 3 7

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 4 9 0 1 3 8

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 7 8 1 2 3 5

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .affine (1,2,4,8)

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (1,3,4,8)

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (1,4,7,8)

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .affine (2,4,5,8)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (2,4,7,9)

def clause17 : Clause := [(relation17.index facts true).getD []]

def terms18 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause18 : Clause := [(terms18.index facts).getD []]

theorem clause18_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause18).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms18 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms18,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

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

def terms21 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause21 : Clause := [(terms21.index facts).getD []]

theorem clause21_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause21).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms21 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms21,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation22 : Relation := .fan (0,3,5) 8

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .fan (0,4,7) 8

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .fan (0,8,9) 7

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .fan (1,2,3) 7

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .fan (1,2,4) 8

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .fan (2,3,4) 7

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .fan (2,4,5) 8

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .fan (2,4,9) 7

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .six 2 4 3 5 7 8

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .affine (3,5,7,8)

def clause31 : Clause := [(relation31.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   clause18_holds S hbox hs,
   clause19_holds S hs,
   clause20_holds S hs,
   clause21_holds S hs,
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[8, 46, 14],⟨areaIndex (0,8,9),false,(694137/1000000)⟩⟩, .regular ⟨.polynomial 1,[1, 33, 27],⟨areaIndex (3,5,7),false,(48313/62500)⟩⟩,
   .regular ⟨.polynomial 2,[57, 41, 54, 44, 13],⟨areaIndex (1,2,5),true,(1616/15625)⟩⟩, .regular ⟨.polynomial 3,[58, 39, 56, 43, 9],⟨areaIndex (0,1,9),true,(47927/500000)⟩⟩,
   .regular ⟨.polynomial 4,[37, 33, 36, 34, 5],⟨areaIndex (2,5,7),true,(26209/250000)⟩⟩, .regular ⟨.polynomial 5,[42, 32, 41, 33, 11],⟨areaIndex (4,8,9),true,(116627/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[39, 19, 1, 25, 4],⟨areaIndex (2,5,8),true,(96107/1000000)⟩⟩, .regular ⟨.polynomial 7,[3, 34, 52, 47, 9],⟨areaIndex (0,2,9),true,(102073/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[53, 20, 52, 2, 7],⟨areaIndex (4,7,9),true,(108607/1000000)⟩⟩, .regular ⟨.polynomial 9,[55, 49, 3, 64, 52, 50, 17],⟨areaIndex (1,2,8),true,(1728/15625)⟩⟩,
   .regular ⟨.polynomial 10,[64, 1, 48, 55, 61, 31, 12],⟨areaIndex (0,3,7),true,(51319/500000)⟩⟩, .regular ⟨.polynomial 11,[65, 5, 59, 47, 61, 32, 19],⟨areaIndex (1,3,8),true,(105851/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(105851/1000000)⟩, ⟨areaIndex (0,3,7),true,(51319/500000)⟩, ⟨areaIndex (1,2,8),true,(1728/15625)⟩,
   ⟨areaIndex (4,7,9),true,(108607/1000000)⟩, ⟨areaIndex (0,2,9),true,(102073/1000000)⟩, ⟨areaIndex (2,5,8),true,(96107/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(116627/1000000)⟩, ⟨areaIndex (2,5,7),true,(26209/250000)⟩, ⟨areaIndex (0,1,9),true,(47927/500000)⟩,
   ⟨areaIndex (1,2,5),true,(1616/15625)⟩, ⟨areaIndex (3,5,7),false,(48313/62500)⟩, ⟨areaIndex (0,8,9),false,(694137/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[54, 25, 51, 37, 9, 30, 12],⟨areaIndex (1,7,8),true,(47929/500000)⟩⟩, .regular ⟨.polynomial 13,[3, 50, 41],⟨areaIndex (1,2,4),true,(18537/62500)⟩⟩,
   .regular ⟨.polynomial 14,[2, 51, 36],⟨areaIndex (1,3,4),true,(291851/1000000)⟩⟩, .regular ⟨.polynomial 15,[52, 2, 30],⟨areaIndex (1,4,7),true,(140929/500000)⟩⟩,
   .regular ⟨.polynomial 16,[44, 9, 32],⟨areaIndex (2,4,5),true,(282107/1000000)⟩⟩, .regular ⟨.polynomial 17,[46, 41, 8],⟨areaIndex (2,4,9),true,(294607/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[1],⟨areaIndex (2,4,9),false,(717893/1000000)⟩⟩, .regular ⟨.polynomial 18,[1],⟨areaIndex (2,4,5),false,(705393/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[62],⟨areaIndex (1,2,5),true,(279/1000)⟩⟩, .regular ⟨.polynomial 20,[44],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 20,[55],⟨areaIndex (3,4,5),false,(153/500)⟩⟩, .regular ⟨.polynomial 21,[6],⟨areaIndex (2,3,4),false,(717893/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(717893/1000000)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (1,2,5),true,(279/1000)⟩, ⟨areaIndex (2,4,5),false,(705393/1000000)⟩, ⟨areaIndex (2,4,9),false,(717893/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(294607/1000000)⟩, ⟨areaIndex (2,4,5),true,(282107/1000000)⟩, ⟨areaIndex (1,4,7),true,(140929/500000)⟩,
   ⟨areaIndex (1,3,4),true,(291851/1000000)⟩, ⟨areaIndex (1,2,4),true,(18537/62500)⟩, ⟨areaIndex (1,7,8),true,(47929/500000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[34, 46, 70, 72, 75, 62, 8],⟨areaIndex (1,7,8),true,(114193/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[34, 42, 69, 14, 80, 67, 65],⟨areaIndex (1,2,7),true,(4599/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[34, 20, 69, 72, 81, 12, 66],⟨areaIndex (1,2,8),true,(157537/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,0,9, true⟩,[33, 55, 64, 0, 23, 19, 35],⟨areaIndex (0,8,9),false,(645421/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,1,9, true⟩,[34, 56, 65, 1, 68, 30],⟨areaIndex (1,8,9),false,(668769/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,2,3, true⟩,[35, 57, 66, 2, 36, 5],⟨areaIndex (2,3,8),false,(31449/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,2,9, true⟩,[36, 58, 67, 3, 35, 11],⟨areaIndex (2,8,9),false,(150283/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,4,9, true⟩,[37, 59, 68, 4, 67, 13],⟨areaIndex (4,8,9),true,(118497/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[36, 54, 69, 20, 84, 81, 79],⟨areaIndex (0,5,8),true,(56171/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[36, 50, 68, 71, 83, 81, 76],⟨areaIndex (0,7,8),true,(117573/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[5, 46, 69, 9, 19, 56, 55],⟨areaIndex (3,4,7),true,(30163/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,4,9, true⟩,[6, 47, 70, 10, 71, 3],⟨areaIndex (4,7,9),true,(112987/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(112987/1000000)⟩, ⟨areaIndex (3,4,7),true,(30163/250000)⟩, ⟨areaIndex (0,7,8),true,(117573/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(56171/500000)⟩, ⟨areaIndex (4,8,9),true,(118497/1000000)⟩, ⟨areaIndex (2,8,9),false,(150283/250000)⟩,
   ⟨areaIndex (2,3,8),false,(31449/50000)⟩, ⟨areaIndex (1,8,9),false,(668769/1000000)⟩, ⟨areaIndex (0,8,9),false,(645421/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(157537/1000000)⟩, ⟨areaIndex (1,2,7),true,(4599/40000)⟩, ⟨areaIndex (1,7,8),true,(114193/1000000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[12, 1, 65, 68, 69, 19],⟨areaIndex (2,5,7),true,(2529/20000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[13, 2, 66, 69, 15, 60],⟨areaIndex (3,5,7),false,(659957/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[14, 3, 67, 70, 18, 15],⟨areaIndex (4,5,7),false,(562273/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[17, 58, 32, 70, 94, 93, 91],⟨areaIndex (0,1,8),true,(101291/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[10, 58, 65, 72, 95, 94, 0],⟨areaIndex (0,1,7),true,(26449/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[10, 53, 65, 66, 75, 63, 62],⟨areaIndex (3,4,7),true,(4871/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[4, 55, 60, 61, 96, 94, 1],⟨areaIndex (0,1,8),true,(10583/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[5, 56, 61, 62, 76, 6],⟨areaIndex (2,5,8),true,(3613/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[5, 57, 59, 60, 30, 23, 18],⟨areaIndex (1,2,8),true,(10759/62500)⟩⟩, .regular ⟨.polynomial 22,[93, 12, 64],⟨areaIndex (0,3,5),true,(149171/500000)⟩⟩,
   .regular ⟨.polynomial 23,[92, 12, 61],⟨areaIndex (0,4,7),true,(303573/1000000)⟩⟩, .regular ⟨.polynomial 24,[13, 91, 59],⟨areaIndex (0,8,9),true,(303573/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(303573/1000000)⟩, ⟨areaIndex (0,4,7),true,(303573/1000000)⟩, ⟨areaIndex (0,3,5),true,(149171/500000)⟩,
   ⟨areaIndex (1,2,8),true,(10759/62500)⟩, ⟨areaIndex (2,5,8),true,(3613/31250)⟩, ⟨areaIndex (0,1,8),true,(10583/100000)⟩,
   ⟨areaIndex (3,4,7),true,(4871/40000)⟩, ⟨areaIndex (0,1,7),true,(26449/250000)⟩, ⟨areaIndex (0,1,8),true,(101291/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(562273/1000000)⟩, ⟨areaIndex (3,5,7),false,(659957/1000000)⟩, ⟨areaIndex (2,5,7),true,(2529/20000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 25,[22, 86, 80],⟨areaIndex (1,2,3),true,(12039/40000)⟩⟩, .regular ⟨.polynomial 26,[4, 86, 77],⟨areaIndex (1,2,4),true,(5596/15625)⟩⟩,
   .regular ⟨.polynomial 27,[82, 79, 8],⟨areaIndex (2,3,4),true,(12311/40000)⟩⟩, .regular ⟨.polynomial 28,[79, 7, 67],⟨areaIndex (2,4,5),true,(18851/62500)⟩⟩,
   .regular ⟨.polynomial 29,[81, 76, 16],⟨areaIndex (2,4,9),true,(298987/1000000)⟩⟩, .regular ⟨.polynomial 4,[86, 82, 85, 1, 29],⟨areaIndex (2,5,7),true,(128977/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[91, 1, 90, 82, 60],⟨areaIndex (4,8,9),true,(59511/500000)⟩⟩, .regular ⟨.polynomial 6,[88, 68, 1, 74, 17],⟨areaIndex (2,5,8),true,(28993/250000)⟩⟩,
   .regular ⟨.polynomial 7,[52, 3, 101, 96, 58],⟨areaIndex (0,2,9),true,(13027/125000)⟩⟩, .regular ⟨.polynomial 8,[102, 69, 101, 2, 29],⟨areaIndex (4,7,9),true,(117149/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[112, 3, 106, 94, 15, 79, 66],⟨areaIndex (1,3,8),true,(13459/125000)⟩⟩, .regular ⟨.polynomial 16,[87, 3, 75],⟨areaIndex (2,4,5),true,(75493/250000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(75493/250000)⟩, ⟨areaIndex (1,3,8),true,(13459/125000)⟩, ⟨areaIndex (4,7,9),true,(117149/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(13027/125000)⟩, ⟨areaIndex (2,5,8),true,(28993/250000)⟩, ⟨areaIndex (4,8,9),true,(59511/500000)⟩,
   ⟨areaIndex (2,5,7),true,(128977/1000000)⟩, ⟨areaIndex (2,4,9),true,(298987/1000000)⟩, ⟨areaIndex (2,4,5),true,(18851/62500)⟩,
   ⟨areaIndex (2,3,4),true,(12311/40000)⟩, ⟨areaIndex (1,2,4),true,(5596/15625)⟩, ⟨areaIndex (1,2,3),true,(12039/40000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 17,[89, 84, 2],⟨areaIndex (2,4,9),true,(303149/1000000)⟩⟩, .regular ⟨.polynomial 18,[1],⟨areaIndex (2,4,9),false,(174507/250000)⟩⟩,
   .regular ⟨.polynomial 19,[13],⟨areaIndex (1,2,5),true,(12039/40000)⟩⟩, .regular ⟨.polynomial 21,[12],⟨areaIndex (2,4,5),false,(27689/40000)⟩⟩,
   .regular ⟨.polynomial 21,[4],⟨areaIndex (2,3,4),false,(174507/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[73, 7, 109, 18, 120, 15, 105],⟨areaIndex (1,2,7),true,(15127/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[74, 11, 18, 112, 121, 16, 106],⟨areaIndex (1,2,8),true,(46113/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,0,9, true⟩,[73, 95, 104, 0, 63, 10, 75],⟨areaIndex (0,8,9),false,(161291/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,2,3, true⟩,[74, 96, 105, 1, 75, 3],⟨areaIndex (2,3,8),false,(306939/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,2,9, true⟩,[75, 97, 106, 2, 74, 7],⟨areaIndex (2,8,9),false,(58603/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,4,9, true⟩,[76, 98, 107, 3, 106, 9],⟨areaIndex (4,8,9),true,(119521/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[75, 93, 108, 12, 123, 25, 118],⟨areaIndex (0,5,8),true,(114353/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(114353/1000000)⟩, ⟨areaIndex (4,8,9),true,(119521/1000000)⟩, ⟨areaIndex (2,8,9),false,(58603/100000)⟩,
   ⟨areaIndex (2,3,8),false,(306939/500000)⟩, ⟨areaIndex (0,8,9),false,(161291/250000)⟩, ⟨areaIndex (1,2,8),true,(46113/250000)⟩,
   ⟨areaIndex (1,2,7),true,(15127/125000)⟩, ⟨areaIndex (2,3,4),false,(174507/250000)⟩, ⟨areaIndex (2,4,5),false,(27689/40000)⟩,
   ⟨areaIndex (1,2,5),true,(12039/40000)⟩, ⟨areaIndex (2,4,9),false,(174507/250000)⟩, ⟨areaIndex (2,4,9),true,(303149/1000000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[75, 89, 107, 110, 29, 120, 24],⟨areaIndex (0,7,8),true,(61257/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[8, 31, 102, 105, 106, 13],⟨areaIndex (2,5,7),true,(26539/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[9, 32, 103, 106, 52, 97],⟨areaIndex (3,5,7),false,(326463/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[10, 33, 104, 107, 11, 52],⟨areaIndex (4,5,7),false,(548541/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[7, 94, 101, 108, 131, 130, 33],⟨areaIndex (0,1,7),true,(53399/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[7, 89, 101, 102, 26, 99, 98],⟨areaIndex (3,4,7),true,(127083/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[3, 91, 96, 97, 132, 130, 1],⟨areaIndex (0,1,8),true,(106111/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[4, 92, 97, 98, 112, 5],⟨areaIndex (2,5,8),true,(471/4000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[4, 93, 95, 96, 30, 17, 14],⟨areaIndex (1,2,8),true,(191729/1000000)⟩⟩, .regular ⟨.polynomial 22,[129, 9, 100],⟨areaIndex (0,3,5),true,(300353/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[128, 9, 97],⟨areaIndex (0,4,7),true,(154257/500000)⟩⟩, .regular ⟨.polynomial 24,[10, 127, 95],⟨areaIndex (0,8,9),true,(154257/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(154257/500000)⟩, ⟨areaIndex (0,4,7),true,(154257/500000)⟩, ⟨areaIndex (0,3,5),true,(300353/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(191729/1000000)⟩, ⟨areaIndex (2,5,8),true,(471/4000)⟩, ⟨areaIndex (0,1,8),true,(106111/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(127083/1000000)⟩, ⟨areaIndex (0,1,7),true,(53399/500000)⟩, ⟨areaIndex (4,5,7),false,(548541/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(326463/500000)⟩, ⟨areaIndex (2,5,7),true,(26539/200000)⟩, ⟨areaIndex (0,7,8),true,(61257/500000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 25,[18, 122, 116],⟨areaIndex (1,2,3),true,(38377/125000)⟩⟩, .regular ⟨.polynomial 26,[4, 122, 113],⟨areaIndex (1,2,4),true,(377729/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[118, 115, 8],⟨areaIndex (2,3,4),true,(313083/1000000)⟩⟩, .regular ⟨.polynomial 28,[115, 7, 103],⟨areaIndex (2,4,5),true,(243/800)⟩⟩,
   .regular ⟨.polynomial 4,[121, 117, 120, 0, 23],⟨areaIndex (2,5,7),true,(33233/250000)⟩⟩, .regular ⟨.polynomial 6,[122, 102, 0, 108, 14],⟨areaIndex (2,5,8),true,(14723/125000)⟩⟩,
   .regular ⟨.polynomial 7,[86, 29, 135, 130, 92],⟨areaIndex (0,2,9),true,(52331/500000)⟩⟩, .regular ⟨.polynomial 8,[136, 103, 135, 20, 23],⟨areaIndex (4,7,9),true,(29317/250000)⟩⟩,
   .regular ⟨.polynomial 11,[146, 21, 140, 128, 13, 113, 100],⟨areaIndex (1,3,8),true,(107799/1000000)⟩⟩, .regular ⟨.polynomial 16,[121, 3, 109],⟨areaIndex (2,4,5),true,(37973/125000)⟩⟩,
   .regular ⟨.polynomial 17,[123, 118, 2],⟨areaIndex (2,4,9),true,(75817/250000)⟩⟩, .regular ⟨.polynomial 18,[1],⟨areaIndex (2,4,9),false,(87027/125000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,4,9),false,(87027/125000)⟩, ⟨areaIndex (2,4,9),true,(75817/250000)⟩, ⟨areaIndex (2,4,5),true,(37973/125000)⟩,
   ⟨areaIndex (1,3,8),true,(107799/1000000)⟩, ⟨areaIndex (4,7,9),true,(29317/250000)⟩, ⟨areaIndex (0,2,9),true,(52331/500000)⟩,
   ⟨areaIndex (2,5,8),true,(14723/125000)⟩, ⟨areaIndex (2,5,7),true,(33233/250000)⟩, ⟨areaIndex (2,4,5),true,(243/800)⟩,
   ⟨areaIndex (2,3,4),true,(313083/1000000)⟩, ⟨areaIndex (1,2,4),true,(377729/1000000)⟩, ⟨areaIndex (1,2,3),true,(38377/125000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 19,[11],⟨areaIndex (1,2,5),true,(38377/125000)⟩⟩, .regular ⟨.polynomial 21,[10],⟨areaIndex (2,4,5),false,(686917/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[4],⟨areaIndex (2,3,4),false,(87027/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[107, 7, 143, 16, 154, 13, 139],⟨areaIndex (1,2,7),true,(24617/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[108, 29, 16, 146, 155, 14, 140],⟨areaIndex (1,2,8),true,(38561/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,0,9, true⟩,[107, 129, 138, 0, 97, 10, 109],⟨areaIndex (0,8,9),false,(64511/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,2,3, true⟩,[108, 130, 139, 1, 109, 3],⟨areaIndex (2,3,8),false,(49/80)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,2,9, true⟩,[109, 131, 140, 2, 108, 7],⟨areaIndex (2,8,9),false,(146163/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,4,9, true⟩,[110, 132, 141, 3, 140, 9],⟨areaIndex (4,8,9),true,(7471/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[109, 127, 142, 12, 157, 23, 152],⟨areaIndex (0,5,8),true,(57281/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[109, 123, 141, 144, 27, 154, 22],⟨areaIndex (0,7,8),true,(30801/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[8, 29, 136, 139, 140, 13],⟨areaIndex (2,5,7),true,(133283/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(133283/1000000)⟩, ⟨areaIndex (0,7,8),true,(30801/250000)⟩, ⟨areaIndex (0,5,8),true,(57281/500000)⟩,
   ⟨areaIndex (4,8,9),true,(7471/62500)⟩, ⟨areaIndex (2,8,9),false,(146163/250000)⟩, ⟨areaIndex (2,3,8),false,(49/80)⟩,
   ⟨areaIndex (0,8,9),false,(64511/100000)⟩, ⟨areaIndex (1,2,8),true,(38561/200000)⟩, ⟨areaIndex (1,2,7),true,(24617/200000)⟩,
   ⟨areaIndex (2,3,4),false,(87027/125000)⟩, ⟨areaIndex (2,4,5),false,(686917/1000000)⟩, ⟨areaIndex (1,2,5),true,(38377/125000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[9, 30, 137, 140, 86, 131],⟨areaIndex (3,5,7),false,(130453/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[10, 31, 138, 141, 11, 86],⟨areaIndex (4,5,7),false,(544277/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[7, 128, 135, 142, 165, 164, 31],⟨areaIndex (0,1,7),true,(13359/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[7, 123, 135, 136, 24, 133, 132],⟨areaIndex (3,4,7),true,(16001/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[3, 125, 130, 131, 166, 164, 1],⟨areaIndex (0,1,8),true,(21227/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[4, 126, 131, 132, 146, 5],⟨areaIndex (2,5,8),true,(58977/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[4, 127, 129, 130, 28, 17, 14],⟨areaIndex (1,2,8),true,(198023/1000000)⟩⟩, .regular ⟨.polynomial 22,[163, 9, 134],⟨areaIndex (0,3,5),true,(150281/500000)⟩⟩,
   .regular ⟨.polynomial 23,[162, 9, 131],⟨areaIndex (0,4,7),true,(77301/250000)⟩⟩, .regular ⟨.polynomial 24,[10, 161, 129],⟨areaIndex (0,8,9),true,(77301/250000)⟩⟩,
   .regular ⟨.polynomial 25,[18, 156, 150],⟨areaIndex (1,2,3),true,(61817/200000)⟩⟩, .regular ⟨.polynomial 26,[4, 156, 147],⟨areaIndex (1,2,4),true,(384023/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(384023/1000000)⟩, ⟨areaIndex (1,2,3),true,(61817/200000)⟩, ⟨areaIndex (0,8,9),true,(77301/250000)⟩,
   ⟨areaIndex (0,4,7),true,(77301/250000)⟩, ⟨areaIndex (0,3,5),true,(150281/500000)⟩, ⟨areaIndex (1,2,8),true,(198023/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(58977/500000)⟩, ⟨areaIndex (0,1,8),true,(21227/200000)⟩, ⟨areaIndex (3,4,7),true,(16001/125000)⟩,
   ⟨areaIndex (0,1,7),true,(13359/125000)⟩, ⟨areaIndex (4,5,7),false,(544277/1000000)⟩, ⟨areaIndex (3,5,7),false,(130453/200000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 27,[152, 149, 8],⟨areaIndex (2,3,4),true,(39251/125000)⟩⟩, .regular ⟨.polynomial 28,[149, 7, 137],⟨areaIndex (2,4,5),true,(151977/500000)⟩⟩,
   .regular ⟨.polynomial 4,[155, 151, 154, 0, 23],⟨areaIndex (2,5,7),true,(26661/200000)⟩⟩, .regular ⟨.polynomial 6,[156, 136, 0, 142, 14],⟨areaIndex (2,5,8),true,(117957/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[169, 136, 168, 19, 22],⟨areaIndex (4,7,9),true,(733/6250)⟩⟩, .regular ⟨.polynomial 11,[179, 20, 173, 161, 12, 146, 133],⟨areaIndex (1,3,8),true,(21561/200000)⟩⟩,
   .regular ⟨.polynomial 16,[154, 2, 142],⟨areaIndex (2,4,5),true,(303957/1000000)⟩⟩, .regular ⟨.polynomial 17,[156, 151, 2],⟨areaIndex (2,4,9),true,(3791/12500)⟩⟩,
   .regular ⟨.polynomial 18,[1],⟨areaIndex (2,4,9),false,(696043/1000000)⟩⟩, .regular ⟨.polynomial 19,[10],⟨areaIndex (1,2,5),true,(61817/200000)⟩⟩,
   .regular ⟨.polynomial 21,[9],⟨areaIndex (2,4,5),false,(85749/125000)⟩⟩, .regular ⟨.polynomial 21,[4],⟨areaIndex (2,3,4),false,(696043/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(696043/1000000)⟩, ⟨areaIndex (2,4,5),false,(85749/125000)⟩, ⟨areaIndex (1,2,5),true,(61817/200000)⟩,
   ⟨areaIndex (2,4,9),false,(696043/1000000)⟩, ⟨areaIndex (2,4,9),true,(3791/12500)⟩, ⟨areaIndex (2,4,5),true,(303957/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(21561/200000)⟩, ⟨areaIndex (4,7,9),true,(733/6250)⟩, ⟨areaIndex (2,5,8),true,(117957/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(26661/200000)⟩, ⟨areaIndex (2,4,5),true,(151977/500000)⟩, ⟨areaIndex (2,3,4),true,(39251/125000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[140, 7, 176, 15, 187, 12, 172],⟨areaIndex (1,2,7),true,(123751/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,2,3, true⟩,[139, 161, 170, 18, 140, 1],⟨areaIndex (2,3,8),false,(38273/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,2,9, true⟩,[140, 162, 171, 19, 139, 5],⟨areaIndex (2,8,9),false,(14613/25000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,4,9, true⟩,[141, 163, 172, 20, 171, 7],⟨areaIndex (4,8,9),true,(119537/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[140, 158, 173, 10, 188, 20, 183],⟨areaIndex (0,5,8),true,(14323/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[140, 154, 172, 175, 24, 185, 19],⟨areaIndex (0,7,8),true,(61649/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[6, 26, 167, 170, 171, 11],⟨areaIndex (2,5,7),true,(133339/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[7, 27, 168, 171, 117, 162],⟨areaIndex (3,5,7),false,(326101/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[8, 28, 169, 172, 9, 117],⟨areaIndex (4,5,7),false,(135891/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[7, 159, 166, 173, 196, 195, 28],⟨areaIndex (0,1,7),true,(53439/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[7, 154, 166, 167, 21, 164, 163],⟨areaIndex (3,4,7),true,(128163/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[3, 156, 161, 162, 197, 195, 1],⟨areaIndex (0,1,8),true,(106137/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(106137/1000000)⟩, ⟨areaIndex (3,4,7),true,(128163/1000000)⟩, ⟨areaIndex (0,1,7),true,(53439/500000)⟩,
   ⟨areaIndex (4,5,7),false,(135891/250000)⟩, ⟨areaIndex (3,5,7),false,(326101/500000)⟩, ⟨areaIndex (2,5,7),true,(133339/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(61649/500000)⟩, ⟨areaIndex (0,5,8),true,(14323/125000)⟩, ⟨areaIndex (4,8,9),true,(119537/1000000)⟩,
   ⟨areaIndex (2,8,9),false,(14613/25000)⟩, ⟨areaIndex (2,3,8),false,(38273/62500)⟩, ⟨areaIndex (1,2,7),true,(123751/1000000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[4, 157, 162, 163, 177, 5],⟨areaIndex (2,5,8),true,(117973/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[4, 158, 160, 161, 25, 15, 12],⟨areaIndex (1,2,8),true,(199991/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[194, 9, 165],⟨areaIndex (0,3,5),true,(37573/125000)⟩⟩, .regular ⟨.polynomial 23,[193, 9, 162],⟨areaIndex (0,4,7),true,(154649/500000)⟩⟩,
   .regular ⟨.polynomial 24,[10, 192, 160],⟨areaIndex (0,8,9),true,(154649/500000)⟩⟩, .regular ⟨.polynomial 25,[16, 187, 181],⟨areaIndex (1,2,3),true,(309751/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[4, 187, 178],⟨areaIndex (1,2,4),true,(385991/1000000)⟩⟩, .regular ⟨.polynomial 27,[183, 180, 8],⟨areaIndex (2,3,4),true,(314163/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[180, 7, 168],⟨areaIndex (2,4,5),true,(303973/1000000)⟩⟩, .regular ⟨.polynomial 7,[149, 25, 198, 193, 155],⟨areaIndex (0,2,9),true,(26169/250000)⟩⟩,
   .regular ⟨.polynomial 30,[174, 182, 167, 2, 173, 183, 23],⟨areaIndex (3,7,8),true,(93023/1000000)⟩⟩, .regular ⟨.polynomial 31,[174, 0, 168],⟨areaIndex (3,5,7),true,(279023/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(279023/1000000)⟩, ⟨areaIndex (3,7,8),true,(93023/1000000)⟩, ⟨areaIndex (0,2,9),true,(26169/250000)⟩,
   ⟨areaIndex (2,4,5),true,(303973/1000000)⟩, ⟨areaIndex (2,3,4),true,(314163/1000000)⟩, ⟨areaIndex (1,2,4),true,(385991/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(309751/1000000)⟩, ⟨areaIndex (0,8,9),true,(154649/500000)⟩, ⟨areaIndex (0,4,7),true,(154649/500000)⟩,
   ⟨areaIndex (0,3,5),true,(37573/125000)⟩, ⟨areaIndex (1,2,8),true,(199991/1000000)⟩, ⟨areaIndex (2,5,8),true,(117973/1000000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 18,[3],⟨areaIndex (2,4,9),false,(696027/1000000)⟩⟩, .regular ⟨.polynomial 19,[7],⟨areaIndex (1,2,5),true,(309751/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[6],⟨areaIndex (2,4,5),false,(685837/1000000)⟩⟩, .regular ⟨.polynomial 21,[6],⟨areaIndex (2,3,4),false,(696027/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[168, 35, 204, 12, 215, 9, 200],⟨areaIndex (1,2,7),true,(123959/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,0,9, true⟩,[167, 189, 198, 15, 157, 7, 169],⟨areaIndex (0,8,9),false,(161277/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,2,9, true⟩,[168, 190, 199, 16, 167, 5],⟨areaIndex (2,8,9),false,(146127/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[167, 185, 200, 37, 215, 16, 210],⟨areaIndex (0,5,8),true,(57293/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[167, 181, 199, 202, 20, 212, 15],⟨areaIndex (0,7,8),true,(123311/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[5, 22, 194, 197, 198, 12],⟨areaIndex (2,5,7),true,(4167/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[6, 23, 195, 198, 144, 189],⟨areaIndex (3,5,7),false,(163049/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[7, 24, 196, 199, 8, 144],⟨areaIndex (4,5,7),false,(543447/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(543447/1000000)⟩, ⟨areaIndex (3,5,7),false,(163049/250000)⟩, ⟨areaIndex (2,5,7),true,(4167/31250)⟩,
   ⟨areaIndex (0,7,8),true,(123311/1000000)⟩, ⟨areaIndex (0,5,8),true,(57293/500000)⟩, ⟨areaIndex (2,8,9),false,(146127/250000)⟩,
   ⟨areaIndex (0,8,9),false,(161277/250000)⟩, ⟨areaIndex (1,2,7),true,(123959/1000000)⟩, ⟨areaIndex (2,3,4),false,(696027/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(685837/1000000)⟩, ⟨areaIndex (1,2,5),true,(309751/1000000)⟩, ⟨areaIndex (2,4,9),false,(696027/1000000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[5, 180, 192, 193, 16, 190, 189],⟨areaIndex (3,4,7),true,(32047/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[2, 182, 14, 188, 202, 3],⟨areaIndex (2,5,8),true,(4719/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[2, 183, 185, 186, 19, 12, 9],⟨areaIndex (1,2,8),true,(40119/200000)⟩⟩, .regular ⟨.polynomial 22,[219, 7, 190],⟨areaIndex (0,3,5),true,(150293/500000)⟩⟩,
   .regular ⟨.polynomial 23,[218, 7, 187],⟨areaIndex (0,4,7),true,(309311/1000000)⟩⟩, .regular ⟨.polynomial 24,[8, 217, 185],⟨areaIndex (0,8,9),true,(309311/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[13, 212, 206],⟨areaIndex (1,2,3),true,(309959/1000000)⟩⟩, .regular ⟨.polynomial 26,[4, 212, 203],⟨areaIndex (1,2,4),true,(77319/200000)⟩⟩,
   .regular ⟨.polynomial 27,[208, 205, 7],⟨areaIndex (2,3,4),true,(78547/250000)⟩⟩, .regular ⟨.polynomial 28,[205, 7, 193],⟨areaIndex (2,4,5),true,(12159/40000)⟩⟩,
   .regular ⟨.polynomial 8,[223, 190, 222, 42, 16],⟨areaIndex (4,7,9),true,(117281/1000000)⟩⟩, .regular ⟨.polynomial 30,[23, 207, 192, 2, 198, 208, 20],⟨areaIndex (3,7,8),true,(1861/20000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(1861/20000)⟩, ⟨areaIndex (4,7,9),true,(117281/1000000)⟩, ⟨areaIndex (2,4,5),true,(12159/40000)⟩,
   ⟨areaIndex (2,3,4),true,(78547/250000)⟩, ⟨areaIndex (1,2,4),true,(77319/200000)⟩, ⟨areaIndex (1,2,3),true,(309959/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(309311/1000000)⟩, ⟨areaIndex (0,4,7),true,(309311/1000000)⟩, ⟨areaIndex (0,3,5),true,(150293/500000)⟩,
   ⟨areaIndex (1,2,8),true,(40119/200000)⟩, ⟨areaIndex (2,5,8),true,(4719/40000)⟩, ⟨areaIndex (3,4,7),true,(32047/250000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 31,[199, 0, 193],⟨areaIndex (3,5,7),true,(5581/20000)⟩⟩, .regular ⟨.polynomial 18,[3],⟨areaIndex (2,4,9),false,(27841/40000)⟩⟩,
   .regular ⟨.polynomial 19,[7],⟨areaIndex (1,2,5),true,(309959/1000000)⟩⟩, .regular ⟨.polynomial 21,[6],⟨areaIndex (2,4,5),false,(171453/250000)⟩⟩,
   .regular ⟨.polynomial 21,[6],⟨areaIndex (2,3,4),false,(27841/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[193, 6, 229, 12, 240, 9, 225],⟨areaIndex (1,2,7),true,(62011/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,2,9, true⟩,[192, 214, 223, 15, 191, 4],⟨areaIndex (2,8,9),false,(584507/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[191, 209, 224, 61, 239, 15, 234],⟨areaIndex (0,5,8),true,(114587/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[191, 205, 223, 226, 44, 236, 14],⟨areaIndex (0,7,8),true,(123313/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[4, 20, 218, 221, 5, 166],⟨areaIndex (4,5,7),false,(135857/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[3, 202, 214, 215, 13, 212, 211],⟨areaIndex (3,4,7),true,(2003/15625)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[1, 204, 206, 207, 15, 8, 5],⟨areaIndex (1,2,8),true,(100389/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(100389/500000)⟩, ⟨areaIndex (3,4,7),true,(2003/15625)⟩, ⟨areaIndex (4,5,7),false,(135857/250000)⟩,
   ⟨areaIndex (0,7,8),true,(123313/1000000)⟩, ⟨areaIndex (0,5,8),true,(114587/1000000)⟩, ⟨areaIndex (2,8,9),false,(584507/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(62011/500000)⟩, ⟨areaIndex (2,3,4),false,(27841/40000)⟩, ⟨areaIndex (2,4,5),false,(171453/250000)⟩,
   ⟨areaIndex (1,2,5),true,(309959/1000000)⟩, ⟨areaIndex (2,4,9),false,(27841/40000)⟩, ⟨areaIndex (3,5,7),true,(5581/20000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 22,[240, 4, 211],⟨areaIndex (0,3,5),true,(300587/1000000)⟩⟩, .regular ⟨.polynomial 23,[239, 4, 208],⟨areaIndex (0,4,7),true,(309313/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[5, 238, 206],⟨areaIndex (0,8,9),true,(309313/1000000)⟩⟩, .regular ⟨.polynomial 25,[9, 233, 227],⟨areaIndex (1,2,3),true,(155011/500000)⟩⟩,
   .regular ⟨.polynomial 26,[4, 233, 224],⟨areaIndex (1,2,4),true,(193389/500000)⟩⟩, .regular ⟨.polynomial 27,[229, 226, 6],⟨areaIndex (2,3,4),true,(19637/62500)⟩⟩,
   .regular ⟨.polynomial 30,[17, 226, 211, 0, 217, 227, 14],⟨areaIndex (3,7,8),true,(46529/500000)⟩⟩, .regular ⟨.polynomial 31,[218, 0, 212],⟨areaIndex (3,5,7),true,(139529/500000)⟩⟩,
   .regular ⟨.polynomial 19,[4],⟨areaIndex (1,2,5),true,(155011/500000)⟩⟩, .regular ⟨.polynomial 21,[3],⟨areaIndex (2,4,5),false,(42863/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[210, 23, 246, 8, 257, 5, 242],⟨areaIndex (1,2,7),true,(62021/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[18, 12, 232, 235, 1, 180],⟨areaIndex (4,5,7),false,(21737/40000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(21737/40000)⟩, ⟨areaIndex (1,2,7),true,(62021/500000)⟩, ⟨areaIndex (2,4,5),false,(42863/62500)⟩,
   ⟨areaIndex (1,2,5),true,(155011/500000)⟩, ⟨areaIndex (3,5,7),true,(139529/500000)⟩, ⟨areaIndex (3,7,8),true,(46529/500000)⟩,
   ⟨areaIndex (2,3,4),true,(19637/62500)⟩, ⟨areaIndex (1,2,4),true,(193389/500000)⟩, ⟨areaIndex (1,2,3),true,(155011/500000)⟩,
   ⟨areaIndex (0,8,9),true,(309313/1000000)⟩, ⟨areaIndex (0,4,7),true,(309313/1000000)⟩, ⟨areaIndex (0,3,5),true,(300587/1000000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[17, 216, 228, 229, 6, 226, 225],⟨areaIndex (3,4,7),true,(128193/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[1, 218, 220, 221, 8, 4, 2],⟨areaIndex (1,2,8),true,(200833/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[3, 244, 238],⟨areaIndex (1,2,3),true,(155021/500000)⟩⟩, .regular ⟨.polynomial 26,[1, 244, 235],⟨areaIndex (1,2,4),true,(386833/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[240, 237, 3],⟨areaIndex (2,3,4),true,(314193/1000000)⟩⟩, .regular ⟨.polynomial 30,[9, 237, 222, 0, 228, 238, 7],⟨areaIndex (3,7,8),true,(4653/50000)⟩⟩,
   .regular ⟨.polynomial 31,[229, 0, 223],⟨areaIndex (3,5,7),true,(13953/50000)⟩⟩, .regular ⟨.polynomial 19,[4],⟨areaIndex (1,2,5),true,(155021/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[220, 33, 256, 18, 267, 4, 252],⟨areaIndex (1,2,7),true,(124047/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[9, 226, 228, 229, 5, 1, 0],⟨areaIndex (1,2,8),true,(200849/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[1, 252, 246],⟨areaIndex (1,2,3),true,(310047/1000000)⟩⟩, .regular ⟨.polynomial 26,[1, 252, 243],⟨areaIndex (1,2,4),true,(386849/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(386849/1000000)⟩, ⟨areaIndex (1,2,3),true,(310047/1000000)⟩, ⟨areaIndex (1,2,8),true,(200849/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(124047/1000000)⟩, ⟨areaIndex (1,2,5),true,(155021/500000)⟩, ⟨areaIndex (3,5,7),true,(13953/50000)⟩,
   ⟨areaIndex (3,7,8),true,(4653/50000)⟩, ⟨areaIndex (2,3,4),true,(314193/1000000)⟩, ⟨areaIndex (1,2,4),true,(386833/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(155021/500000)⟩, ⟨areaIndex (1,2,8),true,(200833/1000000)⟩, ⟨areaIndex (3,4,7),true,(128193/1000000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 19,[1],⟨areaIndex (1,2,5),true,(310047/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[225, 38, 261, 23, 272, 1, 257],⟨areaIndex (1,2,7),true,(124049/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[14, 231, 233, 234, 2, 1, 0],⟨areaIndex (1,2,8),true,(100427/500000)⟩⟩, .regular ⟨.polynomial 25,[1, 257, 251],⟨areaIndex (1,2,3),true,(310049/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[1, 257, 248],⟨areaIndex (1,2,4),true,(193427/500000)⟩⟩, .regular ⟨.polynomial 12,[1, 234, 260, 246, 4, 11, 199],⟨areaIndex (1,7,8),true,(25149/200000)⟩⟩,
   .regular ⟨.polynomial 15,[259, 0, 237],⟨areaIndex (1,4,7),true,(62349/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[231, 44, 267, 29, 278, 2, 263],⟨areaIndex (1,2,7),true,(2481/20000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(2481/20000)⟩, ⟨areaIndex (1,4,7),true,(62349/200000)⟩, ⟨areaIndex (1,7,8),true,(25149/200000)⟩,
   ⟨areaIndex (1,2,4),true,(193427/500000)⟩, ⟨areaIndex (1,2,3),true,(310049/1000000)⟩, ⟨areaIndex (1,2,8),true,(100427/500000)⟩,
   ⟨areaIndex (1,2,7),true,(124049/1000000)⟩, ⟨areaIndex (1,2,5),true,(310047/1000000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(300587/1000000)⟩, ⟨areaIndex (0,5,8),true,(114587/1000000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,8,9),true,(309313/1000000)⟩, ⟨areaIndex (1,2,3),true,(310049/1000000)⟩, ⟨areaIndex (1,2,4),true,(193427/500000)⟩,
   ⟨areaIndex (1,2,7),true,(2481/20000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(62349/200000)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,9),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(314193/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(13953/50000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩]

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
  have hsub : exported.all (state18.contains) = true := by decide +kernel
  intro e he
  exact hb19 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmmmppmmStage0
