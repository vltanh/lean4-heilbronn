module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage SE_HA/rmpppmpm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpppmpmStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(156907/250000)), ((21139/200000),(589857/1000000)), ((93/250),(881577/1000000)), ((83193/200000),(907/1000)), ((79249/250000),(881577/1000000)), ((98447/200000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((84331/200000),(907/1000)), ((70069/500000),(788019/1000000)), ((21133/200000),(64067/100000)), ((10339/31250),(872607/1000000)), ((71/100),(1)), ((119863/1000000),(590741/1000000))]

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
   Bracket.fact (0,4,8) true, Bracket.fact (1,3,7) true, Bracket.fact (2,4,7) false,
   Bracket.fact (4,7,9) true, Bracket.fact (5,7,9) false, Bracket.fact (0,4,7) false,
   Bracket.fact (1,3,8) true, Bracket.fact (1,4,8) true, Bracket.fact (2,4,8) true,
   Bracket.fact (4,8,9) true, Bracket.fact (1,4,7) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,4,9),false,(165123279491/250000000000)⟩, ⟨areaIndex (2,3,5),false,(241351/250000)⟩, ⟨areaIndex (1,4,5),false,(881577/1000000)⟩,
   ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,3,4),false,(161282235907/200000000000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩,
   ⟨areaIndex (0,4,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩,
   ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (0,2,3),false,(218478982411/250000000000)⟩, ⟨areaIndex (0,1,3),false,(198104382451/250000000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,8,9),true,(279/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(279/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(279/1000)⟩,
   ⟨areaIndex (2,4,9),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(79249/250000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,5,8),true,(93/1000)⟩, ⟨areaIndex (1,5,7),true,(279/1000)⟩,
   ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩,
   ⟨areaIndex (1,3,4),true,(279/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩,
   ⟨areaIndex (0,8,9),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,7),true,(279/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(279/1000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩,
   ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(21092371843/62500000000)⟩,
   ⟨areaIndex (0,1,8),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(279/1000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (165123279491/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (241351/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (161282235907/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (775908536049/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (218478982411/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (198104382451/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (79249/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (21092371843/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (2,3,5) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨3,0,1,5,7⟩

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨4,0,2,8,9⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .six 0 1 2 3 5 7

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .six 0 7 2 3 4 5

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .six 0 8 1 3 4 5

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .six 1 3 0 2 5 7

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .six 4 8 0 1 3 5

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .affine (0,1,3,7)

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .affine (0,2,3,7)

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .affine (0,3,5,8)

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .affine (0,4,7,9)

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .affine (1,4,5,8)

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (2,4,5,8)

def clause14 : Clause := [(relation14.index facts true).getD []]

def terms15 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause15 : Clause := [(terms15.index facts).getD []]

theorem clause15_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause15).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms15 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms15,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms16 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause16 : Clause := [(terms16.index facts).getD []]

theorem clause16_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause16).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms16 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms16,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms17 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,4,9)]), ((-1),[(4,5,9)])]

def clause17 : Clause := [(terms17.index facts).getD []]

theorem clause17_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause17).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms17 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms17,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms18 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause18 : Clause := [(terms18.index facts).getD []]

theorem clause18_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause18).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms18 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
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

def terms20 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((1),[(3,7,8)]), ((1),[(5,7,8)])]

def clause20 : Clause := [(terms20.index facts).getD []]

theorem clause20_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause20).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms20 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 1 3 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms20,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms21 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(3,7,8)]), ((1),[(5,7,8)])]

def clause21 : Clause := [(terms21.index facts).getD []]

theorem clause21_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause21).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms21 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 3 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms21,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation22 : Relation := .fan (0,1,3) 7

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .fan (0,3,5) 8

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .fan (0,5,7) 8

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .fan (2,4,9) 7

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .fan (2,5,7) 8

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .fan (4,5,9) 7

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .fan (4,8,9) 7

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .plucker ⟨2,0,1,3,5⟩

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .plucker ⟨2,0,4,5,9⟩

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .plucker ⟨4,0,2,3,5⟩

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .six 2 5 0 1 3 7

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .six 2 5 0 3 4 8

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .six 2 5 0 4 8 9

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .six 4 7 1 2 3 5

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .six 7 9 0 2 4 5

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .affine (1,3,4,7)

def clause38 : Clause := [(relation38.index facts true).getD []]

def terms39 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause39 : Clause := [(terms39.index facts).getD []]

theorem clause39_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause39).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms39 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms39,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation40 : Relation := .six 1 3 0 2 5 8

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .six 4 8 0 2 3 5

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .fan (3,8,9) 7

def clause42 : Clause := [(relation42.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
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
   clause15_holds S hbox hs,
   clause16_holds S hbox hs,
   clause17_holds S hbox hs,
   clause18_holds S hs,
   clause19_holds S hs,
   clause20_holds S hs,
   clause21_holds S hs,
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   clause39_holds S hs,
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[1, 31, 20],⟨areaIndex (2,5,7),false,(194851/250000)⟩⟩, .regular ⟨.polynomial 1,[50, 38, 49, 39, 12],⟨areaIndex (3,5,7),true,(114193/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[55, 17, 48, 29, 7],⟨areaIndex (2,4,8),true,(136459/1000000)⟩⟩, .regular ⟨.polynomial 3,[35, 17, 28, 1, 2],⟨areaIndex (3,5,8),true,(19287/200000)⟩⟩,
   .regular ⟨.polynomial 4,[2, 61, 30, 60, 35, 59, 5],⟨areaIndex (0,1,7),true,(100589/1000000)⟩⟩, .regular ⟨.polynomial 5,[38, 50, 29, 56, 34, 53, 6],⟨areaIndex (0,4,7),true,(60063/500000)⟩⟩,
   .regular ⟨.polynomial 6,[45, 50, 30, 60, 44, 52, 8],⟨areaIndex (0,3,8),true,(22491/200000)⟩⟩, .regular ⟨.polynomial 7,[59, 44, 33, 63, 52, 48, 10],⟨areaIndex (0,2,7),true,(113553/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[64, 26, 46, 54, 63, 30, 16],⟨areaIndex (1,4,8),true,(112639/1000000)⟩⟩, .regular ⟨.polynomial 9,[4, 57, 46],⟨areaIndex (0,1,3),true,(286589/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[2, 58, 41],⟨areaIndex (0,2,3),true,(299553/1000000)⟩⟩, .regular ⟨.polynomial 11,[4, 55, 7],⟨areaIndex (0,3,5),true,(30189/100000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(30189/100000)⟩, ⟨areaIndex (0,2,3),true,(299553/1000000)⟩, ⟨areaIndex (0,1,3),true,(286589/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(112639/1000000)⟩, ⟨areaIndex (0,2,7),true,(113553/1000000)⟩, ⟨areaIndex (0,3,8),true,(22491/200000)⟩,
   ⟨areaIndex (0,4,7),true,(60063/500000)⟩, ⟨areaIndex (0,1,7),true,(100589/1000000)⟩, ⟨areaIndex (3,5,8),true,(19287/200000)⟩,
   ⟨areaIndex (2,4,8),true,(136459/1000000)⟩, ⟨areaIndex (3,5,7),true,(114193/1000000)⟩, ⟨areaIndex (2,5,7),false,(194851/250000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[6, 55, 28],⟨areaIndex (0,4,9),true,(153063/500000)⟩⟩, .regular ⟨.polynomial 13,[4, 47, 31],⟨areaIndex (1,4,5),true,(298639/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[11, 39, 32],⟨areaIndex (2,4,5),true,(322459/1000000)⟩⟩, .regular ⟨.polynomial 15,[42],⟨areaIndex (2,4,5),false,(721/1000)⟩⟩,
   .regular ⟨.polynomial 16,[33],⟨areaIndex (2,5,9),false,(721/1000)⟩⟩, .regular ⟨.polynomial 17,[38],⟨areaIndex (4,5,9),false,(787137/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[65],⟨areaIndex (0,2,5),true,(279/1000)⟩⟩, .regular ⟨.polynomial 19,[43],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,1,5, false⟩,[31, 57, 68, 15, 75, 23],⟨areaIndex (1,5,7),false,(746839/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[32, 58, 69, 16, 9, 59],⟨areaIndex (3,5,7),true,(1461/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[33, 59, 70, 17, 69, 8, 46],⟨areaIndex (4,5,7),true,(138963/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,4,8, false⟩,[30, 42, 66, 71, 69, 45, 38],⟨areaIndex (4,7,8),true,(4599/40000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(4599/40000)⟩, ⟨areaIndex (4,5,7),true,(138963/1000000)⟩, ⟨areaIndex (3,5,7),true,(1461/12500)⟩,
   ⟨areaIndex (1,5,7),false,(746839/1000000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (0,2,5),true,(279/1000)⟩,
   ⟨areaIndex (4,5,9),false,(787137/1000000)⟩, ⟨areaIndex (2,5,9),false,(721/1000)⟩, ⟨areaIndex (2,4,5),false,(721/1000)⟩,
   ⟨areaIndex (2,4,5),true,(322459/1000000)⟩, ⟨areaIndex (1,4,5),true,(298639/1000000)⟩, ⟨areaIndex (0,4,9),true,(153063/500000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[30, 42, 68, 70, 19, 60, 59],⟨areaIndex (1,7,8),true,(116203/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[31, 43, 69, 71, 14, 58, 57],⟨areaIndex (2,3,8),true,(66241/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[32, 44, 70, 72, 18, 54, 52],⟨areaIndex (2,7,8),true,(117757/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[33, 45, 71, 73, 75, 50, 5],⟨areaIndex (3,7,8),true,(47931/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,2,5, false⟩,[33, 44, 71, 22, 9, 12, 11],⟨areaIndex (2,5,7),false,(123067/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[33, 52, 65, 66, 69, 59, 56],⟨areaIndex (2,7,9),true,(2289/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,3,5, false⟩,[9, 44, 5, 64, 68, 8],⟨areaIndex (3,5,8),true,(50487/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[11, 9, 57, 62, 88, 21, 86],⟨areaIndex (0,1,7),true,(152549/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,2, false⟩,[12, 1, 57, 6, 21, 13],⟨areaIndex (0,2,8),true,(33149/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,8, true⟩,[33, 49, 3, 61, 0, 79, 75],⟨areaIndex (0,7,8),true,(3943/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[5, 48, 7, 59, 67, 58, 57],⟨areaIndex (3,4,8),true,(121111/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[6, 49, 8, 60, 67, 13],⟨areaIndex (3,5,8),true,(61277/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(61277/500000)⟩, ⟨areaIndex (3,4,8),true,(121111/1000000)⟩, ⟨areaIndex (0,7,8),true,(3943/40000)⟩,
   ⟨areaIndex (0,2,8),true,(33149/250000)⟩, ⟨areaIndex (0,1,7),true,(152549/1000000)⟩, ⟨areaIndex (3,5,8),true,(50487/500000)⟩,
   ⟨areaIndex (2,7,9),true,(2289/20000)⟩, ⟨areaIndex (2,5,7),false,(123067/200000)⟩, ⟨areaIndex (3,7,8),true,(47931/500000)⟩,
   ⟨areaIndex (2,7,8),true,(117757/1000000)⟩, ⟨areaIndex (2,3,8),true,(66241/200000)⟩, ⟨areaIndex (1,7,8),true,(116203/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,9), 7,0,2, false⟩,[18, 49, 52, 13, 89, 17, 86],⟨areaIndex (0,2,7),true,(7193/50000)⟩⟩, .regular ⟨.polynomial 20,[9, 51],⟨areaIndex (1,3,5),true,(21741/31250)⟩⟩,
   .regular ⟨.polynomial 21,[10, 52],⟨areaIndex (2,3,5),true,(21741/31250)⟩⟩, .regular ⟨.polynomial 22,[7, 87, 76],⟨areaIndex (0,1,3),true,(338549/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[33, 84, 4],⟨areaIndex (0,3,5),true,(328009/1000000)⟩⟩, .regular ⟨.polynomial 24,[85, 7, 55],⟨areaIndex (0,5,7),true,(11383/40000)⟩⟩,
   .regular ⟨.polynomial 25,[70, 12, 58],⟨areaIndex (2,4,9),true,(6009/20000)⟩⟩, .regular ⟨.polynomial 26,[68, 16, 57],⟨areaIndex (2,5,7),true,(303757/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[21, 60, 57],⟨areaIndex (4,5,9),true,(324963/1000000)⟩⟩, .regular ⟨.polynomial 28,[21, 61, 57],⟨areaIndex (4,8,9),true,(12039/40000)⟩⟩,
   .regular ⟨.polynomial 29,[103, 7, 27, 87, 56],⟨areaIndex (1,2,5),true,(51863/500000)⟩⟩, .regular ⟨.polynomial 30,[28, 4, 97, 32, 56],⟨areaIndex (2,5,9),true,(129103/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(129103/1000000)⟩, ⟨areaIndex (1,2,5),true,(51863/500000)⟩, ⟨areaIndex (4,8,9),true,(12039/40000)⟩,
   ⟨areaIndex (4,5,9),true,(324963/1000000)⟩, ⟨areaIndex (2,5,7),true,(303757/1000000)⟩, ⟨areaIndex (2,4,9),true,(6009/20000)⟩,
   ⟨areaIndex (0,5,7),true,(11383/40000)⟩, ⟨areaIndex (0,3,5),true,(328009/1000000)⟩, ⟨areaIndex (0,1,3),true,(338549/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(21741/31250)⟩, ⟨areaIndex (1,3,5),true,(21741/31250)⟩, ⟨areaIndex (0,2,7),true,(7193/50000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 31,[1, 78, 88, 9, 31],⟨areaIndex (1,2,3),true,(103117/1000000)⟩⟩, .regular ⟨.polynomial 1,[8, 86, 97, 11, 60],⟨areaIndex (3,5,7),true,(60073/500000)⟩⟩,
   .regular ⟨.polynomial 32,[103, 74, 97, 83, 34],⟨areaIndex (0,3,4),true,(37873/250000)⟩⟩, .regular ⟨.polynomial 2,[104, 5, 97, 8, 56],⟨areaIndex (2,4,8),true,(9197/62500)⟩⟩,
   .regular ⟨.polynomial 3,[13, 66, 77, 2, 23],⟨areaIndex (3,5,8),true,(61653/500000)⟩⟩, .regular ⟨.polynomial 5,[86, 11, 77, 16, 38, 101, 33],⟨areaIndex (0,4,7),true,(135351/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[35, 91, 10, 14, 12, 5, 57],⟨areaIndex (0,2,7),true,(159697/1000000)⟩⟩, .regular ⟨.polynomial 33,[15, 11, 92, 36, 103, 8, 35],⟨areaIndex (0,1,7),true,(9539/62500)⟩⟩,
   .regular ⟨.polynomial 34,[5, 81, 21, 37, 102, 17, 40],⟨areaIndex (0,3,8),true,(9759/62500)⟩⟩, .regular ⟨.polynomial 35,[103, 9, 11, 38, 44, 82, 41],⟨areaIndex (0,8,9),true,(34521/200000)⟩⟩,
   .regular ⟨.polynomial 36,[9, 35, 20, 86, 11, 81, 38],⟨areaIndex (1,4,7),true,(97769/1000000)⟩⟩, .regular ⟨.polynomial 37,[112, 72, 106, 29, 40, 75, 43],⟨areaIndex (0,7,9),true,(24761/200000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(24761/200000)⟩, ⟨areaIndex (1,4,7),true,(97769/1000000)⟩, ⟨areaIndex (0,8,9),true,(34521/200000)⟩,
   ⟨areaIndex (0,3,8),true,(9759/62500)⟩, ⟨areaIndex (0,1,7),true,(9539/62500)⟩, ⟨areaIndex (0,2,7),true,(159697/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(135351/1000000)⟩, ⟨areaIndex (3,5,8),true,(61653/500000)⟩, ⟨areaIndex (2,4,8),true,(9197/62500)⟩,
   ⟨areaIndex (0,3,4),true,(37873/250000)⟩, ⟨areaIndex (3,5,7),true,(60073/500000)⟩, ⟨areaIndex (1,2,3),true,(103117/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 9,[4, 108, 97],⟨areaIndex (0,1,3),true,(5291/15625)⟩⟩, .regular ⟨.polynomial 10,[6, 109, 92],⟨areaIndex (0,2,3),true,(345697/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[5, 106, 9],⟨areaIndex (0,3,5),true,(7449/20000)⟩⟩, .regular ⟨.polynomial 12,[9, 3, 79],⟨areaIndex (0,4,9),true,(88039/250000)⟩⟩,
   .regular ⟨.polynomial 14,[12, 89, 82],⟨areaIndex (2,4,5),true,(10411/31250)⟩⟩, .regular ⟨.polynomial 15,[22],⟨areaIndex (2,4,5),false,(13991/20000)⟩⟩,
   .regular ⟨.polynomial 16,[21],⟨areaIndex (2,5,9),false,(675037/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[78, 104, 115, 11, 4, 29],⟨areaIndex (3,5,7),true,(62681/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,4,5, false⟩,[75, 87, 8, 116, 115, 92, 23],⟨areaIndex (4,5,7),true,(71191/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,4,8, false⟩,[76, 88, 9, 117, 115, 34, 23],⟨areaIndex (4,7,8),true,(121993/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[76, 88, 114, 116, 8, 103, 31],⟨areaIndex (2,3,8),true,(336941/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[77, 89, 115, 117, 16, 99, 27],⟨areaIndex (2,7,8),true,(25251/200000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(25251/200000)⟩, ⟨areaIndex (2,3,8),true,(336941/1000000)⟩, ⟨areaIndex (4,7,8),true,(121993/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(71191/500000)⟩, ⟨areaIndex (3,5,7),true,(62681/500000)⟩, ⟨areaIndex (2,5,9),false,(675037/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(13991/20000)⟩, ⟨areaIndex (2,4,5),true,(10411/31250)⟩, ⟨areaIndex (0,4,9),true,(88039/250000)⟩,
   ⟨areaIndex (0,3,5),true,(7449/20000)⟩, ⟨areaIndex (0,2,3),true,(345697/1000000)⟩, ⟨areaIndex (0,1,3),true,(5291/15625)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[78, 90, 116, 118, 120, 95, 4],⟨areaIndex (3,7,8),true,(48439/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,2,5, false⟩,[78, 89, 13, 19, 54, 7, 6],⟨areaIndex (2,5,7),false,(296191/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[78, 97, 15, 111, 114, 104, 31],⟨areaIndex (2,7,9),true,(29231/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[55, 7, 31, 106, 132, 14, 130],⟨areaIndex (0,1,7),true,(8763/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,2, false⟩,[56, 23, 101, 5, 14, 57],⟨areaIndex (0,2,8),true,(139091/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,8, true⟩,[77, 93, 2, 105, 0, 123, 19],⟨areaIndex (0,7,8),true,(55349/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[4, 92, 6, 103, 111, 102, 101],⟨areaIndex (3,4,8),true,(611/5000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[5, 93, 7, 104, 40, 11],⟨areaIndex (3,5,8),true,(128903/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[7, 94],⟨areaIndex (1,3,5),true,(87091/125000)⟩⟩, .regular ⟨.polynomial 21,[8, 95],⟨areaIndex (2,3,5),true,(87091/125000)⟩⟩,
   .regular ⟨.polynomial 22,[6, 130, 119],⟨areaIndex (0,1,3),true,(18063/50000)⟩⟩, .regular ⟨.polynomial 23,[26, 127, 3],⟨areaIndex (0,3,5),true,(378047/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(378047/1000000)⟩, ⟨areaIndex (0,1,3),true,(18063/50000)⟩, ⟨areaIndex (2,3,5),true,(87091/125000)⟩,
   ⟨areaIndex (1,3,5),true,(87091/125000)⟩, ⟨areaIndex (3,5,8),true,(128903/1000000)⟩, ⟨areaIndex (3,4,8),true,(611/5000)⟩,
   ⟨areaIndex (0,7,8),true,(55349/500000)⟩, ⟨areaIndex (0,2,8),true,(139091/1000000)⟩, ⟨areaIndex (0,1,7),true,(8763/50000)⟩,
   ⟨areaIndex (2,7,9),true,(29231/250000)⟩, ⟨areaIndex (2,5,7),false,(296191/500000)⟩, ⟨areaIndex (3,7,8),true,(48439/500000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 24,[128, 6, 98],⟨areaIndex (0,5,7),true,(148349/500000)⟩⟩, .regular ⟨.polynomial 25,[113, 10, 101],⟨areaIndex (2,4,9),true,(75731/250000)⟩⟩,
   .regular ⟨.polynomial 26,[111, 14, 100],⟨areaIndex (2,5,7),true,(62451/200000)⟩⟩, .regular ⟨.polynomial 27,[18, 103, 100],⟨areaIndex (4,5,9),true,(164191/500000)⟩⟩,
   .regular ⟨.polynomial 28,[18, 104, 100],⟨areaIndex (4,8,9),true,(307993/1000000)⟩⟩, .regular ⟨.polynomial 29,[146, 7, 70, 40, 99],⟨areaIndex (1,2,5),true,(13383/125000)⟩⟩,
   .regular ⟨.polynomial 30,[71, 4, 140, 25, 99],⟨areaIndex (2,5,9),true,(65507/500000)⟩⟩, .regular ⟨.polynomial 31,[1, 121, 131, 9, 24],⟨areaIndex (1,2,3),true,(55369/500000)⟩⟩,
   .regular ⟨.polynomial 1,[8, 129, 140, 11, 103],⟨areaIndex (3,5,7),true,(63069/500000)⟩⟩, .regular ⟨.polynomial 32,[146, 117, 140, 126, 27],⟨areaIndex (0,3,4),true,(78069/500000)⟩⟩,
   .regular ⟨.polynomial 2,[147, 5, 140, 8, 99],⟨areaIndex (2,4,8),true,(18763/125000)⟩⟩, .regular ⟨.polynomial 3,[13, 109, 120, 2, 21],⟨areaIndex (3,5,8),true,(4037/31250)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(4037/31250)⟩, ⟨areaIndex (2,4,8),true,(18763/125000)⟩, ⟨areaIndex (0,3,4),true,(78069/500000)⟩,
   ⟨areaIndex (3,5,7),true,(63069/500000)⟩, ⟨areaIndex (1,2,3),true,(55369/500000)⟩, ⟨areaIndex (2,5,9),true,(65507/500000)⟩,
   ⟨areaIndex (1,2,5),true,(13383/125000)⟩, ⟨areaIndex (4,8,9),true,(307993/1000000)⟩, ⟨areaIndex (4,5,9),true,(164191/500000)⟩,
   ⟨areaIndex (2,5,7),true,(62451/200000)⟩, ⟨areaIndex (2,4,9),true,(75731/250000)⟩, ⟨areaIndex (0,5,7),true,(148349/500000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 5,[129, 11, 120, 41, 31, 144, 76],⟨areaIndex (0,4,7),true,(141801/1000000)⟩⟩, .regular ⟨.polynomial 7,[78, 134, 10, 14, 12, 5, 100],⟨areaIndex (0,2,7),true,(173311/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[4, 123, 19, 79, 144, 16, 32],⟨areaIndex (0,3,8),true,(81059/500000)⟩⟩, .regular ⟨.polynomial 35,[145, 8, 10, 80, 35, 124, 33],⟨areaIndex (0,8,9),true,(18707/100000)⟩⟩,
   .regular ⟨.polynomial 36,[8, 31, 19, 128, 10, 123, 80],⟨areaIndex (1,4,7),true,(99801/1000000)⟩⟩, .regular ⟨.polynomial 37,[154, 114, 148, 26, 82, 117, 35],⟨areaIndex (0,7,9),true,(32147/250000)⟩⟩,
   .regular ⟨.polynomial 10,[4, 150, 133],⟨areaIndex (0,2,3),true,(359311/1000000)⟩⟩, .regular ⟨.polynomial 11,[4, 147, 7],⟨areaIndex (0,3,5),true,(192151/500000)⟩⟩,
   .regular ⟨.polynomial 12,[7, 2, 120],⟨areaIndex (0,4,9),true,(363389/1000000)⟩⟩, .regular ⟨.polynomial 38,[142, 4, 128],⟨areaIndex (1,3,4),true,(285801/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[11, 131, 124],⟨areaIndex (2,4,5),true,(42013/125000)⟩⟩, .regular ⟨.polynomial 15,[21],⟨areaIndex (2,4,5),false,(174269/250000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(174269/250000)⟩, ⟨areaIndex (2,4,5),true,(42013/125000)⟩, ⟨areaIndex (1,3,4),true,(285801/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(363389/1000000)⟩, ⟨areaIndex (0,3,5),true,(192151/500000)⟩, ⟨areaIndex (0,2,3),true,(359311/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(32147/250000)⟩, ⟨areaIndex (1,4,7),true,(99801/1000000)⟩, ⟨areaIndex (0,8,9),true,(18707/100000)⟩,
   ⟨areaIndex (0,3,8),true,(81059/500000)⟩, ⟨areaIndex (0,2,7),true,(173311/1000000)⟩, ⟨areaIndex (0,4,7),true,(141801/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 16,[20],⟨areaIndex (2,5,9),false,(335809/500000)⟩⟩, .regular ⟨.polynomial 39,[17],⟨areaIndex (1,2,5),true,(55369/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[121, 147, 158, 34, 6, 29],⟨areaIndex (3,5,7),true,(15859/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,4,5, false⟩,[118, 130, 9, 159, 158, 135, 23],⟨areaIndex (4,5,7),true,(71393/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,4,8, false⟩,[119, 131, 10, 160, 158, 33, 23],⟨areaIndex (4,7,8),true,(123171/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[119, 131, 157, 159, 30, 7, 32],⟨areaIndex (1,3,8),true,(172049/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[120, 132, 158, 160, 11, 147, 32],⟨areaIndex (2,3,8),true,(169347/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[121, 133, 159, 161, 17, 143, 28],⟨areaIndex (2,7,8),true,(25781/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[122, 134, 160, 162, 164, 139, 5],⟨areaIndex (3,7,8),true,(97059/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,2,5, false⟩,[122, 133, 15, 20, 98, 9, 8],⟨areaIndex (2,5,7),false,(589837/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[122, 141, 17, 155, 158, 148, 32],⟨areaIndex (2,7,9),true,(117209/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[99, 8, 32, 150, 176, 36, 174],⟨areaIndex (0,1,7),true,(92677/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(92677/500000)⟩, ⟨areaIndex (2,7,9),true,(117209/1000000)⟩, ⟨areaIndex (2,5,7),false,(589837/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(97059/1000000)⟩, ⟨areaIndex (2,7,8),true,(25781/200000)⟩, ⟨areaIndex (2,3,8),true,(169347/500000)⟩,
   ⟨areaIndex (1,3,8),true,(172049/500000)⟩, ⟨areaIndex (4,7,8),true,(123171/1000000)⟩, ⟨areaIndex (4,5,7),true,(71393/500000)⟩,
   ⟨areaIndex (3,5,7),true,(15859/125000)⟩, ⟨areaIndex (1,2,5),true,(55369/500000)⟩, ⟨areaIndex (2,5,9),false,(335809/500000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,0,2, false⟩,[100, 24, 145, 5, 17, 101],⟨areaIndex (0,2,8),true,(141027/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,8, true⟩,[121, 137, 2, 149, 0, 167, 21],⟨areaIndex (0,7,8),true,(113007/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[4, 136, 6, 147, 155, 146, 145],⟨areaIndex (3,4,8),true,(61163/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[5, 137, 7, 148, 41, 12],⟨areaIndex (3,5,8),true,(129857/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[7, 138],⟨areaIndex (1,3,5),true,(696909/1000000)⟩⟩, .regular ⟨.polynomial 21,[8, 139],⟨areaIndex (2,3,5),true,(696909/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[6, 174, 163],⟨areaIndex (0,1,3),true,(185677/500000)⟩⟩, .regular ⟨.polynomial 23,[28, 171, 3],⟨areaIndex (0,3,5),true,(15399/40000)⟩⟩,
   .regular ⟨.polynomial 24,[172, 6, 142],⟨areaIndex (0,5,7),true,(299007/1000000)⟩⟩, .regular ⟨.polynomial 25,[157, 10, 145],⟨areaIndex (2,4,9),true,(303209/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[155, 14, 144],⟨areaIndex (2,5,7),true,(62981/200000)⟩⟩, .regular ⟨.polynomial 27,[19, 147, 144],⟨areaIndex (4,5,9),true,(164393/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(164393/500000)⟩, ⟨areaIndex (2,5,7),true,(62981/200000)⟩, ⟨areaIndex (2,4,9),true,(303209/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(299007/1000000)⟩, ⟨areaIndex (0,3,5),true,(15399/40000)⟩, ⟨areaIndex (0,1,3),true,(185677/500000)⟩,
   ⟨areaIndex (2,3,5),true,(696909/1000000)⟩, ⟨areaIndex (1,3,5),true,(696909/1000000)⟩, ⟨areaIndex (3,5,8),true,(129857/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(61163/500000)⟩, ⟨areaIndex (0,7,8),true,(113007/1000000)⟩, ⟨areaIndex (0,2,8),true,(141027/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 28,[19, 148, 144],⟨areaIndex (4,8,9),true,(309171/1000000)⟩⟩, .regular ⟨.polynomial 30,[114, 3, 183, 26, 142],⟨areaIndex (2,5,9),true,(26283/200000)⟩⟩,
   .regular ⟨.polynomial 31,[24, 164, 174, 8, 25],⟨areaIndex (1,2,3),true,(27959/250000)⟩⟩, .regular ⟨.polynomial 1,[7, 172, 183, 10, 146],⟨areaIndex (3,5,7),true,(31743/250000)⟩⟩,
   .regular ⟨.polynomial 32,[189, 160, 183, 169, 28],⟨areaIndex (0,3,4),true,(39173/250000)⟩⟩, .regular ⟨.polynomial 2,[190, 4, 183, 7, 142],⟨areaIndex (2,4,8),true,(75293/500000)⟩⟩,
   .regular ⟨.polynomial 3,[12, 152, 163, 2, 20],⟨areaIndex (3,5,8),true,(129901/1000000)⟩⟩, .regular ⟨.polynomial 5,[172, 10, 163, 41, 32, 187, 119],⟨areaIndex (0,4,7),true,(14421/100000)⟩⟩,
   .regular ⟨.polynomial 7,[121, 177, 9, 13, 11, 5, 143],⟨areaIndex (0,2,7),true,(89039/500000)⟩⟩, .regular ⟨.polynomial 40,[122, 27, 166, 14, 185, 6, 144],⟨areaIndex (0,2,8),true,(142339/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[5, 167, 19, 123, 188, 16, 34],⟨areaIndex (0,3,8),true,(81421/500000)⟩⟩, .regular ⟨.polynomial 35,[189, 9, 10, 124, 38, 168, 35],⟨areaIndex (0,8,9),true,(189757/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(189757/1000000)⟩, ⟨areaIndex (0,3,8),true,(81421/500000)⟩, ⟨areaIndex (0,2,8),true,(142339/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(89039/500000)⟩, ⟨areaIndex (0,4,7),true,(14421/100000)⟩, ⟨areaIndex (3,5,8),true,(129901/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(75293/500000)⟩, ⟨areaIndex (0,3,4),true,(39173/250000)⟩, ⟨areaIndex (3,5,7),true,(31743/250000)⟩,
   ⟨areaIndex (1,2,3),true,(27959/250000)⟩, ⟨areaIndex (2,5,9),true,(26283/200000)⟩, ⟨areaIndex (4,8,9),true,(309171/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 36,[9, 32, 19, 172, 34, 167, 124],⟨areaIndex (1,4,7),true,(50209/500000)⟩⟩, .regular ⟨.polynomial 37,[198, 158, 192, 26, 126, 161, 37],⟨areaIndex (0,7,9),true,(129159/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[5, 194, 177],⟨areaIndex (0,2,3),true,(182039/500000)⟩⟩, .regular ⟨.polynomial 11,[4, 191, 8],⟨areaIndex (0,3,5),true,(385743/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[8, 2, 164],⟨areaIndex (0,4,9),true,(366369/1000000)⟩⟩, .regular ⟨.polynomial 38,[186, 4, 172],⟨areaIndex (1,3,4),true,(143209/500000)⟩⟩,
   .regular ⟨.polynomial 14,[12, 175, 168],⟨areaIndex (2,4,5),true,(168293/500000)⟩⟩, .regular ⟨.polynomial 15,[21],⟨areaIndex (2,4,5),false,(696791/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[20],⟨areaIndex (2,5,9),false,(335607/500000)⟩⟩, .regular ⟨.polynomial 39,[18],⟨areaIndex (1,2,5),true,(27959/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[165, 191, 202, 34, 6, 29],⟨areaIndex (3,5,7),true,(63531/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,4,5, false⟩,[162, 174, 9, 203, 202, 179, 23],⟨areaIndex (4,5,7),true,(142833/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(142833/1000000)⟩, ⟨areaIndex (3,5,7),true,(63531/500000)⟩, ⟨areaIndex (1,2,5),true,(27959/250000)⟩,
   ⟨areaIndex (2,5,9),false,(335607/500000)⟩, ⟨areaIndex (2,4,5),false,(696791/1000000)⟩, ⟨areaIndex (2,4,5),true,(168293/500000)⟩,
   ⟨areaIndex (1,3,4),true,(143209/500000)⟩, ⟨areaIndex (0,4,9),true,(366369/1000000)⟩, ⟨areaIndex (0,3,5),true,(385743/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(182039/500000)⟩, ⟨areaIndex (0,7,9),true,(129159/1000000)⟩, ⟨areaIndex (1,4,7),true,(50209/500000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,3), 7,4,8, false⟩,[163, 175, 10, 204, 202, 33, 23],⟨areaIndex (4,7,8),true,(15419/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[163, 175, 201, 203, 30, 7, 32],⟨areaIndex (1,3,8),true,(345799/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[164, 176, 202, 204, 17, 186, 27],⟨areaIndex (2,7,8),true,(64897/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[165, 177, 203, 205, 207, 182, 4],⟨areaIndex (3,7,8),true,(48541/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,2,5, false⟩,[165, 176, 14, 20, 141, 8, 7],⟨areaIndex (2,5,7),false,(589493/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[165, 184, 16, 198, 201, 191, 31],⟨areaIndex (2,7,9),true,(58621/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[142, 7, 31, 193, 219, 35, 217],⟨areaIndex (0,1,7),true,(94821/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,8, true⟩,[163, 179, 1, 191, 21, 209, 19],⟨areaIndex (0,7,8),true,(11357/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[3, 178, 5, 189, 197, 188, 187],⟨areaIndex (3,4,8),true,(122343/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[4, 179, 6, 190, 39, 10],⟨areaIndex (3,5,8),true,(129991/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[6, 180],⟨areaIndex (1,3,5),true,(174233/250000)⟩⟩, .regular ⟨.polynomial 21,[7, 181],⟨areaIndex (2,3,5),true,(174233/250000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(174233/250000)⟩, ⟨areaIndex (1,3,5),true,(174233/250000)⟩, ⟨areaIndex (3,5,8),true,(129991/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(122343/1000000)⟩, ⟨areaIndex (0,7,8),true,(11357/100000)⟩, ⟨areaIndex (0,1,7),true,(94821/500000)⟩,
   ⟨areaIndex (2,7,9),true,(58621/500000)⟩, ⟨areaIndex (2,5,7),false,(589493/1000000)⟩, ⟨areaIndex (3,7,8),true,(48541/500000)⟩,
   ⟨areaIndex (2,7,8),true,(64897/500000)⟩, ⟨areaIndex (1,3,8),true,(345799/1000000)⟩, ⟨areaIndex (4,7,8),true,(15419/125000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 22,[5, 216, 205],⟨areaIndex (0,1,3),true,(187821/500000)⟩⟩, .regular ⟨.polynomial 23,[26, 213, 3],⟨areaIndex (0,3,5),true,(385833/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[214, 6, 184],⟨areaIndex (0,5,7),true,(29957/100000)⟩⟩, .regular ⟨.polynomial 25,[199, 9, 187],⟨areaIndex (2,4,9),true,(151621/500000)⟩⟩,
   .regular ⟨.polynomial 26,[197, 13, 186],⟨areaIndex (2,5,7),true,(157897/500000)⟩⟩, .regular ⟨.polynomial 27,[17, 189, 186],⟨areaIndex (4,5,9),true,(328833/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[17, 190, 186],⟨areaIndex (4,8,9),true,(38669/125000)⟩⟩, .regular ⟨.polynomial 30,[156, 3, 225, 24, 184],⟨areaIndex (2,5,9),true,(32869/250000)⟩⟩,
   .regular ⟨.polynomial 31,[22, 206, 216, 8, 23],⟨areaIndex (1,2,3),true,(56029/500000)⟩⟩, .regular ⟨.polynomial 1,[7, 214, 225, 10, 188],⟨areaIndex (3,5,7),true,(5083/40000)⟩⟩,
   .regular ⟨.polynomial 32,[231, 202, 225, 211, 26],⟨areaIndex (0,3,4),true,(39189/250000)⟩⟩, .regular ⟨.polynomial 3,[11, 193, 204, 1, 18],⟨areaIndex (3,5,8),true,(129997/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(129997/1000000)⟩, ⟨areaIndex (0,3,4),true,(39189/250000)⟩, ⟨areaIndex (3,5,7),true,(5083/40000)⟩,
   ⟨areaIndex (1,2,3),true,(56029/500000)⟩, ⟨areaIndex (2,5,9),true,(32869/250000)⟩, ⟨areaIndex (4,8,9),true,(38669/125000)⟩,
   ⟨areaIndex (4,5,9),true,(328833/1000000)⟩, ⟨areaIndex (2,5,7),true,(157897/500000)⟩, ⟨areaIndex (2,4,9),true,(151621/500000)⟩,
   ⟨areaIndex (0,5,7),true,(29957/100000)⟩, ⟨areaIndex (0,3,5),true,(385833/1000000)⟩, ⟨areaIndex (0,1,3),true,(187821/500000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 5,[213, 9, 204, 39, 29, 228, 160],⟨areaIndex (0,4,7),true,(144921/1000000)⟩⟩, .regular ⟨.polynomial 7,[162, 218, 8, 12, 10, 4, 184],⟨areaIndex (0,2,7),true,(17991/100000)⟩⟩,
   .regular ⟨.polynomial 40,[163, 24, 207, 13, 226, 5, 185],⟨areaIndex (0,2,8),true,(71621/500000)⟩⟩, .regular ⟨.polynomial 34,[4, 208, 18, 164, 229, 15, 31],⟨areaIndex (0,3,8),true,(162927/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[230, 8, 9, 165, 35, 209, 32],⟨areaIndex (0,8,9),true,(190313/1000000)⟩⟩, .regular ⟨.polynomial 36,[8, 29, 18, 213, 31, 208, 165],⟨areaIndex (1,4,7),true,(50287/500000)⟩⟩,
   .regular ⟨.polynomial 41,[39, 204, 18, 232, 167, 21, 194],⟨areaIndex (2,4,8),true,(75447/500000)⟩⟩, .regular ⟨.polynomial 37,[240, 200, 234, 25, 168, 203, 35],⟨areaIndex (0,7,9),true,(5169/40000)⟩⟩,
   .regular ⟨.polynomial 10,[6, 236, 219],⟨areaIndex (0,2,3),true,(36591/100000)⟩⟩, .regular ⟨.polynomial 11,[5, 233, 9],⟨areaIndex (0,3,5),true,(96481/250000)⟩⟩,
   .regular ⟨.polynomial 12,[9, 2, 206],⟨areaIndex (0,4,9),true,(183573/500000)⟩⟩, .regular ⟨.polynomial 38,[228, 5, 214],⟨areaIndex (1,3,4),true,(143287/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(143287/500000)⟩, ⟨areaIndex (0,4,9),true,(183573/500000)⟩, ⟨areaIndex (0,3,5),true,(96481/250000)⟩,
   ⟨areaIndex (0,2,3),true,(36591/100000)⟩, ⟨areaIndex (0,7,9),true,(5169/40000)⟩, ⟨areaIndex (2,4,8),true,(75447/500000)⟩,
   ⟨areaIndex (1,4,7),true,(50287/500000)⟩, ⟨areaIndex (0,8,9),true,(190313/1000000)⟩, ⟨areaIndex (0,3,8),true,(162927/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(71621/500000)⟩, ⟨areaIndex (0,2,7),true,(17991/100000)⟩, ⟨areaIndex (0,4,7),true,(144921/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 14,[5, 217, 210],⟨areaIndex (2,4,5),true,(168447/500000)⟩⟩, .regular ⟨.polynomial 15,[21],⟨areaIndex (2,4,5),false,(348379/500000)⟩⟩,
   .regular ⟨.polynomial 16,[20],⟨areaIndex (2,5,9),false,(671167/1000000)⟩⟩, .regular ⟨.polynomial 39,[18],⟨areaIndex (1,2,5),true,(56029/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[207, 233, 244, 33, 6, 29],⟨areaIndex (3,5,7),true,(63543/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,4,5, false⟩,[204, 216, 9, 245, 244, 221, 23],⟨areaIndex (4,5,7),true,(142839/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,4,8, false⟩,[205, 217, 10, 246, 244, 33, 23],⟨areaIndex (4,7,8),true,(123379/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[205, 217, 243, 245, 30, 7, 32],⟨areaIndex (1,3,8),true,(173217/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[206, 218, 244, 246, 18, 228, 27],⟨areaIndex (2,7,8),true,(3253/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[207, 219, 245, 247, 249, 224, 4],⟨areaIndex (3,7,8),true,(19417/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,2,5, false⟩,[207, 218, 14, 21, 183, 8, 7],⟨areaIndex (2,5,7),false,(589441/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[207, 226, 17, 240, 243, 233, 31],⟨areaIndex (2,7,9),true,(58623/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(58623/500000)⟩, ⟨areaIndex (2,5,7),false,(589441/1000000)⟩, ⟨areaIndex (3,7,8),true,(19417/200000)⟩,
   ⟨areaIndex (2,7,8),true,(3253/25000)⟩, ⟨areaIndex (1,3,8),true,(173217/500000)⟩, ⟨areaIndex (4,7,8),true,(123379/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(142839/1000000)⟩, ⟨areaIndex (3,5,7),true,(63543/500000)⟩, ⟨areaIndex (1,2,5),true,(56029/500000)⟩,
   ⟨areaIndex (2,5,9),false,(671167/1000000)⟩, ⟨areaIndex (2,4,5),false,(348379/500000)⟩, ⟨areaIndex (2,4,5),true,(168447/500000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[184, 7, 31, 235, 261, 35, 259],⟨areaIndex (0,1,7),true,(11963/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,8, true⟩,[205, 221, 1, 233, 22, 251, 20],⟨areaIndex (0,7,8),true,(7111/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[3, 220, 5, 231, 239, 230, 229],⟨areaIndex (3,4,8),true,(61173/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[4, 221, 6, 232, 39, 10],⟨areaIndex (3,5,8),true,(13001/100000)⟩⟩,
   .regular ⟨.polynomial 20,[6, 222],⟨areaIndex (1,3,5),true,(139387/200000)⟩⟩, .regular ⟨.polynomial 21,[7, 223],⟨areaIndex (2,3,5),true,(139387/200000)⟩⟩,
   .regular ⟨.polynomial 22,[5, 258, 247],⟨areaIndex (0,1,3),true,(5897/15625)⟩⟩, .regular ⟨.polynomial 23,[27, 255, 3],⟨areaIndex (0,3,5),true,(385937/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[256, 6, 226],⟨areaIndex (0,5,7),true,(4684/15625)⟩⟩, .regular ⟨.polynomial 25,[241, 9, 229],⟨areaIndex (2,4,9),true,(151623/500000)⟩⟩,
   .regular ⟨.polynomial 26,[239, 13, 228],⟨areaIndex (2,5,7),true,(7903/25000)⟩⟩, .regular ⟨.polynomial 27,[17, 231, 228],⟨areaIndex (4,5,9),true,(328839/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(328839/1000000)⟩, ⟨areaIndex (2,5,7),true,(7903/25000)⟩, ⟨areaIndex (2,4,9),true,(151623/500000)⟩,
   ⟨areaIndex (0,5,7),true,(4684/15625)⟩, ⟨areaIndex (0,3,5),true,(385937/1000000)⟩, ⟨areaIndex (0,1,3),true,(5897/15625)⟩,
   ⟨areaIndex (2,3,5),true,(139387/200000)⟩, ⟨areaIndex (1,3,5),true,(139387/200000)⟩, ⟨areaIndex (3,5,8),true,(13001/100000)⟩,
   ⟨areaIndex (3,4,8),true,(61173/500000)⟩, ⟨areaIndex (0,7,8),true,(7111/62500)⟩, ⟨areaIndex (0,1,7),true,(11963/62500)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 28,[17, 232, 228],⟨areaIndex (4,8,9),true,(309379/1000000)⟩⟩, .regular ⟨.polynomial 30,[198, 3, 267, 24, 226],⟨areaIndex (2,5,9),true,(13151/100000)⟩⟩,
   .regular ⟨.polynomial 31,[22, 248, 258, 8, 23],⟨areaIndex (1,2,3),true,(112097/1000000)⟩⟩, .regular ⟨.polynomial 1,[7, 256, 267, 10, 230],⟨areaIndex (3,5,7),true,(7943/62500)⟩⟩,
   .regular ⟨.polynomial 32,[273, 244, 267, 253, 26],⟨areaIndex (0,3,4),true,(156763/1000000)⟩⟩, .regular ⟨.polynomial 3,[11, 235, 246, 1, 18],⟨areaIndex (3,5,8),true,(130011/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[255, 9, 246, 40, 29, 270, 202],⟨areaIndex (0,4,7),true,(36301/250000)⟩⟩, .regular ⟨.polynomial 7,[204, 260, 8, 12, 10, 4, 226],⟨areaIndex (0,2,7),true,(22579/125000)⟩⟩,
   .regular ⟨.polynomial 40,[205, 24, 249, 13, 268, 5, 227],⟨areaIndex (0,2,8),true,(14359/100000)⟩⟩, .regular ⟨.polynomial 34,[4, 250, 18, 206, 271, 15, 31],⟨areaIndex (0,3,8),true,(81469/500000)⟩⟩,
   .regular ⟨.polynomial 35,[272, 8, 9, 207, 35, 251, 32],⟨areaIndex (0,8,9),true,(190441/1000000)⟩⟩, .regular ⟨.polynomial 41,[38, 245, 17, 273, 208, 20, 235],⟨areaIndex (2,4,8),true,(151089/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(151089/1000000)⟩, ⟨areaIndex (0,8,9),true,(190441/1000000)⟩, ⟨areaIndex (0,3,8),true,(81469/500000)⟩,
   ⟨areaIndex (0,2,8),true,(14359/100000)⟩, ⟨areaIndex (0,2,7),true,(22579/125000)⟩, ⟨areaIndex (0,4,7),true,(36301/250000)⟩,
   ⟨areaIndex (3,5,8),true,(130011/1000000)⟩, ⟨areaIndex (0,3,4),true,(156763/1000000)⟩, ⟨areaIndex (3,5,7),true,(7943/62500)⟩,
   ⟨areaIndex (1,2,3),true,(112097/1000000)⟩, ⟨areaIndex (2,5,9),true,(13151/100000)⟩, ⟨areaIndex (4,8,9),true,(309379/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 37,[281, 241, 275, 24, 209, 244, 34],⟨areaIndex (0,7,9),true,(8077/62500)⟩⟩, .regular ⟨.polynomial 11,[3, 273, 7],⟨areaIndex (0,3,5),true,(385949/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[2, 255, 248],⟨areaIndex (2,4,5),true,(337089/1000000)⟩⟩, .regular ⟨.polynomial 15,[17],⟨areaIndex (2,4,5),false,(348377/500000)⟩⟩,
   .regular ⟨.polynomial 16,[16],⟨areaIndex (2,5,9),false,(671161/1000000)⟩⟩, .regular ⟨.polynomial 39,[14],⟨areaIndex (1,2,5),true,(112097/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[245, 271, 282, 29, 4, 25],⟨areaIndex (3,5,7),true,(127089/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,4,5, false⟩,[242, 254, 6, 283, 282, 259, 19],⟨areaIndex (4,5,7),true,(3571/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[242, 254, 280, 282, 12, 264, 21],⟨areaIndex (2,7,8),true,(65123/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,2,5, false⟩,[242, 253, 8, 14, 218, 5, 4],⟨areaIndex (2,5,7),false,(589429/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[218, 3, 23, 269, 295, 27, 293],⟨areaIndex (0,1,7),true,(1537/8000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,8, true⟩,[239, 255, 35, 267, 14, 285, 12],⟨areaIndex (0,7,8),true,(113843/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(113843/1000000)⟩, ⟨areaIndex (0,1,7),true,(1537/8000)⟩, ⟨areaIndex (2,5,7),false,(589429/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(65123/500000)⟩, ⟨areaIndex (4,5,7),true,(3571/25000)⟩, ⟨areaIndex (3,5,7),true,(127089/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(112097/1000000)⟩, ⟨areaIndex (2,5,9),false,(671161/1000000)⟩, ⟨areaIndex (2,4,5),false,(348377/500000)⟩,
   ⟨areaIndex (2,4,5),true,(337089/1000000)⟩, ⟨areaIndex (0,3,5),true,(385949/1000000)⟩, ⟨areaIndex (0,7,9),true,(8077/62500)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[2, 254, 3, 265, 273, 264, 263],⟨areaIndex (3,4,8),true,(122347/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[3, 255, 4, 266, 31, 6],⟨areaIndex (3,5,8),true,(65007/500000)⟩⟩,
   .regular ⟨.polynomial 22,[3, 290, 279],⟨areaIndex (0,1,3),true,(121/320)⟩⟩, .regular ⟨.polynomial 23,[17, 287, 1],⟨areaIndex (0,3,5),true,(12061/31250)⟩⟩,
   .regular ⟨.polynomial 24,[288, 4, 258],⟨areaIndex (0,5,7),true,(299843/1000000)⟩⟩, .regular ⟨.polynomial 26,[270, 8, 259],⟨areaIndex (2,5,7),true,(158123/500000)⟩⟩,
   .regular ⟨.polynomial 27,[10, 262, 259],⟨areaIndex (4,5,9),true,(8221/25000)⟩⟩, .regular ⟨.polynomial 31,[13, 277, 287, 37, 14],⟨areaIndex (1,2,3),true,(14013/125000)⟩⟩,
   .regular ⟨.polynomial 1,[4, 285, 296, 39, 259],⟨areaIndex (3,5,7),true,(12709/100000)⟩⟩, .regular ⟨.polynomial 32,[302, 273, 296, 282, 17],⟨areaIndex (0,3,4),true,(39191/250000)⟩⟩,
   .regular ⟨.polynomial 5,[283, 5, 274, 26, 19, 298, 230],⟨areaIndex (0,4,7),true,(72659/500000)⟩⟩, .regular ⟨.polynomial 7,[232, 288, 5, 8, 6, 3, 254],⟨areaIndex (0,2,7),true,(180919/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(180919/1000000)⟩, ⟨areaIndex (0,4,7),true,(72659/500000)⟩, ⟨areaIndex (0,3,4),true,(39191/250000)⟩,
   ⟨areaIndex (3,5,7),true,(12709/100000)⟩, ⟨areaIndex (1,2,3),true,(14013/125000)⟩, ⟨areaIndex (4,5,9),true,(8221/25000)⟩,
   ⟨areaIndex (2,5,7),true,(158123/500000)⟩, ⟨areaIndex (0,5,7),true,(299843/1000000)⟩, ⟨areaIndex (0,3,5),true,(12061/31250)⟩,
   ⟨areaIndex (0,1,3),true,(121/320)⟩, ⟨areaIndex (3,5,8),true,(65007/500000)⟩, ⟨areaIndex (3,4,8),true,(122347/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 34,[2, 277, 11, 233, 298, 42, 20],⟨areaIndex (0,3,8),true,(162939/1000000)⟩⟩, .regular ⟨.polynomial 37,[306, 266, 300, 49, 234, 269, 21],⟨areaIndex (0,7,9),true,(129233/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[7],⟨areaIndex (2,5,9),false,(16779/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[261, 273, 299, 301, 3, 283, 9],⟨areaIndex (2,7,8),true,(16287/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[262, 274, 300, 302, 304, 279, 7],⟨areaIndex (3,7,8),true,(48543/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,2,5, false⟩,[262, 273, 3, 6, 238, 25, 2],⟨areaIndex (2,5,7),false,(23577/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[0, 272, 2, 283, 48, 9],⟨areaIndex (3,5,8),true,(26003/200000)⟩⟩, .regular ⟨.polynomial 23,[6, 303, 0],⟨areaIndex (0,3,5),true,(192977/500000)⟩⟩,
   .regular ⟨.polynomial 42,[3, 279, 272],⟨areaIndex (3,8,9),true,(141543/500000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(141543/500000)⟩, ⟨areaIndex (0,3,5),true,(192977/500000)⟩, ⟨areaIndex (3,5,8),true,(26003/200000)⟩,
   ⟨areaIndex (2,5,7),false,(23577/40000)⟩, ⟨areaIndex (3,7,8),true,(48543/500000)⟩, ⟨areaIndex (2,7,8),true,(16287/125000)⟩,
   ⟨areaIndex (2,5,9),false,(16779/25000)⟩, ⟨areaIndex (0,7,9),true,(129233/1000000)⟩, ⟨areaIndex (0,3,8),true,(162939/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(192977/500000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,7,9),true,(129233/1000000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(26003/200000)⟩,
   ⟨areaIndex (3,8,9),true,(141543/500000)⟩]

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
  have hsub : exported.all (state21.contains) = true := by decide +kernel
  intro e he
  exact hb22 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpppmpmStage0
