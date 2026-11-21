module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage CS_FH/rmpmmppppm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmmppppmStage0

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(721/1000)), ((21139/200000),(201211/500000)), ((22883/40000),(881577/1000000)), ((606061/1000000),(907/1000)), ((22883/40000),(881577/1000000)), ((606061/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((20401/62500),(788577/1000000)), ((119863/1000000),(117717/200000)), ((21133/200000),(568803/1000000)), ((156123/500000),(417923/500000)), ((365581/500000),(1)), ((119863/1000000),(663527/1000000))]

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
   Bracket.fact (1,3,7) false, Bracket.fact (2,4,7) true, Bracket.fact (3,5,8) true,
   Bracket.fact (0,7,9) true, Bracket.fact (1,4,8) true, Bracket.fact (1,7,9) false,
   Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false, Bracket.fact (3,5,7) true,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (2,4,8) true,
   Bracket.fact (5,7,9) true, Bracket.fact (0,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (1,5,9),false,(192887297253/200000000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (1,3,4),false,(30582513541/50000000000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩,
   ⟨areaIndex (0,3,4),false,(12039905583/20000000000)⟩, ⟨areaIndex (0,2,9),false,(27524845341/40000000000)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩,
   ⟨areaIndex (0,2,3),false,(442486661/500000000)⟩, ⟨areaIndex (0,1,9),false,(142985078253/200000000000)⟩, ⟨areaIndex (0,1,4),false,(149578551/200000000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(279/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,8),true,(279/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,4),true,(118423/1000000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (1,3,9),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(606061/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(32596883/200000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(279/1000)⟩, ⟨areaIndex (0,2,8),true,(93/1000)⟩,
   ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(347/500)⟩, ⟨areaIndex (0,2,3),true,(7960094417/20000000000)⟩,
   ⟨areaIndex (0,1,9),true,(279/1000)⟩, ⟨areaIndex (0,1,8),true,(93/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (192887297253/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (30582513541/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (12039905583/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (27524845341/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (442486661/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (142985078253/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (149578551/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (118423/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (606061/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (32596883/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (7960094417/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,2,4) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,2,4) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨0,2,3,4,8⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨1,0,3,5,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨2,0,4,7,8⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨2,4,5,7,8⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨3,0,1,4,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨4,0,2,5,8⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨8,0,2,3,4⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 0 4 2 5 7 8

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 1 7 0 2 3 4

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 7 8 0 2 4 5

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 7 9 0 2 3 4

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (0,3,4,8)

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (0,4,7,8)

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .affine (4,5,7,8)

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

def terms21 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,4)]), ((-1),[(0,7,8)]), ((-1),[(2,7,8)])]

def clause21 : Clause := [(terms21.index facts).getD []]

theorem clause21_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause21).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms21 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 0 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms21,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation22 : Relation := .fan (0,1,4) 8

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .fan (0,1,9) 7

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .fan (0,2,9) 7

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .fan (0,3,4) 8

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .fan (1,3,9) 7

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .fan (2,3,8) 7

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .fan (2,4,5) 7

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .fan (2,4,8) 7

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .fan (2,8,9) 7

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .plucker ⟨3,0,2,4,9⟩

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .plucker ⟨4,0,2,3,8⟩

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .six 2 5 1 3 4 7

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .six 2 7 0 3 4 8

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .affine (0,2,4,7)

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .affine (0,2,4,8)

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .affine (0,2,4,9)

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .affine (0,2,7,9)

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .affine (1,4,7,9)

def clause41 : Clause := [(relation41.index facts true).getD []]

def terms42 : SignedPoly := [((-1),[(2,8,9),(2,4,8)]), ((1023/1000),[(2,8,9)]), ((-1023/1000),[(2,4,9)])]

def clause42 : Clause := [(terms42.index facts).getD []]

theorem clause42_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause42).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms42 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 2) (b := 9) (c := 3) (d := 4) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms42,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation43 : Relation := .plucker ⟨4,0,2,3,9⟩

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .six 0 8 1 3 4 9

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .affine (0,2,3,4)

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .affine (1,2,3,7)

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .affine (2,3,7,8)

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .six 0 7 2 3 4 9

def clause49 : Clause := [(relation49.index facts false).getD []]

def terms50 : SignedPoly := [((-1),[(0,3,4),(0,4,7)]), ((-1023/1000),[(0,3,4)]), ((1023/1000),[(3,4,7)])]

def clause50 : Clause := [(terms50.index facts).getD []]

theorem clause50_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause50).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms50 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 4) (b := 3) (c := 9) (d := 7) (e := 0) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms50,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation51 : Relation := .fan (0,2,3) 7

def clause51 : Clause := [(relation51.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   clause17_holds S hbox hs,
   clause18_holds S hs,
   clause19_holds S hs,
   clause20_holds S hs,
   clause21_holds S hs,
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   clause42_holds S hs,
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   clause50_holds S hs,
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[8, 45, 21],⟨areaIndex (0,4,7),false,(695577/1000000)⟩⟩, .regular ⟨.polynomial 1,[9, 40, 21],⟨areaIndex (0,2,8),false,(509577/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[10, 46, 41],⟨areaIndex (2,4,8),false,(695577/1000000)⟩⟩, .regular ⟨.polynomial 2,[56, 43, 54, 49, 14],⟨areaIndex (0,2,5),true,(48931/500000)⟩⟩,
   .regular ⟨.polynomial 3,[51, 43, 50, 45, 10],⟨areaIndex (0,2,8),true,(168699/1000000)⟩⟩, .regular ⟨.polynomial 4,[56, 35, 53, 37, 6],⟨areaIndex (0,1,3),true,(20223/100000)⟩⟩,
   .regular ⟨.polynomial 5,[52, 24, 1, 27, 3],⟨areaIndex (0,2,7),true,(7209/62500)⟩⟩, .regular ⟨.polynomial 6,[29, 25, 28, 26, 4],⟨areaIndex (2,5,7),true,(105223/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[2, 23, 51, 38, 11],⟨areaIndex (0,3,9),true,(39503/250000)⟩⟩, .regular ⟨.polynomial 8,[49, 29, 48, 31, 17],⟨areaIndex (4,5,8),true,(25661/250000)⟩⟩,
   .regular ⟨.polynomial 9,[51, 30, 49, 34, 8],⟨areaIndex (3,4,8),true,(101837/1000000)⟩⟩, .regular ⟨.polynomial 10,[3, 50, 23, 57, 29, 51, 10],⟨areaIndex (2,5,8),true,(119291/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(119291/1000000)⟩, ⟨areaIndex (3,4,8),true,(101837/1000000)⟩, ⟨areaIndex (4,5,8),true,(25661/250000)⟩,
   ⟨areaIndex (0,3,9),true,(39503/250000)⟩, ⟨areaIndex (2,5,7),true,(105223/1000000)⟩, ⟨areaIndex (0,2,7),true,(7209/62500)⟩,
   ⟨areaIndex (0,1,3),true,(20223/100000)⟩, ⟨areaIndex (0,2,8),true,(168699/1000000)⟩, ⟨areaIndex (0,2,5),true,(48931/500000)⟩,
   ⟨areaIndex (2,4,8),false,(695577/1000000)⟩, ⟨areaIndex (0,2,8),false,(509577/1000000)⟩, ⟨areaIndex (0,4,7),false,(695577/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[39, 62, 55, 47, 58, 43, 21],⟨areaIndex (1,4,7),true,(22939/200000)⟩⟩, .regular ⟨.polynomial 12,[59, 25, 53, 31, 9, 26, 13],⟨areaIndex (0,7,8),true,(46673/500000)⟩⟩,
   .regular ⟨.polynomial 13,[41, 51, 57, 31, 60, 28, 23],⟨areaIndex (4,7,9),true,(22939/200000)⟩⟩, .regular ⟨.polynomial 14,[56, 54, 4],⟨areaIndex (0,3,4),true,(287837/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[55, 2, 29],⟨areaIndex (0,4,7),true,(139673/500000)⟩⟩, .regular ⟨.polynomial 16,[7, 30, 29],⟨areaIndex (4,5,7),true,(72161/250000)⟩⟩,
   .regular ⟨.polynomial 17,[40],⟨areaIndex (2,4,9),false,(153/500)⟩⟩, .regular ⟨.polynomial 18,[55],⟨areaIndex (1,2,5),true,(279/1000)⟩⟩,
   .regular ⟨.polynomial 19,[36],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 19,[47],⟨areaIndex (3,4,5),false,(153/500)⟩⟩,
   .regular ⟨.polynomial 20,[44],⟨areaIndex (2,3,4),false,(153/500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[34, 52, 62, 72, 14, 53, 38],⟨areaIndex (3,8,9),true,(124213/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(124213/1000000)⟩, ⟨areaIndex (2,3,4),false,(153/500)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(279/1000)⟩, ⟨areaIndex (2,4,9),false,(153/500)⟩,
   ⟨areaIndex (4,5,7),true,(72161/250000)⟩, ⟨areaIndex (0,4,7),true,(139673/500000)⟩, ⟨areaIndex (0,3,4),true,(287837/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(22939/200000)⟩, ⟨areaIndex (0,7,8),true,(46673/500000)⟩, ⟨areaIndex (1,4,7),true,(22939/200000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[34, 52, 61, 74, 8, 57, 39],⟨areaIndex (3,4,7),true,(15931/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[33, 46, 8, 18, 16, 48, 40],⟨areaIndex (3,7,9),true,(49929/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,2,9, true⟩,[34, 46, 65, 21, 33, 7],⟨areaIndex (2,8,9),false,(542407/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,3,4, false⟩,[35, 47, 66, 22, 11, 54],⟨areaIndex (3,4,8),true,(51793/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[35, 45, 65, 21, 69, 52, 4],⟨areaIndex (3,7,8),true,(123369/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,3, true⟩,[35, 1, 68, 70, 38, 6],⟨areaIndex (2,3,8),false,(329407/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,2,4, true⟩,[36, 2, 69, 71, 38, 57],⟨areaIndex (2,4,8),false,(5909/10000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[37, 3, 70, 72, 68, 5, 16],⟨areaIndex (7,8,9),true,(97411/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[37, 57, 63, 67, 81, 27, 73],⟨areaIndex (0,7,8),true,(12893/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[38, 58, 64, 68, 62, 53, 5],⟨areaIndex (4,7,8),true,(119343/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,3,9, true⟩,[38, 55, 21, 69, 64, 57, 49],⟨areaIndex (3,7,9),true,(57647/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,2,5, true⟩,[5, 6, 53, 60, 61, 23],⟨areaIndex (2,5,7),true,(57403/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(57403/500000)⟩, ⟨areaIndex (3,7,9),true,(57647/500000)⟩, ⟨areaIndex (4,7,8),true,(119343/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(12893/125000)⟩, ⟨areaIndex (7,8,9),true,(97411/1000000)⟩, ⟨areaIndex (2,4,8),false,(5909/10000)⟩,
   ⟨areaIndex (2,3,8),false,(329407/500000)⟩, ⟨areaIndex (3,7,8),true,(123369/1000000)⟩, ⟨areaIndex (3,4,8),true,(51793/500000)⟩,
   ⟨areaIndex (2,8,9),false,(542407/1000000)⟩, ⟨areaIndex (3,7,9),true,(49929/500000)⟩, ⟨areaIndex (3,4,7),true,(15931/125000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[36, 18, 0, 57, 36],⟨areaIndex (4,5,7),false,(673771/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[37, 27, 25, 57, 90, 89, 88],⟨areaIndex (0,1,8),true,(14771/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[38, 28, 26, 58, 15, 16],⟨areaIndex (3,4,8),false,(132297/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,0,2, false⟩,[8, 5, 57, 60, 85, 34],⟨areaIndex (0,2,7),true,(135777/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[9, 6, 58, 61, 62, 28],⟨areaIndex (2,5,7),true,(128001/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[10, 7, 59, 62, 18, 2],⟨areaIndex (3,4,7),false,(251323/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,1, false⟩,[15, 10, 59, 60, 95, 4, 90],⟨areaIndex (0,1,7),true,(64603/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[6, 55, 9, 33, 95, 94, 0],⟨areaIndex (0,1,8),true,(124189/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,4, true⟩,[7, 56, 10, 34, 22, 2],⟨areaIndex (3,4,8),false,(127717/500000)⟩⟩, .regular ⟨.polynomial 21,[12, 63],⟨areaIndex (0,2,4),true,(351497/500000)⟩⟩,
   .regular ⟨.polynomial 22,[2, 85, 75],⟨areaIndex (0,1,4),true,(310189/1000000)⟩⟩, .regular ⟨.polynomial 23,[4, 84, 75],⟨areaIndex (0,1,9),true,(157603/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(157603/500000)⟩, ⟨areaIndex (0,1,4),true,(310189/1000000)⟩, ⟨areaIndex (0,2,4),true,(351497/500000)⟩,
   ⟨areaIndex (3,4,8),false,(127717/500000)⟩, ⟨areaIndex (0,1,8),true,(124189/1000000)⟩, ⟨areaIndex (0,1,7),true,(64603/500000)⟩,
   ⟨areaIndex (3,4,7),false,(251323/1000000)⟩, ⟨areaIndex (2,5,7),true,(128001/1000000)⟩, ⟨areaIndex (0,2,7),true,(135777/1000000)⟩,
   ⟨areaIndex (3,4,8),false,(132297/500000)⟩, ⟨areaIndex (0,1,8),true,(14771/125000)⟩, ⟨areaIndex (4,5,7),false,(673771/1000000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 0,[56, 8, 69],⟨areaIndex (0,4,7),false,(408/625)⟩⟩, .regular ⟨.polynomial 24,[9, 86, 66],⟨areaIndex (0,2,9),true,(321777/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[91, 89, 22],⟨areaIndex (0,3,4),true,(144793/500000)⟩⟩, .regular ⟨.polynomial 26,[82, 79, 16],⟨areaIndex (1,3,9),true,(150647/500000)⟩⟩,
   .regular ⟨.polynomial 27,[77, 70, 23],⟨areaIndex (2,3,8),true,(309369/1000000)⟩⟩, .regular ⟨.polynomial 28,[53, 74, 12],⟨areaIndex (4,5,7),false,(20643/31250)⟩⟩,
   .regular ⟨.polynomial 29,[75, 72, 20],⟨areaIndex (2,4,8),true,(305343/1000000)⟩⟩, .regular ⟨.polynomial 30,[73, 72, 23],⟨areaIndex (2,8,9),true,(283411/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[103, 71, 5, 79, 33],⟨areaIndex (0,3,9),true,(208973/1000000)⟩⟩, .regular ⟨.polynomial 32,[83, 72, 80, 73, 34],⟨areaIndex (3,5,9),true,(119593/500000)⟩⟩,
   .regular ⟨.polynomial 33,[7, 3, 97, 85, 66],⟨areaIndex (3,4,8),true,(112793/1000000)⟩⟩, .regular ⟨.polynomial 8,[99, 4, 98, 81, 67],⟨areaIndex (4,5,8),true,(105423/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(105423/1000000)⟩, ⟨areaIndex (3,4,8),true,(112793/1000000)⟩, ⟨areaIndex (3,5,9),true,(119593/500000)⟩,
   ⟨areaIndex (0,3,9),true,(208973/1000000)⟩, ⟨areaIndex (2,8,9),true,(283411/1000000)⟩, ⟨areaIndex (2,4,8),true,(305343/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(20643/31250)⟩, ⟨areaIndex (2,3,8),true,(309369/1000000)⟩, ⟨areaIndex (1,3,9),true,(150647/500000)⟩,
   ⟨areaIndex (0,3,4),true,(144793/500000)⟩, ⟨areaIndex (0,2,9),true,(321777/1000000)⟩, ⟨areaIndex (0,4,7),false,(408/625)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 34,[111, 86, 102, 40, 62],⟨areaIndex (0,2,5),true,(35949/250000)⟩⟩, .regular ⟨.polynomial 9,[102, 6, 100, 8, 16],⟨areaIndex (0,2,8),true,(3497/15625)⟩⟩,
   .regular ⟨.polynomial 10,[21, 101, 74, 16, 80, 102, 13],⟨areaIndex (2,5,8),true,(26327/200000)⟩⟩, .regular ⟨.polynomial 35,[96, 22, 38, 43, 94, 85, 42],⟨areaIndex (1,4,7),true,(26673/200000)⟩⟩,
   .regular ⟨.polynomial 36,[13, 82, 103, 89, 105, 85, 19],⟨areaIndex (0,2,7),true,(86577/500000)⟩⟩, .regular ⟨.polynomial 13,[92, 102, 14, 82, 19, 30, 74],⟨areaIndex (4,7,9),true,(67231/500000)⟩⟩,
   .regular ⟨.polynomial 37,[74, 1, 87],⟨areaIndex (0,4,7),false,(615423/1000000)⟩⟩, .regular ⟨.polynomial 38,[75, 106, 12],⟨areaIndex (0,2,8),false,(241617/500000)⟩⟩,
   .regular ⟨.polynomial 38,[76, 6, 107],⟨areaIndex (2,4,8),false,(564769/1000000)⟩⟩, .regular ⟨.polynomial 39,[77, 19, 50],⟨areaIndex (0,4,9),false,(4329/5000)⟩⟩,
   .regular ⟨.polynomial 40,[5, 107, 87],⟨areaIndex (0,2,9),true,(179577/500000)⟩⟩, .regular ⟨.polynomial 14,[112, 110, 12],⟨areaIndex (0,3,4),true,(298793/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(298793/1000000)⟩, ⟨areaIndex (0,2,9),true,(179577/500000)⟩, ⟨areaIndex (0,4,9),false,(4329/5000)⟩,
   ⟨areaIndex (2,4,8),false,(564769/1000000)⟩, ⟨areaIndex (0,2,8),false,(241617/500000)⟩, ⟨areaIndex (0,4,7),false,(615423/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(67231/500000)⟩, ⟨areaIndex (0,2,7),true,(86577/500000)⟩, ⟨areaIndex (1,4,7),true,(26673/200000)⟩,
   ⟨areaIndex (2,5,8),true,(26327/200000)⟩, ⟨areaIndex (0,2,8),true,(3497/15625)⟩, ⟨areaIndex (0,2,5),true,(35949/250000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 41,[8, 100, 6],⟨areaIndex (1,4,9),true,(360827/1000000)⟩⟩, .support 42 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [17, 4] ⟨areaIndex (2,4,9),true,(126947/1000000)⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[85, 103, 113, 30, 17, 22, 89],⟨areaIndex (3,8,9),true,(66661/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[85, 103, 112, 32, 3, 108, 90],⟨areaIndex (3,4,7),true,(64437/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,0,9, true⟩,[84, 21, 115, 14, 5, 6],⟨areaIndex (0,8,9),false,(218349/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,2,9, true⟩,[85, 22, 116, 15, 84, 58],⟨areaIndex (2,8,9),false,(12963/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,3,4, false⟩,[86, 23, 117, 16, 6, 105],⟨areaIndex (3,4,8),true,(57991/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[86, 96, 116, 14, 120, 26, 4],⟨areaIndex (3,7,8),true,(33097/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[86, 1, 119, 121, 117, 45, 14],⟨areaIndex (7,8,9),true,(102849/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[86, 106, 112, 116, 37, 19, 122],⟨areaIndex (0,7,8),true,(28677/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[87, 107, 113, 117, 111, 27, 3],⟨areaIndex (4,7,8),true,(62267/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,3,9, true⟩,[87, 104, 19, 118, 31, 106, 98],⟨areaIndex (3,7,9),true,(58983/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(58983/500000)⟩, ⟨areaIndex (4,7,8),true,(62267/500000)⟩, ⟨areaIndex (0,7,8),true,(28677/250000)⟩,
   ⟨areaIndex (7,8,9),true,(102849/1000000)⟩, ⟨areaIndex (3,7,8),true,(33097/250000)⟩, ⟨areaIndex (3,4,8),true,(57991/500000)⟩,
   ⟨areaIndex (2,8,9),false,(12963/25000)⟩, ⟨areaIndex (0,8,9),false,(218349/500000)⟩, ⟨areaIndex (3,4,7),true,(64437/500000)⟩,
   ⟨areaIndex (3,8,9),true,(66661/500000)⟩, ⟨areaIndex (2,4,9),true,(126947/1000000)⟩, ⟨areaIndex (1,4,9),true,(360827/1000000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[84, 24, 21, 29, 137, 37, 135],⟨areaIndex (0,1,8),true,(12543/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[85, 25, 22, 30, 108, 100, 27],⟨areaIndex (3,8,9),true,(8977/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[17, 3, 104, 107, 63, 41],⟨areaIndex (3,4,7),false,(49457/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,1, false⟩,[9, 6, 104, 105, 140, 2, 39],⟨areaIndex (0,1,7),true,(13867/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[34, 100, 5, 28, 41, 139, 0],⟨areaIndex (0,1,8),true,(26173/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[35, 101, 6, 29, 43, 28, 24],⟨areaIndex (0,2,8),true,(28401/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,4, true⟩,[36, 102, 7, 30, 68, 3],⟨areaIndex (3,4,8),false,(253549/1000000)⟩⟩, .regular ⟨.polynomial 21,[9, 109],⟨areaIndex (0,2,4),true,(357279/500000)⟩⟩,
   .regular ⟨.polynomial 22,[3, 131, 121],⟨areaIndex (0,1,4),true,(63373/200000)⟩⟩, .regular ⟨.polynomial 23,[5, 130, 121],⟨areaIndex (0,1,9),true,(32467/100000)⟩⟩,
   .regular ⟨.polynomial 1,[102, 4, 133],⟨areaIndex (2,4,8),false,(561369/1000000)⟩⟩, .regular ⟨.polynomial 25,[136, 134, 16],⟨areaIndex (0,3,4),true,(150991/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(150991/500000)⟩, ⟨areaIndex (2,4,8),false,(561369/1000000)⟩, ⟨areaIndex (0,1,9),true,(32467/100000)⟩,
   ⟨areaIndex (0,1,4),true,(63373/200000)⟩, ⟨areaIndex (0,2,4),true,(357279/500000)⟩, ⟨areaIndex (3,4,8),false,(253549/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(28401/125000)⟩, ⟨areaIndex (0,1,8),true,(26173/200000)⟩, ⟨areaIndex (0,1,7),true,(13867/100000)⟩,
   ⟨areaIndex (3,4,7),false,(49457/200000)⟩, ⟨areaIndex (3,8,9),true,(8977/62500)⟩, ⟨areaIndex (0,1,8),true,(12543/100000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 26,[127, 124, 12],⟨areaIndex (1,3,9),true,(151983/500000)⟩⟩, .regular ⟨.polynomial 27,[122, 115, 17],⟨areaIndex (2,3,8),true,(79597/250000)⟩⟩,
   .regular ⟨.polynomial 29,[119, 116, 15],⟨areaIndex (2,4,8),true,(155267/500000)⟩⟩, .regular ⟨.polynomial 30,[117, 116, 18],⟨areaIndex (2,8,9),true,(288849/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[122, 118, 121, 37, 5],⟨areaIndex (2,5,7),true,(6839/50000)⟩⟩, .regular ⟨.polynomial 43,[9, 116, 5, 27, 31],⟨areaIndex (2,3,4),true,(15129/125000)⟩⟩,
   .regular ⟨.polynomial 8,[142, 3, 141, 124, 110],⟨areaIndex (4,5,8),true,(105971/1000000)⟩⟩, .regular ⟨.polynomial 9,[144, 4, 142, 5, 12],⟨areaIndex (0,2,8),true,(57671/250000)⟩⟩,
   .regular ⟨.polynomial 9,[145, 5, 143, 6, 36],⟨areaIndex (3,4,8),true,(60519/500000)⟩⟩, .regular ⟨.polynomial 10,[4, 144, 117, 13, 123, 145, 38],⟨areaIndex (2,5,8),true,(8919/62500)⟩⟩,
   .regular ⟨.polynomial 44,[121, 17, 33, 147, 9, 145, 29],⟨areaIndex (1,3,4),true,(42361/250000)⟩⟩, .regular ⟨.polynomial 35,[0, 6, 31, 87, 138, 129, 86],⟨areaIndex (1,4,7),true,(27271/200000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(27271/200000)⟩, ⟨areaIndex (1,3,4),true,(42361/250000)⟩, ⟨areaIndex (2,5,8),true,(8919/62500)⟩,
   ⟨areaIndex (3,4,8),true,(60519/500000)⟩, ⟨areaIndex (0,2,8),true,(57671/250000)⟩, ⟨areaIndex (4,5,8),true,(105971/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(15129/125000)⟩, ⟨areaIndex (2,5,7),true,(6839/50000)⟩, ⟨areaIndex (2,8,9),true,(288849/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(155267/500000)⟩, ⟨areaIndex (2,3,8),true,(79597/250000)⟩, ⟨areaIndex (1,3,9),true,(151983/500000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 36,[12, 126, 147, 133, 149, 129, 17],⟨areaIndex (0,2,7),true,(44747/250000)⟩⟩, .regular ⟨.polynomial 13,[7, 146, 13, 126, 17, 25, 118],⟨areaIndex (4,7,9),true,(139703/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[118, 1, 131],⟨areaIndex (0,4,7),false,(609589/1000000)⟩⟩, .regular ⟨.polynomial 38,[119, 150, 12],⟨areaIndex (0,2,8),false,(478043/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[120, 8, 151],⟨areaIndex (2,4,8),false,(557893/1000000)⟩⟩, .regular ⟨.polynomial 39,[121, 42, 94],⟨areaIndex (0,4,9),false,(828423/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[5, 151, 131],⟨areaIndex (0,2,9),true,(91247/250000)⟩⟩, .regular ⟨.polynomial 14,[156, 154, 10],⟨areaIndex (0,3,4),true,(153519/500000)⟩⟩,
   .regular ⟨.polynomial 41,[8, 144, 6],⟨areaIndex (1,4,9),true,(184529/500000)⟩⟩, .regular ⟨.polynomial 16,[14, 34, 129],⟨areaIndex (4,5,7),true,(64701/200000)⟩⟩,
   .regular ⟨.polynomial 17,[44],⟨areaIndex (2,4,5),false,(873053/1000000)⟩⟩, .support 42 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [19, 6] ⟨areaIndex (2,4,9),true,(5253/40000)⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(5253/40000)⟩, ⟨areaIndex (2,4,5),false,(873053/1000000)⟩, ⟨areaIndex (4,5,7),true,(64701/200000)⟩,
   ⟨areaIndex (1,4,9),true,(184529/500000)⟩, ⟨areaIndex (0,3,4),true,(153519/500000)⟩, ⟨areaIndex (0,2,9),true,(91247/250000)⟩,
   ⟨areaIndex (0,4,9),false,(828423/1000000)⟩, ⟨areaIndex (2,4,8),false,(557893/1000000)⟩, ⟨areaIndex (0,2,8),false,(478043/1000000)⟩,
   ⟨areaIndex (0,4,7),false,(609589/1000000)⟩, ⟨areaIndex (4,7,9),true,(139703/1000000)⟩, ⟨areaIndex (0,2,7),true,(44747/250000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[130, 148, 157, 32, 4, 13, 135],⟨areaIndex (3,4,7),true,(65393/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,0,9, true⟩,[129, 22, 160, 17, 6, 7],⟨areaIndex (0,8,9),false,(410717/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,2,9, true⟩,[130, 23, 161, 18, 129, 103],⟨areaIndex (2,8,9),false,(515539/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[130, 140, 160, 14, 164, 25, 37],⟨areaIndex (3,7,8),true,(136631/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[130, 19, 163, 165, 161, 40, 14],⟨areaIndex (7,8,9),true,(104071/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[130, 150, 156, 160, 36, 21, 166],⟨areaIndex (0,7,8),true,(29131/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[131, 151, 157, 161, 155, 27, 21],⟨areaIndex (4,7,8),true,(31477/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,3,9, true⟩,[131, 148, 19, 162, 30, 150, 142],⟨areaIndex (3,7,9),true,(118287/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[9, 10, 27, 149, 9],⟨areaIndex (4,5,7),false,(643273/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[10, 26, 23, 30, 152, 144, 71],⟨areaIndex (3,8,9),true,(36249/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[17, 3, 148, 151, 152, 24],⟨areaIndex (2,5,7),true,(139477/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[18, 4, 149, 152, 108, 40],⟨areaIndex (3,4,7),false,(246247/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(246247/1000000)⟩, ⟨areaIndex (2,5,7),true,(139477/1000000)⟩, ⟨areaIndex (3,8,9),true,(36249/250000)⟩,
   ⟨areaIndex (4,5,7),false,(643273/1000000)⟩, ⟨areaIndex (3,7,9),true,(118287/1000000)⟩, ⟨areaIndex (4,7,8),true,(31477/250000)⟩,
   ⟨areaIndex (0,7,8),true,(29131/250000)⟩, ⟨areaIndex (7,8,9),true,(104071/1000000)⟩, ⟨areaIndex (3,7,8),true,(136631/1000000)⟩,
   ⟨areaIndex (2,8,9),false,(515539/1000000)⟩, ⟨areaIndex (0,8,9),false,(410717/1000000)⟩, ⟨areaIndex (3,4,7),true,(65393/500000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,8), 7,0,1, false⟩,[9, 7, 149, 150, 185, 43, 38],⟨areaIndex (0,1,7),true,(70811/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[4, 145, 6, 30, 40, 184, 0],⟨areaIndex (0,1,8),true,(66687/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[5, 146, 7, 31, 42, 73, 25],⟨areaIndex (0,2,8),true,(23211/100000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,4, true⟩,[6, 147, 8, 32, 113, 3],⟨areaIndex (3,4,8),false,(125959/500000)⟩⟩,
   .regular ⟨.polynomial 21,[10, 154],⟨areaIndex (0,2,4),true,(358187/500000)⟩⟩, .regular ⟨.polynomial 22,[3, 176, 166],⟨areaIndex (0,1,4),true,(159687/500000)⟩⟩,
   .regular ⟨.polynomial 23,[5, 175, 166],⟨areaIndex (0,1,9),true,(163811/500000)⟩⟩, .regular ⟨.polynomial 1,[147, 4, 178],⟨areaIndex (2,4,8),false,(556467/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[171, 168, 12],⟨areaIndex (1,3,9),true,(304287/1000000)⟩⟩, .regular ⟨.polynomial 27,[166, 159, 17],⟨areaIndex (2,3,8),true,(322631/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[163, 160, 15],⟨areaIndex (2,4,8),true,(77977/250000)⟩⟩, .regular ⟨.polynomial 30,[161, 160, 18],⟨areaIndex (2,8,9),true,(290071/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(290071/1000000)⟩, ⟨areaIndex (2,4,8),true,(77977/250000)⟩, ⟨areaIndex (2,3,8),true,(322631/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(304287/1000000)⟩, ⟨areaIndex (2,4,8),false,(556467/1000000)⟩, ⟨areaIndex (0,1,9),true,(163811/500000)⟩,
   ⟨areaIndex (0,1,4),true,(159687/500000)⟩, ⟨areaIndex (0,2,4),true,(358187/500000)⟩, ⟨areaIndex (3,4,8),false,(125959/500000)⟩,
   ⟨areaIndex (0,2,8),true,(23211/100000)⟩, ⟨areaIndex (0,1,8),true,(66687/500000)⟩, ⟨areaIndex (0,1,7),true,(70811/500000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 45,[42, 13, 170, 165, 25],⟨areaIndex (2,3,7),true,(46631/500000)⟩⟩, .regular ⟨.polynomial 6,[167, 163, 166, 39, 5],⟨areaIndex (2,5,7),true,(69917/500000)⟩⟩,
   .regular ⟨.polynomial 43,[9, 161, 30, 26, 32],⟨areaIndex (2,3,4),true,(64547/500000)⟩⟩, .regular ⟨.polynomial 8,[187, 4, 186, 169, 155],⟨areaIndex (4,5,8),true,(26529/250000)⟩⟩,
   .regular ⟨.polynomial 9,[189, 5, 187, 6, 12],⟨areaIndex (0,2,8),true,(234251/1000000)⟩⟩, .regular ⟨.polynomial 9,[190, 6, 188, 7, 37],⟨areaIndex (3,4,8),true,(24689/200000)⟩⟩,
   .regular ⟨.polynomial 10,[4, 189, 162, 13, 168, 190, 39],⟨areaIndex (2,5,8),true,(36203/250000)⟩⟩, .regular ⟨.polynomial 44,[166, 17, 34, 192, 10, 190, 29],⟨areaIndex (1,3,4),true,(45667/250000)⟩⟩,
   .regular ⟨.polynomial 35,[0, 6, 31, 132, 183, 174, 131],⟨areaIndex (1,4,7),true,(4361/31250)⟩⟩, .regular ⟨.polynomial 36,[37, 171, 192, 8, 194, 174, 17],⟨areaIndex (0,2,7),true,(18211/100000)⟩⟩,
   .regular ⟨.polynomial 13,[7, 191, 38, 171, 17, 26, 163],⟨areaIndex (4,7,9),true,(141583/1000000)⟩⟩, .regular ⟨.polynomial 46,[163, 39, 132],⟨areaIndex (0,2,3),false,(880539/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,2,3),false,(880539/1000000)⟩, ⟨areaIndex (4,7,9),true,(141583/1000000)⟩, ⟨areaIndex (0,2,7),true,(18211/100000)⟩,
   ⟨areaIndex (1,4,7),true,(4361/31250)⟩, ⟨areaIndex (1,3,4),true,(45667/250000)⟩, ⟨areaIndex (2,5,8),true,(36203/250000)⟩,
   ⟨areaIndex (3,4,8),true,(24689/200000)⟩, ⟨areaIndex (0,2,8),true,(234251/1000000)⟩, ⟨areaIndex (4,5,8),true,(26529/250000)⟩,
   ⟨areaIndex (2,3,4),true,(64547/500000)⟩, ⟨areaIndex (2,5,7),true,(69917/500000)⟩, ⟨areaIndex (2,3,7),true,(46631/500000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 37,[164, 2, 177],⟨areaIndex (0,4,7),false,(606467/1000000)⟩⟩, .regular ⟨.polynomial 38,[165, 196, 14],⟨areaIndex (0,2,8),false,(476669/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[166, 9, 197],⟨areaIndex (2,4,8),false,(277163/500000)⟩⟩, .regular ⟨.polynomial 39,[167, 44, 140],⟨areaIndex (0,4,9),false,(822589/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[6, 197, 177],⟨areaIndex (0,2,9),true,(36811/100000)⟩⟩, .regular ⟨.polynomial 14,[202, 200, 11],⟨areaIndex (0,3,4),true,(61889/200000)⟩⟩,
   .regular ⟨.polynomial 47,[197, 193, 17],⟨areaIndex (1,2,3),true,(139631/500000)⟩⟩, .regular ⟨.polynomial 41,[10, 191, 8],⟨areaIndex (1,4,9),true,(74827/200000)⟩⟩,
   .regular ⟨.polynomial 48,[19, 182, 40],⟨areaIndex (2,3,8),true,(322893/1000000)⟩⟩, .regular ⟨.polynomial 16,[17, 38, 177],⟨areaIndex (4,5,7),true,(10157/31250)⟩⟩,
   .regular ⟨.polynomial 17,[46],⟨areaIndex (2,4,5),false,(34747/40000)⟩⟩, .support 42 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [23, 8] ⟨areaIndex (2,4,9),true,(33223/250000)⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(33223/250000)⟩, ⟨areaIndex (2,4,5),false,(34747/40000)⟩, ⟨areaIndex (4,5,7),true,(10157/31250)⟩,
   ⟨areaIndex (2,3,8),true,(322893/1000000)⟩, ⟨areaIndex (1,4,9),true,(74827/200000)⟩, ⟨areaIndex (1,2,3),true,(139631/500000)⟩,
   ⟨areaIndex (0,3,4),true,(61889/200000)⟩, ⟨areaIndex (0,2,9),true,(36811/100000)⟩, ⟨areaIndex (0,4,9),false,(822589/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(277163/500000)⟩, ⟨areaIndex (0,2,8),false,(476669/1000000)⟩, ⟨areaIndex (0,4,7),false,(606467/1000000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 18,[5],⟨areaIndex (1,2,5),true,(139631/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[179, 197, 206, 36, 7, 17, 184],⟨areaIndex (3,4,7),true,(6641/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,0,9, true⟩,[178, 27, 209, 21, 9, 10],⟨areaIndex (0,8,9),false,(202971/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,2,9, true⟩,[179, 28, 210, 22, 178, 152],⟨areaIndex (2,8,9),false,(513993/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[179, 189, 209, 18, 213, 7, 42],⟨areaIndex (3,7,8),true,(13783/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[179, 23, 212, 214, 210, 45, 18],⟨areaIndex (7,8,9),true,(104411/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[179, 29, 205, 209, 36, 37, 12],⟨areaIndex (0,4,7),true,(36531/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[180, 30, 206, 210, 41, 26, 216],⟨areaIndex (0,7,8),true,(58677/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[181, 31, 207, 211, 205, 33, 26],⟨areaIndex (4,7,8),true,(63207/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,3,9, true⟩,[181, 198, 24, 212, 36, 200, 192],⟨areaIndex (3,7,9),true,(4733/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[11, 12, 32, 199, 31, 204],⟨areaIndex (2,3,7),true,(2377/25000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[12, 13, 33, 200, 12],⟨areaIndex (4,5,7),false,(635841/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(635841/1000000)⟩, ⟨areaIndex (2,3,7),true,(2377/25000)⟩, ⟨areaIndex (3,7,9),true,(4733/40000)⟩,
   ⟨areaIndex (4,7,8),true,(63207/500000)⟩, ⟨areaIndex (0,7,8),true,(58677/500000)⟩, ⟨areaIndex (0,4,7),true,(36531/100000)⟩,
   ⟨areaIndex (7,8,9),true,(104411/1000000)⟩, ⟨areaIndex (3,7,8),true,(13783/100000)⟩, ⟨areaIndex (2,8,9),false,(513993/1000000)⟩,
   ⟨areaIndex (0,8,9),false,(202971/500000)⟩, ⟨areaIndex (3,4,7),true,(6641/50000)⟩, ⟨areaIndex (1,2,5),true,(139631/500000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[13, 32, 29, 37, 203, 195, 122],⟨areaIndex (3,8,9),true,(145489/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[22, 4, 199, 202, 203, 30],⟨areaIndex (2,5,7),true,(17591/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[23, 5, 200, 203, 159, 46],⟨areaIndex (3,4,7),false,(245589/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,1, false⟩,[11, 9, 200, 201, 236, 49, 44],⟨areaIndex (0,1,7),true,(35689/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[4, 196, 7, 36, 46, 235, 0],⟨areaIndex (0,1,8),true,(134413/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,4, true⟩,[5, 197, 8, 37, 163, 2],⟨areaIndex (3,4,8),false,(125581/500000)⟩⟩,
   .regular ⟨.polynomial 21,[10, 204],⟨areaIndex (0,2,4),true,(179301/250000)⟩⟩, .regular ⟨.polynomial 22,[2, 226, 216],⟨areaIndex (0,1,4),true,(320413/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[4, 225, 216],⟨areaIndex (0,1,9),true,(82189/250000)⟩⟩, .regular ⟨.polynomial 26,[220, 217, 11],⟨areaIndex (1,3,9),true,(12173/40000)⟩⟩,
   .regular ⟨.polynomial 27,[11, 208, 17],⟨areaIndex (2,3,8),true,(32591/100000)⟩⟩, .regular ⟨.polynomial 29,[212, 209, 14],⟨areaIndex (2,4,8),true,(156207/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(156207/500000)⟩, ⟨areaIndex (2,3,8),true,(32591/100000)⟩, ⟨areaIndex (1,3,9),true,(12173/40000)⟩,
   ⟨areaIndex (0,1,9),true,(82189/250000)⟩, ⟨areaIndex (0,1,4),true,(320413/1000000)⟩, ⟨areaIndex (0,2,4),true,(179301/250000)⟩,
   ⟨areaIndex (3,4,8),false,(125581/500000)⟩, ⟨areaIndex (0,1,8),true,(134413/1000000)⟩, ⟨areaIndex (0,1,7),true,(35689/250000)⟩,
   ⟨areaIndex (3,4,7),false,(245589/1000000)⟩, ⟨areaIndex (2,5,7),true,(17591/125000)⟩, ⟨areaIndex (3,8,9),true,(145489/1000000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 30,[210, 209, 18],⟨areaIndex (2,8,9),true,(290411/1000000)⟩⟩, .regular ⟨.polynomial 45,[46, 11, 219, 214, 26],⟨areaIndex (2,3,7),true,(23803/250000)⟩⟩,
   .regular ⟨.polynomial 43,[7, 209, 32, 26, 34],⟨areaIndex (2,3,4),true,(131077/1000000)⟩⟩, .regular ⟨.polynomial 8,[235, 3, 234, 217, 203],⟨areaIndex (4,5,8),true,(106169/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[237, 4, 235, 5, 10],⟨areaIndex (0,2,8),true,(236357/1000000)⟩⟩, .regular ⟨.polynomial 9,[238, 5, 236, 6, 39],⟨areaIndex (3,4,8),true,(124539/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[16, 237, 210, 11, 216, 238, 41],⟨areaIndex (2,5,8),true,(72911/500000)⟩⟩, .regular ⟨.polynomial 49,[4, 236, 214, 45, 222, 24, 180],⟨areaIndex (0,3,7),true,(206209/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[215, 15, 36, 241, 10, 239, 29],⟨areaIndex (1,3,4),true,(93113/500000)⟩⟩, .regular ⟨.polynomial 35,[0, 19, 31, 32, 232, 223, 180],⟨areaIndex (1,4,7),true,(140949/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[40, 220, 241, 8, 243, 223, 16],⟨areaIndex (0,2,7),true,(184271/1000000)⟩⟩, .regular ⟨.polynomial 13,[8, 240, 41, 220, 16, 25, 47],⟨areaIndex (4,7,9),true,(142903/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(142903/1000000)⟩, ⟨areaIndex (0,2,7),true,(184271/1000000)⟩, ⟨areaIndex (1,4,7),true,(140949/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(93113/500000)⟩, ⟨areaIndex (0,3,7),true,(206209/1000000)⟩, ⟨areaIndex (2,5,8),true,(72911/500000)⟩,
   ⟨areaIndex (3,4,8),true,(124539/1000000)⟩, ⟨areaIndex (0,2,8),true,(236357/1000000)⟩, ⟨areaIndex (4,5,8),true,(106169/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(131077/1000000)⟩, ⟨areaIndex (2,3,7),true,(23803/250000)⟩, ⟨areaIndex (2,8,9),true,(290411/1000000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 46,[212, 42, 181],⟨areaIndex (0,2,3),false,(219533/250000)⟩⟩, .regular ⟨.polynomial 37,[213, 2, 226],⟨areaIndex (0,4,7),false,(302153/500000)⟩⟩,
   .regular ⟨.polynomial 38,[214, 245, 14],⟨areaIndex (0,2,8),false,(476163/1000000)⟩⟩, .regular ⟨.polynomial 38,[215, 10, 246],⟨areaIndex (2,4,8),false,(27611/50000)⟩⟩,
   .regular ⟨.polynomial 39,[216, 47, 189],⟨areaIndex (0,4,9),false,(819467/1000000)⟩⟩, .regular ⟨.polynomial 40,[6, 246, 226],⟨areaIndex (0,2,9),true,(370271/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[251, 249, 12],⟨areaIndex (0,3,4),true,(310539/1000000)⟩⟩, .regular ⟨.polynomial 48,[17, 229, 38],⟨areaIndex (2,3,8),true,(163021/500000)⟩⟩,
   .regular ⟨.polynomial 16,[16, 35, 224],⟨areaIndex (4,5,7),true,(325583/1000000)⟩⟩, .regular ⟨.polynomial 17,[45],⟨areaIndex (2,4,5),false,(216777/250000)⟩⟩,
   .support 50 ⟨areaIndex (0,3,4), areaIndex (0,4,7), areaIndex (3,4,7), (1023/1000)⟩ [31, 8] ⟨areaIndex (0,3,4),false,(600051/1000000)⟩, .support 42 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [22, 7] ⟨areaIndex (2,4,9),true,(26729/200000)⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(26729/200000)⟩, ⟨areaIndex (0,3,4),false,(600051/1000000)⟩, ⟨areaIndex (2,4,5),false,(216777/250000)⟩,
   ⟨areaIndex (4,5,7),true,(325583/1000000)⟩, ⟨areaIndex (2,3,8),true,(163021/500000)⟩, ⟨areaIndex (0,3,4),true,(310539/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(370271/1000000)⟩, ⟨areaIndex (0,4,9),false,(819467/1000000)⟩, ⟨areaIndex (2,4,8),false,(27611/50000)⟩,
   ⟨areaIndex (0,2,8),false,(476163/1000000)⟩, ⟨areaIndex (0,4,7),false,(302153/500000)⟩, ⟨areaIndex (0,2,3),false,(219533/250000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,4), 8,2,9, true⟩,[224, 24, 255, 19, 223, 197],⟨areaIndex (2,8,9),false,(12827/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[224, 234, 254, 14, 258, 5, 36],⟨areaIndex (3,7,8),true,(138551/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[3, 20, 257, 259, 255, 40, 14],⟨areaIndex (7,8,9),true,(104659/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[224, 25, 250, 254, 31, 32, 8],⟨areaIndex (0,4,7),true,(366389/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[225, 26, 251, 255, 35, 23, 261],⟨areaIndex (0,7,8),true,(29473/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[226, 27, 252, 256, 250, 29, 23],⟨areaIndex (4,7,8),true,(126629/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,3,9, true⟩,[226, 243, 20, 257, 32, 245, 237],⟨areaIndex (3,7,9),true,(11833/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[9, 10, 41, 244, 28, 249],⟨areaIndex (2,3,7),true,(47853/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[10, 11, 42, 245, 10],⟨areaIndex (4,5,7),false,(31669/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[17, 3, 243, 246, 247, 26],⟨areaIndex (2,5,7),true,(28287/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[18, 4, 244, 247, 203, 40],⟨areaIndex (3,4,7),false,(245231/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,1, false⟩,[10, 8, 244, 245, 280, 42, 38],⟨areaIndex (0,1,7),true,(143239/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(143239/1000000)⟩, ⟨areaIndex (3,4,7),false,(245231/1000000)⟩, ⟨areaIndex (2,5,7),true,(28287/200000)⟩,
   ⟨areaIndex (4,5,7),false,(31669/50000)⟩, ⟨areaIndex (2,3,7),true,(47853/500000)⟩, ⟨areaIndex (3,7,9),true,(11833/100000)⟩,
   ⟨areaIndex (4,7,8),true,(126629/1000000)⟩, ⟨areaIndex (0,7,8),true,(29473/250000)⟩, ⟨areaIndex (0,4,7),true,(366389/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(104659/1000000)⟩, ⟨areaIndex (3,7,8),true,(138551/1000000)⟩, ⟨areaIndex (2,8,9),false,(12827/25000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[3, 240, 6, 32, 40, 279, 0],⟨areaIndex (0,1,8),true,(33703/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,4, true⟩,[4, 241, 7, 33, 207, 2],⟨areaIndex (3,4,8),false,(62721/250000)⟩⟩,
   .regular ⟨.polynomial 21,[9, 248],⟨areaIndex (0,2,4),true,(358871/500000)⟩⟩, .regular ⟨.polynomial 22,[2, 270, 260],⟨areaIndex (0,1,4),true,(80203/250000)⟩⟩,
   .regular ⟨.polynomial 23,[4, 269, 260],⟨areaIndex (0,1,9),true,(329239/1000000)⟩⟩, .regular ⟨.polynomial 51,[30, 33, 9],⟨areaIndex (0,2,3),true,(243093/500000)⟩⟩,
   .regular ⟨.polynomial 26,[265, 262, 11],⟨areaIndex (1,3,9),true,(30433/100000)⟩⟩, .regular ⟨.polynomial 27,[11, 253, 17],⟨areaIndex (2,3,8),true,(327257/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[257, 254, 14],⟨areaIndex (2,4,8),true,(312629/1000000)⟩⟩, .regular ⟨.polynomial 30,[255, 254, 18],⟨areaIndex (2,8,9),true,(290659/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[43, 12, 264, 259, 24],⟨areaIndex (2,3,7),true,(95813/1000000)⟩⟩, .regular ⟨.polynomial 31,[5, 254, 28, 262, 216],⟨areaIndex (0,3,9),true,(242141/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(242141/1000000)⟩, ⟨areaIndex (2,3,7),true,(95813/1000000)⟩, ⟨areaIndex (2,8,9),true,(290659/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(312629/1000000)⟩, ⟨areaIndex (2,3,8),true,(327257/1000000)⟩, ⟨areaIndex (1,3,9),true,(30433/100000)⟩,
   ⟨areaIndex (0,2,3),true,(243093/500000)⟩, ⟨areaIndex (0,1,9),true,(329239/1000000)⟩, ⟨areaIndex (0,1,4),true,(80203/250000)⟩,
   ⟨areaIndex (0,2,4),true,(358871/500000)⟩, ⟨areaIndex (3,4,8),false,(62721/250000)⟩, ⟨areaIndex (0,1,8),true,(33703/250000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 43,[9, 255, 29, 24, 31],⟨areaIndex (2,3,4),true,(1321/10000)⟩⟩, .regular ⟨.polynomial 8,[281, 4, 280, 263, 249],⟨areaIndex (4,5,8),true,(6637/62500)⟩⟩,
   .regular ⟨.polynomial 9,[283, 5, 281, 6, 12],⟨areaIndex (0,2,8),true,(118599/500000)⟩⟩, .regular ⟨.polynomial 9,[284, 6, 282, 7, 36],⟨areaIndex (3,4,8),true,(7811/62500)⟩⟩,
   .regular ⟨.polynomial 10,[18, 283, 256, 13, 262, 284, 38],⟨areaIndex (2,5,8),true,(29307/200000)⟩⟩, .regular ⟨.polynomial 49,[4, 282, 260, 42, 268, 25, 226],⟨areaIndex (0,3,7),true,(41501/200000)⟩⟩,
   .regular ⟨.polynomial 36,[35, 264, 285, 7, 287, 267, 16],⟨areaIndex (0,2,7),true,(11569/62500)⟩⟩, .regular ⟨.polynomial 13,[6, 284, 36, 264, 16, 24, 42],⟨areaIndex (4,7,9),true,(28719/200000)⟩⟩,
   .regular ⟨.polynomial 46,[256, 37, 225],⟨areaIndex (0,2,3),false,(438519/500000)⟩⟩, .regular ⟨.polynomial 37,[257, 2, 270],⟨areaIndex (0,4,7),false,(603473/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[258, 289, 13],⟨areaIndex (0,2,8),false,(118987/250000)⟩⟩, .regular ⟨.polynomial 38,[259, 8, 290],⟨areaIndex (2,4,8),false,(551379/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(551379/1000000)⟩, ⟨areaIndex (0,2,8),false,(118987/250000)⟩, ⟨areaIndex (0,4,7),false,(603473/1000000)⟩,
   ⟨areaIndex (0,2,3),false,(438519/500000)⟩, ⟨areaIndex (4,7,9),true,(28719/200000)⟩, ⟨areaIndex (0,2,7),true,(11569/62500)⟩,
   ⟨areaIndex (0,3,7),true,(41501/200000)⟩, ⟨areaIndex (2,5,8),true,(29307/200000)⟩, ⟨areaIndex (3,4,8),true,(7811/62500)⟩,
   ⟨areaIndex (0,2,8),true,(118599/500000)⟩, ⟨areaIndex (4,5,8),true,(6637/62500)⟩, ⟨areaIndex (2,3,4),true,(1321/10000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 39,[260, 42, 233],⟨areaIndex (0,4,9),false,(408653/500000)⟩⟩, .regular ⟨.polynomial 40,[6, 290, 270],⟨areaIndex (0,2,9),true,(11597/31250)⟩⟩,
   .regular ⟨.polynomial 14,[295, 293, 10],⟨areaIndex (0,3,4),true,(4859/15625)⟩⟩, .regular ⟨.polynomial 48,[16, 273, 37],⟨areaIndex (2,3,8),true,(81841/250000)⟩⟩,
   .regular ⟨.polynomial 16,[14, 34, 268],⟨areaIndex (4,5,7),true,(325821/1000000)⟩⟩, .regular ⟨.polynomial 17,[41],⟨areaIndex (2,4,5),false,(173271/200000)⟩⟩,
   .support 50 ⟨areaIndex (0,3,4), areaIndex (0,4,7), areaIndex (3,4,7), (1023/1000)⟩ [31, 8] ⟨areaIndex (0,3,4),false,(597987/1000000)⟩, .support 42 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [21, 7] ⟨areaIndex (2,4,9),true,(66999/500000)⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,2,9, true⟩,[268, 23, 299, 17, 267, 241],⟨areaIndex (2,8,9),false,(128179/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,3,9, true⟩,[269, 24, 300, 18, 21, 284, 276],⟨areaIndex (3,8,9),true,(145889/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[269, 279, 299, 15, 303, 6, 0],⟨areaIndex (3,7,8),true,(138901/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[4, 19, 302, 304, 300, 40, 15],⟨areaIndex (7,8,9),true,(104807/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(104807/1000000)⟩, ⟨areaIndex (3,7,8),true,(138901/1000000)⟩, ⟨areaIndex (3,8,9),true,(145889/1000000)⟩,
   ⟨areaIndex (2,8,9),false,(128179/250000)⟩, ⟨areaIndex (2,4,9),true,(66999/500000)⟩, ⟨areaIndex (0,3,4),false,(597987/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(173271/200000)⟩, ⟨areaIndex (4,5,7),true,(325821/1000000)⟩, ⟨areaIndex (2,3,8),true,(81841/250000)⟩,
   ⟨areaIndex (0,3,4),true,(4859/15625)⟩, ⟨areaIndex (0,2,9),true,(11597/31250)⟩, ⟨areaIndex (0,4,9),false,(408653/500000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[269, 25, 295, 299, 32, 33, 9],⟨areaIndex (0,4,7),true,(183421/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[270, 26, 296, 300, 36, 22, 306],⟨areaIndex (0,7,8),true,(23619/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[271, 27, 297, 301, 295, 29, 22],⟨areaIndex (4,7,8),true,(31679/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[9, 10, 41, 288, 26, 293],⟨areaIndex (2,3,7),true,(1501/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[10, 11, 42, 289, 10],⟨areaIndex (4,5,7),false,(7899/12500)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[17, 2, 287, 290, 291, 24],⟨areaIndex (2,5,7),true,(141771/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[18, 3, 288, 291, 247, 40],⟨areaIndex (3,4,7),false,(61273/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,1, false⟩,[10, 7, 288, 289, 324, 42, 38],⟨areaIndex (0,1,7),true,(71717/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[3, 284, 5, 30, 40, 323, 0],⟨areaIndex (0,1,8),true,(67501/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,4, true⟩,[4, 285, 6, 31, 251, 2],⟨areaIndex (3,4,8),false,(250731/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[8, 292],⟨areaIndex (0,2,4),true,(143589/200000)⟩⟩, .regular ⟨.polynomial 22,[2, 314, 304],⟨areaIndex (0,1,4),true,(160501/500000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(160501/500000)⟩, ⟨areaIndex (0,2,4),true,(143589/200000)⟩, ⟨areaIndex (3,4,8),false,(250731/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(67501/500000)⟩, ⟨areaIndex (0,1,7),true,(71717/500000)⟩, ⟨areaIndex (3,4,7),false,(61273/250000)⟩,
   ⟨areaIndex (2,5,7),true,(141771/1000000)⟩, ⟨areaIndex (4,5,7),false,(7899/12500)⟩, ⟨areaIndex (2,3,7),true,(1501/15625)⟩,
   ⟨areaIndex (4,7,8),true,(31679/250000)⟩, ⟨areaIndex (0,7,8),true,(23619/200000)⟩, ⟨areaIndex (0,4,7),true,(183421/500000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 23,[4, 313, 304],⟨areaIndex (0,1,9),true,(164717/500000)⟩⟩, .regular ⟨.polynomial 51,[30, 31, 9],⟨areaIndex (0,2,3),true,(488673/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[10, 296, 15],⟨areaIndex (2,3,8),true,(65593/200000)⟩⟩, .regular ⟨.polynomial 29,[300, 297, 12],⟨areaIndex (2,4,8),true,(78179/250000)⟩⟩,
   .regular ⟨.polynomial 30,[298, 297, 16],⟨areaIndex (2,8,9),true,(290807/1000000)⟩⟩, .regular ⟨.polynomial 45,[40, 11, 307, 302, 23],⟨areaIndex (2,3,7),true,(19223/200000)⟩⟩,
   .regular ⟨.polynomial 31,[4, 297, 27, 305, 259],⟨areaIndex (0,3,9),true,(24303/100000)⟩⟩, .regular ⟨.polynomial 43,[8, 298, 28, 23, 30],⟨areaIndex (2,3,4),true,(66339/500000)⟩⟩,
   .regular ⟨.polynomial 8,[324, 4, 323, 306, 292],⟨areaIndex (4,5,8),true,(106201/1000000)⟩⟩, .regular ⟨.polynomial 9,[326, 5, 324, 6, 11],⟨areaIndex (0,2,8),true,(118819/500000)⟩⟩,
   .regular ⟨.polynomial 9,[327, 6, 325, 7, 35],⟨areaIndex (3,4,8),true,(31297/250000)⟩⟩, .regular ⟨.polynomial 10,[17, 326, 299, 12, 305, 327, 37],⟨areaIndex (2,5,8),true,(146821/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(146821/1000000)⟩, ⟨areaIndex (3,4,8),true,(31297/250000)⟩, ⟨areaIndex (0,2,8),true,(118819/500000)⟩,
   ⟨areaIndex (4,5,8),true,(106201/1000000)⟩, ⟨areaIndex (2,3,4),true,(66339/500000)⟩, ⟨areaIndex (0,3,9),true,(24303/100000)⟩,
   ⟨areaIndex (2,3,7),true,(19223/200000)⟩, ⟨areaIndex (2,8,9),true,(290807/1000000)⟩, ⟨areaIndex (2,4,8),true,(78179/250000)⟩,
   ⟨areaIndex (2,3,8),true,(65593/200000)⟩, ⟨areaIndex (0,2,3),true,(488673/1000000)⟩, ⟨areaIndex (0,1,9),true,(164717/500000)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 49,[4, 325, 303, 41, 311, 23, 269],⟨areaIndex (0,3,7),true,(26009/125000)⟩⟩, .regular ⟨.polynomial 36,[34, 307, 328, 7, 330, 310, 15],⟨areaIndex (0,2,7),true,(185491/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[6, 327, 35, 307, 15, 67, 41],⟨areaIndex (4,7,9),true,(143909/1000000)⟩⟩, .regular ⟨.polynomial 46,[299, 36, 268],⟨areaIndex (0,2,3),false,(876601/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[300, 2, 313],⟨areaIndex (0,4,7),false,(301543/500000)⟩⟩, .regular ⟨.polynomial 38,[301, 332, 13],⟨areaIndex (0,2,8),false,(475861/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[302, 8, 333],⟨areaIndex (2,4,8),false,(550939/1000000)⟩⟩, .regular ⟨.polynomial 39,[303, 41, 276],⟨areaIndex (0,4,9),false,(816473/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[6, 333, 313],⟨areaIndex (0,2,9),true,(371491/1000000)⟩⟩, .regular ⟨.polynomial 14,[338, 336, 10],⟨areaIndex (0,3,4),true,(77797/250000)⟩⟩,
   .regular ⟨.polynomial 48,[16, 316, 35],⟨areaIndex (2,3,8),true,(20501/62500)⟩⟩, .regular ⟨.polynomial 16,[14, 32, 311],⟨areaIndex (4,5,7),true,(325917/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(325917/1000000)⟩, ⟨areaIndex (2,3,8),true,(20501/62500)⟩, ⟨areaIndex (0,3,4),true,(77797/250000)⟩,
   ⟨areaIndex (0,2,9),true,(371491/1000000)⟩, ⟨areaIndex (0,4,9),false,(816473/1000000)⟩, ⟨areaIndex (2,4,8),false,(550939/1000000)⟩,
   ⟨areaIndex (0,2,8),false,(475861/1000000)⟩, ⟨areaIndex (0,4,7),false,(301543/500000)⟩, ⟨areaIndex (0,2,3),false,(876601/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(143909/1000000)⟩, ⟨areaIndex (0,2,7),true,(185491/1000000)⟩, ⟨areaIndex (0,3,7),true,(26009/125000)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 17,[40],⟨areaIndex (2,4,5),false,(433001/500000)⟩⟩, .support 50 ⟨areaIndex (0,3,4), areaIndex (0,4,7), areaIndex (3,4,7), (1023/1000)⟩ [30, 8] ⟨areaIndex (0,3,4),false,(597097/1000000)⟩,
   .support 42 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [21, 7] ⟨areaIndex (2,4,9),true,(8387/62500)⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,2,9, true⟩,[311, 23, 342, 17, 310, 284],⟨areaIndex (2,8,9),false,(20501/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,3,9, true⟩,[312, 24, 343, 18, 21, 327, 319],⟨areaIndex (3,8,9),true,(146219/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[312, 322, 342, 15, 346, 6, 0],⟨areaIndex (3,7,8),true,(34777/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[4, 19, 345, 347, 343, 83, 15],⟨areaIndex (7,8,9),true,(52437/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[312, 25, 338, 342, 31, 32, 9],⟨areaIndex (0,4,7),true,(183527/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[313, 26, 339, 343, 35, 22, 349],⟨areaIndex (0,7,8),true,(118199/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[314, 27, 340, 344, 338, 29, 22],⟨areaIndex (4,7,8),true,(31689/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[9, 10, 40, 331, 26, 336],⟨areaIndex (2,3,7),true,(96249/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[10, 11, 41, 332, 10],⟨areaIndex (4,5,7),false,(631231/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(631231/1000000)⟩, ⟨areaIndex (2,3,7),true,(96249/1000000)⟩, ⟨areaIndex (4,7,8),true,(31689/250000)⟩,
   ⟨areaIndex (0,7,8),true,(118199/1000000)⟩, ⟨areaIndex (0,4,7),true,(183527/500000)⟩, ⟨areaIndex (7,8,9),true,(52437/500000)⟩,
   ⟨areaIndex (3,7,8),true,(34777/250000)⟩, ⟨areaIndex (3,8,9),true,(146219/1000000)⟩, ⟨areaIndex (2,8,9),false,(20501/40000)⟩,
   ⟨areaIndex (2,4,9),true,(8387/62500)⟩, ⟨areaIndex (0,3,4),false,(597097/1000000)⟩, ⟨areaIndex (2,4,5),false,(433001/500000)⟩] ++ state24

theorem steps25_checked : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[17, 2, 330, 333, 334, 24],⟨areaIndex (2,5,7),true,(35483/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[18, 3, 331, 334, 290, 39],⟨areaIndex (3,4,7),false,(245017/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,1, false⟩,[10, 7, 331, 332, 367, 41, 37],⟨areaIndex (0,1,7),true,(143523/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[3, 327, 5, 30, 39, 366, 0],⟨areaIndex (0,1,8),true,(33773/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,4, true⟩,[4, 328, 6, 31, 294, 2],⟨areaIndex (3,4,8),false,(250657/1000000)⟩⟩, .regular ⟨.polynomial 21,[8, 335],⟨areaIndex (0,2,4),true,(718049/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[2, 357, 347],⟨areaIndex (0,1,4),true,(80273/250000)⟩⟩, .regular ⟨.polynomial 23,[4, 356, 347],⟨areaIndex (0,1,9),true,(329523/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[30, 31, 9],⟨areaIndex (0,2,3),true,(122453/250000)⟩⟩, .regular ⟨.polynomial 27,[10, 339, 15],⟨areaIndex (2,3,8),true,(328357/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[343, 340, 12],⟨areaIndex (2,4,8),true,(78189/250000)⟩⟩, .regular ⟨.polynomial 30,[341, 340, 16],⟨areaIndex (2,8,9),true,(145437/500000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(145437/500000)⟩, ⟨areaIndex (2,4,8),true,(78189/250000)⟩, ⟨areaIndex (2,3,8),true,(328357/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(122453/250000)⟩, ⟨areaIndex (0,1,9),true,(329523/1000000)⟩, ⟨areaIndex (0,1,4),true,(80273/250000)⟩,
   ⟨areaIndex (0,2,4),true,(718049/1000000)⟩, ⟨areaIndex (3,4,8),false,(250657/1000000)⟩, ⟨areaIndex (0,1,8),true,(33773/250000)⟩,
   ⟨areaIndex (0,1,7),true,(143523/1000000)⟩, ⟨areaIndex (3,4,7),false,(245017/1000000)⟩, ⟨areaIndex (2,5,7),true,(35483/250000)⟩] ++ state25

theorem steps26_checked : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 45,[40, 11, 350, 345, 23],⟨areaIndex (2,3,7),true,(96273/1000000)⟩⟩, .regular ⟨.polynomial 31,[4, 340, 27, 348, 302],⟨areaIndex (0,3,9),true,(243441/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[8, 341, 28, 23, 30],⟨areaIndex (2,3,4),true,(66467/500000)⟩⟩, .regular ⟨.polynomial 8,[367, 4, 366, 349, 335],⟨areaIndex (4,5,8),true,(21241/200000)⟩⟩,
   .regular ⟨.polynomial 9,[369, 5, 367, 6, 11],⟨areaIndex (0,2,8),true,(59467/250000)⟩⟩, .regular ⟨.polynomial 9,[370, 6, 368, 7, 35],⟨areaIndex (3,4,8),true,(7831/62500)⟩⟩,
   .regular ⟨.polynomial 10,[17, 369, 342, 12, 348, 370, 37],⟨areaIndex (2,5,8),true,(36739/250000)⟩⟩, .regular ⟨.polynomial 49,[4, 368, 346, 41, 354, 23, 312],⟨areaIndex (0,3,7),true,(208331/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[34, 350, 371, 7, 373, 353, 15],⟨areaIndex (0,2,7),true,(185683/1000000)⟩⟩, .regular ⟨.polynomial 13,[6, 370, 35, 350, 15, 110, 41],⟨areaIndex (4,7,9),true,(28809/200000)⟩⟩,
   .regular ⟨.polynomial 46,[342, 36, 311],⟨areaIndex (0,2,3),false,(876389/1000000)⟩⟩, .regular ⟨.polynomial 37,[343, 2, 356],⟨areaIndex (0,4,7),false,(301447/500000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,4,7),false,(301447/500000)⟩, ⟨areaIndex (0,2,3),false,(876389/1000000)⟩, ⟨areaIndex (4,7,9),true,(28809/200000)⟩,
   ⟨areaIndex (0,2,7),true,(185683/1000000)⟩, ⟨areaIndex (0,3,7),true,(208331/1000000)⟩, ⟨areaIndex (2,5,8),true,(36739/250000)⟩,
   ⟨areaIndex (3,4,8),true,(7831/62500)⟩, ⟨areaIndex (0,2,8),true,(59467/250000)⟩, ⟨areaIndex (4,5,8),true,(21241/200000)⟩,
   ⟨areaIndex (2,3,4),true,(66467/500000)⟩, ⟨areaIndex (0,3,9),true,(243441/1000000)⟩, ⟨areaIndex (2,3,7),true,(96273/1000000)⟩] ++ state26

theorem steps27_checked : replayFast facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 38,[344, 375, 13],⟨areaIndex (0,2,8),false,(475821/1000000)⟩⟩, .regular ⟨.polynomial 38,[345, 8, 376],⟨areaIndex (2,4,8),false,(550709/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[346, 41, 319],⟨areaIndex (0,4,9),false,(408043/500000)⟩⟩, .regular ⟨.polynomial 14,[380, 378, 9],⟨areaIndex (0,3,4),true,(4864/15625)⟩⟩,
   .regular ⟨.polynomial 48,[15, 358, 34],⟨areaIndex (2,3,8),true,(328381/1000000)⟩⟩, .regular ⟨.polynomial 16,[13, 31, 353],⟨areaIndex (4,5,7),true,(325961/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[39],⟨areaIndex (2,4,5),false,(54113/62500)⟩⟩, .support 50 ⟨areaIndex (0,3,4), areaIndex (0,4,7), areaIndex (3,4,7), (1023/1000)⟩ [29, 7] ⟨areaIndex (0,3,4),false,(596641/1000000)⟩,
   .support 42 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [20, 6] ⟨areaIndex (2,4,9),true,(8393/62500)⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,2,9, true⟩,[353, 22, 384, 16, 352, 326],⟨areaIndex (2,8,9),false,(256213/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,3,9, true⟩,[354, 23, 385, 17, 20, 369, 361],⟨areaIndex (3,8,9),true,(146371/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[354, 364, 384, 14, 388, 6, 0],⟨areaIndex (3,7,8),true,(139213/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(139213/1000000)⟩, ⟨areaIndex (3,8,9),true,(146371/1000000)⟩, ⟨areaIndex (2,8,9),false,(256213/500000)⟩,
   ⟨areaIndex (2,4,9),true,(8393/62500)⟩, ⟨areaIndex (0,3,4),false,(596641/1000000)⟩, ⟨areaIndex (2,4,5),false,(54113/62500)⟩,
   ⟨areaIndex (4,5,7),true,(325961/1000000)⟩, ⟨areaIndex (2,3,8),true,(328381/1000000)⟩, ⟨areaIndex (0,3,4),true,(4864/15625)⟩,
   ⟨areaIndex (0,4,9),false,(408043/500000)⟩, ⟨areaIndex (2,4,8),false,(550709/1000000)⟩, ⟨areaIndex (0,2,8),false,(475821/1000000)⟩] ++ state27

theorem steps28_checked : replayFast facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[4, 18, 387, 389, 385, 125, 14],⟨areaIndex (7,8,9),true,(13113/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[354, 24, 380, 384, 30, 31, 9],⟨areaIndex (0,4,7),true,(183581/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[355, 25, 381, 385, 34, 21, 391],⟨areaIndex (0,7,8),true,(29563/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[356, 26, 382, 386, 380, 28, 21],⟨areaIndex (4,7,8),true,(15847/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[9, 10, 39, 373, 25, 378],⟨areaIndex (2,3,7),true,(96337/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[10, 11, 40, 374, 10],⟨areaIndex (4,5,7),false,(157719/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[16, 2, 372, 375, 376, 23],⟨areaIndex (2,5,7),true,(71007/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[17, 3, 373, 376, 332, 38],⟨areaIndex (3,4,7),false,(244979/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,1, false⟩,[10, 7, 373, 374, 409, 40, 36],⟨areaIndex (0,1,7),true,(28713/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[3, 369, 5, 29, 38, 408, 0],⟨areaIndex (0,1,8),true,(4223/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,4, true⟩,[4, 370, 6, 30, 336, 2],⟨areaIndex (3,4,8),false,(250619/1000000)⟩⟩, .regular ⟨.polynomial 21,[8, 377],⟨areaIndex (0,2,4),true,(359051/500000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(359051/500000)⟩, ⟨areaIndex (3,4,8),false,(250619/1000000)⟩, ⟨areaIndex (0,1,8),true,(4223/31250)⟩,
   ⟨areaIndex (0,1,7),true,(28713/200000)⟩, ⟨areaIndex (3,4,7),false,(244979/1000000)⟩, ⟨areaIndex (2,5,7),true,(71007/500000)⟩,
   ⟨areaIndex (4,5,7),false,(157719/250000)⟩, ⟨areaIndex (2,3,7),true,(96337/1000000)⟩, ⟨areaIndex (4,7,8),true,(15847/125000)⟩,
   ⟨areaIndex (0,7,8),true,(29563/250000)⟩, ⟨areaIndex (0,4,7),true,(183581/500000)⟩, ⟨areaIndex (7,8,9),true,(13113/125000)⟩] ++ state28

theorem steps29_checked : replayFast facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 23,[3, 397, 388],⟨areaIndex (0,1,9),true,(65913/200000)⟩⟩, .regular ⟨.polynomial 51,[28, 29, 8],⟨areaIndex (0,2,3),true,(490351/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[9, 380, 14],⟨areaIndex (2,3,8),true,(6571/20000)⟩⟩, .regular ⟨.polynomial 29,[384, 381, 11],⟨areaIndex (2,4,8),true,(39097/125000)⟩⟩,
   .regular ⟨.polynomial 45,[37, 9, 390, 385, 21],⟨areaIndex (2,3,7),true,(96349/1000000)⟩⟩, .regular ⟨.polynomial 31,[3, 380, 25, 388, 342],⟨areaIndex (0,3,9),true,(243637/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[6, 381, 26, 21, 27],⟨areaIndex (2,3,4),true,(66529/500000)⟩⟩, .regular ⟨.polynomial 8,[407, 3, 406, 389, 375],⟨areaIndex (4,5,8),true,(106207/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[409, 4, 407, 5, 9],⟨areaIndex (0,2,8),true,(7437/31250)⟩⟩, .regular ⟨.polynomial 9,[410, 5, 408, 6, 32],⟨areaIndex (3,4,8),true,(31337/250000)⟩⟩,
   .regular ⟨.polynomial 49,[3, 407, 385, 37, 393, 20, 351],⟨areaIndex (0,3,7),true,(10423/50000)⟩⟩, .regular ⟨.polynomial 36,[31, 389, 410, 6, 412, 392, 12],⟨areaIndex (0,2,7),true,(185779/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(185779/1000000)⟩, ⟨areaIndex (0,3,7),true,(10423/50000)⟩, ⟨areaIndex (3,4,8),true,(31337/250000)⟩,
   ⟨areaIndex (0,2,8),true,(7437/31250)⟩, ⟨areaIndex (4,5,8),true,(106207/1000000)⟩, ⟨areaIndex (2,3,4),true,(66529/500000)⟩,
   ⟨areaIndex (0,3,9),true,(243637/1000000)⟩, ⟨areaIndex (2,3,7),true,(96349/1000000)⟩, ⟨areaIndex (2,4,8),true,(39097/125000)⟩,
   ⟨areaIndex (2,3,8),true,(6571/20000)⟩, ⟨areaIndex (0,2,3),true,(490351/1000000)⟩, ⟨areaIndex (0,1,9),true,(65913/200000)⟩] ++ state29

theorem steps30_checked : replayFast facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 13,[5, 409, 32, 389, 12, 149, 37],⟨areaIndex (4,7,9),true,(144111/1000000)⟩⟩, .regular ⟨.polynomial 37,[381, 1, 394],⟨areaIndex (0,4,7),false,(301399/500000)⟩⟩,
   .regular ⟨.polynomial 38,[382, 5, 413],⟨areaIndex (2,4,8),false,(550593/1000000)⟩⟩, .regular ⟨.polynomial 14,[416, 414, 5],⟨areaIndex (0,3,4),true,(77837/250000)⟩⟩,
   .regular ⟨.polynomial 48,[11, 394, 28],⟨areaIndex (2,3,8),true,(164281/500000)⟩⟩, .regular ⟨.polynomial 16,[9, 25, 389],⟨areaIndex (4,5,7),true,(325983/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[33],⟨areaIndex (2,4,5),false,(54107/62500)⟩⟩, .support 50 ⟨areaIndex (0,3,4), areaIndex (0,4,7), areaIndex (3,4,7), (1023/1000)⟩ [23, 5] ⟨areaIndex (0,3,4),false,(596413/1000000)⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,2,9, true⟩,[388, 16, 419, 11, 387, 361],⟨areaIndex (2,8,9),false,(4099/8000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,3,9, true⟩,[389, 17, 420, 12, 15, 404, 396],⟨areaIndex (3,8,9),true,(36611/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[389, 399, 419, 10, 423, 5, 0],⟨areaIndex (3,7,8),true,(27853/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[3, 13, 422, 424, 420, 160, 10],⟨areaIndex (7,8,9),true,(104919/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(104919/1000000)⟩, ⟨areaIndex (3,7,8),true,(27853/200000)⟩, ⟨areaIndex (3,8,9),true,(36611/250000)⟩,
   ⟨areaIndex (2,8,9),false,(4099/8000)⟩, ⟨areaIndex (0,3,4),false,(596413/1000000)⟩, ⟨areaIndex (2,4,5),false,(54107/62500)⟩,
   ⟨areaIndex (4,5,7),true,(325983/1000000)⟩, ⟨areaIndex (2,3,8),true,(164281/500000)⟩, ⟨areaIndex (0,3,4),true,(77837/250000)⟩,
   ⟨areaIndex (2,4,8),false,(550593/1000000)⟩, ⟨areaIndex (0,4,7),false,(301399/500000)⟩, ⟨areaIndex (4,7,9),true,(144111/1000000)⟩] ++ state30

theorem steps31_checked : replayFast facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[389, 19, 415, 419, 413, 20, 14],⟨areaIndex (4,7,8),true,(63393/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[6, 7, 30, 406, 18, 411],⟨areaIndex (2,3,7),true,(4819/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[7, 8, 31, 407, 7],⟨areaIndex (4,5,7),false,(315349/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[12, 2, 405, 408, 364, 28],⟨areaIndex (3,4,7),false,(1531/6250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,1, false⟩,[7, 4, 405, 406, 441, 30, 27],⟨areaIndex (0,1,7),true,(71793/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,4, true⟩,[2, 401, 4, 21, 367, 1],⟨areaIndex (3,4,8),false,(1253/5000)⟩⟩,
   .regular ⟨.polynomial 23,[1, 427, 418],⟨areaIndex (0,1,9),true,(164793/500000)⟩⟩, .regular ⟨.polynomial 51,[19, 20, 5],⟨areaIndex (0,2,3),true,(490619/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[6, 410, 9],⟨areaIndex (2,3,8),true,(65729/200000)⟩⟩, .regular ⟨.polynomial 29,[414, 411, 8],⟨areaIndex (2,4,8),true,(156393/500000)⟩⟩,
   .regular ⟨.polynomial 31,[2, 409, 18, 417, 371],⟨areaIndex (0,3,9),true,(48747/200000)⟩⟩, .regular ⟨.polynomial 9,[436, 1, 434, 2, 5],⟨areaIndex (0,2,8),true,(238041/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(238041/1000000)⟩, ⟨areaIndex (0,3,9),true,(48747/200000)⟩, ⟨areaIndex (2,4,8),true,(156393/500000)⟩,
   ⟨areaIndex (2,3,8),true,(65729/200000)⟩, ⟨areaIndex (0,2,3),true,(490619/1000000)⟩, ⟨areaIndex (0,1,9),true,(164793/500000)⟩,
   ⟨areaIndex (3,4,8),false,(1253/5000)⟩, ⟨areaIndex (0,1,7),true,(71793/500000)⟩, ⟨areaIndex (3,4,7),false,(1531/6250)⟩,
   ⟨areaIndex (4,5,7),false,(315349/500000)⟩, ⟨areaIndex (2,3,7),true,(4819/50000)⟩, ⟨areaIndex (4,7,8),true,(63393/500000)⟩] ++ state31

theorem steps32_checked : replayFast facts clauses state31 steps32 = some state32 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,9),true,(164793/500000)⟩, ⟨areaIndex (0,2,8),true,(238041/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(48747/200000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(30433/100000)⟩, ⟨areaIndex (2,3,4),false,(153/500)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(156393/500000)⟩]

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
  have hb31 := replayFast_sound hs hx hr hb30 steps30_checked
  have hb32 := replayFast_sound hs hx hr hb31 steps31_checked
  have hb33 := replayFast_sound hs hx hr hb32 steps32_checked
  have hsub : exported.all (state32.contains) = true := by decide +kernel
  intro e he
  exact hb33 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmmppppmStage0
