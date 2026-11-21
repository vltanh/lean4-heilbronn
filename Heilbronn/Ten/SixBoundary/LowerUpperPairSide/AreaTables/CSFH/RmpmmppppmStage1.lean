module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage CS_FH/rmpmmppppm-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmmppppmStage1

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((85771/500000),(721/1000)), ((1754/15625),(201211/500000)), ((574269/1000000),(881577/1000000)), ((30527/50000),(907/1000)), ((574269/1000000),(881577/1000000)), ((152597/250000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((33311/100000),(788577/1000000)), ((24177/200000),(115153/200000)), ((1754/15625),(568791/1000000)), ((1034/3125),(417697/500000)), ((366533/500000),(1)), ((24177/200000),(141047/250000))]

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
  [⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (1,3,5),false,(7730939/7812500)⟩, ⟨areaIndex (1,3,4),false,(30283329149/50000000000)⟩,
   ⟨areaIndex (1,2,4),false,(769321/1000000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,3,4),false,(288177528769/500000000000)⟩,
   ⟨areaIndex (0,2,9),false,(157736932393/250000000000)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (0,2,3),false,(442486661/500000000)⟩,
   ⟨areaIndex (0,1,9),false,(686911047/976562500)⟩, ⟨areaIndex (0,1,4),false,(149578551/200000000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(279/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(118423/1000000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,4),true,(32596883/200000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,9),true,(279/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(279/1000)⟩,
   ⟨areaIndex (0,2,9),true,(279/1000)⟩, ⟨areaIndex (0,2,8),true,(93/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩,
   ⟨areaIndex (0,2,4),true,(347/500)⟩, ⟨areaIndex (0,2,3),true,(211822471231/500000000000)⟩, ⟨areaIndex (0,1,9),true,(279/1000)⟩,
   ⟨areaIndex (0,1,8),true,(93/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(279/1000)⟩, ⟨areaIndex (0,1,3),true,(1725173121/7812500000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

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
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (7730939/7812500) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (30283329149/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (769321/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (288177528769/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (157736932393/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (686911047/976562500) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (211822471231/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (1725173121/7812500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,2,4) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,2,4) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨0,2,3,4,8⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨2,0,4,7,8⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨2,4,5,7,8⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨3,0,1,4,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨4,0,2,5,8⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨8,0,2,3,4⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 0 2 1 3 4 9

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 0 4 2 5 7 8

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 0 8 1 3 4 9

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 0 9 2 4 7 8

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 1 7 0 2 3 4

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 7 8 0 2 4 5

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 7 9 0 2 3 4

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (0,3,4,8)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (0,4,7,8)

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .affine (2,4,7,8)

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .affine (4,5,7,8)

def clause19 : Clause := [(relation19.index facts true).getD []]

def terms20 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause20 : Clause := [(terms20.index facts).getD []]

theorem clause20_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause20).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms20 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms20,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms21 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause21 : Clause := [(terms21.index facts).getD []]

theorem clause21_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause21).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms21 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms21,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms22 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms23 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms24 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,4)]), ((-1),[(0,7,8)]), ((-1),[(2,7,8)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 0 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation25 : Relation := .fan (0,1,4) 8

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .fan (0,1,9) 7

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .fan (0,2,9) 7

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .fan (0,3,4) 8

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .fan (1,3,9) 7

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .fan (2,3,8) 7

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .fan (2,4,5) 7

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .fan (2,4,8) 7

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .fan (2,8,9) 7

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .plucker ⟨3,0,2,4,9⟩

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .six 2 5 1 3 4 7

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .six 2 7 0 3 4 8

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .affine (0,2,4,7)

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .affine (0,2,4,8)

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .affine (0,2,4,9)

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .affine (0,2,7,9)

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .affine (1,4,7,9)

def clause43 : Clause := [(relation43.index facts true).getD []]

def terms44 : SignedPoly := [((-1),[(2,8,9),(2,4,8)]), ((1023/1000),[(2,8,9)]), ((-1023/1000),[(2,4,9)])]

def clause44 : Clause := [(terms44.index facts).getD []]

theorem clause44_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause44).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms44 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 2) (b := 9) (c := 3) (d := 4) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms44,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation45 : Relation := .plucker ⟨4,0,2,3,9⟩

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .affine (0,2,3,4)

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .affine (1,2,3,7)

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .affine (2,3,7,8)

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .six 0 7 2 3 4 9

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .six 0 8 3 4 7 9

def clause51 : Clause := [(relation51.index facts false).getD []]

def terms52 : SignedPoly := [((-1),[(2,4,8),(2,8,9)]), ((-1023/1000),[(2,4,8)]), ((1023/1000),[(4,8,9)])]

def clause52 : Clause := [(terms52.index facts).getD []]

theorem clause52_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause52).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms52 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 8) (b := 4) (c := 3) (d := 9) (e := 2) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms52,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation53 : Relation := .fan (0,2,3) 7

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .fan (0,4,9) 8

def clause54 : Clause := [(relation54.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   clause20_holds S hbox hs,
   clause21_holds S hs,
   clause22_holds S hs,
   clause23_holds S hs,
   clause24_holds S hs,
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   clause44_holds S hs,
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   clause52_holds S hs,
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[7, 44, 19],⟨areaIndex (0,4,7),false,(695577/1000000)⟩⟩, .regular ⟨.polynomial 1,[8, 38, 19],⟨areaIndex (0,2,8),false,(509577/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[9, 45, 39],⟨areaIndex (2,4,8),false,(695577/1000000)⟩⟩, .regular ⟨.polynomial 2,[56, 41, 53, 48, 13],⟨areaIndex (0,2,5),true,(48931/500000)⟩⟩,
   .regular ⟨.polynomial 3,[50, 41, 49, 43, 9],⟨areaIndex (0,2,8),true,(180341/1000000)⟩⟩, .regular ⟨.polynomial 4,[50, 21, 0, 24, 2],⟨areaIndex (0,2,7),true,(116901/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[26, 22, 25, 23, 3],⟨areaIndex (2,5,7),true,(105223/1000000)⟩⟩, .regular ⟨.polynomial 6,[59, 20, 48, 35, 9],⟨areaIndex (0,3,9),true,(40607/250000)⟩⟩,
   .regular ⟨.polynomial 7,[46, 26, 45, 28, 15],⟨areaIndex (4,5,8),true,(25661/250000)⟩⟩, .regular ⟨.polynomial 8,[48, 27, 46, 31, 7],⟨areaIndex (3,4,8),true,(101837/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[40, 52, 23, 63, 38, 55, 18],⟨areaIndex (1,4,9),true,(279949/1000000)⟩⟩, .regular ⟨.polynomial 10,[4, 48, 22, 56, 27, 49, 10],⟨areaIndex (2,5,8),true,(119291/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(119291/1000000)⟩, ⟨areaIndex (1,4,9),true,(279949/1000000)⟩, ⟨areaIndex (3,4,8),true,(101837/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(25661/250000)⟩, ⟨areaIndex (0,3,9),true,(40607/250000)⟩, ⟨areaIndex (2,5,7),true,(105223/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(116901/1000000)⟩, ⟨areaIndex (0,2,8),true,(180341/1000000)⟩, ⟨areaIndex (0,2,5),true,(48931/500000)⟩,
   ⟨areaIndex (2,4,8),false,(695577/1000000)⟩, ⟨areaIndex (0,2,8),false,(509577/1000000)⟩, ⟨areaIndex (0,4,7),false,(695577/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[25, 60, 1, 51, 40, 49, 14],⟨areaIndex (0,8,9),true,(50053/500000)⟩⟩, .regular ⟨.polynomial 12,[32, 0, 29, 49, 31, 47, 19],⟨areaIndex (4,7,8),true,(97003/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[39, 63, 55, 46, 59, 43, 22],⟨areaIndex (1,4,7),true,(22939/200000)⟩⟩, .regular ⟨.polynomial 14,[60, 26, 53, 31, 11, 1, 15],⟨areaIndex (0,7,8),true,(9379/100000)⟩⟩,
   .regular ⟨.polynomial 15,[41, 50, 57, 31, 61, 28, 24],⟨areaIndex (4,7,9),true,(22939/200000)⟩⟩, .regular ⟨.polynomial 16,[56, 54, 7],⟨areaIndex (0,3,4),true,(287837/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[55, 2, 4],⟨areaIndex (0,4,7),true,(283793/1000000)⟩⟩, .regular ⟨.polynomial 18,[38, 35, 5],⟨areaIndex (2,4,8),true,(283003/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[11, 6, 31],⟨areaIndex (4,5,7),true,(292647/1000000)⟩⟩, .regular ⟨.polynomial 20,[41],⟨areaIndex (2,4,9),false,(153/500)⟩⟩,
   .regular ⟨.polynomial 21,[55],⟨areaIndex (1,2,5),true,(279/1000)⟩⟩, .regular ⟨.polynomial 22,[37],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(279/1000)⟩, ⟨areaIndex (2,4,9),false,(153/500)⟩,
   ⟨areaIndex (4,5,7),true,(292647/1000000)⟩, ⟨areaIndex (2,4,8),true,(283003/1000000)⟩, ⟨areaIndex (0,4,7),true,(283793/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(287837/1000000)⟩, ⟨areaIndex (4,7,9),true,(22939/200000)⟩, ⟨areaIndex (0,7,8),true,(9379/100000)⟩,
   ⟨areaIndex (1,4,7),true,(22939/200000)⟩, ⟨areaIndex (4,7,8),true,(97003/1000000)⟩, ⟨areaIndex (0,8,9),true,(50053/500000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 22,[48],⟨areaIndex (3,4,5),false,(153/500)⟩⟩, .regular ⟨.polynomial 23,[45],⟨areaIndex (2,3,4),false,(153/500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[36, 53, 63, 74, 18, 54, 39],⟨areaIndex (3,8,9),true,(62381/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[36, 53, 61, 76, 9, 57, 40],⟨areaIndex (3,4,7),true,(128013/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[35, 47, 9, 22, 20, 49, 41],⟨areaIndex (3,7,9),true,(25081/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,0,2, true⟩,[36, 9, 66, 24, 36],⟨areaIndex (0,2,8),false,(252787/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,2,9, true⟩,[37, 10, 67, 25, 36, 8],⟨areaIndex (2,8,9),false,(248957/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,3,4, false⟩,[38, 11, 68, 26, 13, 56],⟨areaIndex (3,4,8),true,(104893/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,4,5, false⟩,[39, 12, 69, 27, 70, 52],⟨areaIndex (4,5,8),true,(51533/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[39, 48, 67, 27, 72, 55, 6],⟨areaIndex (3,7,8),true,(1263/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,2,3, true⟩,[39, 2, 71, 73, 42, 8],⟨areaIndex (2,3,8),false,(648753/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,4, true⟩,[40, 3, 72, 74, 42, 60],⟨areaIndex (2,4,8),false,(36123/62500)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(36123/62500)⟩, ⟨areaIndex (2,3,8),false,(648753/1000000)⟩, ⟨areaIndex (3,7,8),true,(1263/10000)⟩,
   ⟨areaIndex (4,5,8),true,(51533/500000)⟩, ⟨areaIndex (3,4,8),true,(104893/1000000)⟩, ⟨areaIndex (2,8,9),false,(248957/500000)⟩,
   ⟨areaIndex (0,2,8),false,(252787/500000)⟩, ⟨areaIndex (3,7,9),true,(25081/250000)⟩, ⟨areaIndex (3,4,7),true,(128013/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(62381/500000)⟩, ⟨areaIndex (2,3,4),false,(153/500)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[41, 4, 73, 75, 70, 7, 19],⟨areaIndex (7,8,9),true,(48841/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[41, 60, 66, 69, 85, 32, 76],⟨areaIndex (0,7,8),true,(1636/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[42, 61, 67, 70, 65, 18, 6],⟨areaIndex (4,7,8),true,(24011/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,3,9, true⟩,[42, 58, 24, 71, 67, 60, 52],⟨areaIndex (3,7,9),true,(28871/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,2,5, true⟩,[5, 6, 56, 63, 64, 28],⟨areaIndex (2,5,7),true,(58293/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[41, 20, 0, 60, 41],⟨areaIndex (4,5,7),false,(671991/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[42, 9, 30, 22, 95, 93, 92],⟨areaIndex (0,1,8),true,(14771/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[43, 10, 31, 23, 17, 18],⟨areaIndex (3,4,8),false,(132297/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,0,2, false⟩,[8, 5, 60, 63, 89, 39],⟨areaIndex (0,2,7),true,(8793/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[9, 6, 61, 64, 65, 33],⟨areaIndex (2,5,7),true,(26173/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[10, 7, 62, 65, 20, 2],⟨areaIndex (3,4,7),false,(2501/10000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,1, false⟩,[16, 10, 62, 63, 100, 4, 94],⟨areaIndex (0,1,7),true,(132441/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(132441/1000000)⟩, ⟨areaIndex (3,4,7),false,(2501/10000)⟩, ⟨areaIndex (2,5,7),true,(26173/200000)⟩,
   ⟨areaIndex (0,2,7),true,(8793/62500)⟩, ⟨areaIndex (3,4,8),false,(132297/500000)⟩, ⟨areaIndex (0,1,8),true,(14771/125000)⟩,
   ⟨areaIndex (4,5,7),false,(671991/1000000)⟩, ⟨areaIndex (2,5,7),true,(58293/500000)⟩, ⟨areaIndex (3,7,9),true,(28871/250000)⟩,
   ⟨areaIndex (4,7,8),true,(24011/200000)⟩, ⟨areaIndex (0,7,8),true,(1636/15625)⟩, ⟨areaIndex (7,8,9),true,(48841/500000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[6, 59, 9, 15, 99, 98, 0],⟨areaIndex (0,1,8),true,(12479/100000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,4, true⟩,[7, 60, 10, 16, 24, 2],⟨areaIndex (3,4,8),false,(127539/500000)⟩⟩,
   .regular ⟨.polynomial 24,[12, 66],⟨areaIndex (0,2,4),true,(352277/500000)⟩⟩, .regular ⟨.polynomial 25,[2, 88, 78],⟨areaIndex (0,1,4),true,(31079/100000)⟩⟩,
   .regular ⟨.polynomial 26,[4, 86, 78],⟨areaIndex (0,1,9),true,(318441/1000000)⟩⟩, .regular ⟨.polynomial 0,[60, 8, 72],⟨areaIndex (0,4,7),false,(647889/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[9, 88, 69],⟨areaIndex (0,2,9),true,(10209/31250)⟩⟩, .regular ⟨.polynomial 28,[94, 92, 23],⟨areaIndex (0,3,4),true,(290893/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[85, 82, 16],⟨areaIndex (1,3,9),true,(75371/250000)⟩⟩, .regular ⟨.polynomial 30,[80, 73, 23],⟨areaIndex (2,3,8),true,(3123/10000)⟩⟩,
   .regular ⟨.polynomial 31,[58, 77, 12],⟨areaIndex (4,5,7),false,(41107/62500)⟩⟩, .regular ⟨.polynomial 32,[78, 75, 20],⟨areaIndex (2,4,8),true,(61211/200000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(61211/200000)⟩, ⟨areaIndex (4,5,7),false,(41107/62500)⟩, ⟨areaIndex (2,3,8),true,(3123/10000)⟩,
   ⟨areaIndex (1,3,9),true,(75371/250000)⟩, ⟨areaIndex (0,3,4),true,(290893/1000000)⟩, ⟨areaIndex (0,2,9),true,(10209/31250)⟩,
   ⟨areaIndex (0,4,7),false,(647889/1000000)⟩, ⟨areaIndex (0,1,9),true,(318441/1000000)⟩, ⟨areaIndex (0,1,4),true,(31079/100000)⟩,
   ⟨areaIndex (0,2,4),true,(352277/500000)⟩, ⟨areaIndex (3,4,8),false,(127539/500000)⟩, ⟨areaIndex (0,1,8),true,(12479/100000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 33,[76, 75, 23],⟨areaIndex (2,8,9),true,(141841/500000)⟩⟩, .regular ⟨.polynomial 34,[107, 74, 5, 82, 35],⟨areaIndex (0,3,9),true,(217163/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[86, 75, 83, 76, 36],⟨areaIndex (3,5,9),true,(119593/500000)⟩⟩, .regular ⟨.polynomial 7,[101, 3, 100, 83, 70],⟨areaIndex (4,5,8),true,(52749/500000)⟩⟩,
   .regular ⟨.polynomial 36,[114, 88, 104, 41, 65],⟨areaIndex (0,2,5),true,(28777/200000)⟩⟩, .regular ⟨.polynomial 8,[104, 5, 102, 7, 15],⟨areaIndex (0,2,8),true,(28181/125000)⟩⟩,
   .regular ⟨.polynomial 8,[105, 6, 103, 8, 36],⟨areaIndex (3,4,8),true,(22749/200000)⟩⟩, .regular ⟨.polynomial 10,[21, 104, 78, 16, 83, 105, 13],⟨areaIndex (2,5,8),true,(33317/250000)⟩⟩,
   .regular ⟨.polynomial 37,[98, 22, 40, 45, 97, 88, 44],⟨areaIndex (1,4,7),true,(134053/1000000)⟩⟩, .regular ⟨.polynomial 38,[13, 85, 106, 92, 108, 88, 19],⟨areaIndex (0,2,7),true,(10867/62500)⟩⟩,
   .regular ⟨.polynomial 15,[95, 104, 14, 85, 19, 30, 78],⟨areaIndex (4,7,9),true,(67477/500000)⟩⟩, .regular ⟨.polynomial 39,[78, 1, 90],⟨areaIndex (0,4,7),false,(122941/200000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,4,7),false,(122941/200000)⟩, ⟨areaIndex (4,7,9),true,(67477/500000)⟩, ⟨areaIndex (0,2,7),true,(10867/62500)⟩,
   ⟨areaIndex (1,4,7),true,(134053/1000000)⟩, ⟨areaIndex (2,5,8),true,(33317/250000)⟩, ⟨areaIndex (3,4,8),true,(22749/200000)⟩,
   ⟨areaIndex (0,2,8),true,(28181/125000)⟩, ⟨areaIndex (0,2,5),true,(28777/200000)⟩, ⟨areaIndex (4,5,8),true,(52749/500000)⟩,
   ⟨areaIndex (3,5,9),true,(119593/500000)⟩, ⟨areaIndex (0,3,9),true,(217163/1000000)⟩, ⟨areaIndex (2,8,9),true,(141841/500000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 40,[79, 109, 12],⟨areaIndex (0,2,8),false,(241261/500000)⟩⟩, .regular ⟨.polynomial 40,[80, 7, 110],⟨areaIndex (2,4,8),false,(563129/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[81, 19, 52],⟨areaIndex (0,4,9),false,(860889/1000000)⟩⟩, .regular ⟨.polynomial 42,[5, 109, 90],⟨areaIndex (0,2,9),true,(5623/15625)⟩⟩,
   .regular ⟨.polynomial 16,[115, 113, 9],⟨areaIndex (0,3,4),true,(59949/200000)⟩⟩, .regular ⟨.polynomial 43,[8, 103, 6],⟨areaIndex (1,4,9),true,(362007/1000000)⟩⟩,
   .support 44 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [17, 4] ⟨areaIndex (2,4,9),true,(31881/250000)⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[88, 105, 113, 31, 2, 109, 92],⟨areaIndex (3,4,7),true,(129587/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,0,9, true⟩,[87, 20, 117, 14, 4, 5],⟨areaIndex (0,8,9),false,(86647/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,2,9, true⟩,[88, 21, 118, 15, 87, 59],⟨areaIndex (2,8,9),false,(60161/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,3,4, false⟩,[89, 22, 119, 16, 5, 107],⟨areaIndex (3,4,8),true,(58277/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,3,9, true⟩,[90, 23, 120, 17, 21, 104, 96],⟨areaIndex (3,8,9),true,(27221/200000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(27221/200000)⟩, ⟨areaIndex (3,4,8),true,(58277/500000)⟩, ⟨areaIndex (2,8,9),false,(60161/125000)⟩,
   ⟨areaIndex (0,8,9),false,(86647/200000)⟩, ⟨areaIndex (3,4,7),true,(129587/1000000)⟩, ⟨areaIndex (2,4,9),true,(31881/250000)⟩,
   ⟨areaIndex (1,4,9),true,(362007/1000000)⟩, ⟨areaIndex (0,3,4),true,(59949/200000)⟩, ⟨areaIndex (0,2,9),true,(5623/15625)⟩,
   ⟨areaIndex (0,4,9),false,(860889/1000000)⟩, ⟨areaIndex (2,4,8),false,(563129/1000000)⟩, ⟨areaIndex (0,2,8),false,(241261/500000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[90, 99, 118, 14, 123, 26, 0],⟨areaIndex (3,7,8),true,(68601/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[90, 2, 122, 124, 119, 45, 14],⟨areaIndex (7,8,9),true,(103397/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[90, 109, 115, 118, 37, 20, 125],⟨areaIndex (0,7,8),true,(1797/15625)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[91, 110, 116, 119, 114, 27, 4],⟨areaIndex (4,7,8),true,(62353/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,3,9, true⟩,[91, 107, 19, 120, 31, 109, 101],⟨areaIndex (3,7,9),true,(59101/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[89, 25, 21, 29, 142, 37, 139],⟨areaIndex (0,1,8),true,(125923/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[90, 26, 22, 30, 111, 103, 27],⟨areaIndex (3,8,9),true,(143751/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[17, 3, 107, 110, 65, 41],⟨areaIndex (3,4,7),false,(49411/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,1, false⟩,[10, 6, 107, 108, 145, 2, 39],⟨areaIndex (0,1,7),true,(35731/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[34, 104, 5, 29, 41, 143, 0],⟨areaIndex (0,1,8),true,(131803/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[35, 105, 6, 30, 43, 29, 24],⟨areaIndex (0,2,8),true,(227973/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,4, true⟩,[36, 106, 7, 31, 70, 3],⟨areaIndex (3,4,8),false,(253277/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (3,4,8),false,(253277/1000000)⟩, ⟨areaIndex (0,2,8),true,(227973/1000000)⟩, ⟨areaIndex (0,1,8),true,(131803/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(35731/250000)⟩, ⟨areaIndex (3,4,7),false,(49411/200000)⟩, ⟨areaIndex (3,8,9),true,(143751/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(125923/1000000)⟩, ⟨areaIndex (3,7,9),true,(59101/500000)⟩, ⟨areaIndex (4,7,8),true,(62353/500000)⟩,
   ⟨areaIndex (0,7,8),true,(1797/15625)⟩, ⟨areaIndex (7,8,9),true,(103397/1000000)⟩, ⟨areaIndex (3,7,8),true,(68601/500000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 24,[9, 112],⟨areaIndex (0,2,4),true,(357429/500000)⟩⟩, .regular ⟨.polynomial 25,[3, 134, 124],⟨areaIndex (0,1,4),true,(317803/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[5, 132, 124],⟨areaIndex (0,1,9),true,(82231/250000)⟩⟩, .regular ⟨.polynomial 1,[106, 4, 136],⟨areaIndex (2,4,8),false,(140151/250000)⟩⟩,
   .regular ⟨.polynomial 28,[139, 137, 17],⟨areaIndex (0,3,4),true,(151277/500000)⟩⟩, .regular ⟨.polynomial 29,[130, 127, 12],⟨areaIndex (1,3,9),true,(152101/500000)⟩⟩,
   .regular ⟨.polynomial 30,[125, 118, 17],⟨areaIndex (2,3,8),true,(161601/500000)⟩⟩, .regular ⟨.polynomial 32,[122, 119, 15],⟨areaIndex (2,4,8),true,(155353/500000)⟩⟩,
   .regular ⟨.polynomial 33,[120, 119, 18],⟨areaIndex (2,8,9),true,(289397/1000000)⟩⟩, .regular ⟨.polynomial 5,[125, 121, 124, 37, 5],⟨areaIndex (2,5,7),true,(137237/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[9, 119, 5, 27, 31],⟨areaIndex (2,3,4),true,(61021/500000)⟩⟩, .regular ⟨.polynomial 7,[145, 3, 144, 127, 114],⟨areaIndex (4,5,8),true,(105989/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(105989/1000000)⟩, ⟨areaIndex (2,3,4),true,(61021/500000)⟩, ⟨areaIndex (2,5,7),true,(137237/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(289397/1000000)⟩, ⟨areaIndex (2,4,8),true,(155353/500000)⟩, ⟨areaIndex (2,3,8),true,(161601/500000)⟩,
   ⟨areaIndex (1,3,9),true,(152101/500000)⟩, ⟨areaIndex (0,3,4),true,(151277/500000)⟩, ⟨areaIndex (2,4,8),false,(140151/250000)⟩,
   ⟨areaIndex (0,1,9),true,(82231/250000)⟩, ⟨areaIndex (0,1,4),true,(317803/1000000)⟩, ⟨areaIndex (0,2,4),true,(357429/500000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 8,[147, 4, 145, 5, 12],⟨areaIndex (0,2,8),true,(116381/500000)⟩⟩, .regular ⟨.polynomial 8,[148, 5, 146, 6, 36],⟨areaIndex (3,4,8),true,(122177/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[4, 147, 121, 13, 126, 148, 38],⟨areaIndex (2,5,8),true,(28597/200000)⟩⟩, .regular ⟨.polynomial 11,[124, 17, 33, 150, 9, 148, 30],⟨areaIndex (1,3,4),true,(21413/125000)⟩⟩,
   .regular ⟨.polynomial 37,[0, 6, 32, 89, 141, 132, 88],⟨areaIndex (1,4,7),true,(136941/1000000)⟩⟩, .regular ⟨.polynomial 38,[12, 129, 150, 136, 152, 132, 17],⟨areaIndex (0,2,7),true,(17939/100000)⟩⟩,
   .regular ⟨.polynomial 15,[7, 148, 13, 129, 17, 25, 122],⟨areaIndex (4,7,9),true,(1401/10000)⟩⟩, .regular ⟨.polynomial 39,[122, 1, 134],⟨areaIndex (0,4,7),false,(609187/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[123, 153, 12],⟨areaIndex (0,2,8),false,(477871/1000000)⟩⟩, .regular ⟨.polynomial 40,[124, 8, 154],⟨areaIndex (2,4,8),false,(111163/200000)⟩⟩,
   .regular ⟨.polynomial 41,[125, 42, 96],⟨areaIndex (0,4,9),false,(165541/200000)⟩⟩, .regular ⟨.polynomial 42,[5, 153, 134],⟨areaIndex (0,2,9),true,(36539/100000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(36539/100000)⟩, ⟨areaIndex (0,4,9),false,(165541/200000)⟩, ⟨areaIndex (2,4,8),false,(111163/200000)⟩,
   ⟨areaIndex (0,2,8),false,(477871/1000000)⟩, ⟨areaIndex (0,4,7),false,(609187/1000000)⟩, ⟨areaIndex (4,7,9),true,(1401/10000)⟩,
   ⟨areaIndex (0,2,7),true,(17939/100000)⟩, ⟨areaIndex (1,4,7),true,(136941/1000000)⟩, ⟨areaIndex (1,3,4),true,(21413/125000)⟩,
   ⟨areaIndex (2,5,8),true,(28597/200000)⟩, ⟨areaIndex (3,4,8),true,(122177/1000000)⟩, ⟨areaIndex (0,2,8),true,(116381/500000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 16,[159, 157, 10],⟨areaIndex (0,3,4),true,(308177/1000000)⟩⟩, .regular ⟨.polynomial 43,[8, 147, 6],⟨areaIndex (1,4,9),true,(370041/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[14, 34, 133],⟨areaIndex (4,5,7),true,(64739/200000)⟩⟩, .regular ⟨.polynomial 20,[44],⟨areaIndex (2,4,5),false,(218119/250000)⟩⟩,
   .support 44 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [19, 6] ⟨areaIndex (2,4,9),true,(66081/500000)⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[134, 151, 159, 32, 4, 13, 138],⟨areaIndex (3,4,7),true,(65901/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,0,9, true⟩,[133, 22, 163, 17, 6, 7],⟨areaIndex (0,8,9),false,(410123/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,2,9, true⟩,[134, 23, 164, 18, 133, 105],⟨areaIndex (2,8,9),false,(7478/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[134, 143, 162, 14, 167, 25, 37],⟨areaIndex (3,7,8),true,(1767/12500)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[134, 19, 166, 168, 163, 40, 14],⟨areaIndex (7,8,9),true,(52333/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[134, 153, 159, 162, 36, 21, 169],⟨areaIndex (0,7,8),true,(1827/15625)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[135, 154, 160, 163, 158, 27, 21],⟨areaIndex (4,7,8),true,(126083/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(126083/1000000)⟩, ⟨areaIndex (0,7,8),true,(1827/15625)⟩, ⟨areaIndex (7,8,9),true,(52333/500000)⟩,
   ⟨areaIndex (3,7,8),true,(1767/12500)⟩, ⟨areaIndex (2,8,9),false,(7478/15625)⟩, ⟨areaIndex (0,8,9),false,(410123/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(65901/500000)⟩, ⟨areaIndex (2,4,9),true,(66081/500000)⟩, ⟨areaIndex (2,4,5),false,(218119/250000)⟩,
   ⟨areaIndex (4,5,7),true,(64739/200000)⟩, ⟨areaIndex (1,4,9),true,(370041/1000000)⟩, ⟨areaIndex (0,3,4),true,(308177/1000000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,4), 7,3,9, true⟩,[135, 151, 19, 164, 30, 153, 145],⟨areaIndex (3,7,9),true,(118531/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[9, 10, 27, 152, 26, 157],⟨areaIndex (2,3,7),true,(23293/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[10, 11, 28, 153, 10],⟨areaIndex (4,5,7),false,(642239/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[11, 27, 24, 31, 156, 148, 72],⟨areaIndex (3,8,9),true,(145059/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[18, 4, 152, 155, 156, 25],⟨areaIndex (2,5,7),true,(28009/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[19, 5, 153, 156, 111, 41],⟨areaIndex (3,4,7),false,(122989/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,1, false⟩,[10, 8, 153, 154, 191, 44, 39],⟨areaIndex (0,1,7),true,(9149/62500)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[4, 150, 7, 31, 41, 189, 0],⟨areaIndex (0,1,8),true,(67181/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,4, true⟩,[5, 151, 8, 32, 115, 2],⟨areaIndex (3,4,8),false,(31473/125000)⟩⟩, .regular ⟨.polynomial 24,[10, 157],⟨areaIndex (0,2,4),true,(358389/500000)⟩⟩,
   .regular ⟨.polynomial 25,[2, 179, 169],⟨areaIndex (0,1,4),true,(160181/500000)⟩⟩, .regular ⟨.polynomial 26,[4, 177, 169],⟨areaIndex (0,1,9),true,(10387/31250)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(10387/31250)⟩, ⟨areaIndex (0,1,4),true,(160181/500000)⟩, ⟨areaIndex (0,2,4),true,(358389/500000)⟩,
   ⟨areaIndex (3,4,8),false,(31473/125000)⟩, ⟨areaIndex (0,1,8),true,(67181/500000)⟩, ⟨areaIndex (0,1,7),true,(9149/62500)⟩,
   ⟨areaIndex (3,4,7),false,(122989/500000)⟩, ⟨areaIndex (2,5,7),true,(28009/200000)⟩, ⟨areaIndex (3,8,9),true,(145059/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(642239/1000000)⟩, ⟨areaIndex (2,3,7),true,(23293/250000)⟩, ⟨areaIndex (3,7,9),true,(118531/1000000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 29,[173, 170, 11],⟨areaIndex (1,3,9),true,(304531/1000000)⟩⟩, .regular ⟨.polynomial 30,[11, 161, 16],⟨areaIndex (2,3,8),true,(81883/250000)⟩⟩,
   .regular ⟨.polynomial 32,[165, 162, 14],⟨areaIndex (2,4,8),true,(312083/1000000)⟩⟩, .regular ⟨.polynomial 33,[163, 162, 17],⟨areaIndex (2,8,9),true,(145333/500000)⟩⟩,
   .regular ⟨.polynomial 46,[41, 11, 172, 167, 24],⟨areaIndex (2,3,7),true,(18713/200000)⟩⟩, .regular ⟨.polynomial 45,[7, 162, 28, 24, 30],⟨areaIndex (2,3,4),true,(129743/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[188, 3, 187, 170, 157],⟨areaIndex (4,5,8),true,(53067/500000)⟩⟩, .regular ⟨.polynomial 8,[190, 4, 188, 5, 10],⟨areaIndex (0,2,8),true,(189/800)⟩⟩,
   .regular ⟨.polynomial 8,[191, 5, 189, 6, 35],⟨areaIndex (3,4,8),true,(124477/1000000)⟩⟩, .regular ⟨.polynomial 10,[16, 190, 164, 11, 169, 191, 37],⟨areaIndex (2,5,8),true,(72501/500000)⟩⟩,
   .regular ⟨.polynomial 11,[167, 14, 32, 193, 9, 191, 27],⟨areaIndex (1,3,4),true,(91717/500000)⟩⟩, .regular ⟨.polynomial 37,[0, 18, 29, 132, 184, 175, 131],⟨areaIndex (1,4,7),true,(70013/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(70013/500000)⟩, ⟨areaIndex (1,3,4),true,(91717/500000)⟩, ⟨areaIndex (2,5,8),true,(72501/500000)⟩,
   ⟨areaIndex (3,4,8),true,(124477/1000000)⟩, ⟨areaIndex (0,2,8),true,(189/800)⟩, ⟨areaIndex (4,5,8),true,(53067/500000)⟩,
   ⟨areaIndex (2,3,4),true,(129743/1000000)⟩, ⟨areaIndex (2,3,7),true,(18713/200000)⟩, ⟨areaIndex (2,8,9),true,(145333/500000)⟩,
   ⟨areaIndex (2,4,8),true,(312083/1000000)⟩, ⟨areaIndex (2,3,8),true,(81883/250000)⟩, ⟨areaIndex (1,3,9),true,(304531/1000000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 38,[35, 172, 193, 7, 195, 175, 15],⟨areaIndex (0,2,7),true,(182739/1000000)⟩⟩, .regular ⟨.polynomial 15,[7, 191, 36, 172, 15, 24, 165],⟨areaIndex (4,7,9),true,(142023/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[165, 37, 132],⟨areaIndex (0,2,3),false,(4397/5000)⟩⟩, .regular ⟨.polynomial 39,[166, 2, 178],⟨areaIndex (0,4,7),false,(302919/500000)⟩⟩,
   .regular ⟨.polynomial 40,[167, 197, 13],⟨areaIndex (0,2,8),false,(238247/500000)⟩⟩, .regular ⟨.polynomial 40,[168, 9, 198],⟨areaIndex (2,4,8),false,(552327/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[169, 42, 140],⟨areaIndex (0,4,9),false,(822187/1000000)⟩⟩, .regular ⟨.polynomial 42,[6, 197, 178],⟨areaIndex (0,2,9),true,(368739/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[203, 201, 11],⟨areaIndex (0,3,4),true,(310477/1000000)⟩⟩, .regular ⟨.polynomial 48,[197, 194, 16],⟨areaIndex (1,2,3),true,(55913/200000)⟩⟩,
   .regular ⟨.polynomial 43,[10, 192, 8],⟨areaIndex (1,4,9),true,(375049/1000000)⟩⟩, .regular ⟨.polynomial 49,[18, 183, 38],⟨areaIndex (2,3,8),true,(13117/40000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(13117/40000)⟩, ⟨areaIndex (1,4,9),true,(375049/1000000)⟩, ⟨areaIndex (1,2,3),true,(55913/200000)⟩,
   ⟨areaIndex (0,3,4),true,(310477/1000000)⟩, ⟨areaIndex (0,2,9),true,(368739/1000000)⟩, ⟨areaIndex (0,4,9),false,(822187/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(552327/1000000)⟩, ⟨areaIndex (0,2,8),false,(238247/500000)⟩, ⟨areaIndex (0,4,7),false,(302919/500000)⟩,
   ⟨areaIndex (0,2,3),false,(4397/5000)⟩, ⟨areaIndex (4,7,9),true,(142023/1000000)⟩, ⟨areaIndex (0,2,7),true,(182739/1000000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 19,[17, 36, 179],⟨areaIndex (4,5,7),true,(325217/1000000)⟩⟩, .regular ⟨.polynomial 20,[44],⟨areaIndex (2,4,5),false,(433919/500000)⟩⟩,
   .support 44 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [22, 8] ⟨areaIndex (2,4,9),true,(33433/250000)⟩, .regular ⟨.polynomial 21,[5],⟨areaIndex (1,2,5),true,(55913/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[181, 198, 206, 33, 7, 17, 185],⟨areaIndex (3,4,7),true,(13371/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,0,9, true⟩,[180, 26, 210, 21, 9, 10],⟨areaIndex (0,8,9),false,(81099/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,2,9, true⟩,[181, 27, 211, 22, 180, 152],⟨areaIndex (2,8,9),false,(238653/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[181, 190, 209, 18, 214, 7, 39],⟨areaIndex (3,7,8),true,(8919/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[181, 23, 213, 215, 210, 43, 18],⟨areaIndex (7,8,9),true,(105029/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[181, 28, 206, 209, 34, 35, 12],⟨areaIndex (0,4,7),true,(22891/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[182, 29, 207, 210, 38, 26, 217],⟨areaIndex (0,7,8),true,(29443/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[183, 30, 208, 211, 206, 32, 26],⟨areaIndex (4,7,8),true,(7911/62500)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(7911/62500)⟩, ⟨areaIndex (0,7,8),true,(29443/250000)⟩, ⟨areaIndex (0,4,7),true,(22891/62500)⟩,
   ⟨areaIndex (7,8,9),true,(105029/1000000)⟩, ⟨areaIndex (3,7,8),true,(8919/62500)⟩, ⟨areaIndex (2,8,9),false,(238653/500000)⟩,
   ⟨areaIndex (0,8,9),false,(81099/200000)⟩, ⟨areaIndex (3,4,7),true,(13371/100000)⟩, ⟨areaIndex (1,2,5),true,(55913/200000)⟩,
   ⟨areaIndex (2,4,9),true,(33433/250000)⟩, ⟨areaIndex (2,4,5),false,(433919/500000)⟩, ⟨areaIndex (4,5,7),true,(325217/1000000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,4), 7,3,9, true⟩,[183, 199, 24, 212, 35, 201, 193],⟨areaIndex (3,7,9),true,(118571/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[11, 12, 44, 200, 31, 205],⟨areaIndex (2,3,7),true,(95307/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[12, 13, 45, 201, 12],⟨areaIndex (4,5,7),false,(634793/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[13, 32, 29, 36, 204, 196, 120],⟨areaIndex (3,8,9),true,(145569/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[22, 4, 200, 203, 204, 30],⟨areaIndex (2,5,7),true,(141269/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[23, 5, 201, 204, 159, 44],⟨areaIndex (3,4,7),false,(61337/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,1, false⟩,[11, 9, 201, 202, 239, 46, 42],⟨areaIndex (0,1,7),true,(147701/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[4, 198, 7, 36, 44, 237, 0],⟨areaIndex (0,1,8),true,(27091/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,4, true⟩,[5, 199, 8, 37, 163, 2],⟨areaIndex (3,4,8),false,(251029/1000000)⟩⟩, .regular ⟨.polynomial 24,[10, 205],⟨areaIndex (0,2,4),true,(358811/500000)⟩⟩,
   .regular ⟨.polynomial 25,[2, 227, 217],⟨areaIndex (0,1,4),true,(64291/200000)⟩⟩, .regular ⟨.polynomial 26,[4, 225, 217],⟨areaIndex (0,1,9),true,(333701/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(333701/1000000)⟩, ⟨areaIndex (0,1,4),true,(64291/200000)⟩, ⟨areaIndex (0,2,4),true,(358811/500000)⟩,
   ⟨areaIndex (3,4,8),false,(251029/1000000)⟩, ⟨areaIndex (0,1,8),true,(27091/200000)⟩, ⟨areaIndex (0,1,7),true,(147701/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(61337/250000)⟩, ⟨areaIndex (2,5,7),true,(141269/1000000)⟩, ⟨areaIndex (3,8,9),true,(145569/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(634793/1000000)⟩, ⟨areaIndex (2,3,7),true,(95307/1000000)⟩, ⟨areaIndex (3,7,9),true,(118571/1000000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 29,[221, 218, 11],⟨areaIndex (1,3,9),true,(304571/1000000)⟩⟩, .regular ⟨.polynomial 30,[11, 209, 17],⟨areaIndex (2,3,8),true,(331011/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[213, 210, 14],⟨areaIndex (2,4,8),true,(4884/15625)⟩⟩, .regular ⟨.polynomial 33,[211, 210, 18],⟨areaIndex (2,8,9),true,(291029/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[46, 11, 220, 215, 26],⟨areaIndex (2,3,7),true,(9549/100000)⟩⟩, .regular ⟨.polynomial 45,[7, 210, 32, 26, 34],⟨areaIndex (2,3,4),true,(16459/125000)⟩⟩,
   .regular ⟨.polynomial 7,[236, 3, 235, 218, 205],⟨areaIndex (4,5,8),true,(53093/500000)⟩⟩, .regular ⟨.polynomial 8,[238, 4, 236, 5, 10],⟨areaIndex (0,2,8),true,(7451/31250)⟩⟩,
   .regular ⟨.polynomial 8,[239, 5, 237, 6, 39],⟨areaIndex (3,4,8),true,(31403/250000)⟩⟩, .regular ⟨.polynomial 10,[16, 238, 212, 11, 217, 239, 41],⟨areaIndex (2,5,8),true,(146121/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[4, 236, 215, 45, 223, 24, 180],⟨areaIndex (0,3,7),true,(206869/1000000)⟩⟩, .regular ⟨.polynomial 11,[216, 15, 36, 242, 10, 240, 29],⟨areaIndex (1,3,4),true,(23367/125000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(23367/125000)⟩, ⟨areaIndex (0,3,7),true,(206869/1000000)⟩, ⟨areaIndex (2,5,8),true,(146121/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(31403/250000)⟩, ⟨areaIndex (0,2,8),true,(7451/31250)⟩, ⟨areaIndex (4,5,8),true,(53093/500000)⟩,
   ⟨areaIndex (2,3,4),true,(16459/125000)⟩, ⟨areaIndex (2,3,7),true,(9549/100000)⟩, ⟨areaIndex (2,8,9),true,(291029/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(4884/15625)⟩, ⟨areaIndex (2,3,8),true,(331011/1000000)⟩, ⟨areaIndex (1,3,9),true,(304571/1000000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 51,[46, 243, 23, 241, 217, 25, 18],⟨areaIndex (0,8,9),true,(7171/50000)⟩⟩, .regular ⟨.polynomial 37,[1, 20, 32, 33, 234, 225, 181],⟨areaIndex (1,4,7),true,(141489/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[41, 222, 243, 9, 245, 225, 17],⟨areaIndex (0,2,7),true,(92427/500000)⟩⟩, .regular ⟨.polynomial 15,[9, 241, 42, 222, 17, 26, 48],⟨areaIndex (4,7,9),true,(143517/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[215, 43, 182],⟨areaIndex (0,2,3),false,(8771/10000)⟩⟩, .regular ⟨.polynomial 39,[216, 2, 228],⟨areaIndex (0,4,7),false,(603723/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[217, 247, 15],⟨areaIndex (0,2,8),false,(476001/1000000)⟩⟩, .regular ⟨.polynomial 40,[218, 11, 248],⟨areaIndex (2,4,8),false,(110029/200000)⟩⟩,
   .regular ⟨.polynomial 41,[219, 48, 190],⟨areaIndex (0,4,9),false,(409419/500000)⟩⟩, .regular ⟨.polynomial 42,[6, 247, 228],⟨areaIndex (0,2,9),true,(185427/500000)⟩⟩,
   .regular ⟨.polynomial 16,[253, 251, 13],⟨areaIndex (0,3,4),true,(77903/250000)⟩⟩, .regular ⟨.polynomial 48,[247, 244, 18],⟨areaIndex (1,2,3),true,(28149/100000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(28149/100000)⟩, ⟨areaIndex (0,3,4),true,(77903/250000)⟩, ⟨areaIndex (0,2,9),true,(185427/500000)⟩,
   ⟨areaIndex (0,4,9),false,(409419/500000)⟩, ⟨areaIndex (2,4,8),false,(110029/200000)⟩, ⟨areaIndex (0,2,8),false,(476001/1000000)⟩,
   ⟨areaIndex (0,4,7),false,(603723/1000000)⟩, ⟨areaIndex (0,2,3),false,(8771/10000)⟩, ⟨areaIndex (4,7,9),true,(143517/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(92427/500000)⟩, ⟨areaIndex (1,4,7),true,(141489/1000000)⟩, ⟨areaIndex (0,8,9),true,(7171/50000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 43,[10, 242, 8],⟨areaIndex (1,4,9),true,(189003/500000)⟩⟩, .regular ⟨.polynomial 49,[20, 233, 41],⟨areaIndex (2,3,8),true,(165597/500000)⟩⟩,
   .regular ⟨.polynomial 19,[19, 38, 229],⟨areaIndex (4,5,7),true,(162881/500000)⟩⟩, .regular ⟨.polynomial 20,[48],⟨areaIndex (2,4,5),false,(216567/250000)⟩⟩,
   .support 44 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [24, 8] ⟨areaIndex (2,4,9),true,(3363/25000)⟩, .support 52 ⟨areaIndex (2,4,8), areaIndex (2,8,9), areaIndex (4,8,9), (1023/1000)⟩ [26, 46] ⟨areaIndex (4,8,9),true,(33347/200000)⟩,
   .regular ⟨.polynomial 21,[6],⟨areaIndex (1,2,5),true,(28149/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[232, 249, 257, 36, 8, 19, 236],⟨areaIndex (3,4,7),true,(134323/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,0,9, true⟩,[231, 29, 261, 24, 10, 11],⟨areaIndex (0,8,9),false,(100751/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,2,9, true⟩,[232, 30, 262, 25, 231, 203],⟨areaIndex (2,8,9),false,(238251/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[232, 241, 260, 19, 265, 8, 42],⟨areaIndex (3,7,8),true,(14351/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[232, 26, 264, 266, 261, 46, 19],⟨areaIndex (7,8,9),true,(105277/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(105277/1000000)⟩, ⟨areaIndex (3,7,8),true,(14351/100000)⟩, ⟨areaIndex (2,8,9),false,(238251/500000)⟩,
   ⟨areaIndex (0,8,9),false,(100751/250000)⟩, ⟨areaIndex (3,4,7),true,(134323/1000000)⟩, ⟨areaIndex (1,2,5),true,(28149/100000)⟩,
   ⟨areaIndex (4,8,9),true,(33347/200000)⟩, ⟨areaIndex (2,4,9),true,(3363/25000)⟩, ⟨areaIndex (2,4,5),false,(216567/250000)⟩,
   ⟨areaIndex (4,5,7),true,(162881/500000)⟩, ⟨areaIndex (2,3,8),true,(165597/500000)⟩, ⟨areaIndex (1,4,9),true,(189003/500000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[232, 31, 257, 260, 37, 38, 13],⟨areaIndex (0,4,7),true,(183687/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[233, 32, 258, 261, 41, 29, 268],⟨areaIndex (0,7,8),true,(11833/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[234, 33, 259, 262, 257, 35, 29],⟨areaIndex (4,7,8),true,(63397/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,3,9, true⟩,[234, 250, 25, 263, 38, 252, 244],⟨areaIndex (3,7,9),true,(4743/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[12, 13, 47, 251, 34, 256],⟨areaIndex (2,3,7),true,(47989/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[13, 14, 48, 252, 13],⟨areaIndex (4,5,7),false,(631999/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[22, 3, 250, 253, 254, 32],⟨areaIndex (2,5,7),true,(142019/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[23, 4, 251, 254, 209, 46],⟨areaIndex (3,4,7),false,(12249/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,1, false⟩,[10, 8, 251, 252, 289, 48, 44],⟨areaIndex (0,1,7),true,(18533/125000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[3, 248, 6, 38, 46, 287, 0],⟨areaIndex (0,1,8),true,(67951/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,4, true⟩,[4, 249, 7, 39, 213, 2],⟨areaIndex (3,4,8),false,(1567/6250)⟩⟩, .regular ⟨.polynomial 24,[9, 255],⟨areaIndex (0,2,4),true,(35909/50000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(35909/50000)⟩, ⟨areaIndex (3,4,8),false,(1567/6250)⟩, ⟨areaIndex (0,1,8),true,(67951/500000)⟩,
   ⟨areaIndex (0,1,7),true,(18533/125000)⟩, ⟨areaIndex (3,4,7),false,(12249/50000)⟩, ⟨areaIndex (2,5,7),true,(142019/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(631999/1000000)⟩, ⟨areaIndex (2,3,7),true,(47989/500000)⟩, ⟨areaIndex (3,7,9),true,(4743/40000)⟩,
   ⟨areaIndex (4,7,8),true,(63397/500000)⟩, ⟨areaIndex (0,7,8),true,(11833/100000)⟩, ⟨areaIndex (0,4,7),true,(183687/500000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 25,[2, 277, 267],⟨areaIndex (0,1,4),true,(160951/500000)⟩⟩, .regular ⟨.polynomial 26,[4, 275, 267],⟨areaIndex (0,1,9),true,(41783/125000)⟩⟩,
   .regular ⟨.polynomial 53,[35, 39, 9],⟨areaIndex (0,2,3),true,(487701/1000000)⟩⟩, .regular ⟨.polynomial 54,[280, 38, 21],⟨areaIndex (0,4,9),true,(80631/200000)⟩⟩,
   .regular ⟨.polynomial 29,[273, 270, 12],⟨areaIndex (1,3,9),true,(12183/40000)⟩⟩, .regular ⟨.polynomial 30,[12, 261, 18],⟨areaIndex (2,3,8),true,(41561/125000)⟩⟩,
   .regular ⟨.polynomial 32,[265, 262, 15],⟨areaIndex (2,4,8),true,(156397/500000)⟩⟩, .regular ⟨.polynomial 33,[263, 262, 19],⟨areaIndex (2,8,9),true,(291277/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[50, 13, 272, 267, 28],⟨areaIndex (2,3,7),true,(24023/250000)⟩⟩, .regular ⟨.polynomial 34,[6, 262, 34, 270, 223],⟨areaIndex (0,3,9),true,(15183/62500)⟩⟩,
   .regular ⟨.polynomial 45,[10, 263, 35, 29, 37],⟨areaIndex (2,3,4),true,(132759/1000000)⟩⟩, .regular ⟨.polynomial 7,[289, 4, 288, 271, 258],⟨areaIndex (4,5,8),true,(106209/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(106209/1000000)⟩, ⟨areaIndex (2,3,4),true,(132759/1000000)⟩, ⟨areaIndex (0,3,9),true,(15183/62500)⟩,
   ⟨areaIndex (2,3,7),true,(24023/250000)⟩, ⟨areaIndex (2,8,9),true,(291277/1000000)⟩, ⟨areaIndex (2,4,8),true,(156397/500000)⟩,
   ⟨areaIndex (2,3,8),true,(41561/125000)⟩, ⟨areaIndex (1,3,9),true,(12183/40000)⟩, ⟨areaIndex (0,4,9),true,(80631/200000)⟩,
   ⟨areaIndex (0,2,3),true,(487701/1000000)⟩, ⟨areaIndex (0,1,9),true,(41783/125000)⟩, ⟨areaIndex (0,1,4),true,(160951/500000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 8,[291, 5, 289, 6, 13],⟨areaIndex (0,2,8),true,(47871/200000)⟩⟩, .regular ⟨.polynomial 8,[292, 6, 290, 7, 42],⟨areaIndex (3,4,8),true,(126073/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[19, 291, 265, 14, 270, 292, 44],⟨areaIndex (2,5,8),true,(73417/500000)⟩⟩, .regular ⟨.polynomial 50,[4, 289, 268, 48, 276, 26, 233],⟨areaIndex (0,3,7),true,(104091/500000)⟩⟩,
   .regular ⟨.polynomial 11,[269, 18, 39, 295, 11, 293, 31],⟨areaIndex (1,3,4),true,(94439/500000)⟩⟩, .regular ⟨.polynomial 51,[49, 296, 25, 294, 270, 27, 21],⟨areaIndex (0,8,9),true,(4513/31250)⟩⟩,
   .regular ⟨.polynomial 12,[277, 0, 274, 14, 11, 292, 264],⟨areaIndex (4,7,8),true,(25363/200000)⟩⟩, .regular ⟨.polynomial 37,[2, 24, 35, 36, 288, 279, 235],⟨areaIndex (1,4,7),true,(71211/500000)⟩⟩,
   .regular ⟨.polynomial 38,[45, 276, 297, 11, 299, 279, 21],⟨areaIndex (0,2,7),true,(92863/500000)⟩⟩, .regular ⟨.polynomial 15,[10, 295, 46, 276, 21, 29, 52],⟨areaIndex (4,7,9),true,(144207/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[269, 47, 236],⟨areaIndex (0,2,3),false,(175193/200000)⟩⟩, .regular ⟨.polynomial 39,[270, 2, 282],⟨areaIndex (0,4,7),false,(602851/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,4,7),false,(602851/1000000)⟩, ⟨areaIndex (0,2,3),false,(175193/200000)⟩, ⟨areaIndex (4,7,9),true,(144207/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(92863/500000)⟩, ⟨areaIndex (1,4,7),true,(71211/500000)⟩, ⟨areaIndex (4,7,8),true,(25363/200000)⟩,
   ⟨areaIndex (0,8,9),true,(4513/31250)⟩, ⟨areaIndex (1,3,4),true,(94439/500000)⟩, ⟨areaIndex (0,3,7),true,(104091/500000)⟩,
   ⟨areaIndex (2,5,8),true,(73417/500000)⟩, ⟨areaIndex (3,4,8),true,(126073/1000000)⟩, ⟨areaIndex (0,2,8),true,(47871/200000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 40,[271, 11, 301],⟨areaIndex (2,4,8),false,(274611/500000)⟩⟩, .regular ⟨.polynomial 41,[272, 51, 243],⟨areaIndex (0,4,9),false,(816723/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[5, 300, 281],⟨areaIndex (0,2,9),true,(185863/500000)⟩⟩, .regular ⟨.polynomial 16,[306, 304, 13],⟨areaIndex (0,3,4),true,(312073/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[19, 284, 41],⟨areaIndex (2,3,8),true,(166301/500000)⟩⟩, .regular ⟨.polynomial 18,[288, 285, 10],⟨areaIndex (2,4,8),true,(62563/200000)⟩⟩,
   .regular ⟨.polynomial 19,[18, 11, 281],⟨areaIndex (4,5,7),true,(40753/125000)⟩⟩, .regular ⟨.polynomial 20,[50],⟨areaIndex (2,4,5),false,(21637/25000)⟩⟩,
   .support 44 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [24, 7] ⟨areaIndex (2,4,9),true,(134897/1000000)⟩, .support 52 ⟨areaIndex (2,4,8), areaIndex (2,8,9), areaIndex (4,8,9), (1023/1000)⟩ [3, 47] ⟨areaIndex (4,8,9),true,(167109/1000000)⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,0,2, true⟩,[281, 4, 311, 21, 281],⟨areaIndex (0,2,8),false,(237881/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,2,9, true⟩,[282, 5, 312, 22, 281, 253],⟨areaIndex (2,8,9),false,(238081/500000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,8,9),false,(238081/500000)⟩, ⟨areaIndex (0,2,8),false,(237881/500000)⟩, ⟨areaIndex (4,8,9),true,(167109/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(134897/1000000)⟩, ⟨areaIndex (2,4,5),false,(21637/25000)⟩, ⟨areaIndex (4,5,7),true,(40753/125000)⟩,
   ⟨areaIndex (2,4,8),true,(62563/200000)⟩, ⟨areaIndex (2,3,8),true,(166301/500000)⟩, ⟨areaIndex (0,3,4),true,(312073/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(185863/500000)⟩, ⟨areaIndex (0,4,9),false,(816723/1000000)⟩, ⟨areaIndex (2,4,8),false,(274611/500000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,4), 8,3,9, true⟩,[283, 6, 313, 23, 26, 297, 289],⟨areaIndex (3,8,9),true,(146199/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,4,5, false⟩,[284, 7, 314, 24, 315, 297],⟨areaIndex (4,5,8),true,(106211/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[284, 293, 312, 17, 317, 9, 1],⟨areaIndex (3,7,8),true,(17997/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[284, 25, 316, 318, 313, 47, 17],⟨areaIndex (7,8,9),true,(105389/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[284, 31, 309, 312, 39, 40, 12],⟨areaIndex (0,4,7),true,(183927/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[285, 32, 310, 313, 43, 28, 320],⟨areaIndex (0,7,8),true,(14819/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[286, 33, 311, 314, 309, 12, 28],⟨areaIndex (4,7,8),true,(15861/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,3,9, true⟩,[286, 302, 23, 315, 38, 304, 296],⟨areaIndex (3,7,9),true,(7411/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[12, 13, 49, 303, 33, 308],⟨areaIndex (2,3,7),true,(48179/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[13, 14, 50, 304, 13],⟨areaIndex (4,5,7),false,(630461/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[21, 3, 302, 305, 306, 31],⟨areaIndex (2,5,7),true,(71189/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[22, 4, 303, 306, 261, 48],⟨areaIndex (3,4,7),false,(9793/40000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(9793/40000)⟩, ⟨areaIndex (2,5,7),true,(71189/500000)⟩, ⟨areaIndex (4,5,7),false,(630461/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(48179/500000)⟩, ⟨areaIndex (3,7,9),true,(7411/62500)⟩, ⟨areaIndex (4,7,8),true,(15861/125000)⟩,
   ⟨areaIndex (0,7,8),true,(14819/125000)⟩, ⟨areaIndex (0,4,7),true,(183927/500000)⟩, ⟨areaIndex (7,8,9),true,(105389/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(17997/125000)⟩, ⟨areaIndex (4,5,8),true,(106211/1000000)⟩, ⟨areaIndex (3,8,9),true,(146199/1000000)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,8), 7,0,1, false⟩,[12, 8, 303, 304, 341, 50, 46],⟨areaIndex (0,1,7),true,(297/2000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[3, 300, 6, 11, 48, 339, 0],⟨areaIndex (0,1,8),true,(27223/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,4, true⟩,[4, 301, 7, 12, 265, 2],⟨areaIndex (3,4,8),false,(62639/250000)⟩⟩, .regular ⟨.polynomial 24,[9, 307],⟨areaIndex (0,2,4),true,(359201/500000)⟩⟩,
   .regular ⟨.polynomial 25,[2, 329, 319],⟨areaIndex (0,1,4),true,(64423/200000)⟩⟩, .regular ⟨.polynomial 26,[4, 327, 319],⟨areaIndex (0,1,9),true,(669/2000)⟩⟩,
   .regular ⟨.polynomial 53,[33, 38, 9],⟨areaIndex (0,2,3),true,(245133/500000)⟩⟩, .regular ⟨.polynomial 54,[332, 37, 21],⟨areaIndex (0,4,9),true,(16181/40000)⟩⟩,
   .regular ⟨.polynomial 29,[325, 322, 12],⟨areaIndex (1,3,9),true,(4759/15625)⟩⟩, .regular ⟨.polynomial 30,[12, 313, 18],⟨areaIndex (2,3,8),true,(166667/500000)⟩⟩,
   .regular ⟨.polynomial 32,[317, 314, 15],⟨areaIndex (2,4,8),true,(39111/125000)⟩⟩, .regular ⟨.polynomial 33,[315, 314, 19],⟨areaIndex (2,8,9),true,(291389/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(291389/1000000)⟩, ⟨areaIndex (2,4,8),true,(39111/125000)⟩, ⟨areaIndex (2,3,8),true,(166667/500000)⟩,
   ⟨areaIndex (1,3,9),true,(4759/15625)⟩, ⟨areaIndex (0,4,9),true,(16181/40000)⟩, ⟨areaIndex (0,2,3),true,(245133/500000)⟩,
   ⟨areaIndex (0,1,9),true,(669/2000)⟩, ⟨areaIndex (0,1,4),true,(64423/200000)⟩, ⟨areaIndex (0,2,4),true,(359201/500000)⟩,
   ⟨areaIndex (3,4,8),false,(62639/250000)⟩, ⟨areaIndex (0,1,8),true,(27223/200000)⟩, ⟨areaIndex (0,1,7),true,(297/2000)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 46,[49, 13, 324, 319, 28],⟨areaIndex (2,3,7),true,(96413/1000000)⟩⟩, .regular ⟨.polynomial 34,[6, 314, 33, 322, 275],⟨areaIndex (0,3,9),true,(30481/125000)⟩⟩,
   .regular ⟨.polynomial 45,[10, 315, 34, 29, 36],⟨areaIndex (2,3,4),true,(33337/250000)⟩⟩, .regular ⟨.polynomial 7,[341, 4, 340, 323, 310],⟨areaIndex (4,5,8),true,(106219/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[343, 5, 341, 6, 13],⟨areaIndex (0,2,8),true,(239861/1000000)⟩⟩, .regular ⟨.polynomial 8,[344, 6, 342, 7, 30],⟨areaIndex (3,4,8),true,(1579/12500)⟩⟩,
   .regular ⟨.polynomial 10,[19, 343, 317, 14, 322, 344, 42],⟨areaIndex (2,5,8),true,(2299/15625)⟩⟩, .regular ⟨.polynomial 50,[4, 341, 320, 46, 328, 26, 285],⟨areaIndex (0,3,7),true,(52193/250000)⟩⟩,
   .regular ⟨.polynomial 51,[46, 347, 24, 345, 321, 26, 20],⟨areaIndex (0,8,9),true,(28971/200000)⟩⟩, .regular ⟨.polynomial 12,[328, 0, 325, 13, 10, 343, 315],⟨areaIndex (4,7,8),true,(25419/200000)⟩⟩,
   .regular ⟨.polynomial 38,[42, 326, 347, 9, 349, 329, 19],⟨areaIndex (0,2,7),true,(93069/500000)⟩⟩, .regular ⟨.polynomial 15,[8, 345, 43, 326, 19, 27, 48],⟨areaIndex (4,7,9),true,(144537/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(144537/1000000)⟩, ⟨areaIndex (0,2,7),true,(93069/500000)⟩, ⟨areaIndex (4,7,8),true,(25419/200000)⟩,
   ⟨areaIndex (0,8,9),true,(28971/200000)⟩, ⟨areaIndex (0,3,7),true,(52193/250000)⟩, ⟨areaIndex (2,5,8),true,(2299/15625)⟩,
   ⟨areaIndex (3,4,8),true,(1579/12500)⟩, ⟨areaIndex (0,2,8),true,(239861/1000000)⟩, ⟨areaIndex (4,5,8),true,(106219/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(33337/250000)⟩, ⟨areaIndex (0,3,9),true,(30481/125000)⟩, ⟨areaIndex (2,3,7),true,(96413/1000000)⟩] ++ state24

theorem steps25_checked : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 47,[319, 44, 286],⟨areaIndex (0,2,3),false,(54719/62500)⟩⟩, .regular ⟨.polynomial 39,[320, 2, 332],⟨areaIndex (0,4,7),false,(602439/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[321, 9, 351],⟨areaIndex (2,4,8),false,(137179/250000)⟩⟩, .regular ⟨.polynomial 41,[322, 48, 293],⟨areaIndex (0,4,9),false,(815851/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[5, 350, 331],⟨areaIndex (0,2,9),true,(186069/500000)⟩⟩, .regular ⟨.polynomial 16,[356, 354, 11],⟨areaIndex (0,3,4),true,(976/3125)⟩⟩,
   .regular ⟨.polynomial 49,[17, 334, 39],⟨areaIndex (2,3,8),true,(333389/1000000)⟩⟩, .regular ⟨.polynomial 18,[338, 335, 9],⟨areaIndex (2,4,8),true,(62619/200000)⟩⟩,
   .regular ⟨.polynomial 19,[16, 10, 331],⟨areaIndex (4,5,7),true,(163157/500000)⟩⟩, .regular ⟨.polynomial 20,[48],⟨areaIndex (2,4,5),false,(865103/1000000)⟩⟩,
   .support 44 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [22, 7] ⟨areaIndex (2,4,9),true,(135093/1000000)⟩, .support 52 ⟨areaIndex (2,4,8), areaIndex (2,8,9), areaIndex (4,8,9), (1023/1000)⟩ [3, 47] ⟨areaIndex (4,8,9),true,(83681/500000)⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(83681/500000)⟩, ⟨areaIndex (2,4,9),true,(135093/1000000)⟩, ⟨areaIndex (2,4,5),false,(865103/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(163157/500000)⟩, ⟨areaIndex (2,4,8),true,(62619/200000)⟩, ⟨areaIndex (2,3,8),true,(333389/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(976/3125)⟩, ⟨areaIndex (0,2,9),true,(186069/500000)⟩, ⟨areaIndex (0,4,9),false,(815851/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(137179/250000)⟩, ⟨areaIndex (0,4,7),false,(602439/1000000)⟩, ⟨areaIndex (0,2,3),false,(54719/62500)⟩] ++ state25

theorem steps26_checked : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,4), 8,0,2, true⟩,[331, 4, 361, 19, 331],⟨areaIndex (0,2,8),false,(237741/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,2,9, true⟩,[332, 5, 362, 20, 331, 303],⟨areaIndex (2,8,9),false,(19039/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,3,9, true⟩,[333, 6, 363, 21, 24, 347, 339],⟨areaIndex (3,8,9),true,(73287/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,4,5, false⟩,[334, 7, 364, 22, 365, 347],⟨areaIndex (4,5,8),true,(106241/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[334, 343, 362, 17, 367, 9, 1],⟨areaIndex (3,7,8),true,(144237/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[334, 23, 366, 368, 363, 45, 17],⟨areaIndex (7,8,9),true,(52721/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[334, 29, 359, 362, 37, 38, 12],⟨areaIndex (0,4,7),true,(184049/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[335, 30, 360, 363, 41, 26, 370],⟨areaIndex (0,7,8),true,(118669/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[10, 11, 45, 351, 29, 356],⟨areaIndex (2,3,7),true,(12069/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[11, 12, 46, 352, 11],⟨areaIndex (4,5,7),false,(25189/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[19, 24, 350, 353, 354, 27],⟨areaIndex (2,5,7),true,(142561/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[20, 25, 351, 354, 309, 44],⟨areaIndex (3,4,7),false,(244741/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(244741/1000000)⟩, ⟨areaIndex (2,5,7),true,(142561/1000000)⟩, ⟨areaIndex (4,5,7),false,(25189/40000)⟩,
   ⟨areaIndex (2,3,7),true,(12069/125000)⟩, ⟨areaIndex (0,7,8),true,(118669/1000000)⟩, ⟨areaIndex (0,4,7),true,(184049/500000)⟩,
   ⟨areaIndex (7,8,9),true,(52721/500000)⟩, ⟨areaIndex (3,7,8),true,(144237/1000000)⟩, ⟨areaIndex (4,5,8),true,(106241/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(73287/500000)⟩, ⟨areaIndex (2,8,9),false,(19039/40000)⟩, ⟨areaIndex (0,2,8),false,(237741/500000)⟩] ++ state26

theorem steps27_checked : replayFast facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,8), 7,0,1, false⟩,[10, 6, 351, 352, 389, 46, 42],⟨areaIndex (0,1,7),true,(14861/100000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[3, 348, 27, 9, 44, 387, 0],⟨areaIndex (0,1,8),true,(68109/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,4, true⟩,[4, 349, 28, 10, 313, 2],⟨areaIndex (3,4,8),false,(125237/500000)⟩⟩, .regular ⟨.polynomial 24,[7, 355],⟨areaIndex (0,2,4),true,(718519/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[2, 377, 367],⟨areaIndex (0,1,4),true,(161109/500000)⟩⟩, .regular ⟨.polynomial 26,[4, 375, 367],⟨areaIndex (0,1,9),true,(33461/100000)⟩⟩,
   .regular ⟨.polynomial 53,[31, 34, 9],⟨areaIndex (0,2,3),true,(245731/500000)⟩⟩, .regular ⟨.polynomial 54,[380, 34, 19],⟨areaIndex (0,4,9),true,(405217/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[11, 360, 15],⟨areaIndex (2,3,8),true,(333789/1000000)⟩⟩, .regular ⟨.polynomial 33,[361, 360, 15],⟨areaIndex (2,8,9),true,(145721/500000)⟩⟩,
   .regular ⟨.polynomial 46,[43, 11, 370, 365, 24],⟨areaIndex (2,3,7),true,(4829/50000)⟩⟩, .regular ⟨.polynomial 34,[4, 360, 29, 368, 321],⟨areaIndex (0,3,9),true,(122143/500000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(122143/500000)⟩, ⟨areaIndex (2,3,7),true,(4829/50000)⟩, ⟨areaIndex (2,8,9),true,(145721/500000)⟩,
   ⟨areaIndex (2,3,8),true,(333789/1000000)⟩, ⟨areaIndex (0,4,9),true,(405217/1000000)⟩, ⟨areaIndex (0,2,3),true,(245731/500000)⟩,
   ⟨areaIndex (0,1,9),true,(33461/100000)⟩, ⟨areaIndex (0,1,4),true,(161109/500000)⟩, ⟨areaIndex (0,2,4),true,(718519/1000000)⟩,
   ⟨areaIndex (3,4,8),false,(125237/500000)⟩, ⟨areaIndex (0,1,8),true,(68109/500000)⟩, ⟨areaIndex (0,1,7),true,(14861/100000)⟩] ++ state27

theorem steps28_checked : replayFast facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 45,[8, 361, 30, 25, 32],⟨areaIndex (2,3,4),true,(6681/50000)⟩⟩, .regular ⟨.polynomial 8,[388, 29, 386, 4, 10],⟨areaIndex (0,2,8),true,(48037/200000)⟩⟩,
   .regular ⟨.polynomial 8,[389, 30, 387, 5, 25],⟨areaIndex (3,4,8),true,(31631/250000)⟩⟩, .regular ⟨.polynomial 10,[16, 388, 362, 11, 367, 389, 37],⟨areaIndex (2,5,8),true,(147283/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[3, 386, 365, 41, 373, 21, 330],⟨areaIndex (0,3,7),true,(104527/500000)⟩⟩, .regular ⟨.polynomial 51,[41, 392, 69, 390, 366, 21, 17],⟨areaIndex (0,8,9),true,(72537/500000)⟩⟩,
   .regular ⟨.polynomial 12,[373, 0, 370, 10, 34, 388, 360],⟨areaIndex (4,7,8),true,(6363/50000)⟩⟩, .regular ⟨.polynomial 38,[37, 371, 392, 8, 394, 374, 16],⟨areaIndex (0,2,7),true,(186353/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[7, 390, 38, 371, 16, 72, 43],⟨areaIndex (4,7,9),true,(36171/250000)⟩⟩, .regular ⟨.polynomial 47,[364, 39, 331],⟨areaIndex (0,2,3),false,(875257/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[365, 8, 395],⟨areaIndex (2,4,8),false,(68549/125000)⟩⟩, .regular ⟨.polynomial 41,[366, 42, 337],⟨areaIndex (0,4,9),false,(815439/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (0,4,9),false,(815439/1000000)⟩, ⟨areaIndex (2,4,8),false,(68549/125000)⟩, ⟨areaIndex (0,2,3),false,(875257/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(36171/250000)⟩, ⟨areaIndex (0,2,7),true,(186353/1000000)⟩, ⟨areaIndex (4,7,8),true,(6363/50000)⟩,
   ⟨areaIndex (0,8,9),true,(72537/500000)⟩, ⟨areaIndex (0,3,7),true,(104527/500000)⟩, ⟨areaIndex (2,5,8),true,(147283/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(31631/250000)⟩, ⟨areaIndex (0,2,8),true,(48037/200000)⟩, ⟨areaIndex (2,3,4),true,(6681/50000)⟩] ++ state28

theorem steps29_checked : replayFast facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 16,[399, 397, 9],⟨areaIndex (0,3,4),true,(78131/250000)⟩⟩, .regular ⟨.polynomial 49,[14, 377, 32],⟨areaIndex (2,3,8),true,(333817/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[381, 378, 7],⟨areaIndex (2,4,8),true,(15663/50000)⟩⟩, .regular ⟨.polynomial 19,[35, 8, 374],⟨areaIndex (4,5,7),true,(326501/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[41],⟨areaIndex (2,4,5),false,(864907/1000000)⟩⟩, .support 44 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [19, 6] ⟨areaIndex (2,4,9),true,(13521/100000)⟩,
   .support 52 ⟨areaIndex (2,4,8), areaIndex (2,8,9), areaIndex (4,8,9), (1023/1000)⟩ [3, 40] ⟨areaIndex (4,8,9),true,(41877/250000)⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,0,2, true⟩,[374, 4, 404, 17, 374],⟨areaIndex (0,2,8),false,(475317/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,2,9, true⟩,[375, 5, 405, 18, 374, 346],⟨areaIndex (2,8,9),false,(29741/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,3,9, true⟩,[376, 6, 406, 19, 21, 390, 382],⟨areaIndex (3,8,9),true,(73379/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,4,5, false⟩,[377, 7, 407, 20, 408, 390],⟨areaIndex (4,5,8),true,(53129/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[377, 386, 405, 15, 410, 9, 1],⟨areaIndex (3,7,8),true,(144373/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(144373/1000000)⟩, ⟨areaIndex (4,5,8),true,(53129/500000)⟩, ⟨areaIndex (3,8,9),true,(73379/500000)⟩,
   ⟨areaIndex (2,8,9),false,(29741/62500)⟩, ⟨areaIndex (0,2,8),false,(475317/1000000)⟩, ⟨areaIndex (4,8,9),true,(41877/250000)⟩,
   ⟨areaIndex (2,4,9),true,(13521/100000)⟩, ⟨areaIndex (2,4,5),false,(864907/1000000)⟩, ⟨areaIndex (4,5,7),true,(326501/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(15663/50000)⟩, ⟨areaIndex (2,3,8),true,(333817/1000000)⟩, ⟨areaIndex (0,3,4),true,(78131/250000)⟩] ++ state29

theorem steps30_checked : replayFast facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[377, 21, 409, 411, 406, 88, 15],⟨areaIndex (7,8,9),true,(52733/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[377, 26, 402, 405, 35, 23, 412],⟨areaIndex (0,7,8),true,(59369/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[9, 10, 39, 393, 25, 398],⟨areaIndex (2,3,7),true,(96647/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[10, 11, 40, 394, 10],⟨areaIndex (4,5,7),false,(314673/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[17, 21, 392, 395, 396, 24],⟨areaIndex (2,5,7),true,(14267/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[18, 22, 393, 396, 351, 38],⟨areaIndex (3,4,7),false,(24469/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,1, false⟩,[9, 5, 393, 394, 431, 40, 36],⟨areaIndex (0,1,7),true,(74333/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[3, 390, 24, 8, 38, 429, 0],⟨areaIndex (0,1,8),true,(13627/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,4, true⟩,[4, 391, 25, 9, 355, 2],⟨areaIndex (3,4,8),false,(250431/1000000)⟩⟩, .regular ⟨.polynomial 24,[7, 397],⟨areaIndex (0,2,4),true,(179647/250000)⟩⟩,
   .regular ⟨.polynomial 26,[3, 416, 408],⟨areaIndex (0,1,9),true,(167333/500000)⟩⟩, .regular ⟨.polynomial 53,[27, 30, 8],⟨areaIndex (0,2,3),true,(246027/500000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(246027/500000)⟩, ⟨areaIndex (0,1,9),true,(167333/500000)⟩, ⟨areaIndex (0,2,4),true,(179647/250000)⟩,
   ⟨areaIndex (3,4,8),false,(250431/1000000)⟩, ⟨areaIndex (0,1,8),true,(13627/100000)⟩, ⟨areaIndex (0,1,7),true,(74333/500000)⟩,
   ⟨areaIndex (3,4,7),false,(24469/100000)⟩, ⟨areaIndex (2,5,7),true,(14267/100000)⟩, ⟨areaIndex (4,5,7),false,(314673/500000)⟩,
   ⟨areaIndex (2,3,7),true,(96647/1000000)⟩, ⟨areaIndex (0,7,8),true,(59369/500000)⟩, ⟨areaIndex (7,8,9),true,(52733/500000)⟩] ++ state30

theorem steps31_checked : replayFast facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 54,[421, 30, 17],⟨areaIndex (0,4,9),true,(202791/500000)⟩⟩, .regular ⟨.polynomial 30,[10, 401, 13],⟨areaIndex (2,3,8),true,(16701/50000)⟩⟩,
   .regular ⟨.polynomial 46,[37, 9, 410, 405, 21],⟨areaIndex (2,3,7),true,(12083/125000)⟩⟩, .regular ⟨.polynomial 34,[3, 400, 26, 408, 361],⟨areaIndex (0,3,9),true,(15283/62500)⟩⟩,
   .regular ⟨.polynomial 45,[6, 401, 27, 22, 28],⟨areaIndex (2,3,4),true,(66887/500000)⟩⟩, .regular ⟨.polynomial 8,[428, 26, 426, 3, 8],⟨areaIndex (0,2,8),true,(240373/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[429, 27, 427, 4, 22],⟨areaIndex (3,4,8),true,(63323/500000)⟩⟩, .regular ⟨.polynomial 51,[34, 430, 107, 428, 404, 17, 13],⟨areaIndex (0,8,9),true,(145187/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[411, 0, 408, 7, 29, 426, 398],⟨areaIndex (4,7,8),true,(25471/200000)⟩⟩, .regular ⟨.polynomial 38,[32, 409, 430, 6, 432, 412, 12],⟨areaIndex (0,2,7),true,(46623/250000)⟩⟩,
   .regular ⟨.polynomial 15,[5, 428, 33, 409, 12, 110, 36],⟨areaIndex (4,7,9),true,(36193/250000)⟩⟩, .regular ⟨.polynomial 40,[402, 5, 432],⟨areaIndex (2,4,8),false,(137051/250000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(137051/250000)⟩, ⟨areaIndex (4,7,9),true,(36193/250000)⟩, ⟨areaIndex (0,2,7),true,(46623/250000)⟩,
   ⟨areaIndex (4,7,8),true,(25471/200000)⟩, ⟨areaIndex (0,8,9),true,(145187/1000000)⟩, ⟨areaIndex (3,4,8),true,(63323/500000)⟩,
   ⟨areaIndex (0,2,8),true,(240373/1000000)⟩, ⟨areaIndex (2,3,4),true,(66887/500000)⟩, ⟨areaIndex (0,3,9),true,(15283/62500)⟩,
   ⟨areaIndex (2,3,7),true,(12083/125000)⟩, ⟨areaIndex (2,3,8),true,(16701/50000)⟩, ⟨areaIndex (0,4,9),true,(202791/500000)⟩] ++ state31

theorem steps32_checked : replayFast facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 49,[9, 412, 24],⟨areaIndex (2,3,8),true,(334037/1000000)⟩⟩, .regular ⟨.polynomial 18,[416, 413, 4],⟨areaIndex (2,4,8),true,(62671/200000)⟩⟩,
   .regular ⟨.polynomial 19,[27, 5, 409],⟨areaIndex (4,5,7),true,(326613/1000000)⟩⟩, .regular ⟨.polynomial 20,[33],⟨areaIndex (2,4,5),false,(86479/100000)⟩⟩,
   .support 52 ⟨areaIndex (2,4,8), areaIndex (2,8,9), areaIndex (4,8,9), (1023/1000)⟩ [2, 31] ⟨areaIndex (4,8,9),true,(33519/200000)⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,2,9, true⟩,[408, 3, 438, 11, 407, 379],⟨areaIndex (2,8,9),false,(475787/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,3,9, true⟩,[409, 4, 439, 12, 14, 423, 415],⟨areaIndex (3,8,9),true,(7343/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,4,5, false⟩,[410, 5, 440, 13, 441, 423],⟨areaIndex (4,5,8),true,(26567/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[410, 419, 438, 10, 443, 7, 1],⟨areaIndex (3,7,8),true,(144447/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[410, 14, 442, 444, 439, 121, 10],⟨areaIndex (7,8,9),true,(2637/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[410, 19, 435, 438, 26, 16, 445],⟨areaIndex (0,7,8),true,(4751/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[7, 8, 30, 426, 18, 431],⟨areaIndex (2,3,7),true,(48351/500000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(48351/500000)⟩, ⟨areaIndex (0,7,8),true,(4751/40000)⟩, ⟨areaIndex (7,8,9),true,(2637/25000)⟩,
   ⟨areaIndex (3,7,8),true,(144447/1000000)⟩, ⟨areaIndex (4,5,8),true,(26567/250000)⟩, ⟨areaIndex (3,8,9),true,(7343/50000)⟩,
   ⟨areaIndex (2,8,9),false,(475787/1000000)⟩, ⟨areaIndex (4,8,9),true,(33519/200000)⟩, ⟨areaIndex (2,4,5),false,(86479/100000)⟩,
   ⟨areaIndex (4,5,7),true,(326613/1000000)⟩, ⟨areaIndex (2,4,8),true,(62671/200000)⟩, ⟨areaIndex (2,3,8),true,(334037/1000000)⟩] ++ state32

theorem steps33_checked : replayFast facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[8, 9, 31, 427, 8],⟨areaIndex (4,5,7),false,(1966/3125)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[13, 16, 425, 428, 383, 28],⟨areaIndex (3,4,7),false,(122331/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,1, false⟩,[8, 4, 425, 426, 463, 30, 27],⟨areaIndex (0,1,7),true,(29739/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,4, true⟩,[2, 422, 18, 7, 386, 1],⟨areaIndex (3,4,8),false,(50081/200000)⟩⟩,
   .regular ⟨.polynomial 26,[1, 446, 438],⟨areaIndex (0,1,9),true,(66939/200000)⟩⟩, .regular ⟨.polynomial 54,[450, 21, 12],⟨areaIndex (0,4,9),true,(202891/500000)⟩⟩,
   .regular ⟨.polynomial 30,[6, 430, 9],⟨areaIndex (2,3,8),true,(334149/1000000)⟩⟩, .regular ⟨.polynomial 8,[454, 17, 452, 0, 3],⟨areaIndex (0,2,8),true,(240481/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[21, 455, 132, 453, 429, 9, 6],⟨areaIndex (0,8,9),true,(145251/1000000)⟩⟩, .regular ⟨.polynomial 12,[436, 0, 433, 3, 19, 451, 423],⟨areaIndex (4,7,8),true,(7963/62500)⟩⟩,
   .regular ⟨.polynomial 18,[437, 434, 0],⟨areaIndex (2,4,8),true,(4897/15625)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(4897/15625)⟩, ⟨areaIndex (4,7,8),true,(7963/62500)⟩, ⟨areaIndex (0,8,9),true,(145251/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(240481/1000000)⟩, ⟨areaIndex (2,3,8),true,(334149/1000000)⟩, ⟨areaIndex (0,4,9),true,(202891/500000)⟩,
   ⟨areaIndex (0,1,9),true,(66939/200000)⟩, ⟨areaIndex (3,4,8),false,(50081/200000)⟩, ⟨areaIndex (0,1,7),true,(29739/200000)⟩,
   ⟨areaIndex (3,4,7),false,(122331/500000)⟩, ⟨areaIndex (4,5,7),false,(1966/3125)⟩] ++ state33

theorem steps34_checked : replayFast facts clauses state33 steps34 = some state34 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,9),true,(66939/200000)⟩, ⟨areaIndex (0,2,8),true,(240481/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,9),true,(4759/15625)⟩, ⟨areaIndex (2,3,4),false,(153/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(4897/15625)⟩]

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
  have hb34 := replayFast_sound hs hx hr hb33 steps33_checked
  have hb35 := replayFast_sound hs hx hr hb34 steps34_checked
  have hsub : exported.all (state34.contains) = true := by decide +kernel
  intro e he
  exact hb35 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmmppppmStage1
