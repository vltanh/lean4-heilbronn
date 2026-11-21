module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage SE_HA/rmpmmmmm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmmmmmStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(296061/500000)), ((21139/200000),(72333/250000)), ((234281/500000),(881577/1000000)), ((606061/1000000),(907/1000)), ((21139/200000),(72333/250000)), ((607281/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((507469/1000000),(881851/1000000)), ((184463/1000000),(683183/1000000)), ((284663/1000000),(645551/1000000)), ((351049/1000000),(381543/500000)), ((71/100),(1)), ((119863/1000000),(517217/1000000))]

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
   Bracket.fact (0,4,8) false, Bracket.fact (1,3,7) false, Bracket.fact (2,4,7) false,
   Bracket.fact (2,4,8) false, Bracket.fact (4,7,9) false, Bracket.fact (0,4,7) false,
   Bracket.fact (1,4,7) false, Bracket.fact (1,3,8) true, Bracket.fact (1,4,8) false,
   Bracket.fact (5,7,9) false, Bracket.fact (4,8,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (3,4,9),false,(347/500)⟩, ⟨areaIndex (2,5,7),false,(366701296423/500000000000)⟩, ⟨areaIndex (2,4,9),false,(719118981139/1000000000000)⟩,
   ⟨areaIndex (2,3,4),false,(860558369/1000000000)⟩, ⟨areaIndex (1,4,5),false,(72333/250000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (1,3,4),false,(178861/200000)⟩, ⟨areaIndex (1,2,5),false,(387941/500000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩,
   ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,3,4),false,(82874830239/100000000000)⟩, ⟨areaIndex (0,1,4),false,(72333/250000)⟩,
   ⟨areaIndex (0,1,3),false,(85403285187/125000000000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,7),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(279/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(279/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(279/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(279/1000)⟩, ⟨areaIndex (2,3,8),true,(279/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(347/500)⟩,
   ⟨areaIndex (1,4,9),true,(105167/250000)⟩, ⟨areaIndex (1,4,5),true,(21139/200000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(7586600187/12500000000)⟩, ⟨areaIndex (1,3,4),true,(177667/250000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,5,7),true,(279/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(126850233113/500000000000)⟩,
   ⟨areaIndex (0,2,3),true,(86919226819/250000000000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(21139/200000)⟩, ⟨areaIndex (0,1,3),true,(17125169761/100000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.cap_seed hs (3,4,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.2
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (2,5,7) false false
      [((1),[2, 9]), ((1),[5, 8]), ((-1),[2, 5])] (366701296423/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (719118981139/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (860558369/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (72333/250000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (178861/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,5) true false
      [((1),[2, 5]), ((-1),[1, 5])] (387941/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (1,2,3) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.1
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (72333/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (85403285187/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,9) false true
      [((1),[4, 13]), ((-1),[1, 13]), ((-1),[12]), ((1),[1])] (105167/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (21139/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (7586600187/12500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (177667/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (126850233113/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (86919226819/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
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

def relation0 : Relation := .fan (2,3,4) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨3,1,2,4,7⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨4,0,2,3,5⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨4,2,3,8,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .six 1 5 2 3 4 8

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .six 4 9 1 2 3 7

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .six 5 7 2 3 4 8

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 7 9 2 3 4 5

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .affine (1,2,3,7)

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .affine (1,3,4,7)

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .affine (2,3,4,7)

def clause13 : Clause := [(relation13.index facts true).getD []]

def terms14 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

def clause14 : Clause := [(terms14.index facts).getD []]

theorem clause14_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause14).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms14 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms14,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms15 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause15 : Clause := [(terms15.index facts).getD []]

theorem clause15_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause15).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms15 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms15,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms16 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause16 : Clause := [(terms16.index facts).getD []]

theorem clause16_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause16).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms16 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms16,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms17 : SignedPoly := [((1),[(1,2,5),(1,4,5)]), ((-110889/40000),[(1,2,5)]), ((110889/40000),[(1,2,4)])]

def clause17 : Clause := [(terms17.index facts).getD []]

theorem clause17_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause17).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms17 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 1) (b := 2)
        (c := 3) (d := 4) (e := 5) (by decide +kernel)
      have he0 := UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (1,2,3) true hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((66/125) : ℝ)^2 ≤ sarea (W 1) (W 2) (W 3) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((833/1000) : ℝ)^2 ≤ sarea (W 2) (W 3) (W 4) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((38/125) : ℝ)^2 ≤ sarea (W 3) (W 4) (W 5) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (66/125)) (v := (833/1000))
        (w := (38/125)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms17,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation18 : Relation := .fan (1,2,3) 7

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .plucker ⟨3,0,1,4,8⟩

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .plucker ⟨4,1,2,3,5⟩

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 1 3 2 4 5 8

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .six 2 4 3 5 7 8

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .six 4 8 1 2 3 5

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (0,3,5,8)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .fan (0,3,5) 8

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .six 4 8 0 2 3 5

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .six 0 8 1 2 3 4

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .six 7 9 1 2 3 4

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .affine (0,3,4,8)

def clause30 : Clause := [(relation30.index facts true).getD []]

def terms31 : SignedPoly := [((1),[]), ((-1),[(0,1,3)]), ((-1),[(0,3,4)])]

def clause31 : Clause := [(terms31.index facts).getD []]

theorem clause31_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause31).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms31 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms31,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   clause14_holds S hbox hs,
   clause15_holds S hs,
   clause16_holds S hs,
   clause17_holds S hs,
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   clause31_holds S hbox hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[3, 30, 28],⟨areaIndex (3,4,7),false,(488559/1000000)⟩⟩, .regular ⟨.polynomial 1,[51, 43, 48, 45, 12],⟨areaIndex (0,2,5),true,(111439/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[52, 38, 49, 41, 14],⟨areaIndex (1,2,5),true,(120591/1000000)⟩⟩, .regular ⟨.polynomial 3,[40, 33, 38, 35, 11],⟨areaIndex (3,4,7),true,(188233/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[40, 34, 39, 35, 12],⟨areaIndex (3,5,7),true,(174331/1000000)⟩⟩, .regular ⟨.polynomial 5,[49, 28, 47, 37, 15],⟨areaIndex (2,4,5),true,(26587/250000)⟩⟩,
   .regular ⟨.polynomial 6,[38, 20, 33, 28, 8],⟨areaIndex (3,4,8),true,(125833/1000000)⟩⟩, .regular ⟨.polynomial 7,[0, 4, 34, 43, 36, 41, 10],⟨areaIndex (1,5,8),true,(11749/100000)⟩⟩,
   .regular ⟨.polynomial 8,[47, 23, 38, 41, 43, 34, 8],⟨areaIndex (1,2,7),true,(131147/1000000)⟩⟩, .regular ⟨.polynomial 9,[41, 22, 36, 4, 38, 27, 10],⟨areaIndex (3,4,8),true,(9093/62500)⟩⟩,
   .regular ⟨.polynomial 10,[33, 34, 4, 30, 41, 25, 13],⟨areaIndex (5,7,9),true,(96543/1000000)⟩⟩, .regular ⟨.polynomial 11,[2, 46, 41],⟨areaIndex (1,2,3),true,(317147/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(317147/1000000)⟩, ⟨areaIndex (5,7,9),true,(96543/1000000)⟩, ⟨areaIndex (3,4,8),true,(9093/62500)⟩,
   ⟨areaIndex (1,2,7),true,(131147/1000000)⟩, ⟨areaIndex (1,5,8),true,(11749/100000)⟩, ⟨areaIndex (3,4,8),true,(125833/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(26587/250000)⟩, ⟨areaIndex (3,5,7),true,(174331/1000000)⟩, ⟨areaIndex (3,4,7),true,(188233/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(120591/1000000)⟩, ⟨areaIndex (0,2,5),true,(111439/1000000)⟩, ⟨areaIndex (3,4,7),false,(488559/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[49, 47, 11],⟨areaIndex (1,4,7),true,(315109/1000000)⟩⟩, .regular ⟨.polynomial 13,[16, 43, 9],⟨areaIndex (2,4,7),false,(289663/500000)⟩⟩,
   .regular ⟨.polynomial 14,[37],⟨areaIndex (3,5,9),false,(787137/1000000)⟩⟩, .regular ⟨.polynomial 15,[3],⟨areaIndex (1,2,5),true,(317147/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[39],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 16,[48],⟨areaIndex (3,4,5),false,(153/500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[28, 8, 59, 61, 64, 53, 5],⟨areaIndex (1,7,8),true,(29481/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,1,5, false⟩,[27, 49, 54, 10, 26, 24],⟨areaIndex (1,5,7),false,(414383/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[28, 50, 55, 11, 4, 3],⟨areaIndex (2,5,7),false,(124283/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[1, 34, 2, 13, 58, 44, 17],⟨areaIndex (3,4,8),true,(43953/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[25, 0, 49, 51, 72, 71, 70],⟨areaIndex (0,1,8),true,(26393/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,2,5, true⟩,[26, 1, 50, 52, 54, 17],⟨areaIndex (2,5,8),true,(109479/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(109479/1000000)⟩, ⟨areaIndex (0,1,8),true,(26393/250000)⟩, ⟨areaIndex (3,4,8),true,(43953/250000)⟩,
   ⟨areaIndex (2,5,7),false,(124283/200000)⟩, ⟨areaIndex (1,5,7),false,(414383/500000)⟩, ⟨areaIndex (1,7,8),true,(29481/250000)⟩,
   ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(317147/1000000)⟩,
   ⟨areaIndex (3,5,9),false,(787137/1000000)⟩, ⟨areaIndex (2,4,7),false,(289663/500000)⟩, ⟨areaIndex (1,4,7),true,(315109/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,4), 8,0,5, true⟩,[10, 40, 49, 51, 22, 66, 64],⟨areaIndex (0,5,8),true,(62909/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[4, 38, 50, 1, 57, 48, 21],⟨areaIndex (3,4,8),true,(99861/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[11, 15, 46, 21, 14, 10, 64],⟨areaIndex (1,2,7),true,(73487/500000)⟩⟩, .support 17 ⟨areaIndex (1,2,5), areaIndex (1,4,5), areaIndex (1,2,4), (110889/40000)⟩ [11, 31] ⟨areaIndex (1,2,4),true,(142023/500000)⟩,
   .regular ⟨.polynomial 18,[1, 63, 58],⟨areaIndex (1,2,3),true,(166487/500000)⟩⟩, .regular ⟨.polynomial 19,[78, 3, 72, 66, 39],⟨areaIndex (1,3,8),true,(121019/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[2, 53, 64, 62, 36],⟨areaIndex (2,4,5),true,(111559/1000000)⟩⟩, .regular ⟨.polynomial 21,[0, 1, 48, 2, 58, 67, 37],⟨areaIndex (2,5,8),true,(56419/500000)⟩⟩,
   .regular ⟨.polynomial 22,[27, 59, 45, 64, 53, 1, 18],⟨areaIndex (3,5,8),true,(157303/1000000)⟩⟩, .regular ⟨.polynomial 23,[4, 50, 69, 60, 17, 7, 16],⟨areaIndex (1,4,8),true,(166209/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[57, 58, 3, 54, 65, 49, 37],⟨areaIndex (5,7,9),true,(48553/500000)⟩⟩, .regular ⟨.polynomial 24,[78, 10, 2],⟨areaIndex (0,3,5),true,(376121/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(376121/1000000)⟩, ⟨areaIndex (5,7,9),true,(48553/500000)⟩, ⟨areaIndex (1,4,8),true,(166209/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(157303/1000000)⟩, ⟨areaIndex (2,5,8),true,(56419/500000)⟩, ⟨areaIndex (2,4,5),true,(111559/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(121019/1000000)⟩, ⟨areaIndex (1,2,3),true,(166487/500000)⟩, ⟨areaIndex (1,2,4),true,(142023/500000)⟩,
   ⟨areaIndex (1,2,7),true,(73487/500000)⟩, ⟨areaIndex (3,4,8),true,(99861/500000)⟩, ⟨areaIndex (0,5,8),true,(62909/500000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 15,[7],⟨areaIndex (1,2,5),true,(166487/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[45, 67, 72, 10, 0, 20],⟨areaIndex (2,5,7),false,(309647/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[44, 12, 4, 8, 85, 2, 80],⟨areaIndex (0,5,8),true,(72809/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[1, 52, 64, 7, 71, 62, 35],⟨areaIndex (3,4,8),true,(50151/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[25, 5, 60, 35, 11, 3, 78],⟨areaIndex (1,2,7),true,(150957/1000000)⟩⟩, .support 17 ⟨areaIndex (1,2,5), areaIndex (1,4,5), areaIndex (1,2,4), (110889/40000)⟩ [4, 45] ⟨areaIndex (1,2,4),true,(149111/500000)⟩,
   .regular ⟨.polynomial 18,[1, 77, 72],⟨areaIndex (1,2,3),true,(336957/1000000)⟩⟩, .regular ⟨.polynomial 19,[92, 3, 86, 80, 53],⟨areaIndex (1,3,8),true,(121201/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[2, 67, 78, 76, 50],⟨areaIndex (2,4,5),true,(56517/500000)⟩⟩, .regular ⟨.polynomial 21,[0, 1, 62, 2, 72, 81, 51],⟨areaIndex (2,5,8),true,(56737/500000)⟩⟩,
   .regular ⟨.polynomial 22,[41, 73, 59, 78, 67, 1, 32],⟨areaIndex (3,5,8),true,(157539/1000000)⟩⟩, .regular ⟨.polynomial 23,[4, 64, 83, 74, 10, 7, 30],⟨areaIndex (1,4,8),true,(85213/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(85213/500000)⟩, ⟨areaIndex (3,5,8),true,(157539/1000000)⟩, ⟨areaIndex (2,5,8),true,(56737/500000)⟩,
   ⟨areaIndex (2,4,5),true,(56517/500000)⟩, ⟨areaIndex (1,3,8),true,(121201/1000000)⟩, ⟨areaIndex (1,2,3),true,(336957/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(149111/500000)⟩, ⟨areaIndex (1,2,7),true,(150957/1000000)⟩, ⟨areaIndex (3,4,8),true,(50151/250000)⟩,
   ⟨areaIndex (0,5,8),true,(72809/500000)⟩, ⟨areaIndex (2,5,7),false,(309647/500000)⟩, ⟨areaIndex (1,2,5),true,(166487/500000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 24,[91, 9, 1],⟨areaIndex (0,3,5),true,(396157/1000000)⟩⟩, .regular ⟨.polynomial 15,[6],⟨areaIndex (1,2,5),true,(336957/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[58, 80, 85, 9, 0, 33],⟨areaIndex (2,5,7),false,(15469/25000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[57, 11, 3, 7, 98, 2, 93],⟨areaIndex (0,5,8),true,(37693/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[1, 65, 77, 6, 84, 75, 48],⟨areaIndex (3,4,8),true,(40159/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,1,2, false⟩,[53, 68, 73, 49, 10, 11, 91],⟨areaIndex (1,2,7),true,(19149/125000)⟩⟩,
   .support 17 ⟨areaIndex (1,2,5), areaIndex (1,4,5), areaIndex (1,2,4), (110889/40000)⟩ [4, 58] ⟨areaIndex (1,2,4),true,(301789/1000000)⟩, .regular ⟨.polynomial 18,[1, 90, 85],⟨areaIndex (1,2,3),true,(42399/125000)⟩⟩,
   .regular ⟨.polynomial 19,[105, 3, 99, 93, 66],⟨areaIndex (1,3,8),true,(121241/1000000)⟩⟩, .regular ⟨.polynomial 20,[2, 80, 91, 89, 63],⟨areaIndex (2,4,5),true,(22681/200000)⟩⟩,
   .regular ⟨.polynomial 21,[0, 1, 75, 2, 85, 94, 64],⟨areaIndex (2,5,8),true,(56881/500000)⟩⟩, .regular ⟨.polynomial 22,[54, 86, 72, 91, 80, 1, 45],⟨areaIndex (3,5,8),true,(157599/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(157599/1000000)⟩, ⟨areaIndex (2,5,8),true,(56881/500000)⟩, ⟨areaIndex (2,4,5),true,(22681/200000)⟩,
   ⟨areaIndex (1,3,8),true,(121241/1000000)⟩, ⟨areaIndex (1,2,3),true,(42399/125000)⟩, ⟨areaIndex (1,2,4),true,(301789/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(19149/125000)⟩, ⟨areaIndex (3,4,8),true,(40159/200000)⟩, ⟨areaIndex (0,5,8),true,(37693/250000)⟩,
   ⟨areaIndex (2,5,7),false,(15469/25000)⟩, ⟨areaIndex (1,2,5),true,(336957/1000000)⟩, ⟨areaIndex (0,3,5),true,(396157/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 23,[4, 77, 96, 87, 10, 7, 43],⟨areaIndex (1,4,8),true,(171607/1000000)⟩⟩, .regular ⟨.polynomial 24,[104, 9, 1],⟨areaIndex (0,3,5),true,(401371/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[6],⟨areaIndex (1,2,5),true,(42399/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[71, 93, 98, 9, 0, 46],⟨areaIndex (2,5,7),false,(30923/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[70, 11, 3, 7, 111, 2, 106],⟨areaIndex (0,5,8),true,(38043/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[1, 78, 90, 6, 97, 88, 61],⟨areaIndex (3,4,8),true,(50223/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,1,2, false⟩,[66, 81, 86, 62, 10, 11, 104],⟨areaIndex (1,2,7),true,(15397/100000)⟩⟩, .support 17 ⟨areaIndex (1,2,5), areaIndex (1,4,5), areaIndex (1,2,4), (110889/40000)⟩ [4, 71] ⟨areaIndex (1,2,4),true,(303791/1000000)⟩,
   .regular ⟨.polynomial 18,[1, 103, 98],⟨areaIndex (1,2,3),true,(33997/100000)⟩⟩, .regular ⟨.polynomial 19,[118, 3, 112, 106, 79],⟨areaIndex (1,3,8),true,(121261/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[2, 93, 104, 102, 76],⟨areaIndex (2,4,5),true,(113613/1000000)⟩⟩, .regular ⟨.polynomial 21,[0, 1, 88, 2, 98, 107, 77],⟨areaIndex (2,5,8),true,(56937/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(56937/500000)⟩, ⟨areaIndex (2,4,5),true,(113613/1000000)⟩, ⟨areaIndex (1,3,8),true,(121261/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(33997/100000)⟩, ⟨areaIndex (1,2,4),true,(303791/1000000)⟩, ⟨areaIndex (1,2,7),true,(15397/100000)⟩,
   ⟨areaIndex (3,4,8),true,(50223/250000)⟩, ⟨areaIndex (0,5,8),true,(38043/250000)⟩, ⟨areaIndex (2,5,7),false,(30923/50000)⟩,
   ⟨areaIndex (1,2,5),true,(42399/125000)⟩, ⟨areaIndex (0,3,5),true,(401371/1000000)⟩, ⟨areaIndex (1,4,8),true,(171607/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 22,[67, 99, 85, 104, 93, 1, 58],⟨areaIndex (3,5,8),true,(2463/15625)⟩⟩, .regular ⟨.polynomial 23,[4, 90, 109, 100, 10, 7, 56],⟨areaIndex (1,4,8),true,(86109/500000)⟩⟩,
   .regular ⟨.polynomial 24,[117, 9, 1],⟨areaIndex (0,3,5),true,(100701/250000)⟩⟩, .regular ⟨.polynomial 15,[6],⟨areaIndex (1,2,5),true,(33997/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[84, 106, 111, 9, 0, 59],⟨areaIndex (2,5,7),false,(154589/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[83, 11, 3, 7, 124, 2, 119],⟨areaIndex (0,5,8),true,(152659/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[1, 91, 103, 6, 110, 101, 74],⟨areaIndex (3,4,8),true,(200927/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,1,2, false⟩,[79, 94, 99, 75, 10, 11, 117],⟨areaIndex (1,2,7),true,(77171/500000)⟩⟩,
   .support 17 ⟨areaIndex (1,2,5), areaIndex (1,4,5), areaIndex (1,2,4), (110889/40000)⟩ [4, 84] ⟨areaIndex (1,2,4),true,(304487/1000000)⟩, .regular ⟨.polynomial 18,[1, 116, 111],⟨areaIndex (1,2,3),true,(170171/500000)⟩⟩,
   .regular ⟨.polynomial 19,[131, 3, 125, 119, 92],⟨areaIndex (1,3,8),true,(30317/250000)⟩⟩, .regular ⟨.polynomial 20,[2, 106, 117, 115, 89],⟨areaIndex (2,4,5),true,(22737/200000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(22737/200000)⟩, ⟨areaIndex (1,3,8),true,(30317/250000)⟩, ⟨areaIndex (1,2,3),true,(170171/500000)⟩,
   ⟨areaIndex (1,2,4),true,(304487/1000000)⟩, ⟨areaIndex (1,2,7),true,(77171/500000)⟩, ⟨areaIndex (3,4,8),true,(200927/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(152659/1000000)⟩, ⟨areaIndex (2,5,7),false,(154589/250000)⟩, ⟨areaIndex (1,2,5),true,(33997/100000)⟩,
   ⟨areaIndex (0,3,5),true,(100701/250000)⟩, ⟨areaIndex (1,4,8),true,(86109/500000)⟩, ⟨areaIndex (3,5,8),true,(2463/15625)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 21,[0, 1, 101, 2, 111, 120, 90],⟨areaIndex (2,5,8),true,(113923/1000000)⟩⟩, .regular ⟨.polynomial 22,[80, 112, 98, 117, 106, 1, 71],⟨areaIndex (3,5,8),true,(39411/250000)⟩⟩,
   .regular ⟨.polynomial 23,[4, 103, 122, 113, 10, 7, 69],⟨areaIndex (1,4,8),true,(86221/500000)⟩⟩, .regular ⟨.polynomial 24,[130, 9, 1],⟨areaIndex (0,3,5),true,(403303/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[6],⟨areaIndex (1,2,5),true,(170171/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[97, 119, 124, 9, 0, 72],⟨areaIndex (2,5,7),false,(309153/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[96, 11, 3, 7, 137, 2, 132],⟨areaIndex (0,5,8),true,(152833/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[1, 104, 116, 6, 123, 114, 87],⟨areaIndex (3,4,8),true,(200943/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,1,2, false⟩,[92, 107, 112, 88, 10, 11, 130],⟨areaIndex (1,2,7),true,(30897/200000)⟩⟩, .support 17 ⟨areaIndex (1,2,5), areaIndex (1,4,5), areaIndex (1,2,4), (110889/40000)⟩ [4, 97] ⟨areaIndex (1,2,4),true,(304821/1000000)⟩,
   .regular ⟨.polynomial 18,[1, 129, 124],⟨areaIndex (1,2,3),true,(68097/200000)⟩⟩, .regular ⟨.polynomial 19,[144, 3, 138, 132, 105],⟨areaIndex (1,3,8),true,(121271/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(121271/1000000)⟩, ⟨areaIndex (1,2,3),true,(68097/200000)⟩, ⟨areaIndex (1,2,4),true,(304821/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(30897/200000)⟩, ⟨areaIndex (3,4,8),true,(200943/1000000)⟩, ⟨areaIndex (0,5,8),true,(152833/1000000)⟩,
   ⟨areaIndex (2,5,7),false,(309153/500000)⟩, ⟨areaIndex (1,2,5),true,(170171/500000)⟩, ⟨areaIndex (0,3,5),true,(403303/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(86221/500000)⟩, ⟨areaIndex (3,5,8),true,(39411/250000)⟩, ⟨areaIndex (2,5,8),true,(113923/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 20,[2, 119, 130, 128, 102],⟨areaIndex (2,4,5),true,(2843/25000)⟩⟩, .regular ⟨.polynomial 21,[0, 1, 114, 2, 124, 133, 103],⟨areaIndex (2,5,8),true,(113943/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[93, 125, 111, 130, 119, 1, 84],⟨areaIndex (3,5,8),true,(157649/1000000)⟩⟩, .regular ⟨.polynomial 23,[4, 116, 135, 126, 10, 7, 82],⟨areaIndex (1,4,8),true,(34509/200000)⟩⟩,
   .regular ⟨.polynomial 24,[143, 9, 1],⟨areaIndex (0,3,5),true,(201741/500000)⟩⟩, .regular ⟨.polynomial 15,[6],⟨areaIndex (1,2,5),true,(68097/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[110, 132, 137, 9, 0, 85],⟨areaIndex (2,5,7),false,(618287/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[109, 11, 3, 7, 150, 2, 145],⟨areaIndex (0,5,8),true,(152903/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[1, 117, 129, 6, 136, 127, 100],⟨areaIndex (3,4,8),true,(4019/20000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,1,2, false⟩,[105, 120, 125, 101, 10, 11, 143],⟨areaIndex (1,2,7),true,(154549/1000000)⟩⟩,
   .support 17 ⟨areaIndex (1,2,5), areaIndex (1,4,5), areaIndex (1,2,4), (110889/40000)⟩ [4, 110] ⟨areaIndex (1,2,4),true,(304949/1000000)⟩, .regular ⟨.polynomial 18,[1, 142, 137],⟨areaIndex (1,2,3),true,(340549/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(340549/1000000)⟩, ⟨areaIndex (1,2,4),true,(304949/1000000)⟩, ⟨areaIndex (1,2,7),true,(154549/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(4019/20000)⟩, ⟨areaIndex (0,5,8),true,(152903/1000000)⟩, ⟨areaIndex (2,5,7),false,(618287/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(68097/200000)⟩, ⟨areaIndex (0,3,5),true,(201741/500000)⟩, ⟨areaIndex (1,4,8),true,(34509/200000)⟩,
   ⟨areaIndex (3,5,8),true,(157649/1000000)⟩, ⟨areaIndex (2,5,8),true,(113943/1000000)⟩, ⟨areaIndex (2,4,5),true,(2843/25000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 19,[157, 3, 151, 145, 118],⟨areaIndex (1,3,8),true,(121273/1000000)⟩⟩, .regular ⟨.polynomial 20,[2, 132, 143, 141, 115],⟨areaIndex (2,4,5),true,(113733/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[0, 1, 127, 2, 137, 146, 116],⟨areaIndex (2,5,8),true,(3561/31250)⟩⟩, .regular ⟨.polynomial 22,[106, 138, 124, 143, 132, 1, 97],⟨areaIndex (3,5,8),true,(39413/250000)⟩⟩,
   .regular ⟨.polynomial 23,[4, 129, 148, 139, 10, 7, 95],⟨areaIndex (1,4,8),true,(86293/500000)⟩⟩, .regular ⟨.polynomial 24,[156, 9, 1],⟨areaIndex (0,3,5),true,(80711/200000)⟩⟩,
   .regular ⟨.polynomial 15,[6],⟨areaIndex (1,2,5),true,(340549/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[123, 145, 150, 9, 0, 98],⟨areaIndex (2,5,7),false,(618279/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[122, 11, 3, 7, 163, 2, 158],⟨areaIndex (0,5,8),true,(152931/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[1, 130, 142, 6, 149, 140, 113],⟨areaIndex (3,4,8),true,(25119/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,1,2, false⟩,[118, 133, 138, 114, 10, 11, 156],⟨areaIndex (1,2,7),true,(6183/40000)⟩⟩, .support 17 ⟨areaIndex (1,2,5), areaIndex (1,4,5), areaIndex (1,2,4), (110889/40000)⟩ [4, 123] ⟨areaIndex (1,2,4),true,(152503/500000)⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(152503/500000)⟩, ⟨areaIndex (1,2,7),true,(6183/40000)⟩, ⟨areaIndex (3,4,8),true,(25119/125000)⟩,
   ⟨areaIndex (0,5,8),true,(152931/1000000)⟩, ⟨areaIndex (2,5,7),false,(618279/1000000)⟩, ⟨areaIndex (1,2,5),true,(340549/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(80711/200000)⟩, ⟨areaIndex (1,4,8),true,(86293/500000)⟩, ⟨areaIndex (3,5,8),true,(39413/250000)⟩,
   ⟨areaIndex (2,5,8),true,(3561/31250)⟩, ⟨areaIndex (2,4,5),true,(113733/1000000)⟩, ⟨areaIndex (1,3,8),true,(121273/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 25,[163, 3, 8],⟨areaIndex (0,3,5),true,(403583/1000000)⟩⟩, .regular ⟨.polynomial 18,[2, 156, 151],⟨areaIndex (1,2,3),true,(13623/40000)⟩⟩,
   .regular ⟨.polynomial 20,[2, 145, 156, 154, 128],⟨areaIndex (2,4,5),true,(113739/1000000)⟩⟩, .regular ⟨.polynomial 26,[170, 154, 2, 8, 128],⟨areaIndex (0,2,5),true,(101993/500000)⟩⟩,
   .regular ⟨.polynomial 21,[1, 15, 141, 2, 151, 160, 130],⟨areaIndex (2,5,8),true,(22791/200000)⟩⟩, .regular ⟨.polynomial 22,[120, 152, 138, 157, 146, 2, 111],⟨areaIndex (3,5,8),true,(157653/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[171, 143, 5, 153, 2, 8, 109],⟨areaIndex (0,4,8),true,(4889/40000)⟩⟩, .regular ⟨.polynomial 23,[5, 144, 163, 154, 12, 9, 110],⟨areaIndex (1,4,8),true,(172603/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[171, 11, 2],⟨areaIndex (0,3,5),true,(6306/15625)⟩⟩, .regular ⟨.polynomial 15,[7],⟨areaIndex (1,2,5),true,(13623/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[138, 160, 165, 11, 0, 113],⟨areaIndex (2,5,7),false,(24731/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[137, 13, 3, 22, 178, 2, 173],⟨areaIndex (0,5,8),true,(152943/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(152943/1000000)⟩, ⟨areaIndex (2,5,7),false,(24731/40000)⟩, ⟨areaIndex (1,2,5),true,(13623/40000)⟩,
   ⟨areaIndex (0,3,5),true,(6306/15625)⟩, ⟨areaIndex (1,4,8),true,(172603/1000000)⟩, ⟨areaIndex (0,4,8),true,(4889/40000)⟩,
   ⟨areaIndex (3,5,8),true,(157653/1000000)⟩, ⟨areaIndex (2,5,8),true,(22791/200000)⟩, ⟨areaIndex (0,2,5),true,(101993/500000)⟩,
   ⟨areaIndex (2,4,5),true,(113739/1000000)⟩, ⟨areaIndex (1,2,3),true,(13623/40000)⟩, ⟨areaIndex (0,3,5),true,(403583/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[1, 145, 157, 7, 164, 155, 128],⟨areaIndex (3,4,8),true,(100477/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,1,2, false⟩,[133, 148, 153, 129, 11, 13, 171],⟨areaIndex (1,2,7),true,(77293/500000)⟩⟩,
   .support 17 ⟨areaIndex (1,2,5), areaIndex (1,4,5), areaIndex (1,2,4), (110889/40000)⟩ [4, 138] ⟨areaIndex (1,2,4),true,(305029/1000000)⟩, .regular ⟨.polynomial 25,[178, 3, 9],⟨areaIndex (0,3,5),true,(100899/250000)⟩⟩,
   .regular ⟨.polynomial 18,[2, 171, 166],⟨areaIndex (1,2,3),true,(170293/500000)⟩⟩, .regular ⟨.polynomial 26,[184, 168, 1, 7, 142],⟨areaIndex (0,2,5),true,(204001/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[1, 11, 170, 115, 3, 181, 144],⟨areaIndex (0,2,8),true,(80097/500000)⟩⟩, .regular ⟨.polynomial 27,[184, 156, 3, 166, 1, 6, 122],⟨areaIndex (0,4,8),true,(12223/100000)⟩⟩,
   .regular ⟨.polynomial 29,[3, 155, 177, 164, 5, 160, 143],⟨areaIndex (1,7,9),true,(36643/250000)⟩⟩, .regular ⟨.polynomial 30,[184, 1, 8],⟨areaIndex (0,3,4),true,(52023/125000)⟩⟩,
   .regular ⟨.polynomial 31,[0],⟨areaIndex (0,1,3),false,(72977/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[151, 173, 178, 9, 120, 4, 186],⟨areaIndex (0,7,8),true,(103689/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(103689/1000000)⟩, ⟨areaIndex (0,1,3),false,(72977/125000)⟩, ⟨areaIndex (0,3,4),true,(52023/125000)⟩,
   ⟨areaIndex (1,7,9),true,(36643/250000)⟩, ⟨areaIndex (0,4,8),true,(12223/100000)⟩, ⟨areaIndex (0,2,8),true,(80097/500000)⟩,
   ⟨areaIndex (0,2,5),true,(204001/1000000)⟩, ⟨areaIndex (1,2,3),true,(170293/500000)⟩, ⟨areaIndex (0,3,5),true,(100899/250000)⟩,
   ⟨areaIndex (1,2,4),true,(305029/1000000)⟩, ⟨areaIndex (1,2,7),true,(77293/500000)⟩, ⟨areaIndex (3,4,8),true,(100477/500000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 7,1,2, false⟩,[144, 159, 164, 140, 7, 9, 182],⟨areaIndex (1,2,7),true,(154591/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(154591/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,3),false,(72977/125000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,7,8),true,(103689/1000000)⟩, ⟨areaIndex (1,2,3),true,(170293/500000)⟩, ⟨areaIndex (1,2,7),true,(154591/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(36643/250000)⟩, ⟨areaIndex (2,3,4),true,(347/500)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (3,4,8),true,(100477/500000)⟩, ⟨areaIndex (3,8,9),true,(279/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩]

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
  have hsub : exported.all (state12.contains) = true := by decide +kernel
  intro e he
  exact hb13 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmmmmmStage0
