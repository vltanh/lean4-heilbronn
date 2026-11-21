module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage SE_HA/rmpmmmpmpm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmmmpmpmStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(638269/1000000)), ((21139/200000),(201211/500000)), ((464897/1000000),(881577/1000000)), ((606061/1000000),(907/1000)), ((21139/200000),(881577/1000000)), ((606061/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((14051/31250),(881851/1000000)), ((61207/250000),(683183/1000000)), ((39739/200000),(645551/1000000)), ((77367/250000),(823157/1000000)), ((207039/250000),(1)), ((119863/1000000),(269209/500000))]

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
   Bracket.fact (2,4,8) true, Bracket.fact (1,4,8) false, Bracket.fact (4,7,9) true,
   Bracket.fact (5,7,9) false, Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false,
   Bracket.fact (1,3,8) true, Bracket.fact (4,8,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (4,8,9),false,(68280458587/100000000000)⟩, ⟨areaIndex (4,5,9),false,(411279987123/500000000000)⟩, ⟨areaIndex (2,5,7),false,(734563727151/1000000000000)⟩,
   ⟨areaIndex (1,4,9),false,(178861/200000)⟩, ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (1,3,4),false,(178861/200000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩,
   ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,3,4),false,(82874830239/100000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(279/1000)⟩,
   ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(279/1000)⟩,
   ⟨areaIndex (3,8,9),true,(279/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(279/1000)⟩, ⟨areaIndex (2,4,9),true,(279/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(279/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,5,9),true,(7656407049/25000000000)⟩,
   ⟨areaIndex (1,4,9),true,(347/500)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(606061/1000000)⟩, ⟨areaIndex (1,3,4),true,(279/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,7),true,(279/1000)⟩, ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,1,9),true,(24816315657/250000000000)⟩, ⟨areaIndex (0,1,8),true,(93/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(21139/200000)⟩, ⟨areaIndex (0,1,3),true,(17125169761/100000000000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,8,9) true false
      [((1),[10, 13]), ((-1),[10]), ((-1),[4, 13]), ((-1),[11, 12]), ((1),[4, 11]), ((1),[12])] (68280458587/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (411279987123/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,7) false false
      [((1),[2, 9]), ((1),[5, 8]), ((-1),[2, 5])] (734563727151/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,5,9) false true
      [((-1),[1, 13]), ((-1),[5, 12]), ((1),[1, 5])] (7656407049/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (606061/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,9) true true
      [((-1),[1, 13]), ((1),[0, 1]), ((-1),[0, 12])] (24816315657/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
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

def relation1 : Relation := .fan (1,4,9) 8

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨0,3,4,8,9⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨4,0,1,8,9⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨8,0,3,4,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨9,0,4,7,8⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨9,1,4,5,7⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .six 1 3 4 5 7 9

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 1 4 0 3 8 9

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 4 9 0 1 3 7

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 4 9 0 1 3 8

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 7 8 0 1 4 9

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .affine (0,4,7,8)

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .affine (1,3,7,9)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (1,4,7,8)

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .affine (4,5,7,9)

def clause17 : Clause := [(relation17.index facts false).getD []]

def terms18 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause18 : Clause := [(terms18.index facts).getD []]

theorem clause18_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause18).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms18 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms18,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms19 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause19 : Clause := [(terms19.index facts).getD []]

theorem clause19_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause19).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms19 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms19,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms20 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,4,9)]), ((-1),[(4,5,9)])]

def clause20 : Clause := [(terms20.index facts).getD []]

theorem clause20_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause20).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms20 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms20,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms21 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

def clause21 : Clause := [(terms21.index facts).getD []]

theorem clause21_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause21).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms21 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms21,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms22 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms23 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms24 : SignedPoly := [((-10137/20000),[]), ((-1),[(0,4,9)]), ((-1),[(0,7,8)]), ((-1),[(7,8,9)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 0 9 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms25 : SignedPoly := [((-10137/20000),[]), ((-1),[(1,4,9)]), ((-1),[(1,7,8)]), ((-1),[(7,8,9)])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms25 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 1 9 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation26 : Relation := .fan (0,3,9) 7

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .fan (0,5,7) 8

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .fan (1,2,3) 7

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .fan (1,2,4) 8

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .fan (1,3,4) 8

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .plucker ⟨8,1,3,4,9⟩

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .plucker ⟨9,1,4,7,8⟩

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .six 1 3 4 7 8 9

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .affine (0,4,7,9)

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .affine (1,3,4,8)

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .affine (4,7,8,9)

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .six 0 8 1 2 3 5

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .six 1 4 0 7 8 9

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .fan (0,4,9) 7

def clause39 : Clause := [(relation39.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   clause18_holds S hbox hs,
   clause19_holds S hbox hs,
   clause20_holds S hbox hs,
   clause21_holds S hbox hs,
   clause22_holds S hs,
   clause23_holds S hs,
   clause24_holds S hs,
   clause25_holds S hs,
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[8, 44, 14],⟨areaIndex (0,8,9),false,(508137/1000000)⟩⟩, .regular ⟨.polynomial 1,[4, 35, 15],⟨areaIndex (1,8,9),false,(104461/200000)⟩⟩,
   .regular ⟨.polynomial 2,[49, 45, 48, 46, 12],⟨areaIndex (0,8,9),true,(109187/1000000)⟩⟩, .regular ⟨.polynomial 3,[39, 32, 38, 33, 10],⟨areaIndex (3,5,7),true,(34843/200000)⟩⟩,
   .regular ⟨.polynomial 4,[56, 18, 47, 38, 7],⟨areaIndex (0,4,8),true,(13143/125000)⟩⟩, .regular ⟨.polynomial 5,[35, 18, 29, 1, 7],⟨areaIndex (3,5,8),true,(109921/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[53, 20, 1, 24, 5],⟨areaIndex (3,4,8),true,(108793/1000000)⟩⟩, .regular ⟨.polynomial 7,[50, 18, 4, 22, 7],⟨areaIndex (0,7,9),true,(27349/250000)⟩⟩,
   .regular ⟨.polynomial 8,[41, 20, 40, 23, 9],⟨areaIndex (1,7,9),true,(11309/100000)⟩⟩, .regular ⟨.polynomial 9,[21, 46, 24, 45, 26, 44, 13],⟨areaIndex (4,5,7),true,(38447/250000)⟩⟩,
   .regular ⟨.polynomial 10,[57, 43, 28, 62, 56, 44, 16],⟨areaIndex (0,8,9),true,(134157/1000000)⟩⟩, .regular ⟨.polynomial 11,[64, 26, 46, 54, 61, 31, 14],⟨areaIndex (0,3,7),true,(99649/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(99649/1000000)⟩, ⟨areaIndex (0,8,9),true,(134157/1000000)⟩, ⟨areaIndex (4,5,7),true,(38447/250000)⟩,
   ⟨areaIndex (1,7,9),true,(11309/100000)⟩, ⟨areaIndex (0,7,9),true,(27349/250000)⟩, ⟨areaIndex (3,4,8),true,(108793/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(109921/1000000)⟩, ⟨areaIndex (0,4,8),true,(13143/125000)⟩, ⟨areaIndex (3,5,7),true,(34843/200000)⟩,
   ⟨areaIndex (0,8,9),true,(109187/1000000)⟩, ⟨areaIndex (1,8,9),false,(104461/200000)⟩, ⟨areaIndex (0,8,9),false,(508137/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[65, 26, 59, 45, 61, 32, 20],⟨areaIndex (1,3,8),true,(34361/250000)⟩⟩, .regular ⟨.polynomial 13,[65, 24, 46, 54, 61, 29, 21],⟨areaIndex (1,7,8),true,(23747/250000)⟩⟩,
   .regular ⟨.polynomial 14,[9, 55, 30],⟨areaIndex (0,4,7),true,(36393/125000)⟩⟩, .regular ⟨.polynomial 15,[50, 6, 34],⟨areaIndex (1,3,9),true,(29909/100000)⟩⟩,
   .regular ⟨.polynomial 16,[50, 2, 32],⟨areaIndex (1,4,7),true,(70247/250000)⟩⟩, .regular ⟨.polynomial 17,[7, 32, 29],⟨areaIndex (4,5,9),true,(84947/250000)⟩⟩,
   .regular ⟨.polynomial 18,[44],⟨areaIndex (2,4,5),false,(721/1000)⟩⟩, .regular ⟨.polynomial 19,[1],⟨areaIndex (2,5,9),false,(165053/250000)⟩⟩,
   .regular ⟨.polynomial 20,[40],⟨areaIndex (4,5,9),false,(787137/1000000)⟩⟩, .regular ⟨.polynomial 21,[43],⟨areaIndex (3,5,9),false,(787137/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[62],⟨areaIndex (1,2,5),true,(279/1000)⟩⟩, .regular ⟨.polynomial 23,[45],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(279/1000)⟩, ⟨areaIndex (3,5,9),false,(787137/1000000)⟩,
   ⟨areaIndex (4,5,9),false,(787137/1000000)⟩, ⟨areaIndex (2,5,9),false,(165053/250000)⟩, ⟨areaIndex (2,4,5),false,(721/1000)⟩,
   ⟨areaIndex (4,5,9),true,(84947/250000)⟩, ⟨areaIndex (1,4,7),true,(70247/250000)⟩, ⟨areaIndex (1,3,9),true,(29909/100000)⟩,
   ⟨areaIndex (0,4,7),true,(36393/125000)⟩, ⟨areaIndex (1,7,8),true,(23747/250000)⟩, ⟨areaIndex (1,3,8),true,(34361/250000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[34, 17, 19, 71, 78, 64, 63],⟨areaIndex (1,2,8),true,(13747/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[35, 18, 20, 72, 75, 60, 8],⟨areaIndex (1,7,8),true,(22819/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[36, 19, 21, 73, 74, 10, 59],⟨areaIndex (1,8,9),true,(47839/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,4, false⟩,[35, 42, 19, 12, 79, 30],⟨areaIndex (1,4,7),false,(677483/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[32, 47, 19, 63, 77, 75, 17],⟨areaIndex (0,7,8),true,(98437/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[1, 45, 3, 63, 80, 74, 71],⟨areaIndex (0,5,8),true,(29633/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,2,5, false⟩,[33, 45, 21, 13, 7, 11, 10],⟨areaIndex (2,5,7),false,(59791/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,4,9, false⟩,[34, 45, 4, 65, 34],⟨areaIndex (4,8,9),false,(609949/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[8, 28, 57, 61, 86, 85, 83],⟨areaIndex (0,1,7),true,(11707/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[9, 27, 57, 61, 87, 86, 84],⟨areaIndex (0,1,8),true,(101023/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[3, 47, 57, 58, 65, 56, 55],⟨areaIndex (3,4,8),true,(12193/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[4, 48, 58, 59, 65, 31],⟨areaIndex (3,5,8),true,(135043/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(135043/1000000)⟩, ⟨areaIndex (3,4,8),true,(12193/100000)⟩, ⟨areaIndex (0,1,8),true,(101023/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(11707/100000)⟩, ⟨areaIndex (4,8,9),false,(609949/1000000)⟩, ⟨areaIndex (2,5,7),false,(59791/100000)⟩,
   ⟨areaIndex (0,5,8),true,(29633/250000)⟩, ⟨areaIndex (0,7,8),true,(98437/1000000)⟩, ⟨areaIndex (1,4,7),false,(677483/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(47839/250000)⟩, ⟨areaIndex (1,7,8),true,(22819/200000)⟩, ⟨areaIndex (1,2,8),true,(13747/100000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[14, 48, 55, 32, 76, 13, 74],⟨areaIndex (1,2,7),true,(136951/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,0,9, false⟩,[5, 48, 52, 53, 80, 26],⟨areaIndex (0,7,9),true,(12627/100000)⟩⟩,
   .regular ⟨.polynomial 24,[9, 49],⟨areaIndex (0,4,9),true,(698287/1000000)⟩⟩, .regular ⟨.polynomial 25,[13, 50],⟨areaIndex (1,4,9),true,(142789/200000)⟩⟩,
   .regular ⟨.polynomial 26,[28, 2, 59],⟨areaIndex (0,3,9),true,(318919/1000000)⟩⟩, .regular ⟨.polynomial 27,[11, 12, 54],⟨areaIndex (0,5,7),true,(309969/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[5, 77, 71],⟨areaIndex (1,2,3),true,(322951/1000000)⟩⟩, .regular ⟨.polynomial 29,[18, 77, 70],⟨areaIndex (1,2,4),true,(32347/100000)⟩⟩,
   .regular ⟨.polynomial 30,[31, 78, 9],⟨areaIndex (1,3,4),true,(176187/500000)⟩⟩, .regular ⟨.polynomial 4,[97, 59, 6, 79, 48],⟨areaIndex (0,4,8),true,(105589/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[33, 60, 80, 64, 44],⟨areaIndex (3,4,8),true,(15387/125000)⟩⟩, .regular ⟨.polynomial 7,[8, 58, 36, 62, 15],⟨areaIndex (0,7,9),true,(31731/250000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(31731/250000)⟩, ⟨areaIndex (3,4,8),true,(15387/125000)⟩, ⟨areaIndex (0,4,8),true,(105589/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(176187/500000)⟩, ⟨areaIndex (1,2,4),true,(32347/100000)⟩, ⟨areaIndex (1,2,3),true,(322951/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(309969/1000000)⟩, ⟨areaIndex (0,3,9),true,(318919/1000000)⟩, ⟨areaIndex (1,4,9),true,(142789/200000)⟩,
   ⟨areaIndex (0,4,9),true,(698287/1000000)⟩, ⟨areaIndex (0,7,9),true,(12627/100000)⟩, ⟨areaIndex (1,2,7),true,(136951/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 32,[8, 59, 21, 63, 16],⟨areaIndex (1,7,9),true,(8627/62500)⟩⟩, .regular ⟨.polynomial 9,[61, 4, 64, 85, 31, 84, 53],⟨areaIndex (4,5,7),true,(21439/125000)⟩⟩,
   .regular ⟨.polynomial 33,[61, 5, 64, 85, 65, 37, 54],⟨areaIndex (4,7,8),true,(101571/1000000)⟩⟩, .regular ⟨.polynomial 10,[98, 11, 69, 103, 10, 85, 57],⟨areaIndex (0,8,9),true,(140383/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[105, 66, 99, 12, 18, 72, 60],⟨areaIndex (1,3,8),true,(351/2500)⟩⟩, .regular ⟨.polynomial 14,[7, 24, 2],⟨areaIndex (0,4,7),true,(305597/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[62, 6, 69],⟨areaIndex (0,4,7),false,(660213/1000000)⟩⟩, .regular ⟨.polynomial 35,[2, 89, 8],⟨areaIndex (1,3,4),true,(22281/62500)⟩⟩,
   .regular ⟨.polynomial 16,[90, 30, 5],⟨areaIndex (1,4,7),true,(154333/500000)⟩⟩, .regular ⟨.polynomial 17,[7, 72, 69],⟨areaIndex (4,5,9),true,(44689/125000)⟩⟩,
   .regular ⟨.polynomial 36,[7, 73, 69],⟨areaIndex (4,8,9),true,(287571/1000000)⟩⟩, .regular ⟨.polynomial 19,[1],⟨areaIndex (2,5,9),false,(80311/125000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(80311/125000)⟩, ⟨areaIndex (4,8,9),true,(287571/1000000)⟩, ⟨areaIndex (4,5,9),true,(44689/125000)⟩,
   ⟨areaIndex (1,4,7),true,(154333/500000)⟩, ⟨areaIndex (1,3,4),true,(22281/62500)⟩, ⟨areaIndex (0,4,7),false,(660213/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(305597/1000000)⟩, ⟨areaIndex (1,3,8),true,(351/2500)⟩, ⟨areaIndex (0,8,9),true,(140383/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(101571/1000000)⟩, ⟨areaIndex (4,5,7),true,(21439/125000)⟩, ⟨areaIndex (1,7,9),true,(8627/62500)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 22,[17],⟨areaIndex (1,2,5),true,(322951/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[71, 14, 15, 108, 28, 96, 4],⟨areaIndex (1,7,8),true,(15097/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,2, false⟩,[71, 26, 32, 109, 116, 19, 1],⟨areaIndex (1,2,8),true,(74133/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,9, false⟩,[8, 12, 34, 17, 111, 23, 14],⟨areaIndex (1,8,9),true,(197113/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,4, false⟩,[72, 79, 16, 10, 116, 67],⟨areaIndex (1,4,7),false,(659673/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[69, 84, 16, 100, 31, 112, 13],⟨areaIndex (0,7,8),true,(100319/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[1, 15, 4, 100, 117, 111, 24],⟨areaIndex (0,5,8),true,(30897/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,2,5, false⟩,[70, 82, 18, 10, 6, 48, 7],⟨areaIndex (2,5,7),false,(29267/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,1,9, true⟩,[71, 9, 4, 102, 71],⟨areaIndex (1,8,9),false,(256867/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,3,4, false⟩,[72, 10, 5, 103, 13, 89],⟨areaIndex (3,4,8),true,(24861/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,4,9, false⟩,[73, 11, 6, 104, 73],⟨areaIndex (4,8,9),false,(18881/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[3, 84, 94, 95, 101, 67],⟨areaIndex (3,5,8),true,(137943/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(137943/1000000)⟩, ⟨areaIndex (4,8,9),false,(18881/31250)⟩, ⟨areaIndex (3,4,8),true,(24861/200000)⟩,
   ⟨areaIndex (1,8,9),false,(256867/500000)⟩, ⟨areaIndex (2,5,7),false,(29267/50000)⟩, ⟨areaIndex (0,5,8),true,(30897/250000)⟩,
   ⟨areaIndex (0,7,8),true,(100319/1000000)⟩, ⟨areaIndex (1,4,7),false,(659673/1000000)⟩, ⟨areaIndex (1,8,9),true,(197113/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(74133/500000)⟩, ⟨areaIndex (1,7,8),true,(15097/125000)⟩, ⟨areaIndex (1,2,5),true,(322951/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,9), 7,1,2, false⟩,[51, 84, 87, 22, 28, 11, 110],⟨areaIndex (1,2,7),true,(73699/500000)⟩⟩, .regular ⟨.polynomial 24,[7, 84],⟨areaIndex (0,4,9),true,(700169/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[12, 85],⟨areaIndex (1,4,9),true,(360313/500000)⟩⟩, .regular ⟨.polynomial 27,[8, 9, 88],⟨areaIndex (0,5,7),true,(316907/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[3, 111, 105],⟨areaIndex (1,2,3),true,(166699/500000)⟩⟩, .regular ⟨.polynomial 29,[14, 111, 104],⟨areaIndex (1,2,4),true,(167133/500000)⟩⟩,
   .regular ⟨.polynomial 30,[25, 112, 8],⟨areaIndex (1,3,4),true,(71541/200000)⟩⟩, .regular ⟨.polynomial 4,[131, 20, 5, 113, 82],⟨areaIndex (0,4,8),true,(53399/500000)⟩⟩,
   .regular ⟨.polynomial 31,[27, 21, 114, 98, 11],⟨areaIndex (3,4,8),true,(129097/1000000)⟩⟩, .regular ⟨.polynomial 7,[7, 92, 29, 96, 10],⟨areaIndex (0,7,9),true,(129381/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[7, 93, 18, 97, 11],⟨areaIndex (1,7,9),true,(70631/500000)⟩⟩, .regular ⟨.polynomial 37,[6, 16, 113, 49, 22, 130, 88],⟨areaIndex (0,2,8),true,(142751/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(142751/1000000)⟩, ⟨areaIndex (1,7,9),true,(70631/500000)⟩, ⟨areaIndex (0,7,9),true,(129381/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(129097/1000000)⟩, ⟨areaIndex (0,4,8),true,(53399/500000)⟩, ⟨areaIndex (1,3,4),true,(71541/200000)⟩,
   ⟨areaIndex (1,2,4),true,(167133/500000)⟩, ⟨areaIndex (1,2,3),true,(166699/500000)⟩, ⟨areaIndex (0,5,7),true,(316907/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(360313/500000)⟩, ⟨areaIndex (0,4,9),true,(700169/1000000)⟩, ⟨areaIndex (1,2,7),true,(73699/500000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 9,[96, 5, 99, 120, 26, 119, 88],⟨areaIndex (4,5,7),true,(87279/500000)⟩⟩, .regular ⟨.polynomial 33,[96, 6, 26, 120, 100, 32, 89],⟨areaIndex (4,7,8),true,(51899/500000)⟩⟩,
   .regular ⟨.polynomial 38,[20, 11, 97, 138, 4, 120, 21],⟨areaIndex (0,8,9),true,(142729/1000000)⟩⟩, .regular ⟨.polynomial 12,[140, 28, 134, 12, 53, 107, 95],⟨areaIndex (1,3,8),true,(142773/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[8, 22, 2],⟨areaIndex (0,4,7),true,(62183/200000)⟩⟩, .regular ⟨.polynomial 34,[97, 7, 104],⟨areaIndex (0,4,7),false,(164439/250000)⟩⟩,
   .regular ⟨.polynomial 35,[2, 124, 9],⟨areaIndex (1,3,4),true,(36487/100000)⟩⟩, .regular ⟨.polynomial 16,[125, 29, 5],⟨areaIndex (1,4,7),true,(158787/500000)⟩⟩,
   .regular ⟨.polynomial 17,[7, 107, 104],⟨areaIndex (4,5,9),true,(180279/500000)⟩⟩, .regular ⟨.polynomial 36,[7, 108, 104],⟨areaIndex (4,8,9),true,(144899/500000)⟩⟩,
   .regular ⟨.polynomial 19,[1],⟨areaIndex (2,5,9),false,(319721/500000)⟩⟩, .regular ⟨.polynomial 22,[18],⟨areaIndex (1,2,5),true,(166699/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(166699/500000)⟩, ⟨areaIndex (2,5,9),false,(319721/500000)⟩, ⟨areaIndex (4,8,9),true,(144899/500000)⟩,
   ⟨areaIndex (4,5,9),true,(180279/500000)⟩, ⟨areaIndex (1,4,7),true,(158787/500000)⟩, ⟨areaIndex (1,3,4),true,(36487/100000)⟩,
   ⟨areaIndex (0,4,7),false,(164439/250000)⟩, ⟨areaIndex (0,4,7),true,(62183/200000)⟩, ⟨areaIndex (1,3,8),true,(142773/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(142729/1000000)⟩, ⟨areaIndex (4,7,8),true,(51899/500000)⟩, ⟨areaIndex (4,5,7),true,(87279/500000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[106, 15, 16, 143, 63, 131, 4],⟨areaIndex (1,7,8),true,(2439/20000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,2, false⟩,[106, 25, 30, 144, 151, 20, 1],⟨areaIndex (1,2,8),true,(76079/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,1,9, false⟩,[8, 12, 32, 18, 146, 23, 15],⟨areaIndex (1,8,9),true,(50213/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,4, false⟩,[107, 114, 17, 10, 151, 102],⟨areaIndex (1,4,7),false,(82147/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[107, 129, 135, 27, 66, 16, 147],⟨areaIndex (0,7,8),true,(50371/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[1, 15, 4, 135, 152, 146, 25],⟨areaIndex (0,5,8),true,(62343/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,2,5, false⟩,[105, 117, 19, 10, 6, 83, 7],⟨areaIndex (2,5,7),false,(58239/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,1,9, true⟩,[106, 9, 4, 137, 106],⟨areaIndex (1,8,9),false,(511507/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,4,9, false⟩,[107, 10, 5, 138, 107],⟨areaIndex (4,8,9),false,(600453/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[2, 118, 128, 129, 135, 101],⟨areaIndex (3,5,8),true,(69321/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,1,2, false⟩,[85, 118, 121, 21, 28, 10, 144],⟨areaIndex (1,2,7),true,(37477/250000)⟩⟩, .regular ⟨.polynomial 24,[6, 118],⟨areaIndex (0,4,9),true,(43787/62500)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(43787/62500)⟩, ⟨areaIndex (1,2,7),true,(37477/250000)⟩, ⟨areaIndex (3,5,8),true,(69321/500000)⟩,
   ⟨areaIndex (4,8,9),false,(600453/1000000)⟩, ⟨areaIndex (1,8,9),false,(511507/1000000)⟩, ⟨areaIndex (2,5,7),false,(58239/100000)⟩,
   ⟨areaIndex (0,5,8),true,(62343/500000)⟩, ⟨areaIndex (0,7,8),true,(50371/500000)⟩, ⟨areaIndex (1,4,7),false,(82147/125000)⟩,
   ⟨areaIndex (1,8,9),true,(50213/250000)⟩, ⟨areaIndex (1,2,8),true,(76079/500000)⟩, ⟨areaIndex (1,7,8),true,(2439/20000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 25,[11, 119],⟨areaIndex (1,4,9),true,(3609/5000)⟩⟩, .regular ⟨.polynomial 27,[7, 8, 122],⟨areaIndex (0,5,7),true,(79607/250000)⟩⟩,
   .regular ⟨.polynomial 28,[3, 145, 139],⟨areaIndex (1,2,3),true,(83977/250000)⟩⟩, .regular ⟨.polynomial 29,[13, 145, 138],⟨areaIndex (1,2,4),true,(169079/500000)⟩⟩,
   .regular ⟨.polynomial 4,[164, 18, 4, 146, 115],⟨areaIndex (0,4,8),true,(21421/200000)⟩⟩, .regular ⟨.polynomial 31,[25, 19, 147, 131, 9],⟨areaIndex (3,4,8),true,(26323/200000)⟩⟩,
   .regular ⟨.polynomial 7,[6, 125, 27, 129, 9],⟨areaIndex (0,7,9),true,(16327/125000)⟩⟩, .regular ⟨.polynomial 32,[6, 126, 16, 130, 10],⟨areaIndex (1,7,9),true,(142903/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[5, 14, 146, 82, 20, 163, 121],⟨areaIndex (0,2,8),true,(72209/500000)⟩⟩, .regular ⟨.polynomial 9,[129, 26, 132, 153, 24, 152, 121],⟨areaIndex (4,5,7),true,(175907/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[129, 27, 24, 153, 133, 30, 122],⟨areaIndex (4,7,8),true,(13169/125000)⟩⟩, .regular ⟨.polynomial 38,[18, 10, 130, 171, 4, 153, 19],⟨areaIndex (0,8,9),true,(14409/100000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(14409/100000)⟩, ⟨areaIndex (4,7,8),true,(13169/125000)⟩, ⟨areaIndex (4,5,7),true,(175907/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(72209/500000)⟩, ⟨areaIndex (1,7,9),true,(142903/1000000)⟩, ⟨areaIndex (0,7,9),true,(16327/125000)⟩,
   ⟨areaIndex (3,4,8),true,(26323/200000)⟩, ⟨areaIndex (0,4,8),true,(21421/200000)⟩, ⟨areaIndex (1,2,4),true,(169079/500000)⟩,
   ⟨areaIndex (1,2,3),true,(83977/250000)⟩, ⟨areaIndex (0,5,7),true,(79607/250000)⟩, ⟨areaIndex (1,4,9),true,(3609/5000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 12,[173, 26, 167, 11, 86, 140, 128],⟨areaIndex (1,3,8),true,(143331/1000000)⟩⟩, .regular ⟨.polynomial 14,[8, 20, 2],⟨areaIndex (0,4,7),true,(313199/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[130, 7, 137],⟨areaIndex (0,4,7),false,(656521/1000000)⟩⟩, .regular ⟨.polynomial 35,[2, 157, 9],⟨areaIndex (1,3,4),true,(183973/500000)⟩⟩,
   .regular ⟨.polynomial 16,[158, 27, 5],⟨areaIndex (1,4,7),true,(160151/500000)⟩⟩, .regular ⟨.polynomial 17,[7, 140, 137],⟨areaIndex (4,5,9),true,(361907/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[7, 141, 137],⟨areaIndex (4,8,9),true,(36419/125000)⟩⟩, .regular ⟨.polynomial 19,[1],⟨areaIndex (2,5,9),false,(638093/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[17],⟨areaIndex (1,2,5),true,(83977/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[139, 15, 16, 176, 96, 164, 4],⟨areaIndex (1,7,8),true,(122329/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,2, false⟩,[139, 24, 28, 177, 184, 19, 1],⟨areaIndex (1,2,8),true,(76539/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,9, false⟩,[8, 12, 30, 18, 179, 22, 15],⟨areaIndex (1,8,9),true,(201911/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(201911/1000000)⟩, ⟨areaIndex (1,2,8),true,(76539/500000)⟩, ⟨areaIndex (1,7,8),true,(122329/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(83977/250000)⟩, ⟨areaIndex (2,5,9),false,(638093/1000000)⟩, ⟨areaIndex (4,8,9),true,(36419/125000)⟩,
   ⟨areaIndex (4,5,9),true,(361907/1000000)⟩, ⟨areaIndex (1,4,7),true,(160151/500000)⟩, ⟨areaIndex (1,3,4),true,(183973/500000)⟩,
   ⟨areaIndex (0,4,7),false,(656521/1000000)⟩, ⟨areaIndex (0,4,7),true,(313199/1000000)⟩, ⟨areaIndex (1,3,8),true,(143331/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,4), 7,1,4, false⟩,[140, 147, 17, 10, 184, 135],⟨areaIndex (1,4,7),false,(327961/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[140, 162, 168, 26, 99, 16, 180],⟨areaIndex (0,7,8),true,(20193/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[1, 15, 4, 168, 185, 179, 24],⟨areaIndex (0,5,8),true,(62481/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,2,5, false⟩,[138, 150, 19, 10, 6, 116, 7],⟨areaIndex (2,5,7),false,(581397/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,1,9, true⟩,[139, 9, 4, 170, 139],⟨areaIndex (1,8,9),false,(509953/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,4,9, false⟩,[140, 10, 5, 171, 140],⟨areaIndex (4,8,9),false,(299697/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[2, 151, 161, 162, 168, 134],⟨areaIndex (3,5,8),true,(138879/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,1,2, false⟩,[118, 151, 154, 21, 27, 10, 177],⟨areaIndex (1,2,7),true,(18833/125000)⟩⟩,
   .regular ⟨.polynomial 24,[6, 151],⟨areaIndex (0,4,9),true,(140163/200000)⟩⟩, .regular ⟨.polynomial 25,[11, 152],⟨areaIndex (1,4,9),true,(722179/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[7, 8, 155],⟨areaIndex (0,5,7),true,(318927/1000000)⟩⟩, .regular ⟨.polynomial 28,[3, 178, 172],⟨areaIndex (1,2,3),true,(42083/125000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(42083/125000)⟩, ⟨areaIndex (0,5,7),true,(318927/1000000)⟩, ⟨areaIndex (1,4,9),true,(722179/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(140163/200000)⟩, ⟨areaIndex (1,2,7),true,(18833/125000)⟩, ⟨areaIndex (3,5,8),true,(138879/1000000)⟩,
   ⟨areaIndex (4,8,9),false,(299697/500000)⟩, ⟨areaIndex (1,8,9),false,(509953/1000000)⟩, ⟨areaIndex (2,5,7),false,(581397/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(62481/500000)⟩, ⟨areaIndex (0,7,8),true,(20193/200000)⟩, ⟨areaIndex (1,4,7),false,(327961/500000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 29,[13, 178, 171],⟨areaIndex (1,2,4),true,(169539/500000)⟩⟩, .regular ⟨.polynomial 4,[197, 18, 4, 179, 148],⟨areaIndex (0,4,8),true,(6707/62500)⟩⟩,
   .regular ⟨.polynomial 31,[25, 19, 180, 164, 9],⟨areaIndex (3,4,8),true,(13277/100000)⟩⟩, .regular ⟨.polynomial 7,[6, 158, 27, 162, 9],⟨areaIndex (0,7,9),true,(32773/250000)⟩⟩,
   .regular ⟨.polynomial 32,[6, 159, 16, 163, 10],⟨areaIndex (1,7,9),true,(71689/500000)⟩⟩, .regular ⟨.polynomial 37,[5, 14, 179, 115, 20, 196, 154],⟨areaIndex (0,2,8),true,(144843/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[162, 26, 165, 186, 24, 185, 154],⟨areaIndex (4,5,7),true,(44123/250000)⟩⟩, .regular ⟨.polynomial 33,[162, 27, 24, 186, 166, 30, 155],⟨areaIndex (4,7,8),true,(53019/500000)⟩⟩,
   .regular ⟨.polynomial 38,[18, 10, 163, 204, 4, 186, 19],⟨areaIndex (0,8,9),true,(4523/31250)⟩⟩, .regular ⟨.polynomial 12,[206, 26, 200, 11, 119, 173, 161],⟨areaIndex (1,3,8),true,(143673/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[8, 20, 2],⟨areaIndex (0,4,7),true,(62863/200000)⟩⟩, .regular ⟨.polynomial 34,[163, 7, 170],⟨areaIndex (0,4,7),false,(131209/200000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,4,7),false,(131209/200000)⟩, ⟨areaIndex (0,4,7),true,(62863/200000)⟩, ⟨areaIndex (1,3,8),true,(143673/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(4523/31250)⟩, ⟨areaIndex (4,7,8),true,(53019/500000)⟩, ⟨areaIndex (4,5,7),true,(44123/250000)⟩,
   ⟨areaIndex (0,2,8),true,(144843/1000000)⟩, ⟨areaIndex (1,7,9),true,(71689/500000)⟩, ⟨areaIndex (0,7,9),true,(32773/250000)⟩,
   ⟨areaIndex (3,4,8),true,(13277/100000)⟩, ⟨areaIndex (0,4,8),true,(6707/62500)⟩, ⟨areaIndex (1,2,4),true,(169539/500000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 35,[2, 190, 9],⟨areaIndex (1,3,4),true,(369443/1000000)⟩⟩, .regular ⟨.polynomial 16,[191, 27, 5],⟨areaIndex (1,4,7),true,(321367/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[7, 173, 170],⟨areaIndex (4,5,9),true,(90623/250000)⟩⟩, .regular ⟨.polynomial 36,[7, 174, 170],⟨areaIndex (4,8,9),true,(146019/500000)⟩⟩,
   .regular ⟨.polynomial 19,[1],⟨areaIndex (2,5,9),false,(159377/250000)⟩⟩, .regular ⟨.polynomial 22,[17],⟨areaIndex (1,2,5),true,(42083/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[172, 15, 16, 209, 129, 197, 4],⟨areaIndex (1,7,8),true,(61241/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,2, false⟩,[172, 24, 28, 210, 217, 19, 1],⟨areaIndex (1,2,8),true,(76671/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,1,9, false⟩,[8, 12, 30, 18, 212, 22, 15],⟨areaIndex (1,8,9),true,(202347/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,4, false⟩,[173, 180, 17, 10, 217, 168],⟨areaIndex (1,4,7),false,(327719/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[173, 195, 201, 26, 132, 16, 213],⟨areaIndex (0,7,8),true,(50511/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[1, 15, 4, 201, 218, 212, 24],⟨areaIndex (0,5,8),true,(1954/15625)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(1954/15625)⟩, ⟨areaIndex (0,7,8),true,(50511/500000)⟩, ⟨areaIndex (1,4,7),false,(327719/500000)⟩,
   ⟨areaIndex (1,8,9),true,(202347/1000000)⟩, ⟨areaIndex (1,2,8),true,(76671/500000)⟩, ⟨areaIndex (1,7,8),true,(61241/500000)⟩,
   ⟨areaIndex (1,2,5),true,(42083/125000)⟩, ⟨areaIndex (2,5,9),false,(159377/250000)⟩, ⟨areaIndex (4,8,9),true,(146019/500000)⟩,
   ⟨areaIndex (4,5,9),true,(90623/250000)⟩, ⟨areaIndex (1,4,7),true,(321367/1000000)⟩, ⟨areaIndex (1,3,4),true,(369443/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,4), 7,2,5, false⟩,[171, 183, 19, 10, 6, 149, 7],⟨areaIndex (2,5,7),false,(58101/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,1,9, true⟩,[172, 9, 4, 203, 172],⟨areaIndex (1,8,9),false,(509267/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,4,9, false⟩,[173, 10, 5, 204, 173],⟨areaIndex (4,8,9),false,(299479/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[2, 184, 194, 195, 201, 167],⟨areaIndex (3,5,8),true,(138971/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,1,2, false⟩,[151, 184, 187, 21, 27, 10, 210],⟨areaIndex (1,2,7),true,(75431/500000)⟩⟩, .regular ⟨.polynomial 24,[6, 184],⟨areaIndex (0,4,9),true,(87609/125000)⟩⟩,
   .regular ⟨.polynomial 25,[11, 185],⟨areaIndex (1,4,9),true,(180583/250000)⟩⟩, .regular ⟨.polynomial 27,[7, 8, 188],⟨areaIndex (0,5,7),true,(159539/500000)⟩⟩,
   .regular ⟨.polynomial 28,[3, 211, 205],⟨areaIndex (1,2,3),true,(168431/500000)⟩⟩, .regular ⟨.polynomial 29,[13, 211, 204],⟨areaIndex (1,2,4),true,(169671/500000)⟩⟩,
   .regular ⟨.polynomial 4,[230, 18, 4, 212, 181],⟨areaIndex (0,4,8),true,(107399/1000000)⟩⟩, .regular ⟨.polynomial 31,[25, 19, 213, 197, 9],⟨areaIndex (3,4,8),true,(66669/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(66669/500000)⟩, ⟨areaIndex (0,4,8),true,(107399/1000000)⟩, ⟨areaIndex (1,2,4),true,(169671/500000)⟩,
   ⟨areaIndex (1,2,3),true,(168431/500000)⟩, ⟨areaIndex (0,5,7),true,(159539/500000)⟩, ⟨areaIndex (1,4,9),true,(180583/250000)⟩,
   ⟨areaIndex (0,4,9),true,(87609/125000)⟩, ⟨areaIndex (1,2,7),true,(75431/500000)⟩, ⟨areaIndex (3,5,8),true,(138971/1000000)⟩,
   ⟨areaIndex (4,8,9),false,(299479/500000)⟩, ⟨areaIndex (1,8,9),false,(509267/1000000)⟩, ⟨areaIndex (2,5,7),false,(58101/100000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 7,[6, 191, 27, 195, 9],⟨areaIndex (0,7,9),true,(131297/1000000)⟩⟩, .regular ⟨.polynomial 32,[6, 192, 16, 196, 10],⟨areaIndex (1,7,9),true,(71787/500000)⟩⟩,
   .regular ⟨.polynomial 37,[5, 14, 212, 148, 20, 229, 187],⟨areaIndex (0,2,8),true,(144971/1000000)⟩⟩, .regular ⟨.polynomial 9,[195, 26, 198, 219, 24, 218, 187],⟨areaIndex (4,5,7),true,(176767/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[195, 27, 24, 219, 199, 30, 188],⟨areaIndex (4,7,8),true,(106371/1000000)⟩⟩, .regular ⟨.polynomial 38,[18, 10, 196, 237, 4, 219, 19],⟨areaIndex (0,8,9),true,(144959/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[239, 26, 233, 11, 152, 206, 194],⟨areaIndex (1,3,8),true,(143823/1000000)⟩⟩, .regular ⟨.polynomial 14,[8, 20, 2],⟨areaIndex (0,4,7),true,(39349/125000)⟩⟩,
   .regular ⟨.polynomial 34,[196, 7, 203],⟨areaIndex (0,4,7),false,(4099/6250)⟩⟩, .regular ⟨.polynomial 35,[2, 223, 9],⟨areaIndex (1,3,4),true,(370161/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[224, 27, 5],⟨areaIndex (1,4,7),true,(321853/1000000)⟩⟩, .regular ⟨.polynomial 17,[7, 206, 203],⟨areaIndex (4,5,9),true,(362767/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(362767/1000000)⟩, ⟨areaIndex (1,4,7),true,(321853/1000000)⟩, ⟨areaIndex (1,3,4),true,(370161/1000000)⟩,
   ⟨areaIndex (0,4,7),false,(4099/6250)⟩, ⟨areaIndex (0,4,7),true,(39349/125000)⟩, ⟨areaIndex (1,3,8),true,(143823/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(144959/1000000)⟩, ⟨areaIndex (4,7,8),true,(106371/1000000)⟩, ⟨areaIndex (4,5,7),true,(176767/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(144971/1000000)⟩, ⟨areaIndex (1,7,9),true,(71787/500000)⟩, ⟨areaIndex (0,7,9),true,(131297/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 36,[7, 207, 203],⟨areaIndex (4,8,9),true,(292371/1000000)⟩⟩, .regular ⟨.polynomial 19,[1],⟨areaIndex (2,5,9),false,(637233/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[17],⟨areaIndex (1,2,5),true,(168431/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[205, 15, 16, 242, 162, 230, 4],⟨areaIndex (1,7,8),true,(122553/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,2, false⟩,[205, 24, 28, 243, 250, 19, 1],⟨areaIndex (1,2,8),true,(153417/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,9, false⟩,[8, 12, 30, 18, 245, 22, 15],⟨areaIndex (1,8,9),true,(101247/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,4, false⟩,[206, 213, 17, 10, 250, 201],⟨areaIndex (1,4,7),false,(65523/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[206, 228, 234, 26, 165, 16, 246],⟨areaIndex (0,7,8),true,(101039/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[1, 15, 4, 234, 251, 245, 24],⟨areaIndex (0,5,8),true,(3909/31250)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,2,5, false⟩,[204, 216, 19, 10, 6, 182, 7],⟨areaIndex (2,5,7),false,(116169/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,1,9, true⟩,[205, 9, 4, 236, 205],⟨areaIndex (1,8,9),false,(254467/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,4,9, false⟩,[206, 10, 5, 237, 206],⟨areaIndex (4,8,9),false,(598811/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (4,8,9),false,(598811/1000000)⟩, ⟨areaIndex (1,8,9),false,(254467/500000)⟩, ⟨areaIndex (2,5,7),false,(116169/200000)⟩,
   ⟨areaIndex (0,5,8),true,(3909/31250)⟩, ⟨areaIndex (0,7,8),true,(101039/1000000)⟩, ⟨areaIndex (1,4,7),false,(65523/100000)⟩,
   ⟨areaIndex (1,8,9),true,(101247/500000)⟩, ⟨areaIndex (1,2,8),true,(153417/1000000)⟩, ⟨areaIndex (1,7,8),true,(122553/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(168431/500000)⟩, ⟨areaIndex (2,5,9),false,(637233/1000000)⟩, ⟨areaIndex (4,8,9),true,(292371/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[2, 217, 227, 228, 234, 200],⟨areaIndex (3,5,8),true,(139011/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,1,2, false⟩,[184, 217, 220, 21, 27, 10, 243],⟨areaIndex (1,2,7),true,(150917/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[6, 217],⟨areaIndex (0,4,9),true,(700889/1000000)⟩⟩, .regular ⟨.polynomial 25,[11, 218],⟨areaIndex (1,4,9),true,(722403/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[7, 8, 221],⟨areaIndex (0,5,7),true,(319127/1000000)⟩⟩, .regular ⟨.polynomial 28,[3, 244, 238],⟨areaIndex (1,2,3),true,(336917/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[13, 244, 237],⟨areaIndex (1,2,4),true,(339417/1000000)⟩⟩, .regular ⟨.polynomial 4,[263, 18, 4, 245, 214],⟨areaIndex (0,4,8),true,(1343/12500)⟩⟩,
   .regular ⟨.polynomial 31,[25, 19, 246, 230, 9],⟨areaIndex (3,4,8),true,(66803/500000)⟩⟩, .regular ⟨.polynomial 7,[6, 224, 27, 228, 9],⟨areaIndex (0,7,9),true,(65683/500000)⟩⟩,
   .regular ⟨.polynomial 32,[6, 225, 16, 229, 10],⟨areaIndex (1,7,9),true,(143643/1000000)⟩⟩, .regular ⟨.polynomial 37,[5, 14, 245, 181, 20, 262, 220],⟨areaIndex (0,2,8),true,(145007/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(145007/1000000)⟩, ⟨areaIndex (1,7,9),true,(143643/1000000)⟩, ⟨areaIndex (0,7,9),true,(65683/500000)⟩,
   ⟨areaIndex (3,4,8),true,(66803/500000)⟩, ⟨areaIndex (0,4,8),true,(1343/12500)⟩, ⟨areaIndex (1,2,4),true,(339417/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(336917/1000000)⟩, ⟨areaIndex (0,5,7),true,(319127/1000000)⟩, ⟨areaIndex (1,4,9),true,(722403/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(700889/1000000)⟩, ⟨areaIndex (1,2,7),true,(150917/1000000)⟩, ⟨areaIndex (3,5,8),true,(139011/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 9,[228, 26, 231, 252, 24, 251, 220],⟨areaIndex (4,5,7),true,(88449/500000)⟩⟩, .regular ⟨.polynomial 33,[228, 27, 24, 252, 232, 30, 221],⟨areaIndex (4,7,8),true,(10653/100000)⟩⟩,
   .regular ⟨.polynomial 38,[18, 10, 229, 270, 4, 252, 19],⟨areaIndex (0,8,9),true,(36261/250000)⟩⟩, .regular ⟨.polynomial 12,[272, 26, 266, 11, 185, 239, 227],⟨areaIndex (1,3,8),true,(28779/200000)⟩⟩,
   .regular ⟨.polynomial 14,[8, 20, 2],⟨areaIndex (0,4,7),true,(315009/1000000)⟩⟩, .regular ⟨.polynomial 34,[229, 7, 236],⟨areaIndex (0,4,7),false,(655771/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[2, 256, 9],⟨areaIndex (1,3,4),true,(370501/1000000)⟩⟩, .regular ⟨.polynomial 16,[257, 27, 5],⟨areaIndex (1,4,7),true,(322083/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[7, 239, 236],⟨areaIndex (4,5,9),true,(181449/500000)⟩⟩, .regular ⟨.polynomial 36,[7, 240, 236],⟨areaIndex (4,8,9),true,(29253/100000)⟩⟩,
   .regular ⟨.polynomial 19,[1],⟨areaIndex (2,5,9),false,(318551/500000)⟩⟩, .regular ⟨.polynomial 22,[17],⟨areaIndex (1,2,5),true,(336917/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(336917/1000000)⟩, ⟨areaIndex (2,5,9),false,(318551/500000)⟩, ⟨areaIndex (4,8,9),true,(29253/100000)⟩,
   ⟨areaIndex (4,5,9),true,(181449/500000)⟩, ⟨areaIndex (1,4,7),true,(322083/1000000)⟩, ⟨areaIndex (1,3,4),true,(370501/1000000)⟩,
   ⟨areaIndex (0,4,7),false,(655771/1000000)⟩, ⟨areaIndex (0,4,7),true,(315009/1000000)⟩, ⟨areaIndex (1,3,8),true,(28779/200000)⟩,
   ⟨areaIndex (0,8,9),true,(36261/250000)⟩, ⟨areaIndex (4,7,8),true,(10653/100000)⟩, ⟨areaIndex (4,5,7),true,(88449/500000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[238, 15, 16, 275, 195, 263, 4],⟨areaIndex (1,7,8),true,(122587/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,2, false⟩,[238, 24, 28, 276, 283, 19, 1],⟨areaIndex (1,2,8),true,(153439/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,1,9, false⟩,[8, 12, 30, 18, 278, 22, 15],⟨areaIndex (1,8,9),true,(101273/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,4, false⟩,[239, 246, 17, 10, 283, 234],⟨areaIndex (1,4,7),false,(655159/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[239, 261, 267, 26, 198, 16, 279],⟨areaIndex (0,7,8),true,(25261/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[1, 15, 4, 267, 284, 278, 24],⟨areaIndex (0,5,8),true,(62549/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,2,5, false⟩,[237, 249, 19, 10, 6, 215, 7],⟨areaIndex (2,5,7),false,(58077/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,1,9, true⟩,[238, 9, 4, 269, 238],⟨areaIndex (1,8,9),false,(20351/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,4,9, false⟩,[239, 10, 5, 270, 239],⟨areaIndex (4,8,9),false,(598759/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[2, 250, 260, 261, 267, 233],⟨areaIndex (3,5,8),true,(139029/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,1,2, false⟩,[217, 250, 253, 21, 27, 10, 276],⟨areaIndex (1,2,7),true,(37733/250000)⟩⟩, .regular ⟨.polynomial 24,[6, 250],⟨areaIndex (0,4,9),true,(350447/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(350447/500000)⟩, ⟨areaIndex (1,2,7),true,(37733/250000)⟩, ⟨areaIndex (3,5,8),true,(139029/1000000)⟩,
   ⟨areaIndex (4,8,9),false,(598759/1000000)⟩, ⟨areaIndex (1,8,9),false,(20351/40000)⟩, ⟨areaIndex (2,5,7),false,(58077/100000)⟩,
   ⟨areaIndex (0,5,8),true,(62549/500000)⟩, ⟨areaIndex (0,7,8),true,(25261/250000)⟩, ⟨areaIndex (1,4,7),false,(655159/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(101273/500000)⟩, ⟨areaIndex (1,2,8),true,(153439/1000000)⟩, ⟨areaIndex (1,7,8),true,(122587/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 25,[11, 251],⟨areaIndex (1,4,9),true,(722437/1000000)⟩⟩, .regular ⟨.polynomial 27,[7, 8, 254],⟨areaIndex (0,5,7),true,(159571/500000)⟩⟩,
   .regular ⟨.polynomial 28,[3, 277, 271],⟨areaIndex (1,2,3),true,(84233/250000)⟩⟩, .regular ⟨.polynomial 29,[13, 277, 270],⟨areaIndex (1,2,4),true,(339439/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[296, 18, 4, 278, 247],⟨areaIndex (0,4,8),true,(5373/50000)⟩⟩, .regular ⟨.polynomial 31,[25, 19, 279, 263, 9],⟨areaIndex (3,4,8),true,(66867/500000)⟩⟩,
   .regular ⟨.polynomial 7,[6, 257, 27, 261, 9],⟨areaIndex (0,7,9),true,(2053/15625)⟩⟩, .regular ⟨.polynomial 32,[6, 258, 16, 262, 10],⟨areaIndex (1,7,9),true,(143669/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[5, 14, 278, 214, 20, 295, 253],⟨areaIndex (0,2,8),true,(72509/500000)⟩⟩, .regular ⟨.polynomial 9,[261, 26, 264, 285, 24, 284, 253],⟨areaIndex (4,5,7),true,(553/3125)⟩⟩,
   .regular ⟨.polynomial 33,[261, 27, 24, 285, 265, 30, 254],⟨areaIndex (4,7,8),true,(21321/200000)⟩⟩, .regular ⟨.polynomial 38,[18, 10, 262, 303, 4, 285, 19],⟨areaIndex (0,8,9),true,(72537/500000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(72537/500000)⟩, ⟨areaIndex (4,7,8),true,(21321/200000)⟩, ⟨areaIndex (4,5,7),true,(553/3125)⟩,
   ⟨areaIndex (0,2,8),true,(72509/500000)⟩, ⟨areaIndex (1,7,9),true,(143669/1000000)⟩, ⟨areaIndex (0,7,9),true,(2053/15625)⟩,
   ⟨areaIndex (3,4,8),true,(66867/500000)⟩, ⟨areaIndex (0,4,8),true,(5373/50000)⟩, ⟨areaIndex (1,2,4),true,(339439/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(84233/250000)⟩, ⟨areaIndex (0,5,7),true,(159571/500000)⟩, ⟨areaIndex (1,4,9),true,(722437/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 12,[305, 26, 299, 11, 218, 272, 260],⟨areaIndex (1,3,8),true,(143929/1000000)⟩⟩, .regular ⟨.polynomial 14,[8, 20, 2],⟨areaIndex (0,4,7),true,(315109/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[262, 7, 269],⟨areaIndex (0,4,7),false,(131149/200000)⟩⟩, .regular ⟨.polynomial 35,[2, 289, 9],⟨areaIndex (1,3,4),true,(370663/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[290, 27, 5],⟨areaIndex (1,4,7),true,(20137/62500)⟩⟩, .regular ⟨.polynomial 17,[7, 272, 269],⟨areaIndex (4,5,9),true,(4537/12500)⟩⟩,
   .regular ⟨.polynomial 36,[7, 273, 269],⟨areaIndex (4,8,9),true,(58521/200000)⟩⟩, .regular ⟨.polynomial 22,[16],⟨areaIndex (1,2,5),true,(84233/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[270, 14, 15, 307, 227, 295, 3],⟨areaIndex (1,7,8),true,(122603/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,2, false⟩,[270, 23, 27, 308, 315, 18, 1],⟨areaIndex (1,2,8),true,(76723/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,1,9, false⟩,[7, 11, 29, 17, 310, 21, 14],⟨areaIndex (1,8,9),true,(101283/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,4, false⟩,[271, 278, 16, 9, 315, 266],⟨areaIndex (1,4,7),false,(655133/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (1,4,7),false,(655133/1000000)⟩, ⟨areaIndex (1,8,9),true,(101283/500000)⟩, ⟨areaIndex (1,2,8),true,(76723/500000)⟩,
   ⟨areaIndex (1,7,8),true,(122603/1000000)⟩, ⟨areaIndex (1,2,5),true,(84233/250000)⟩, ⟨areaIndex (4,8,9),true,(58521/200000)⟩,
   ⟨areaIndex (4,5,9),true,(4537/12500)⟩, ⟨areaIndex (1,4,7),true,(20137/62500)⟩, ⟨areaIndex (1,3,4),true,(370663/1000000)⟩,
   ⟨areaIndex (0,4,7),false,(131149/200000)⟩, ⟨areaIndex (0,4,7),true,(315109/1000000)⟩, ⟨areaIndex (1,3,8),true,(143929/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[271, 293, 299, 25, 230, 15, 311],⟨areaIndex (0,7,8),true,(20209/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[1, 14, 4, 299, 316, 310, 23],⟨areaIndex (0,5,8),true,(62551/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,1,9, true⟩,[269, 7, 3, 300, 269],⟨areaIndex (1,8,9),false,(5087/10000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,4,9, false⟩,[270, 8, 4, 301, 270],⟨areaIndex (4,8,9),false,(598739/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,1,2, false⟩,[247, 280, 283, 18, 24, 8, 306],⟨areaIndex (1,2,7),true,(150937/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,0,9, false⟩,[1, 280, 284, 18, 29, 17],⟨areaIndex (0,7,9),true,(131401/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[5, 281],⟨areaIndex (0,4,9),true,(140179/200000)⟩⟩, .regular ⟨.polynomial 25,[10, 282],⟨areaIndex (1,4,9),true,(722453/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[280, 2, 287],⟨areaIndex (0,4,7),false,(81967/125000)⟩⟩, .regular ⟨.polynomial 27,[7, 8, 286],⟨areaIndex (0,5,7),true,(319147/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[5, 309, 303],⟨areaIndex (1,2,3),true,(336937/1000000)⟩⟩, .regular ⟨.polynomial 29,[13, 309, 302],⟨areaIndex (1,2,4),true,(169723/500000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(169723/500000)⟩, ⟨areaIndex (1,2,3),true,(336937/1000000)⟩, ⟨areaIndex (0,5,7),true,(319147/1000000)⟩,
   ⟨areaIndex (0,4,7),false,(81967/125000)⟩, ⟨areaIndex (1,4,9),true,(722453/1000000)⟩, ⟨areaIndex (0,4,9),true,(140179/200000)⟩,
   ⟨areaIndex (0,7,9),true,(131401/1000000)⟩, ⟨areaIndex (1,2,7),true,(150937/1000000)⟩, ⟨areaIndex (4,8,9),false,(598739/1000000)⟩,
   ⟨areaIndex (1,8,9),false,(5087/10000)⟩, ⟨areaIndex (0,5,8),true,(62551/500000)⟩, ⟨areaIndex (0,7,8),true,(20209/200000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 4,[328, 17, 5, 310, 279],⟨areaIndex (0,4,8),true,(107469/1000000)⟩⟩, .regular ⟨.polynomial 31,[24, 18, 311, 295, 10],⟨areaIndex (3,4,8),true,(66897/500000)⟩⟩,
   .regular ⟨.polynomial 32,[6, 289, 15, 293, 10],⟨areaIndex (1,7,9),true,(143679/1000000)⟩⟩, .regular ⟨.polynomial 37,[4, 13, 309, 245, 19, 326, 284],⟨areaIndex (0,2,8),true,(145021/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[292, 24, 295, 316, 22, 315, 284],⟨areaIndex (4,5,7),true,(17699/100000)⟩⟩, .regular ⟨.polynomial 33,[292, 25, 22, 316, 296, 28, 285],⟨areaIndex (4,7,8),true,(106641/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[17, 10, 293, 334, 12, 316, 18],⟨areaIndex (0,8,9),true,(29017/200000)⟩⟩, .regular ⟨.polynomial 12,[336, 24, 330, 11, 249, 303, 291],⟨areaIndex (1,3,8),true,(71973/500000)⟩⟩,
   .regular ⟨.polynomial 14,[7, 19, 2],⟨areaIndex (0,4,7),true,(63031/200000)⟩⟩, .regular ⟨.polynomial 35,[1, 319, 7],⟨areaIndex (1,3,4),true,(18537/50000)⟩⟩,
   .regular ⟨.polynomial 16,[320, 25, 4],⟨areaIndex (1,4,7),true,(80561/250000)⟩⟩, .regular ⟨.polynomial 36,[5, 302, 298],⟨areaIndex (4,8,9),true,(292641/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(292641/1000000)⟩, ⟨areaIndex (1,4,7),true,(80561/250000)⟩, ⟨areaIndex (1,3,4),true,(18537/50000)⟩,
   ⟨areaIndex (0,4,7),true,(63031/200000)⟩, ⟨areaIndex (1,3,8),true,(71973/500000)⟩, ⟨areaIndex (0,8,9),true,(29017/200000)⟩,
   ⟨areaIndex (4,7,8),true,(106641/1000000)⟩, ⟨areaIndex (4,5,7),true,(17699/100000)⟩, ⟨areaIndex (0,2,8),true,(145021/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(143679/1000000)⟩, ⟨areaIndex (3,4,8),true,(66897/500000)⟩, ⟨areaIndex (0,4,8),true,(107469/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 22,[13],⟨areaIndex (1,2,5),true,(336937/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[299, 11, 12, 336, 256, 324, 2],⟨areaIndex (1,7,8),true,(122611/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,1,9, false⟩,[17, 8, 25, 13, 338, 18, 11],⟨areaIndex (1,8,9),true,(202573/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,4, false⟩,[299, 306, 21, 6, 343, 294],⟨areaIndex (1,4,7),false,(163781/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[299, 321, 327, 23, 258, 12, 339],⟨areaIndex (0,7,8),true,(50523/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[1, 11, 3, 327, 344, 338, 19],⟨areaIndex (0,5,8),true,(125103/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,4, true⟩,[297, 6, 3, 328, 346, 23],⟨areaIndex (0,4,8),true,(107473/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,4,9, false⟩,[298, 7, 4, 329, 298],⟨areaIndex (4,8,9),false,(149683/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,1,2, false⟩,[275, 308, 311, 15, 20, 7, 334],⟨areaIndex (1,2,7),true,(75469/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,0,9, false⟩,[1, 308, 312, 15, 26, 14],⟨areaIndex (0,7,9),true,(32851/250000)⟩⟩,
   .regular ⟨.polynomial 24,[5, 309],⟨areaIndex (0,4,9),true,(21903/31250)⟩⟩, .regular ⟨.polynomial 25,[9, 310],⟨areaIndex (1,4,9),true,(722461/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(722461/1000000)⟩, ⟨areaIndex (0,4,9),true,(21903/31250)⟩, ⟨areaIndex (0,7,9),true,(32851/250000)⟩,
   ⟨areaIndex (1,2,7),true,(75469/500000)⟩, ⟨areaIndex (4,8,9),false,(149683/250000)⟩, ⟨areaIndex (0,4,8),true,(107473/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(125103/1000000)⟩, ⟨areaIndex (0,7,8),true,(50523/500000)⟩, ⟨areaIndex (1,4,7),false,(163781/250000)⟩,
   ⟨areaIndex (1,8,9),true,(202573/1000000)⟩, ⟨areaIndex (1,7,8),true,(122611/1000000)⟩, ⟨areaIndex (1,2,5),true,(336937/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 39,[308, 2, 315],⟨areaIndex (0,4,7),false,(655733/1000000)⟩⟩, .regular ⟨.polynomial 27,[7, 8, 314],⟨areaIndex (0,5,7),true,(319149/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[5, 337, 331],⟨areaIndex (1,2,3),true,(168469/500000)⟩⟩, .regular ⟨.polynomial 32,[3, 314, 12, 318, 7],⟨areaIndex (1,7,9),true,(143683/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[315, 18, 16, 339, 319, 20, 308],⟨areaIndex (4,7,8),true,(53329/500000)⟩⟩, .regular ⟨.polynomial 38,[12, 5, 316, 357, 7, 339, 13],⟨areaIndex (0,8,9),true,(14509/100000)⟩⟩,
   .regular ⟨.polynomial 15,[341, 2, 325],⟨areaIndex (1,3,9),true,(329683/1000000)⟩⟩, .regular ⟨.polynomial 36,[2, 322, 318],⟨areaIndex (4,8,9),true,(146329/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,1,9, false⟩,[7, 3, 15, 13, 356, 8, 4],⟨areaIndex (1,8,9),true,(202577/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,4,9, false⟩,[312, 1, 0, 343, 312],⟨areaIndex (4,8,9),false,(74841/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,0,9, false⟩,[0, 321, 325, 5, 11, 4],⟨areaIndex (0,7,9),true,(65703/500000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(65703/500000)⟩, ⟨areaIndex (4,8,9),false,(74841/125000)⟩, ⟨areaIndex (1,8,9),true,(202577/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(146329/500000)⟩, ⟨areaIndex (1,3,9),true,(329683/1000000)⟩, ⟨areaIndex (0,8,9),true,(14509/100000)⟩,
   ⟨areaIndex (4,7,8),true,(53329/500000)⟩, ⟨areaIndex (1,7,9),true,(143683/1000000)⟩, ⟨areaIndex (1,2,3),true,(168469/500000)⟩,
   ⟨areaIndex (0,5,7),true,(319149/1000000)⟩, ⟨areaIndex (0,4,7),false,(655733/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(319149/1000000)⟩, ⟨areaIndex (0,7,9),true,(65703/500000)⟩, ⟨areaIndex (1,2,3),true,(168469/500000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(329683/1000000)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩]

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
  have hb23 := replay_sound hs hx hr hb22 steps22_checked
  have hb24 := replay_sound hs hx hr hb23 steps23_checked
  have hb25 := replay_sound hs hx hr hb24 steps24_checked
  have hb26 := replay_sound hs hx hr hb25 steps25_checked
  have hsub : exported.all (state25.contains) = true := by decide +kernel
  intro e he
  exact hb26 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmmmpmpmStage0
