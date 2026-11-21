module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage SE_HA/rpmmmpmm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RpmmmpmmStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(287923/1000000)), ((21139/200000),(186321/500000)), ((242373/500000),(881577/1000000)), ((83193/200000),(907/1000)), ((28237/200000),(293619/500000)), ((813863/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((431221/1000000),(907/1000)), ((85137/250000),(405577/500000)), ((215249/1000000),(645551/1000000)), ((466683/1000000),(827811/1000000)), ((71/100),(1)), ((119863/1000000),(275737/500000))]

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
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) true, Bracket.fact (0,4,7) false,
   Bracket.fact (0,4,8) false, Bracket.fact (2,4,7) false, Bracket.fact (2,4,8) true,
   Bracket.fact (1,4,8) false, Bracket.fact (4,7,9) false, Bracket.fact (1,3,7) true,
   Bracket.fact (1,3,8) true, Bracket.fact (1,4,7) false, Bracket.fact (4,8,9) true,
   Bracket.fact (5,7,9) false, Bracket.fact (0,3,8) true]

def seeds : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(814107/1000000)⟩, ⟨areaIndex (3,4,9),false,(347/500)⟩, ⟨areaIndex (2,3,4),false,(826863827/1000000000)⟩,
   ⟨areaIndex (1,4,9),false,(89005106213/100000000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,3,4),false,(17590848043/20000000000)⟩,
   ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,3,8),false,(322106170301/500000000000)⟩,
   ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,3,4),false,(83833183913/100000000000)⟩, ⟨areaIndex (0,2,4),false,(846296644443/1000000000000)⟩,
   ⟨areaIndex (0,1,3),false,(259308545717/500000000000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(93/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,7),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(279/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(13457899787/100000000000)⟩,
   ⟨areaIndex (1,3,9),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,3,4),true,(347/500)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩,
   ⟨areaIndex (0,4,9),true,(175403753931/500000000000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,8),true,(279/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(347/500)⟩,
   ⟨areaIndex (0,3,4),true,(347/500)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(385826886197/1000000000000)⟩,
   ⟨areaIndex (0,2,3),true,(65849315023/250000000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(10994893787/100000000000)⟩,
   ⟨areaIndex (0,1,3),true,(15115950089/100000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (814107/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (3,4,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.2
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (826863827/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (89005106213/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (17590848043/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,3,8) true false
      [((1),[11]), ((-1),[0]), ((-1),[3, 10]), ((1),[0, 10])] (322106170301/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (83833183913/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (846296644443/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (259308545717/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (13457899787/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,9) false true
      [((1),[4, 13]), ((-1),[0, 4]), ((-1),[12]), ((1),[0, 12])] (175403753931/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (385826886197/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (65849315023/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (10994893787/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (15115950089/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,3,4) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,3,5) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨1,2,3,4,9⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨3,0,1,4,7⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨3,0,2,4,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨3,0,2,5,7⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨3,0,4,5,8⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨3,0,4,7,8⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨3,0,5,7,8⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 0 3 1 2 4 8

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 0 4 3 5 7 8

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 1 4 0 3 5 8

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 4 7 2 3 5 9

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 4 9 0 3 7 8

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 5 7 0 3 4 8

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 7 8 0 3 4 5

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (0,3,4,8)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (0,3,5,7)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (0,3,7,8)

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .affine (0,4,7,8)

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .affine (0,5,7,8)

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .affine (1,2,4,8)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (1,3,7,8)

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .affine (2,3,7,8)

def clause25 : Clause := [(relation25.index facts false).getD []]

def terms26 : SignedPoly := [((1),[]), ((-1),[(0,1,3)]), ((-1),[(0,3,4)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms27 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms27,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms28 : SignedPoly := [((-1),[(0,3,9),(0,1,3)]), ((1023/1000),[(0,3,9)]), ((-1023/1000),[(1,3,9)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 9) (c := 2) (d := 1) (e := 0) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms29 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms30 : SignedPoly := [((1),[(1,2,4),(1,3,4)]), ((-20164/15625),[(1,2,4)]), ((20164/15625),[(1,2,3)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 1) (b := 2)
        (c := 9) (d := 3) (e := 4) (by decide +kernel)
      have he0 := UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (1,2,9) true hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((38/125) : ℝ)^2 ≤ sarea (W 1) (W 2) (W 9) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (2,3,9) false hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((38/125) : ℝ)^2 ≤ sarea (W 2) (W 9) (W 3) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (3,4,9) true hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((66/125) : ℝ)^2 ≤ sarea (W 9) (W 3) (W 4) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (38/125)) (v := (38/125))
        (w := (66/125)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation31 : Relation := .fan (1,2,4) 8

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .fan (1,3,8) 7

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .fan (3,4,9) 7

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .six 2 4 0 3 7 8

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .six 2 4 1 3 7 8

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .six 4 8 0 1 3 5

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .affine (3,4,7,9)

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .plucker ⟨3,1,2,4,9⟩

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .six 1 4 3 5 7 8

def clause39 : Clause := [(relation39.index facts true).getD []]

def terms40 : SignedPoly := [((-10137/20000),[]), ((1),[(0,3,4)]), ((1),[(3,7,8)]), ((1),[(4,7,8)])]

def clause40 : Clause := [(terms40.index facts).getD []]

theorem clause40_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause40).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms40 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 0 3 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms40,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms41 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,4)]), ((1),[(3,7,8)]), ((1),[(4,7,8)])]

def clause41 : Clause := [(terms41.index facts).getD []]

theorem clause41_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause41).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms41 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 1 3 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms41,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation42 : Relation := .fan (2,3,8) 7

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .plucker ⟨4,0,1,3,8⟩

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .six 1 4 0 2 3 8

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .fan (0,2,4) 8

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .six 0 3 1 4 5 8

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .affine (1,5,7,8)

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .six 7 9 0 2 3 4

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .affine (0,2,4,8)

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .fan (3,8,9) 7

def clause50 : Clause := [(relation50.index facts true).getD []]

def terms51 : SignedPoly := [((1),[]), ((-1),[(0,1,4)]), ((-1),[(1,3,4)])]

def clause51 : Clause := [(terms51.index facts).getD []]

theorem clause51_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause51).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms51 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms51,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   clause26_holds S hbox hs,
   clause27_holds S hbox hs,
   clause28_holds S hs,
   clause29_holds S hs,
   clause30_holds S hs,
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   clause40_holds S hs,
   clause41_holds S hs,
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   clause51_holds S hbox hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[10, 43, 23],⟨areaIndex (0,4,7),false,(163083/250000)⟩⟩, .regular ⟨.polynomial 1,[10, 44, 22],⟨areaIndex (0,5,7),false,(694137/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[54, 36, 51, 40, 14],⟨areaIndex (1,2,5),true,(141127/1000000)⟩⟩, .regular ⟨.polynomial 3,[40, 36, 39, 38, 6],⟨areaIndex (1,2,3),true,(101667/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[1, 32, 40, 33, 11],⟨areaIndex (2,5,9),true,(111911/1000000)⟩⟩, .regular ⟨.polynomial 5,[56, 28, 48, 40, 15],⟨areaIndex (1,3,7),true,(93757/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[54, 28, 51, 34, 8],⟨areaIndex (0,3,9),true,(166931/1000000)⟩⟩, .regular ⟨.polynomial 7,[55, 28, 50, 36, 16],⟨areaIndex (2,3,7),true,(101163/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[53, 28, 50, 32, 17],⟨areaIndex (3,4,8),true,(25703/250000)⟩⟩, .regular ⟨.polynomial 9,[54, 28, 52, 0, 17],⟨areaIndex (3,4,7),true,(115029/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[54, 29, 53, 30, 18],⟨areaIndex (3,5,7),true,(113613/1000000)⟩⟩, .regular ⟨.polynomial 11,[48, 53, 37, 62, 42, 59, 21],⟨areaIndex (1,2,8),true,(3471/25000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(3471/25000)⟩, ⟨areaIndex (3,5,7),true,(113613/1000000)⟩, ⟨areaIndex (3,4,7),true,(115029/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(25703/250000)⟩, ⟨areaIndex (2,3,7),true,(101163/1000000)⟩, ⟨areaIndex (0,3,9),true,(166931/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(93757/1000000)⟩, ⟨areaIndex (2,5,9),true,(111911/1000000)⟩, ⟨areaIndex (1,2,3),true,(101667/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(141127/1000000)⟩, ⟨areaIndex (0,5,7),false,(694137/1000000)⟩, ⟨areaIndex (0,4,7),false,(163083/250000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[1, 52, 25, 57, 31, 53, 11],⟨areaIndex (3,5,8),true,(32099/250000)⟩⟩, .regular ⟨.polynomial 13,[57, 44, 0, 63, 55, 45, 18],⟨areaIndex (0,5,8),true,(132121/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[43, 29, 9, 4, 42, 31, 14],⟨areaIndex (2,4,7),true,(21143/200000)⟩⟩, .regular ⟨.polynomial 15,[58, 29, 34, 54, 57, 30, 16],⟨areaIndex (0,7,8),true,(4843/50000)⟩⟩,
   .regular ⟨.polynomial 16,[61, 29, 56, 5, 58, 33, 14],⟨areaIndex (3,4,8),true,(145583/1000000)⟩⟩, .regular ⟨.polynomial 17,[62, 30, 41, 1, 58, 36, 26],⟨areaIndex (4,7,8),true,(93393/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[28, 58, 1],⟨areaIndex (0,3,8),false,(599749/1000000)⟩⟩, .regular ⟨.polynomial 19,[28, 62, 8],⟨areaIndex (0,5,7),false,(168381/250000)⟩⟩,
   .regular ⟨.polynomial 20,[63, 4, 39],⟨areaIndex (0,3,8),true,(14143/50000)⟩⟩, .regular ⟨.polynomial 21,[61, 5, 3],⟨areaIndex (0,4,7),true,(283253/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[8, 6, 35],⟨areaIndex (0,5,7),true,(321981/1000000)⟩⟩, .regular ⟨.polynomial 23,[11, 54, 49],⟨areaIndex (1,2,4),true,(8121/25000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(8121/25000)⟩, ⟨areaIndex (0,5,7),true,(321981/1000000)⟩, ⟨areaIndex (0,4,7),true,(283253/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(14143/50000)⟩, ⟨areaIndex (0,5,7),false,(168381/250000)⟩, ⟨areaIndex (0,3,8),false,(599749/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(93393/1000000)⟩, ⟨areaIndex (3,4,8),true,(145583/1000000)⟩, ⟨areaIndex (0,7,8),true,(4843/50000)⟩,
   ⟨areaIndex (2,4,7),true,(21143/200000)⟩, ⟨areaIndex (0,5,8),true,(132121/1000000)⟩, ⟨areaIndex (3,5,8),true,(32099/250000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[18, 54, 43],⟨areaIndex (1,3,8),true,(279757/1000000)⟩⟩, .regular ⟨.polynomial 25,[17, 50, 44],⟨areaIndex (2,3,8),true,(287163/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[71],⟨areaIndex (0,1,3),false,(153/500)⟩⟩, .regular ⟨.polynomial 27,[51],⟨areaIndex (3,5,9),false,(787137/1000000)⟩⟩,
   .support 28 ⟨areaIndex (0,3,9), areaIndex (0,1,3), areaIndex (1,3,9), (1023/1000)⟩ [21, 1] ⟨areaIndex (1,3,9),true,(58499/500000)⟩, .regular ⟨.polynomial 29,[56],⟨areaIndex (2,3,4),false,(721/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,1,3, false⟩,[40, 20, 8, 73, 81, 65],⟨areaIndex (1,3,7),true,(97729/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[41, 14, 71, 10, 83, 27, 7],⟨areaIndex (1,2,8),true,(86093/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,3, false⟩,[41, 21, 9, 75, 80, 61],⟨areaIndex (2,3,7),true,(26833/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[42, 20, 19, 12, 79, 61, 28],⟨areaIndex (2,8,9),true,(99077/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,3,4, false⟩,[15, 53, 18, 77, 79, 17],⟨areaIndex (3,4,7),true,(130189/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[15, 48, 19, 21, 80, 59, 0],⟨areaIndex (3,4,8),true,(183281/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(183281/1000000)⟩, ⟨areaIndex (3,4,7),true,(130189/1000000)⟩, ⟨areaIndex (2,8,9),true,(99077/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(26833/250000)⟩, ⟨areaIndex (1,2,8),true,(86093/500000)⟩, ⟨areaIndex (1,3,7),true,(97729/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(721/1000)⟩, ⟨areaIndex (1,3,9),true,(58499/500000)⟩, ⟨areaIndex (3,5,9),false,(787137/1000000)⟩,
   ⟨areaIndex (0,1,3),false,(153/500)⟩, ⟨areaIndex (2,3,8),true,(287163/1000000)⟩, ⟨areaIndex (1,3,8),true,(279757/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,4), 8,2,3, true⟩,[42, 62, 67, 4, 43, 6],⟨areaIndex (2,3,8),false,(631343/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,3, true⟩,[42, 1, 68, 12, 88, 47],⟨areaIndex (0,3,8),false,(543497/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,4, true⟩,[43, 2, 69, 13, 88, 83],⟨areaIndex (0,4,8),true,(24073/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[44, 3, 70, 14, 88, 83, 80],⟨areaIndex (0,5,8),true,(156547/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,1,3, true⟩,[45, 4, 71, 15, 45],⟨areaIndex (1,3,8),false,(301631/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,3,4, false⟩,[0, 60, 71, 10, 76, 5],⟨areaIndex (3,4,7),true,(3417/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,3,5, false⟩,[1, 61, 72, 11, 76, 29],⟨areaIndex (3,5,7),true,(31947/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[6, 62, 68, 10, 70, 67, 59],⟨areaIndex (4,5,7),true,(60199/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[45, 59, 62, 2, 18, 70, 10],⟨areaIndex (2,7,8),true,(24043/200000)⟩⟩, .support 30 ⟨areaIndex (1,2,4), areaIndex (1,3,4), areaIndex (1,2,3), (20164/15625)⟩ [21, 50] ⟨areaIndex (1,2,3),true,(25861/250000)⟩,
   .regular ⟨.polynomial 0,[56, 89, 4],⟨areaIndex (0,4,7),false,(152163/250000)⟩⟩, .regular ⟨.polynomial 31,[15, 78, 73],⟨areaIndex (1,2,4),true,(179093/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(179093/500000)⟩, ⟨areaIndex (0,4,7),false,(152163/250000)⟩, ⟨areaIndex (1,2,3),true,(25861/250000)⟩,
   ⟨areaIndex (2,7,8),true,(24043/200000)⟩, ⟨areaIndex (4,5,7),true,(60199/500000)⟩, ⟨areaIndex (3,5,7),true,(31947/250000)⟩,
   ⟨areaIndex (3,4,7),true,(3417/25000)⟩, ⟨areaIndex (1,3,8),false,(301631/500000)⟩, ⟨areaIndex (0,5,8),true,(156547/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(24073/250000)⟩, ⟨areaIndex (0,3,8),false,(543497/1000000)⟩, ⟨areaIndex (2,3,8),false,(631343/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 32,[17, 78, 67],⟨areaIndex (1,3,8),true,(283729/1000000)⟩⟩, .regular ⟨.polynomial 33,[7, 67, 64],⟨areaIndex (3,4,9),true,(8067/25000)⟩⟩,
   .regular ⟨.polynomial 2,[102, 84, 99, 4, 23],⟨areaIndex (1,2,5),true,(6059/25000)⟩⟩, .regular ⟨.polynomial 3,[3, 22, 87, 86, 54],⟨areaIndex (1,2,3),true,(59799/500000)⟩⟩,
   .regular ⟨.polynomial 4,[1, 80, 88, 81, 59],⟨areaIndex (2,5,9),true,(125477/1000000)⟩⟩, .regular ⟨.polynomial 5,[104, 11, 96, 88, 63],⟨areaIndex (1,3,7),true,(101633/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[102, 4, 99, 82, 24],⟨areaIndex (0,3,9),true,(207399/1000000)⟩⟩, .regular ⟨.polynomial 7,[103, 12, 98, 84, 64],⟨areaIndex (2,3,7),true,(55787/500000)⟩⟩,
   .regular ⟨.polynomial 9,[101, 75, 99, 20, 18],⟨areaIndex (3,4,7),true,(30023/200000)⟩⟩, .regular ⟨.polynomial 10,[101, 76, 100, 44, 19],⟨areaIndex (3,5,7),true,(140723/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[0, 19, 71, 103, 77, 99, 11],⟨areaIndex (3,5,8),true,(71257/500000)⟩⟩, .regular ⟨.polynomial 34,[102, 85, 78, 106, 38, 44, 29],⟨areaIndex (0,7,8),true,(25809/250000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(25809/250000)⟩, ⟨areaIndex (3,5,8),true,(71257/500000)⟩, ⟨areaIndex (3,5,7),true,(140723/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(30023/200000)⟩, ⟨areaIndex (2,3,7),true,(55787/500000)⟩, ⟨areaIndex (0,3,9),true,(207399/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(101633/1000000)⟩, ⟨areaIndex (2,5,9),true,(125477/1000000)⟩, ⟨areaIndex (1,2,3),true,(59799/500000)⟩,
   ⟨areaIndex (1,2,5),true,(6059/25000)⟩, ⟨areaIndex (3,4,9),true,(8067/25000)⟩, ⟨areaIndex (1,3,8),true,(283729/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 35,[6, 86, 79, 12, 11, 45, 30],⟨areaIndex (1,7,8),true,(6307/62500)⟩⟩, .regular ⟨.polynomial 14,[90, 76, 8, 4, 89, 17, 33],⟨areaIndex (2,4,7),true,(2403/20000)⟩⟩,
   .regular ⟨.polynomial 36,[113, 78, 106, 93, 111, 26, 66],⟨areaIndex (0,4,8),true,(48297/500000)⟩⟩, .regular ⟨.polynomial 17,[108, 76, 87, 3, 104, 82, 72],⟨areaIndex (4,7,8),true,(94067/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[73, 107, 6],⟨areaIndex (0,5,7),false,(323207/500000)⟩⟩, .regular ⟨.polynomial 20,[108, 5, 84],⟨areaIndex (0,3,8),true,(72309/250000)⟩⟩,
   .regular ⟨.polynomial 21,[3, 6, 2],⟨areaIndex (0,4,7),true,(293897/1000000)⟩⟩, .regular ⟨.polynomial 24,[13, 6, 86],⟨areaIndex (1,3,8),true,(59109/200000)⟩⟩,
   .regular ⟨.polynomial 25,[12, 23, 87],⟨areaIndex (2,3,8),true,(324789/1000000)⟩⟩, .regular ⟨.polynomial 37,[12, 87, 84],⟨areaIndex (3,4,9),true,(67223/200000)⟩⟩,
   .support 28 ⟨areaIndex (0,3,9), areaIndex (0,1,3), areaIndex (1,3,9), (1023/1000)⟩ [15, 43] ⟨areaIndex (1,3,9),true,(145361/1000000)⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,3, false⟩,[81, 14, 4, 114, 122, 106],⟨areaIndex (1,3,7),true,(20811/200000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(20811/200000)⟩, ⟨areaIndex (1,3,9),true,(145361/1000000)⟩, ⟨areaIndex (3,4,9),true,(67223/200000)⟩,
   ⟨areaIndex (2,3,8),true,(324789/1000000)⟩, ⟨areaIndex (1,3,8),true,(59109/200000)⟩, ⟨areaIndex (0,4,7),true,(293897/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(72309/250000)⟩, ⟨areaIndex (0,5,7),false,(323207/500000)⟩, ⟨areaIndex (4,7,8),true,(94067/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(48297/500000)⟩, ⟨areaIndex (2,4,7),true,(2403/20000)⟩, ⟨areaIndex (1,7,8),true,(6307/62500)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 7,1,4, false⟩,[82, 15, 5, 115, 122, 77],⟨areaIndex (1,4,7),false,(604789/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[83, 37, 10, 7, 125, 21, 25],⟨areaIndex (1,2,8),true,(187557/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[83, 15, 34, 8, 120, 102, 21],⟨areaIndex (2,8,9),true,(12959/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,3,5, false⟩,[37, 94, 15, 118, 119, 16],⟨areaIndex (3,5,7),true,(143139/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[11, 89, 16, 36, 121, 100, 19],⟨areaIndex (3,4,8),true,(96649/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,3, true⟩,[82, 0, 108, 9, 128, 87],⟨areaIndex (0,3,8),false,(133057/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,4, true⟩,[83, 1, 109, 10, 128, 123],⟨areaIndex (0,4,8),true,(12193/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[80, 94, 97, 22, 10, 105, 4],⟨areaIndex (2,7,8),true,(126369/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[6, 111, 106],⟨areaIndex (1,2,4),true,(373557/1000000)⟩⟩, .regular ⟨.polynomial 32,[9, 20, 100],⟨areaIndex (1,3,8),true,(297967/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[134, 116, 131, 30, 55],⟨areaIndex (1,2,5),true,(247269/1000000)⟩⟩, .regular ⟨.polynomial 3,[2, 12, 119, 118, 86],⟨areaIndex (1,2,3),true,(133523/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(133523/1000000)⟩, ⟨areaIndex (1,2,5),true,(247269/1000000)⟩, ⟨areaIndex (1,3,8),true,(297967/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(373557/1000000)⟩, ⟨areaIndex (2,7,8),true,(126369/1000000)⟩, ⟨areaIndex (0,4,8),true,(12193/125000)⟩,
   ⟨areaIndex (0,3,8),false,(133057/250000)⟩, ⟨areaIndex (3,4,8),true,(96649/500000)⟩, ⟨areaIndex (3,5,7),true,(143139/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(12959/125000)⟩, ⟨areaIndex (1,2,8),true,(187557/1000000)⟩, ⟨areaIndex (1,4,7),false,(604789/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 4,[1, 112, 120, 113, 91],⟨areaIndex (2,5,9),true,(25227/200000)⟩⟩, .regular ⟨.polynomial 7,[133, 9, 128, 114, 94],⟨areaIndex (2,3,7),true,(14521/125000)⟩⟩,
   .regular ⟨.polynomial 9,[131, 105, 129, 9, 8],⟨areaIndex (3,4,7),true,(155043/1000000)⟩⟩, .regular ⟨.polynomial 10,[131, 106, 130, 28, 9],⟨areaIndex (3,5,7),true,(14617/100000)⟩⟩,
   .regular ⟨.polynomial 38,[4, 18, 123, 116, 58],⟨areaIndex (1,3,9),true,(75881/500000)⟩⟩, .regular ⟨.polynomial 39,[1, 120, 102, 124, 108, 121, 16],⟨areaIndex (3,5,8),true,(149889/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[133, 116, 109, 137, 24, 28, 60],⟨areaIndex (0,7,8),true,(54981/500000)⟩⟩, .regular ⟨.polynomial 35,[19, 117, 110, 10, 9, 29, 61],⟨areaIndex (1,7,8),true,(5563/50000)⟩⟩,
   .regular ⟨.polynomial 14,[121, 107, 7, 5, 120, 48, 64],⟨areaIndex (2,4,7),true,(24213/200000)⟩⟩, .regular ⟨.polynomial 17,[138, 106, 117, 2, 134, 112, 102],⟨areaIndex (4,7,8),true,(94777/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[103, 137, 6],⟨areaIndex (0,5,7),false,(640967/1000000)⟩⟩, .regular ⟨.polynomial 20,[138, 4, 114],⟨areaIndex (0,3,8),true,(147981/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(147981/500000)⟩, ⟨areaIndex (0,5,7),false,(640967/1000000)⟩, ⟨areaIndex (4,7,8),true,(94777/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(24213/200000)⟩, ⟨areaIndex (1,7,8),true,(5563/50000)⟩, ⟨areaIndex (0,7,8),true,(54981/500000)⟩,
   ⟨areaIndex (3,5,8),true,(149889/1000000)⟩, ⟨areaIndex (1,3,9),true,(75881/500000)⟩, ⟨areaIndex (3,5,7),true,(14617/100000)⟩,
   ⟨areaIndex (3,4,7),true,(155043/1000000)⟩, ⟨areaIndex (2,3,7),true,(14521/125000)⟩, ⟨areaIndex (2,5,9),true,(25227/200000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 21,[17, 5, 2],⟨areaIndex (0,4,7),true,(302283/1000000)⟩⟩, .regular ⟨.polynomial 22,[57, 6, 110],⟨areaIndex (0,5,7),true,(359509/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[26, 6, 117],⟨areaIndex (1,3,8),true,(61663/200000)⟩⟩, .regular ⟨.polynomial 25,[13, 19, 118],⟨areaIndex (2,3,8),true,(335537/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[13, 118, 115],⟨areaIndex (3,4,9),true,(341043/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,3, false⟩,[111, 14, 4, 144, 152, 136],⟨areaIndex (1,3,7),true,(6559/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,1,4, false⟩,[112, 15, 5, 145, 152, 107],⟨areaIndex (1,4,7),false,(149743/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[113, 26, 24, 7, 155, 19, 22],⟨areaIndex (1,2,8),true,(196761/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,3, false⟩,[113, 16, 6, 147, 152, 133],⟨areaIndex (2,3,7),true,(4683/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[114, 15, 65, 9, 151, 133, 20],⟨areaIndex (2,8,9),true,(52071/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,3,5, false⟩,[28, 125, 15, 149, 150, 16],⟨areaIndex (3,5,7),true,(73729/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[12, 120, 16, 67, 152, 131, 20],⟨areaIndex (3,4,8),true,(97677/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(97677/500000)⟩, ⟨areaIndex (3,5,7),true,(73729/500000)⟩, ⟨areaIndex (2,8,9),true,(52071/500000)⟩,
   ⟨areaIndex (2,3,7),true,(4683/40000)⟩, ⟨areaIndex (1,2,8),true,(196761/1000000)⟩, ⟨areaIndex (1,4,7),false,(149743/250000)⟩,
   ⟨areaIndex (1,3,7),true,(6559/62500)⟩, ⟨areaIndex (3,4,9),true,(341043/1000000)⟩, ⟨areaIndex (2,3,8),true,(335537/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(61663/200000)⟩, ⟨areaIndex (0,5,7),true,(359509/1000000)⟩, ⟨areaIndex (0,4,7),true,(302283/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 8,0,3, true⟩,[113, 0, 139, 9, 159, 118],⟨areaIndex (0,3,8),false,(105983/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[110, 124, 127, 22, 9, 135, 3],⟨areaIndex (2,7,8),true,(12799/100000)⟩⟩,
   .regular ⟨.polynomial 40,[129, 16],⟨areaIndex (0,3,4),true,(694627/1000000)⟩⟩, .regular ⟨.polynomial 41,[130, 17],⟨areaIndex (1,3,4),true,(694627/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[8, 143, 138],⟨areaIndex (1,2,4),true,(382761/1000000)⟩⟩, .regular ⟨.polynomial 32,[11, 21, 132],⟨areaIndex (1,3,8),true,(77301/250000)⟩⟩,
   .regular ⟨.polynomial 42,[9, 4, 133],⟨areaIndex (2,3,8),true,(67613/200000)⟩⟩, .regular ⟨.polynomial 2,[167, 149, 164, 31, 88],⟨areaIndex (1,2,5),true,(125751/500000)⟩⟩,
   .regular ⟨.polynomial 3,[3, 27, 152, 4, 119],⟨areaIndex (1,2,3),true,(34461/250000)⟩⟩, .regular ⟨.polynomial 4,[1, 145, 153, 146, 124],⟨areaIndex (2,5,9),true,(63351/500000)⟩⟩,
   .regular ⟨.polynomial 5,[169, 31, 161, 6, 128],⟨areaIndex (1,3,7),true,(105013/1000000)⟩⟩, .regular ⟨.polynomial 7,[167, 12, 162, 148, 128],⟨areaIndex (2,3,7),true,(117461/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(117461/1000000)⟩, ⟨areaIndex (1,3,7),true,(105013/1000000)⟩, ⟨areaIndex (2,5,9),true,(63351/500000)⟩,
   ⟨areaIndex (1,2,3),true,(34461/250000)⟩, ⟨areaIndex (1,2,5),true,(125751/500000)⟩, ⟨areaIndex (2,3,8),true,(67613/200000)⟩,
   ⟨areaIndex (1,3,8),true,(77301/250000)⟩, ⟨areaIndex (1,2,4),true,(382761/1000000)⟩, ⟨areaIndex (1,3,4),true,(694627/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(694627/1000000)⟩, ⟨areaIndex (2,7,8),true,(12799/100000)⟩, ⟨areaIndex (0,3,8),false,(105983/200000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 9,[9, 139, 163, 12, 11],⟨areaIndex (3,4,7),true,(156191/1000000)⟩⟩, .regular ⟨.polynomial 10,[165, 140, 164, 31, 12],⟨areaIndex (3,5,7),true,(74051/500000)⟩⟩,
   .regular ⟨.polynomial 38,[5, 21, 10, 150, 92],⟨areaIndex (1,3,9),true,(387/2500)⟩⟩, .regular ⟨.polynomial 43,[173, 15, 12, 154, 128],⟨areaIndex (0,4,8),true,(24467/250000)⟩⟩,
   .regular ⟨.polynomial 44,[172, 155, 9, 174, 28, 11, 129],⟨areaIndex (0,2,8),true,(49727/250000)⟩⟩, .regular ⟨.polynomial 39,[3, 156, 138, 13, 144, 157, 22],⟨areaIndex (3,5,8),true,(75871/500000)⟩⟩,
   .regular ⟨.polynomial 34,[169, 152, 145, 173, 30, 33, 96],⟨areaIndex (0,7,8),true,(55729/500000)⟩⟩, .regular ⟨.polynomial 35,[8, 153, 146, 14, 13, 34, 97],⟨areaIndex (1,7,8),true,(28709/250000)⟩⟩,
   .regular ⟨.polynomial 14,[157, 143, 10, 7, 156, 84, 100],⟨areaIndex (2,4,7),true,(60681/500000)⟩⟩, .regular ⟨.polynomial 17,[18, 142, 153, 2, 170, 148, 138],⟨areaIndex (4,7,8),true,(47501/500000)⟩⟩,
   .regular ⟨.polynomial 19,[139, 173, 8],⟨areaIndex (0,5,7),false,(127807/200000)⟩⟩, .regular ⟨.polynomial 20,[174, 4, 150],⟨areaIndex (0,3,8),true,(148729/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(148729/500000)⟩, ⟨areaIndex (0,5,7),false,(127807/200000)⟩, ⟨areaIndex (4,7,8),true,(47501/500000)⟩,
   ⟨areaIndex (2,4,7),true,(60681/500000)⟩, ⟨areaIndex (1,7,8),true,(28709/250000)⟩, ⟨areaIndex (0,7,8),true,(55729/500000)⟩,
   ⟨areaIndex (3,5,8),true,(75871/500000)⟩, ⟨areaIndex (0,2,8),true,(49727/250000)⟩, ⟨areaIndex (0,4,8),true,(24467/250000)⟩,
   ⟨areaIndex (1,3,9),true,(387/2500)⟩, ⟨areaIndex (3,5,7),true,(74051/500000)⟩, ⟨areaIndex (3,4,7),true,(156191/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 21,[8, 5, 2],⟨areaIndex (0,4,7),true,(38041/125000)⟩⟩, .regular ⟨.polynomial 22,[93, 6, 146],⟨areaIndex (0,5,7),true,(72201/200000)⟩⟩,
   .regular ⟨.polynomial 24,[15, 6, 153],⟨areaIndex (1,3,8),true,(312849/1000000)⟩⟩, .regular ⟨.polynomial 25,[15, 25, 154],⟨areaIndex (2,3,8),true,(338451/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[15, 154, 151],⟨areaIndex (3,4,9),true,(342191/1000000)⟩⟩, .regular ⟨.polynomial 26,[26],⟨areaIndex (0,1,3),false,(305373/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,1,3, false⟩,[148, 17, 5, 181, 189, 26],⟨areaIndex (1,3,7),true,(5261/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,4, false⟩,[149, 18, 6, 182, 189, 144],⟨areaIndex (1,4,7),false,(597617/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[150, 32, 16, 8, 192, 23, 27],⟨areaIndex (1,2,8),true,(25131/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,3, false⟩,[150, 19, 7, 184, 189, 170],⟨areaIndex (2,3,7),true,(58827/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[151, 16, 102, 10, 188, 170, 24],⟨areaIndex (2,8,9),true,(10439/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,3,5, false⟩,[34, 162, 16, 186, 187, 17],⟨areaIndex (3,5,7),true,(148427/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(148427/1000000)⟩, ⟨areaIndex (2,8,9),true,(10439/100000)⟩, ⟨areaIndex (2,3,7),true,(58827/500000)⟩,
   ⟨areaIndex (1,2,8),true,(25131/125000)⟩, ⟨areaIndex (1,4,7),false,(597617/1000000)⟩, ⟨areaIndex (1,3,7),true,(5261/50000)⟩,
   ⟨areaIndex (0,1,3),false,(305373/1000000)⟩, ⟨areaIndex (3,4,9),true,(342191/1000000)⟩, ⟨areaIndex (2,3,8),true,(338451/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(312849/1000000)⟩, ⟨areaIndex (0,5,7),true,(72201/200000)⟩, ⟨areaIndex (0,4,7),true,(38041/125000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[13, 157, 17, 104, 33, 168, 23],⟨areaIndex (3,4,8),true,(49009/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,3, true⟩,[150, 0, 176, 10, 196, 155],⟨areaIndex (0,3,8),false,(132287/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,4, true⟩,[151, 1, 177, 11, 196, 35],⟨areaIndex (0,4,8),true,(97953/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[148, 162, 165, 26, 11, 173, 4],⟨areaIndex (2,7,8),true,(25691/200000)⟩⟩,
   .regular ⟨.polynomial 40,[167, 18],⟨areaIndex (0,3,4),true,(173713/250000)⟩⟩, .regular ⟨.polynomial 41,[168, 19],⟨areaIndex (1,3,4),true,(173713/250000)⟩⟩,
   .regular ⟨.polynomial 45,[25, 3, 176],⟨areaIndex (0,2,4),true,(389861/1000000)⟩⟩, .regular ⟨.polynomial 31,[10, 182, 177],⟨areaIndex (1,2,4),true,(48381/125000)⟩⟩,
   .regular ⟨.polynomial 32,[13, 24, 171],⟨areaIndex (1,3,8),true,(9783/31250)⟩⟩, .regular ⟨.polynomial 42,[11, 5, 172],⟨areaIndex (2,3,8),true,(339109/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[206, 188, 203, 37, 16],⟨areaIndex (1,2,5),true,(126667/500000)⟩⟩, .regular ⟨.polynomial 3,[3, 32, 191, 5, 158],⟨areaIndex (1,2,3),true,(1749/12500)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(1749/12500)⟩, ⟨areaIndex (1,2,5),true,(126667/500000)⟩, ⟨areaIndex (2,3,8),true,(339109/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(9783/31250)⟩, ⟨areaIndex (1,2,4),true,(48381/125000)⟩, ⟨areaIndex (0,2,4),true,(389861/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(173713/250000)⟩, ⟨areaIndex (0,3,4),true,(173713/250000)⟩, ⟨areaIndex (2,7,8),true,(25691/200000)⟩,
   ⟨areaIndex (0,4,8),true,(97953/1000000)⟩, ⟨areaIndex (0,3,8),false,(132287/250000)⟩, ⟨areaIndex (3,4,8),true,(49009/250000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 4,[1, 184, 192, 185, 163],⟨areaIndex (2,5,9),true,(31737/250000)⟩⟩, .regular ⟨.polynomial 5,[208, 36, 200, 7, 167],⟨areaIndex (1,3,7),true,(21049/200000)⟩⟩,
   .regular ⟨.polynomial 7,[206, 14, 201, 187, 167],⟨areaIndex (2,3,7),true,(117751/1000000)⟩⟩, .regular ⟨.polynomial 9,[10, 178, 202, 14, 13],⟨areaIndex (3,4,7),true,(156577/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[204, 179, 203, 34, 14],⟨areaIndex (3,5,7),true,(74321/500000)⟩⟩, .regular ⟨.polynomial 38,[5, 24, 11, 189, 131],⟨areaIndex (1,3,9),true,(78017/500000)⟩⟩,
   .regular ⟨.polynomial 43,[212, 17, 13, 193, 167],⟨areaIndex (0,4,8),true,(97977/1000000)⟩⟩, .regular ⟨.polynomial 44,[211, 194, 9, 213, 31, 11, 168],⟨areaIndex (0,2,8),true,(201139/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[3, 195, 177, 14, 183, 196, 24],⟨areaIndex (3,5,8),true,(30441/200000)⟩⟩, .regular ⟨.polynomial 34,[208, 191, 184, 14, 33, 36, 135],⟨areaIndex (0,7,8),true,(3511/31250)⟩⟩,
   .regular ⟨.polynomial 35,[8, 192, 185, 14, 13, 37, 136],⟨areaIndex (1,7,8),true,(58097/500000)⟩⟩, .regular ⟨.polynomial 14,[196, 182, 10, 7, 195, 123, 139],⟨areaIndex (2,4,7),true,(121473/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(121473/1000000)⟩, ⟨areaIndex (1,7,8),true,(58097/500000)⟩, ⟨areaIndex (0,7,8),true,(3511/31250)⟩,
   ⟨areaIndex (3,5,8),true,(30441/200000)⟩, ⟨areaIndex (0,2,8),true,(201139/1000000)⟩, ⟨areaIndex (0,4,8),true,(97977/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(78017/500000)⟩, ⟨areaIndex (3,5,7),true,(74321/500000)⟩, ⟨areaIndex (3,4,7),true,(156577/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(117751/1000000)⟩, ⟨areaIndex (1,3,7),true,(21049/200000)⟩, ⟨areaIndex (2,5,9),true,(31737/250000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 17,[19, 181, 192, 2, 209, 187, 177],⟨areaIndex (4,7,8),true,(1189/12500)⟩⟩, .regular ⟨.polynomial 19,[178, 212, 8],⟨areaIndex (0,5,7),false,(127699/200000)⟩⟩,
   .regular ⟨.polynomial 20,[213, 4, 189],⟨areaIndex (0,3,8),true,(18647/62500)⟩⟩, .regular ⟨.polynomial 21,[8, 5, 2],⟨areaIndex (0,4,7),true,(305449/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[132, 6, 185],⟨areaIndex (0,5,7),true,(361899/1000000)⟩⟩, .regular ⟨.polynomial 24,[15, 6, 192],⟨areaIndex (1,3,8),true,(314439/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[15, 26, 193],⟨areaIndex (2,3,8),true,(169603/500000)⟩⟩, .regular ⟨.polynomial 37,[15, 193, 190],⟨areaIndex (3,4,9),true,(342577/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[27],⟨areaIndex (0,1,3),false,(76287/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,3, false⟩,[187, 17, 5, 220, 228, 27],⟨areaIndex (1,3,7),true,(21063/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,1,4, false⟩,[188, 18, 6, 221, 228, 183],⟨areaIndex (1,4,7),false,(298581/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[189, 34, 16, 8, 231, 23, 27],⟨areaIndex (1,2,8),true,(203131/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(203131/1000000)⟩, ⟨areaIndex (1,4,7),false,(298581/500000)⟩, ⟨areaIndex (1,3,7),true,(21063/200000)⟩,
   ⟨areaIndex (0,1,3),false,(76287/250000)⟩, ⟨areaIndex (3,4,9),true,(342577/1000000)⟩, ⟨areaIndex (2,3,8),true,(169603/500000)⟩,
   ⟨areaIndex (1,3,8),true,(314439/1000000)⟩, ⟨areaIndex (0,5,7),true,(361899/1000000)⟩, ⟨areaIndex (0,4,7),true,(305449/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(18647/62500)⟩, ⟨areaIndex (0,5,7),false,(127699/200000)⟩, ⟨areaIndex (4,7,8),true,(1189/12500)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 7,2,3, false⟩,[189, 19, 7, 223, 228, 209],⟨areaIndex (2,3,7),true,(23563/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[190, 16, 141, 10, 227, 209, 24],⟨areaIndex (2,8,9),true,(104507/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,3,5, false⟩,[36, 201, 16, 225, 226, 17],⟨areaIndex (3,5,7),true,(37181/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[13, 196, 17, 143, 34, 207, 23],⟨areaIndex (3,4,8),true,(157/800)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,3, true⟩,[189, 0, 215, 10, 235, 194],⟨areaIndex (0,3,8),false,(528907/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,4, true⟩,[190, 1, 216, 11, 235, 36],⟨areaIndex (0,4,8),true,(24501/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[187, 201, 204, 26, 11, 212, 4],⟨areaIndex (2,7,8),true,(128589/1000000)⟩⟩, .regular ⟨.polynomial 40,[206, 18],⟨areaIndex (0,3,4),true,(69497/100000)⟩⟩,
   .regular ⟨.polynomial 41,[207, 19],⟨areaIndex (1,3,4),true,(69497/100000)⟩⟩, .regular ⟨.polynomial 45,[25, 3, 215],⟨areaIndex (0,2,4),true,(392143/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[10, 221, 216],⟨areaIndex (1,2,4),true,(389131/1000000)⟩⟩, .regular ⟨.polynomial 32,[13, 24, 210],⟨areaIndex (1,3,8),true,(314509/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(314509/1000000)⟩, ⟨areaIndex (1,2,4),true,(389131/1000000)⟩, ⟨areaIndex (0,2,4),true,(392143/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(69497/100000)⟩, ⟨areaIndex (0,3,4),true,(69497/100000)⟩, ⟨areaIndex (2,7,8),true,(128589/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(24501/250000)⟩, ⟨areaIndex (0,3,8),false,(528907/1000000)⟩, ⟨areaIndex (3,4,8),true,(157/800)⟩,
   ⟨areaIndex (3,5,7),true,(37181/250000)⟩, ⟨areaIndex (2,8,9),true,(104507/1000000)⟩, ⟨areaIndex (2,3,7),true,(23563/200000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 42,[11, 5, 211],⟨areaIndex (2,3,8),true,(84851/250000)⟩⟩, .regular ⟨.polynomial 2,[245, 227, 242, 37, 16],⟨areaIndex (1,2,5),true,(254153/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[3, 32, 230, 5, 197],⟨areaIndex (1,2,3),true,(70417/500000)⟩⟩, .regular ⟨.polynomial 4,[1, 223, 231, 224, 202],⟨areaIndex (2,5,9),true,(127057/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[247, 36, 239, 7, 206],⟨areaIndex (1,3,7),true,(6583/62500)⟩⟩, .regular ⟨.polynomial 7,[245, 14, 240, 226, 206],⟨areaIndex (2,3,7),true,(1473/12500)⟩⟩,
   .regular ⟨.polynomial 9,[10, 217, 241, 14, 13],⟨areaIndex (3,4,7),true,(156707/1000000)⟩⟩, .regular ⟨.polynomial 10,[243, 218, 242, 34, 14],⟨areaIndex (3,5,7),true,(148791/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[5, 24, 11, 228, 170],⟨areaIndex (1,3,9),true,(78279/500000)⟩⟩, .regular ⟨.polynomial 43,[251, 17, 13, 232, 206],⟨areaIndex (0,4,8),true,(3063/31250)⟩⟩,
   .regular ⟨.polynomial 44,[250, 233, 9, 252, 31, 11, 207],⟨areaIndex (0,2,8),true,(50569/250000)⟩⟩, .regular ⟨.polynomial 39,[3, 234, 216, 14, 222, 235, 24],⟨areaIndex (3,5,8),true,(152363/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(152363/1000000)⟩, ⟨areaIndex (0,2,8),true,(50569/250000)⟩, ⟨areaIndex (0,4,8),true,(3063/31250)⟩,
   ⟨areaIndex (1,3,9),true,(78279/500000)⟩, ⟨areaIndex (3,5,7),true,(148791/1000000)⟩, ⟨areaIndex (3,4,7),true,(156707/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(1473/12500)⟩, ⟨areaIndex (1,3,7),true,(6583/62500)⟩, ⟨areaIndex (2,5,9),true,(127057/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(70417/500000)⟩, ⟨areaIndex (1,2,5),true,(254153/1000000)⟩, ⟨areaIndex (2,3,8),true,(84851/250000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 34,[247, 230, 223, 14, 33, 36, 174],⟨areaIndex (0,7,8),true,(112843/1000000)⟩⟩, .regular ⟨.polynomial 35,[8, 231, 224, 14, 13, 37, 175],⟨areaIndex (1,7,8),true,(116767/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[235, 221, 10, 7, 234, 162, 178],⟨areaIndex (2,4,7),true,(24303/200000)⟩⟩, .regular ⟨.polynomial 17,[19, 220, 231, 2, 248, 226, 216],⟨areaIndex (4,7,8),true,(5949/62500)⟩⟩,
   .regular ⟨.polynomial 19,[217, 251, 8],⟨areaIndex (0,5,7),false,(319173/500000)⟩⟩, .regular ⟨.polynomial 20,[252, 4, 228],⟨areaIndex (0,3,8),true,(298843/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[8, 5, 2],⟨areaIndex (0,4,7),true,(306043/1000000)⟩⟩, .regular ⟨.polynomial 22,[171, 6, 224],⟨areaIndex (0,5,7),true,(36239/100000)⟩⟩,
   .regular ⟨.polynomial 24,[15, 6, 231],⟨areaIndex (1,3,8),true,(63019/200000)⟩⟩, .regular ⟨.polynomial 25,[15, 26, 232],⟨areaIndex (2,3,8),true,(339429/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[15, 232, 229],⟨areaIndex (3,4,9),true,(342707/1000000)⟩⟩, .regular ⟨.polynomial 26,[27],⟨areaIndex (0,1,3),false,(30503/100000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,1,3),false,(30503/100000)⟩, ⟨areaIndex (3,4,9),true,(342707/1000000)⟩, ⟨areaIndex (2,3,8),true,(339429/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(63019/200000)⟩, ⟨areaIndex (0,5,7),true,(36239/100000)⟩, ⟨areaIndex (0,4,7),true,(306043/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(298843/1000000)⟩, ⟨areaIndex (0,5,7),false,(319173/500000)⟩, ⟨areaIndex (4,7,8),true,(5949/62500)⟩,
   ⟨areaIndex (2,4,7),true,(24303/200000)⟩, ⟨areaIndex (1,7,8),true,(116767/1000000)⟩, ⟨areaIndex (0,7,8),true,(112843/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 7,1,3, false⟩,[226, 17, 5, 259, 267, 27],⟨areaIndex (1,3,7),true,(13169/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,4, false⟩,[227, 18, 6, 260, 267, 222],⟨areaIndex (1,4,7),false,(37313/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[228, 34, 16, 8, 270, 23, 27],⟨areaIndex (1,2,8),true,(40831/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,3, false⟩,[228, 19, 7, 262, 267, 248],⟨areaIndex (2,3,7),true,(5893/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[229, 16, 180, 10, 266, 248, 24],⟨areaIndex (2,8,9),true,(104563/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,3,5, false⟩,[36, 240, 16, 264, 265, 17],⟨areaIndex (3,5,7),true,(148819/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[13, 235, 17, 182, 34, 246, 23],⟨areaIndex (3,4,8),true,(196323/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,3, true⟩,[228, 0, 254, 10, 274, 233],⟨areaIndex (0,3,8),false,(21153/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,4, true⟩,[229, 1, 255, 11, 274, 36],⟨areaIndex (0,4,8),true,(3921/40000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[226, 240, 243, 26, 11, 251, 4],⟨areaIndex (2,7,8),true,(128633/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[245, 18],⟨areaIndex (0,3,4),true,(347517/500000)⟩⟩, .regular ⟨.polynomial 41,[246, 19],⟨areaIndex (1,3,4),true,(347517/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(347517/500000)⟩, ⟨areaIndex (0,3,4),true,(347517/500000)⟩, ⟨areaIndex (2,7,8),true,(128633/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(3921/40000)⟩, ⟨areaIndex (0,3,8),false,(21153/40000)⟩, ⟨areaIndex (3,4,8),true,(196323/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(148819/1000000)⟩, ⟨areaIndex (2,8,9),true,(104563/1000000)⟩, ⟨areaIndex (2,3,7),true,(5893/50000)⟩,
   ⟨areaIndex (1,2,8),true,(40831/200000)⟩, ⟨areaIndex (1,4,7),false,(37313/62500)⟩, ⟨areaIndex (1,3,7),true,(13169/125000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 45,[25, 3, 254],⟨areaIndex (0,2,4),true,(393301/1000000)⟩⟩, .regular ⟨.polynomial 31,[10, 260, 255],⟨areaIndex (1,2,4),true,(78031/200000)⟩⟩,
   .regular ⟨.polynomial 32,[13, 24, 249],⟨areaIndex (1,3,8),true,(315119/1000000)⟩⟩, .regular ⟨.polynomial 42,[11, 5, 250],⟨areaIndex (2,3,8),true,(339493/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[284, 266, 281, 37, 16],⟨areaIndex (1,2,5),true,(25453/100000)⟩⟩, .regular ⟨.polynomial 3,[3, 32, 269, 5, 236],⟨areaIndex (1,2,3),true,(113/800)⟩⟩,
   .regular ⟨.polynomial 4,[1, 262, 270, 263, 241],⟨areaIndex (2,5,9),true,(31777/250000)⟩⟩, .regular ⟨.polynomial 5,[286, 36, 278, 7, 245],⟨areaIndex (1,3,7),true,(105359/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[284, 14, 279, 265, 245],⟨areaIndex (2,3,7),true,(29467/250000)⟩⟩, .regular ⟨.polynomial 9,[10, 256, 280, 14, 13],⟨areaIndex (3,4,7),true,(31351/200000)⟩⟩,
   .regular ⟨.polynomial 10,[282, 257, 281, 34, 14],⟨areaIndex (3,5,7),true,(74421/500000)⟩⟩, .regular ⟨.polynomial 38,[5, 24, 11, 267, 209],⟨areaIndex (1,3,9),true,(156789/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(156789/1000000)⟩, ⟨areaIndex (3,5,7),true,(74421/500000)⟩, ⟨areaIndex (3,4,7),true,(31351/200000)⟩,
   ⟨areaIndex (2,3,7),true,(29467/250000)⟩, ⟨areaIndex (1,3,7),true,(105359/1000000)⟩, ⟨areaIndex (2,5,9),true,(31777/250000)⟩,
   ⟨areaIndex (1,2,3),true,(113/800)⟩, ⟨areaIndex (1,2,5),true,(25453/100000)⟩, ⟨areaIndex (2,3,8),true,(339493/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(315119/1000000)⟩, ⟨areaIndex (1,2,4),true,(78031/200000)⟩, ⟨areaIndex (0,2,4),true,(393301/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 43,[290, 17, 13, 271, 245],⟨areaIndex (0,4,8),true,(6127/62500)⟩⟩, .regular ⟨.polynomial 44,[289, 272, 9, 291, 31, 11, 246],⟨areaIndex (0,2,8),true,(202853/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[3, 273, 255, 14, 261, 274, 24],⟨areaIndex (3,5,8),true,(7621/50000)⟩⟩, .regular ⟨.polynomial 34,[286, 269, 262, 14, 33, 36, 213],⟨areaIndex (0,7,8),true,(28273/250000)⟩⟩,
   .regular ⟨.polynomial 35,[8, 270, 263, 14, 13, 37, 214],⟨areaIndex (1,7,8),true,(3657/31250)⟩⟩, .regular ⟨.polynomial 14,[274, 260, 10, 7, 273, 201, 217],⟨areaIndex (2,4,7),true,(121533/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[19, 259, 270, 2, 287, 265, 255],⟨areaIndex (4,7,8),true,(95217/1000000)⟩⟩, .regular ⟨.polynomial 19,[256, 290, 8],⟨areaIndex (0,5,7),false,(127659/200000)⟩⟩,
   .regular ⟨.polynomial 20,[291, 4, 267],⟨areaIndex (0,3,8),true,(74773/250000)⟩⟩, .regular ⟨.polynomial 21,[8, 5, 2],⟨areaIndex (0,4,7),true,(306341/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[210, 6, 263],⟨areaIndex (0,5,7),true,(362639/1000000)⟩⟩, .regular ⟨.polynomial 24,[15, 6, 270],⟨areaIndex (1,3,8),true,(315383/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(315383/1000000)⟩, ⟨areaIndex (0,5,7),true,(362639/1000000)⟩, ⟨areaIndex (0,4,7),true,(306341/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(74773/250000)⟩, ⟨areaIndex (0,5,7),false,(127659/200000)⟩, ⟨areaIndex (4,7,8),true,(95217/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(121533/1000000)⟩, ⟨areaIndex (1,7,8),true,(3657/31250)⟩, ⟨areaIndex (0,7,8),true,(28273/250000)⟩,
   ⟨areaIndex (3,5,8),true,(7621/50000)⟩, ⟨areaIndex (0,2,8),true,(202853/1000000)⟩, ⟨areaIndex (0,4,8),true,(6127/62500)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 25,[15, 26, 271],⟨areaIndex (2,3,8),true,(339501/1000000)⟩⟩, .regular ⟨.polynomial 37,[15, 271, 268],⟨areaIndex (3,4,9),true,(68551/200000)⟩⟩,
   .regular ⟨.polynomial 26,[27],⟨areaIndex (0,1,3),false,(152483/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,3, false⟩,[265, 17, 5, 298, 306, 27],⟨areaIndex (1,3,7),true,(105367/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,1,4, false⟩,[266, 18, 6, 299, 306, 261],⟨areaIndex (1,4,7),false,(74619/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[267, 34, 16, 8, 309, 23, 27],⟨areaIndex (1,2,8),true,(102329/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,3, false⟩,[267, 19, 7, 301, 306, 287],⟨areaIndex (2,3,7),true,(943/8000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[268, 16, 219, 10, 305, 287, 24],⟨areaIndex (2,8,9),true,(10459/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,3,5, false⟩,[36, 279, 16, 303, 304, 17],⟨areaIndex (3,5,7),true,(37213/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[13, 274, 17, 221, 34, 285, 23],⟨areaIndex (3,4,8),true,(196353/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,3, true⟩,[267, 0, 293, 10, 313, 272],⟨areaIndex (0,3,8),false,(528791/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,4, true⟩,[268, 1, 294, 11, 313, 36],⟨areaIndex (0,4,8),true,(24509/250000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(24509/250000)⟩, ⟨areaIndex (0,3,8),false,(528791/1000000)⟩, ⟨areaIndex (3,4,8),true,(196353/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(37213/250000)⟩, ⟨areaIndex (2,8,9),true,(10459/100000)⟩, ⟨areaIndex (2,3,7),true,(943/8000)⟩,
   ⟨areaIndex (1,2,8),true,(102329/500000)⟩, ⟨areaIndex (1,4,7),false,(74619/125000)⟩, ⟨areaIndex (1,3,7),true,(105367/1000000)⟩,
   ⟨areaIndex (0,1,3),false,(152483/500000)⟩, ⟨areaIndex (3,4,9),true,(68551/200000)⟩, ⟨areaIndex (2,3,8),true,(339501/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[265, 279, 282, 26, 11, 290, 4],⟨areaIndex (2,7,8),true,(2573/20000)⟩⟩, .regular ⟨.polynomial 40,[284, 18],⟨areaIndex (0,3,4),true,(695067/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[285, 19],⟨areaIndex (1,3,4),true,(695067/1000000)⟩⟩, .regular ⟨.polynomial 45,[25, 3, 293],⟨areaIndex (0,2,4),true,(393889/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[10, 299, 294],⟨areaIndex (1,2,4),true,(195329/500000)⟩⟩, .regular ⟨.polynomial 32,[13, 24, 288],⟨areaIndex (1,3,8),true,(315391/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[11, 5, 289],⟨areaIndex (2,3,8),true,(13581/40000)⟩⟩, .regular ⟨.polynomial 2,[323, 305, 320, 37, 16],⟨areaIndex (1,2,5),true,(254711/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[3, 32, 308, 5, 275],⟨areaIndex (1,2,3),true,(141443/1000000)⟩⟩, .regular ⟨.polynomial 4,[1, 301, 309, 302, 280],⟨areaIndex (2,5,9),true,(31783/250000)⟩⟩,
   .regular ⟨.polynomial 5,[325, 36, 317, 7, 284],⟨areaIndex (1,3,7),true,(105371/1000000)⟩⟩, .regular ⟨.polynomial 7,[323, 14, 318, 304, 284],⟨areaIndex (2,3,7),true,(58939/500000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(58939/500000)⟩, ⟨areaIndex (1,3,7),true,(105371/1000000)⟩, ⟨areaIndex (2,5,9),true,(31783/250000)⟩,
   ⟨areaIndex (1,2,3),true,(141443/1000000)⟩, ⟨areaIndex (1,2,5),true,(254711/1000000)⟩, ⟨areaIndex (2,3,8),true,(13581/40000)⟩,
   ⟨areaIndex (1,3,8),true,(315391/1000000)⟩, ⟨areaIndex (1,2,4),true,(195329/500000)⟩, ⟨areaIndex (0,2,4),true,(393889/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(695067/1000000)⟩, ⟨areaIndex (0,3,4),true,(695067/1000000)⟩, ⟨areaIndex (2,7,8),true,(2573/20000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 9,[10, 295, 319, 14, 13],⟨areaIndex (3,4,7),true,(19597/125000)⟩⟩, .regular ⟨.polynomial 10,[321, 296, 320, 34, 14],⟨areaIndex (3,5,7),true,(74431/500000)⟩⟩,
   .regular ⟨.polynomial 38,[5, 24, 11, 306, 248],⟨areaIndex (1,3,9),true,(31379/200000)⟩⟩, .regular ⟨.polynomial 43,[329, 17, 13, 310, 284],⟨areaIndex (0,4,8),true,(98039/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[312, 31, 296, 331, 311, 324, 290],⟨areaIndex (1,5,8),true,(141771/1000000)⟩⟩, .regular ⟨.polynomial 44,[329, 312, 10, 331, 32, 12, 286],⟨areaIndex (0,2,8),true,(101569/500000)⟩⟩,
   .regular ⟨.polynomial 39,[4, 313, 295, 15, 301, 314, 25],⟨areaIndex (3,5,8),true,(152443/1000000)⟩⟩, .regular ⟨.polynomial 34,[326, 309, 302, 15, 34, 37, 253],⟨areaIndex (0,7,8),true,(56609/500000)⟩⟩,
   .regular ⟨.polynomial 35,[9, 310, 303, 15, 14, 38, 254],⟨areaIndex (1,7,8),true,(14643/125000)⟩⟩, .regular ⟨.polynomial 14,[314, 300, 11, 8, 313, 241, 257],⟨areaIndex (2,4,7),true,(60771/500000)⟩⟩,
   .regular ⟨.polynomial 17,[20, 299, 310, 2, 327, 305, 295],⟨areaIndex (4,7,8),true,(47617/500000)⟩⟩, .regular ⟨.polynomial 19,[296, 330, 9],⟨areaIndex (0,5,7),false,(25531/40000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,5,7),false,(25531/40000)⟩, ⟨areaIndex (4,7,8),true,(47617/500000)⟩, ⟨areaIndex (2,4,7),true,(60771/500000)⟩,
   ⟨areaIndex (1,7,8),true,(14643/125000)⟩, ⟨areaIndex (0,7,8),true,(56609/500000)⟩, ⟨areaIndex (3,5,8),true,(152443/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(101569/500000)⟩, ⟨areaIndex (1,5,8),true,(141771/1000000)⟩, ⟨areaIndex (0,4,8),true,(98039/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(31379/200000)⟩, ⟨areaIndex (3,5,7),true,(74431/500000)⟩, ⟨areaIndex (3,4,7),true,(19597/125000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 20,[331, 4, 307],⟨areaIndex (0,3,8),true,(149609/500000)⟩⟩, .regular ⟨.polynomial 21,[9, 5, 2],⟨areaIndex (0,4,7),true,(306491/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[250, 6, 303],⟨areaIndex (0,5,7),true,(72553/200000)⟩⟩, .regular ⟨.polynomial 24,[16, 6, 310],⟨areaIndex (1,3,8),true,(63103/200000)⟩⟩,
   .regular ⟨.polynomial 47,[11, 7, 305],⟨areaIndex (1,5,7),true,(70383/200000)⟩⟩, .regular ⟨.polynomial 25,[17, 28, 312],⟨areaIndex (2,3,8),true,(42441/125000)⟩⟩,
   .regular ⟨.polynomial 26,[28],⟨areaIndex (0,1,3),false,(304933/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,3, false⟩,[305, 18, 5, 338, 346, 28],⟨areaIndex (1,3,7),true,(843/8000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,1,4, false⟩,[306, 19, 6, 339, 346, 301],⟨areaIndex (1,4,7),false,(596927/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[307, 35, 17, 8, 349, 24, 28],⟨areaIndex (1,2,8),true,(40981/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,3, false⟩,[307, 20, 7, 341, 346, 327],⟨areaIndex (2,3,7),true,(117881/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[308, 16, 259, 10, 345, 327, 25],⟨areaIndex (2,8,9),true,(104603/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(104603/1000000)⟩, ⟨areaIndex (2,3,7),true,(117881/1000000)⟩, ⟨areaIndex (1,2,8),true,(40981/200000)⟩,
   ⟨areaIndex (1,4,7),false,(596927/1000000)⟩, ⟨areaIndex (1,3,7),true,(843/8000)⟩, ⟨areaIndex (0,1,3),false,(304933/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(42441/125000)⟩, ⟨areaIndex (1,5,7),true,(70383/200000)⟩, ⟨areaIndex (1,3,8),true,(63103/200000)⟩,
   ⟨areaIndex (0,5,7),true,(72553/200000)⟩, ⟨areaIndex (0,4,7),true,(306491/1000000)⟩, ⟨areaIndex (0,3,8),true,(149609/500000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,8), 7,3,5, false⟩,[37, 319, 16, 343, 344, 17],⟨areaIndex (3,5,7),true,(74433/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[13, 314, 17, 261, 35, 325, 24],⟨areaIndex (3,4,8),true,(98183/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,3, true⟩,[307, 0, 333, 10, 353, 312],⟨areaIndex (0,3,8),false,(528777/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,4, true⟩,[308, 1, 334, 11, 353, 37],⟨areaIndex (0,4,8),true,(98041/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[308, 3, 11, 8, 340, 332, 30],⟨areaIndex (2,7,9),true,(12079/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[306, 320, 323, 28, 11, 331, 5],⟨areaIndex (2,7,8),true,(128657/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[325, 19],⟨areaIndex (0,3,4),true,(173771/250000)⟩⟩, .regular ⟨.polynomial 41,[326, 20],⟨areaIndex (1,3,4),true,(173771/250000)⟩⟩,
   .regular ⟨.polynomial 45,[26, 4, 334],⟨areaIndex (0,2,4),true,(394179/1000000)⟩⟩, .regular ⟨.polynomial 31,[11, 340, 335],⟨areaIndex (1,2,4),true,(78181/200000)⟩⟩,
   .regular ⟨.polynomial 32,[14, 25, 329],⟨areaIndex (1,3,8),true,(315519/1000000)⟩⟩, .regular ⟨.polynomial 42,[12, 5, 330],⟨areaIndex (2,3,8),true,(169769/500000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(169769/500000)⟩, ⟨areaIndex (1,3,8),true,(315519/1000000)⟩, ⟨areaIndex (1,2,4),true,(78181/200000)⟩,
   ⟨areaIndex (0,2,4),true,(394179/1000000)⟩, ⟨areaIndex (1,3,4),true,(173771/250000)⟩, ⟨areaIndex (0,3,4),true,(173771/250000)⟩,
   ⟨areaIndex (2,7,8),true,(128657/1000000)⟩, ⟨areaIndex (2,7,9),true,(12079/125000)⟩, ⟨areaIndex (0,4,8),true,(98041/1000000)⟩,
   ⟨areaIndex (0,3,8),false,(528777/1000000)⟩, ⟨areaIndex (3,4,8),true,(98183/500000)⟩, ⟨areaIndex (3,5,7),true,(74433/500000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 2,[364, 346, 361, 39, 17],⟨areaIndex (1,2,5),true,(254797/1000000)⟩⟩, .regular ⟨.polynomial 3,[3, 34, 349, 5, 316],⟨areaIndex (1,2,3),true,(28307/200000)⟩⟩,
   .regular ⟨.polynomial 4,[1, 342, 350, 343, 321],⟨areaIndex (2,5,9),true,(15893/125000)⟩⟩, .regular ⟨.polynomial 5,[366, 38, 358, 7, 325],⟨areaIndex (1,3,7),true,(105377/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[9, 335, 359, 14, 13],⟨areaIndex (3,4,7),true,(78393/500000)⟩⟩, .regular ⟨.polynomial 10,[361, 336, 360, 34, 14],⟨areaIndex (3,5,7),true,(14887/100000)⟩⟩,
   .regular ⟨.polynomial 43,[368, 16, 11, 349, 323],⟨areaIndex (0,4,8),true,(98043/1000000)⟩⟩, .regular ⟨.polynomial 44,[367, 350, 7, 369, 30, 9, 324],⟨areaIndex (0,2,8),true,(2541/12500)⟩⟩,
   .regular ⟨.polynomial 39,[2, 351, 333, 12, 339, 352, 23],⟨areaIndex (3,5,8),true,(152453/1000000)⟩⟩, .regular ⟨.polynomial 34,[364, 347, 340, 12, 32, 35, 291],⟨areaIndex (0,7,8),true,(354/3125)⟩⟩,
   .regular ⟨.polynomial 35,[6, 348, 341, 12, 11, 36, 292],⟨areaIndex (1,7,8),true,(58601/500000)⟩⟩, .regular ⟨.polynomial 14,[352, 338, 8, 6, 351, 279, 295],⟨areaIndex (2,4,7),true,(60773/500000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(60773/500000)⟩, ⟨areaIndex (1,7,8),true,(58601/500000)⟩, ⟨areaIndex (0,7,8),true,(354/3125)⟩,
   ⟨areaIndex (3,5,8),true,(152453/1000000)⟩, ⟨areaIndex (0,2,8),true,(2541/12500)⟩, ⟨areaIndex (0,4,8),true,(98043/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(14887/100000)⟩, ⟨areaIndex (3,4,7),true,(78393/500000)⟩, ⟨areaIndex (1,3,7),true,(105377/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(15893/125000)⟩, ⟨areaIndex (1,2,3),true,(28307/200000)⟩, ⟨areaIndex (1,2,5),true,(254797/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 17,[17, 337, 348, 2, 365, 343, 333],⟨areaIndex (4,7,8),true,(47621/500000)⟩⟩, .regular ⟨.polynomial 48,[373, 340, 18, 20, 16, 343, 295],⟨areaIndex (0,7,9),true,(177977/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[6, 7, 352],⟨areaIndex (0,2,4),true,(394323/1000000)⟩⟩, .regular ⟨.polynomial 19,[336, 370, 9],⟨areaIndex (0,5,7),false,(638267/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[371, 6, 347],⟨areaIndex (0,3,8),true,(3741/12500)⟩⟩, .regular ⟨.polynomial 21,[10, 7, 4],⟨areaIndex (0,4,7),true,(61313/200000)⟩⟩,
   .regular ⟨.polynomial 24,[14, 7, 349],⟨areaIndex (1,3,8),true,(315579/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,7,9, true⟩,[342, 357, 12, 11, 5, 26, 346],⟨areaIndex (7,8,9),true,(51379/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,1,4, false⟩,[342, 15, 2, 375, 382, 337],⟨areaIndex (1,4,7),false,(119383/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[343, 31, 14, 4, 385, 19, 23],⟨areaIndex (1,2,8),true,(102513/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[6, 347, 12, 294, 27, 358, 17],⟨areaIndex (3,4,8),true,(49093/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,3, true⟩,[340, 0, 366, 4, 386, 345],⟨areaIndex (0,3,8),false,(52877/100000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,3,8),false,(52877/100000)⟩, ⟨areaIndex (3,4,8),true,(49093/250000)⟩, ⟨areaIndex (1,2,8),true,(102513/500000)⟩,
   ⟨areaIndex (1,4,7),false,(119383/200000)⟩, ⟨areaIndex (7,8,9),true,(51379/500000)⟩, ⟨areaIndex (1,3,8),true,(315579/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(61313/200000)⟩, ⟨areaIndex (0,3,8),true,(3741/12500)⟩, ⟨areaIndex (0,5,7),false,(638267/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(394323/1000000)⟩, ⟨areaIndex (0,7,9),true,(177977/1000000)⟩, ⟨areaIndex (4,7,8),true,(47621/500000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 40,[355, 11],⟨areaIndex (0,3,4),true,(173773/250000)⟩⟩, .regular ⟨.polynomial 41,[356, 12],⟨areaIndex (1,3,4),true,(173773/250000)⟩⟩,
   .regular ⟨.polynomial 31,[4, 369, 364],⟨areaIndex (1,2,4),true,(195513/500000)⟩⟩, .regular ⟨.polynomial 50,[358, 357, 7],⟨areaIndex (3,8,9),true,(144379/500000)⟩⟩,
   .regular ⟨.polynomial 9,[3, 359, 383, 5, 4],⟨areaIndex (3,4,7),true,(15679/100000)⟩⟩, .regular ⟨.polynomial 10,[385, 360, 384, 20, 5],⟨areaIndex (3,5,7),true,(74437/500000)⟩⟩,
   .regular ⟨.polynomial 39,[0, 373, 355, 4, 361, 374, 9],⟨areaIndex (3,5,8),true,(76229/500000)⟩⟩, .regular ⟨.polynomial 34,[386, 369, 362, 16, 14, 19, 313],⟨areaIndex (0,7,8),true,(113311/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[387, 0, 363],⟨areaIndex (0,3,8),true,(299311/1000000)⟩⟩, .regular ⟨.polynomial 37,[4, 363, 360],⟨areaIndex (3,4,9),true,(34279/100000)⟩⟩,
   .regular ⟨.polynomial 51,[8],⟨areaIndex (0,1,4),false,(76227/250000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (0,1,4),false,(76227/250000)⟩, ⟨areaIndex (3,4,9),true,(34279/100000)⟩, ⟨areaIndex (0,3,8),true,(299311/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(113311/1000000)⟩, ⟨areaIndex (3,5,8),true,(76229/500000)⟩, ⟨areaIndex (3,5,7),true,(74437/500000)⟩,
   ⟨areaIndex (3,4,7),true,(15679/100000)⟩, ⟨areaIndex (3,8,9),true,(144379/500000)⟩, ⟨areaIndex (1,2,4),true,(195513/500000)⟩,
   ⟨areaIndex (1,3,4),true,(173773/250000)⟩, ⟨areaIndex (0,3,4),true,(173773/250000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,4),false,(76227/250000)⟩, ⟨areaIndex (0,3,4),true,(173773/250000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(299311/1000000)⟩, ⟨areaIndex (0,7,8),true,(113311/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(195513/500000)⟩, ⟨areaIndex (1,3,4),true,(173773/250000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(34279/100000)⟩, ⟨areaIndex (3,5,8),true,(76229/500000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,8,9),true,(144379/500000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩]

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
  have hb27 := replay_sound hs hx hr hb26 steps26_checked
  have hb28 := replay_sound hs hx hr hb27 steps27_checked
  have hb29 := replay_sound hs hx hr hb28 steps28_checked
  have hsub : exported.all (state28.contains) = true := by decide +kernel
  intro e he
  exact hb29 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RpmmmpmmStage0
