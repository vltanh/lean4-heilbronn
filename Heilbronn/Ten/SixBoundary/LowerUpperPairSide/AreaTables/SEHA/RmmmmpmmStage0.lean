module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage SE_HA/rmmmmpmm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmmmmpmmStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(320943/500000)), ((21139/200000),(201211/500000)), ((271157/500000),(881577/1000000)), ((813863/1000000),(907/1000)), ((168257/1000000),(369947/500000)), ((813863/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((7961/15625),(428029/500000)), ((146527/500000),(589839/1000000)), ((217029/1000000),(632779/1000000)), ((146527/500000),(143329/200000)), ((71/100),(1)), ((119863/1000000),(213/1000))]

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
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) false,
   Bracket.fact (1,3,7) false, Bracket.fact (2,4,7) false, Bracket.fact (2,4,8) true,
   Bracket.fact (1,4,8) false, Bracket.fact (4,7,9) false, Bracket.fact (0,4,7) false,
   Bracket.fact (1,4,7) false, Bracket.fact (0,4,8) false, Bracket.fact (1,3,8) true,
   Bracket.fact (4,8,9) true, Bracket.fact (5,7,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(814107/1000000)⟩, ⟨areaIndex (3,4,9),false,(681665689791/1000000000000)⟩, ⟨areaIndex (2,3,5),false,(474782399/500000000)⟩,
   ⟨areaIndex (2,3,4),false,(796955699/1000000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,3,4),false,(421694051497/500000000000)⟩,
   ⟨areaIndex (1,2,5),false,(387941/500000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩,
   ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,2,5),false,(775908536049/1000000000000)⟩,
   ⟨areaIndex (0,2,3),false,(437802202389/500000000000)⟩, ⟨areaIndex (0,1,3),false,(187143426527/250000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(600863/1000000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(279/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(813863/1000000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,5),true,(78305948503/500000000000)⟩, ⟨areaIndex (1,3,8),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(813863/1000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩,
   ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,7),true,(279/1000)⟩, ⟨areaIndex (0,4,9),true,(163212005851/500000000000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,7),true,(279/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(347/500)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(279/1000)⟩, ⟨areaIndex (0,3,5),true,(171977/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(40489435521/250000000000)⟩, ⟨areaIndex (0,2,3),true,(347/500)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(56596934503/500000000000)⟩, ⟨areaIndex (0,1,3),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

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
   box_seed hbox hs (3,4,9) true false
      [((1),[4, 13]), ((-1),[3, 4]), ((-1),[13]), ((-1),[12]), ((1),[]), ((1),[3, 12])] (681665689791/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (474782399/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (796955699/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (421694051497/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,5) true false
      [((1),[2, 5]), ((-1),[0, 2])] (775908536049/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (437802202389/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (187143426527/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (3,5,9) true true
      [((1),[13]), ((1),[5, 12]), ((-1),[5]), ((-1),[3, 12])] (600863/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (813863/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (78305948503/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (813863/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,9) false true
      [((1),[4, 13]), ((-1),[0, 4]), ((-1),[12]), ((1),[0, 12])] (163212005851/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,5) true true
      [((-1),[5]), ((1),[0])] (171977/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (40489435521/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (56596934503/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,2,3) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,3,9) 7

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .fan (2,3,5) 7

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨0,1,2,3,5⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨2,0,1,3,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨2,0,3,5,7⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨3,0,2,5,7⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨3,0,2,7,9⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨7,0,3,4,9⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨9,0,2,4,7⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 0 3 2 4 8 9

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 0 8 2 3 5 7

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 1 2 3 4 7 9

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 2 3 0 4 7 9

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 3 5 2 4 7 9

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 5 8 0 2 3 7

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 7 8 0 2 3 9

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 7 9 2 3 4 5

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .affine (0,3,7,9)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (1,2,3,7)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (2,3,4,7)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (2,3,5,7)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (2,3,7,8)

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .affine (2,5,7,8)

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .affine (3,4,7,9)

def clause26 : Clause := [(relation26.index facts false).getD []]

def terms27 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms27,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms28 : SignedPoly := [((1),[(0,5,7),(2,5,7)]), ((1023/1000),[(0,5,7)]), ((1023/1000),[(0,2,5)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 0) (c := 1) (d := 2) (e := 7) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms29 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms30 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms31 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause31 : Clause := [(terms31.index facts).getD []]

theorem clause31_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause31).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms31 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms31,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms32 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,3)]), ((-1),[(0,7,8)]), ((-1),[(2,7,8)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 0 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms33 : SignedPoly := [((-10137/20000),[]), ((-1),[(0,3,9)]), ((-1),[(0,7,8)]), ((-1),[(7,8,9)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 0 9 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation34 : Relation := .fan (0,1,3) 8

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .fan (0,4,9) 8

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .fan (0,5,7) 8

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .fan (1,2,3) 7

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .fan (2,3,4) 7

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .fan (2,3,8) 7

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .fan (2,4,5) 8

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .fan (2,5,7) 8

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .fan (3,4,9) 7

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .plucker ⟨3,0,4,7,9⟩

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .plucker ⟨5,2,3,4,9⟩

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .six 0 8 2 3 4 5

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .six 2 3 4 5 7 9

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .six 7 9 1 2 3 5

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .affine (0,4,7,8)

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .affine (1,3,7,9)

def clause49 : Clause := [(relation49.index facts true).getD []]

def terms50 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,4,9)]), ((-1),[(4,5,9)])]

def clause50 : Clause := [(terms50.index facts).getD []]

theorem clause50_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause50).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms50 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms50,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation51 : Relation := .plucker ⟨0,1,2,3,9⟩

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .plucker ⟨5,0,1,2,7⟩

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .plucker ⟨7,0,3,8,9⟩

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .six 7 8 0 1 3 9

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .affine (0,3,7,8)

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .fan (1,3,9) 7

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .plucker ⟨2,1,3,5,8⟩

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .plucker ⟨3,1,4,5,9⟩

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .affine (3,7,8,9)

def clause59 : Clause := [(relation59.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   clause27_holds S hbox hs,
   clause28_holds S hs,
   clause29_holds S hs,
   clause30_holds S hs,
   clause31_holds S hs,
   clause32_holds S hs,
   clause33_holds S hs,
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   clause50_holds S hbox hs,
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[12, 49, 29],⟨areaIndex (0,2,7),false,(100721/200000)⟩⟩, .regular ⟨.polynomial 1,[10, 50, 19],⟨areaIndex (0,7,9),false,(415137/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[4, 31, 27],⟨areaIndex (3,5,7),false,(115513/200000)⟩⟩, .regular ⟨.polynomial 3,[59, 53, 56, 55, 16],⟨areaIndex (0,2,5),true,(21517/200000)⟩⟩,
   .regular ⟨.polynomial 4,[60, 40, 57, 43, 17],⟨areaIndex (1,2,5),true,(135773/1000000)⟩⟩, .regular ⟨.polynomial 5,[61, 33, 57, 42, 13],⟨areaIndex (0,2,9),true,(52731/500000)⟩⟩,
   .regular ⟨.polynomial 6,[58, 31, 2, 35, 8],⟨areaIndex (0,2,7),true,(214447/1000000)⟩⟩, .regular ⟨.polynomial 7,[2, 35, 44, 37, 15],⟨areaIndex (2,5,9),true,(15907/125000)⟩⟩,
   .regular ⟨.polynomial 8,[58, 37, 57, 38, 20],⟨areaIndex (3,5,7),true,(34699/125000)⟩⟩, .regular ⟨.polynomial 9,[58, 37, 56, 38, 21],⟨areaIndex (3,7,9),true,(6459/62500)⟩⟩,
   .regular ⟨.polynomial 10,[59, 26, 55, 0, 8],⟨areaIndex (3,4,7),true,(32989/250000)⟩⟩, .regular ⟨.polynomial 11,[5, 27, 54, 34, 9],⟨areaIndex (2,4,9),true,(6047/62500)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(6047/62500)⟩, ⟨areaIndex (3,4,7),true,(32989/250000)⟩, ⟨areaIndex (3,7,9),true,(6459/62500)⟩,
   ⟨areaIndex (3,5,7),true,(34699/125000)⟩, ⟨areaIndex (2,5,9),true,(15907/125000)⟩, ⟨areaIndex (0,2,7),true,(214447/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(52731/500000)⟩, ⟨areaIndex (1,2,5),true,(135773/1000000)⟩, ⟨areaIndex (0,2,5),true,(21517/200000)⟩,
   ⟨areaIndex (3,5,7),false,(115513/200000)⟩, ⟨areaIndex (0,7,9),false,(415137/1000000)⟩, ⟨areaIndex (0,2,7),false,(100721/200000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[38, 59, 34, 63, 0, 60, 24],⟨areaIndex (4,8,9),true,(101189/1000000)⟩⟩, .regular ⟨.polynomial 13,[43, 53, 38, 61, 42, 54, 10],⟨areaIndex (0,2,8),true,(47737/250000)⟩⟩,
   .regular ⟨.polynomial 14,[3, 51, 30, 53, 4, 52, 15],⟨areaIndex (1,2,7),true,(24591/250000)⟩⟩, .regular ⟨.polynomial 15,[60, 43, 31, 67, 58, 44, 18],⟨areaIndex (0,7,9),true,(30327/200000)⟩⟩,
   .regular ⟨.polynomial 16,[32, 46, 39, 37, 4, 7, 16],⟨areaIndex (2,4,7),true,(68293/500000)⟩⟩, .regular ⟨.polynomial 17,[69, 32, 46, 58, 66, 41, 16],⟨areaIndex (3,5,8),true,(24607/125000)⟩⟩,
   .regular ⟨.polynomial 18,[70, 32, 46, 58, 12, 37, 27],⟨areaIndex (2,7,8),true,(26361/250000)⟩⟩, .regular ⟨.polynomial 19,[40, 42, 46, 9, 49, 35, 22],⟨areaIndex (5,7,9),true,(35501/250000)⟩⟩,
   .regular ⟨.polynomial 20,[29, 4, 10],⟨areaIndex (0,3,7),false,(266079/500000)⟩⟩, .regular ⟨.polynomial 20,[70, 30, 11],⟨areaIndex (0,7,9),false,(404793/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[7, 57, 51],⟨areaIndex (1,2,3),true,(71091/250000)⟩⟩, .regular ⟨.polynomial 22,[52, 6, 12],⟨areaIndex (2,3,4),true,(180771/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(180771/500000)⟩, ⟨areaIndex (1,2,3),true,(71091/250000)⟩, ⟨areaIndex (0,7,9),false,(404793/1000000)⟩,
   ⟨areaIndex (0,3,7),false,(266079/500000)⟩, ⟨areaIndex (5,7,9),true,(35501/250000)⟩, ⟨areaIndex (2,7,8),true,(26361/250000)⟩,
   ⟨areaIndex (3,5,8),true,(24607/125000)⟩, ⟨areaIndex (2,4,7),true,(68293/500000)⟩, ⟨areaIndex (0,7,9),true,(30327/200000)⟩,
   ⟨areaIndex (1,2,7),true,(24591/250000)⟩, ⟨areaIndex (0,2,8),true,(47737/250000)⟩, ⟨areaIndex (4,8,9),true,(101189/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[26, 53, 15],⟨areaIndex (2,5,7),false,(578973/1000000)⟩⟩, .regular ⟨.polynomial 24,[54, 6, 44],⟨areaIndex (2,3,8),true,(72861/250000)⟩⟩,
   .regular ⟨.polynomial 25,[50, 7, 41],⟨areaIndex (2,5,7),true,(72861/250000)⟩⟩, .regular ⟨.polynomial 26,[16, 17, 43],⟨areaIndex (3,4,9),true,(3283/10000)⟩⟩,
   .regular ⟨.polynomial 27,[49],⟨areaIndex (3,5,9),false,(787137/1000000)⟩⟩, .support 28 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [71, 4] ⟨areaIndex (0,2,5),true,(60549/500000)⟩,
   .regular ⟨.polynomial 29,[7],⟨areaIndex (1,2,5),true,(71091/250000)⟩⟩, .regular ⟨.polynomial 30,[52],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 31,[8],⟨areaIndex (2,4,5),false,(319229/500000)⟩⟩, .regular ⟨.polynomial 31,[60],⟨areaIndex (2,3,4),false,(721/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,0,5, false⟩,[46, 63, 83, 27, 45, 44],⟨areaIndex (0,5,7),false,(150689/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,1,4, false⟩,[47, 64, 84, 28, 89, 42, 40],⟨areaIndex (1,4,7),false,(360139/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,4,7),false,(360139/500000)⟩, ⟨areaIndex (0,5,7),false,(150689/200000)⟩, ⟨areaIndex (2,3,4),false,(721/1000)⟩,
   ⟨areaIndex (2,4,5),false,(319229/500000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(71091/250000)⟩,
   ⟨areaIndex (0,2,5),true,(60549/500000)⟩, ⟨areaIndex (3,5,9),false,(787137/1000000)⟩, ⟨areaIndex (3,4,9),true,(3283/10000)⟩,
   ⟨areaIndex (2,5,7),true,(72861/250000)⟩, ⟨areaIndex (2,3,8),true,(72861/250000)⟩, ⟨areaIndex (2,5,7),false,(578973/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 7,1,5, false⟩,[48, 65, 85, 29, 89, 42, 40],⟨areaIndex (1,5,7),false,(161369/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,2,5, false⟩,[49, 66, 86, 30, 7, 5],⟨areaIndex (2,5,7),false,(318/625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[50, 67, 87, 31, 84, 65, 59],⟨areaIndex (4,5,7),true,(76133/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[51, 13, 87, 25, 85, 66, 60],⟨areaIndex (4,5,8),true,(22551/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,0,9, false⟩,[19, 59, 80, 88, 87, 24],⟨areaIndex (0,8,9),true,(147783/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,3,4, false⟩,[50, 31, 25, 90, 92, 13],⟨areaIndex (3,4,7),true,(137629/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,2,9, false⟩,[7, 57, 82, 83, 36, 34, 65],⟨areaIndex (2,8,9),true,(49383/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[7, 60, 74, 75, 96, 89, 85],⟨areaIndex (0,5,8),true,(23403/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,3, false⟩,[12, 35, 17, 73, 56, 94],⟨areaIndex (0,3,7),false,(97367/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,4, false⟩,[13, 36, 18, 74, 52, 50, 78],⟨areaIndex (1,4,7),false,(11253/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[14, 37, 19, 75, 14],⟨areaIndex (3,5,7),false,(130639/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[15, 29, 71, 21, 103, 102, 100],⟨areaIndex (0,1,8),true,(112071/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(112071/1000000)⟩, ⟨areaIndex (3,5,7),false,(130639/250000)⟩, ⟨areaIndex (1,4,7),false,(11253/15625)⟩,
   ⟨areaIndex (0,3,7),false,(97367/200000)⟩, ⟨areaIndex (0,5,8),true,(23403/200000)⟩, ⟨areaIndex (2,8,9),true,(49383/500000)⟩,
   ⟨areaIndex (3,4,7),true,(137629/1000000)⟩, ⟨areaIndex (0,8,9),true,(147783/1000000)⟩, ⟨areaIndex (4,5,8),true,(22551/200000)⟩,
   ⟨areaIndex (4,5,7),true,(76133/500000)⟩, ⟨areaIndex (2,5,7),false,(318/625)⟩, ⟨areaIndex (1,5,7),false,(161369/200000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[15, 8, 72, 74, 71, 64, 28],⟨areaIndex (7,8,9),true,(50069/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[50, 65, 39, 7, 23, 75, 6],⟨areaIndex (2,7,8),true,(121237/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[21, 30, 40, 41, 27, 19, 87],⟨areaIndex (1,2,7),true,(152647/1000000)⟩⟩, .regular ⟨.polynomial 32,[91, 1],⟨areaIndex (0,2,3),true,(721087/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[92, 3],⟨areaIndex (0,3,9),true,(174997/250000)⟩⟩, .regular ⟨.polynomial 34,[5, 101, 87],⟨areaIndex (0,1,3),true,(298071/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[98, 13, 41],⟨areaIndex (0,4,9),true,(85493/250000)⟩⟩, .regular ⟨.polynomial 36,[11, 95, 70],⟨areaIndex (0,5,7),true,(60603/200000)⟩⟩,
   .regular ⟨.polynomial 37,[5, 91, 85],⟨areaIndex (1,2,3),true,(338647/1000000)⟩⟩, .regular ⟨.polynomial 38,[86, 40, 15],⟨areaIndex (2,3,4),true,(73443/200000)⟩⟩,
   .regular ⟨.polynomial 39,[87, 8, 77],⟨areaIndex (2,3,8),true,(307237/1000000)⟩⟩, .regular ⟨.polynomial 40,[85, 83, 19],⟨areaIndex (2,4,5),true,(59751/200000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(59751/200000)⟩, ⟨areaIndex (2,3,8),true,(307237/1000000)⟩, ⟨areaIndex (2,3,4),true,(73443/200000)⟩,
   ⟨areaIndex (1,2,3),true,(338647/1000000)⟩, ⟨areaIndex (0,5,7),true,(60603/200000)⟩, ⟨areaIndex (0,4,9),true,(85493/250000)⟩,
   ⟨areaIndex (0,1,3),true,(298071/1000000)⟩, ⟨areaIndex (0,3,9),true,(174997/250000)⟩, ⟨areaIndex (0,2,3),true,(721087/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(152647/1000000)⟩, ⟨areaIndex (2,7,8),true,(121237/1000000)⟩, ⟨areaIndex (7,8,9),true,(50069/500000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 41,[84, 10, 75],⟨areaIndex (2,5,7),true,(307237/1000000)⟩⟩, .regular ⟨.polynomial 42,[19, 51, 77],⟨areaIndex (3,4,9),true,(333973/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[118, 90, 10, 99, 70],⟨areaIndex (0,2,9),true,(27273/250000)⟩⟩, .regular ⟨.polynomial 7,[32, 91, 100, 93, 71],⟨areaIndex (2,5,9),true,(4599/31250)⟩⟩,
   .regular ⟨.polynomial 9,[113, 92, 11, 93, 76],⟨areaIndex (3,7,9),true,(5199/50000)⟩⟩, .regular ⟨.polynomial 43,[116, 0, 114, 3, 74],⟨areaIndex (3,4,7),true,(13977/100000)⟩⟩,
   .regular ⟨.polynomial 44,[6, 86, 2, 87, 34],⟨areaIndex (4,5,9),true,(213007/1000000)⟩⟩, .regular ⟨.polynomial 11,[4, 83, 12, 90, 45],⟨areaIndex (2,4,9),true,(10363/100000)⟩⟩,
   .regular ⟨.polynomial 12,[94, 15, 25, 119, 0, 116, 80],⟨areaIndex (4,8,9),true,(51811/500000)⟩⟩, .regular ⟨.polynomial 45,[11, 25, 90, 55, 9, 117, 37],⟨areaIndex (0,4,8),true,(97587/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[100, 110, 9, 118, 99, 26, 23],⟨areaIndex (0,2,8),true,(220349/1000000)⟩⟩, .regular ⟨.polynomial 15,[116, 99, 87, 19, 16, 100, 37],⟨areaIndex (0,7,9),true,(43277/250000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(43277/250000)⟩, ⟨areaIndex (0,2,8),true,(220349/1000000)⟩, ⟨areaIndex (0,4,8),true,(97587/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(51811/500000)⟩, ⟨areaIndex (2,4,9),true,(10363/100000)⟩, ⟨areaIndex (4,5,9),true,(213007/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(13977/100000)⟩, ⟨areaIndex (3,7,9),true,(5199/50000)⟩, ⟨areaIndex (2,5,9),true,(4599/31250)⟩,
   ⟨areaIndex (0,2,9),true,(27273/250000)⟩, ⟨areaIndex (3,4,9),true,(333973/1000000)⟩, ⟨areaIndex (2,5,7),true,(307237/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 46,[33, 100, 88, 102, 5, 101, 38],⟨areaIndex (5,7,9),true,(152093/1000000)⟩⟩, .regular ⟨.polynomial 16,[89, 103, 96, 94, 5, 64, 44],⟨areaIndex (2,4,7),true,(143691/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[22, 89, 103, 30, 123, 98, 73],⟨areaIndex (3,5,8),true,(206293/1000000)⟩⟩, .regular ⟨.polynomial 47,[18, 2, 111, 98, 44, 10, 43],⟨areaIndex (1,7,9),true,(172837/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[97, 99, 16, 11, 106, 92, 42],⟨areaIndex (5,7,9),true,(160059/1000000)⟩⟩, .regular ⟨.polynomial 20,[126, 86, 12],⟨areaIndex (0,7,9),false,(404157/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[8, 118, 95],⟨areaIndex (0,4,7),true,(283587/1000000)⟩⟩, .regular ⟨.polynomial 49,[114, 3, 14],⟨areaIndex (1,3,9),true,(369817/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[109, 6, 14],⟨areaIndex (2,3,4),true,(376461/1000000)⟩⟩, .regular ⟨.polynomial 23,[49, 110, 20],⟨areaIndex (3,5,7),false,(506763/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[16, 17, 98],⟨areaIndex (3,4,9),true,(1347/4000)⟩⟩, .regular ⟨.polynomial 50,[16],⟨areaIndex (3,4,9),false,(66713/100000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (3,4,9),false,(66713/100000)⟩, ⟨areaIndex (3,4,9),true,(1347/4000)⟩, ⟨areaIndex (3,5,7),false,(506763/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(376461/1000000)⟩, ⟨areaIndex (1,3,9),true,(369817/1000000)⟩, ⟨areaIndex (0,4,7),true,(283587/1000000)⟩,
   ⟨areaIndex (0,7,9),false,(404157/1000000)⟩, ⟨areaIndex (5,7,9),true,(160059/1000000)⟩, ⟨areaIndex (1,7,9),true,(172837/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(206293/1000000)⟩, ⟨areaIndex (2,4,7),true,(143691/1000000)⟩, ⟨areaIndex (5,7,9),true,(152093/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.support 28 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [28, 46] ⟨areaIndex (0,2,5),true,(152307/1000000)⟩, .regular ⟨.polynomial 29,[28],⟨areaIndex (1,2,5),true,(338647/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[5],⟨areaIndex (2,4,5),false,(623539/1000000)⟩⟩, .regular ⟨.polynomial 31,[27],⟨areaIndex (2,3,4),false,(140249/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[100, 29, 136, 17, 134, 28, 109],⟨areaIndex (4,5,8),true,(114853/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,0,9, false⟩,[44, 108, 129, 137, 36, 17],⟨areaIndex (0,8,9),true,(166787/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,3,4, false⟩,[99, 25, 18, 139, 141, 7],⟨areaIndex (3,4,7),true,(28151/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,2,9, false⟩,[56, 106, 131, 47, 28, 27, 114],⟨areaIndex (2,8,9),true,(12709/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[46, 109, 123, 124, 145, 138, 36],⟨areaIndex (0,5,8),true,(120119/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,4, false⟩,[5, 2, 19, 122, 100, 98],⟨areaIndex (1,4,7),false,(717987/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,3, false⟩,[62, 85, 33, 123, 106, 144],⟨areaIndex (0,3,7),false,(117897/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[63, 20, 119, 36, 151, 41, 148],⟨areaIndex (0,1,8),true,(114027/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(114027/1000000)⟩, ⟨areaIndex (0,3,7),false,(117897/250000)⟩, ⟨areaIndex (1,4,7),false,(717987/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(120119/1000000)⟩, ⟨areaIndex (2,8,9),true,(12709/125000)⟩, ⟨areaIndex (3,4,7),true,(28151/200000)⟩,
   ⟨areaIndex (0,8,9),true,(166787/1000000)⟩, ⟨areaIndex (4,5,8),true,(114853/1000000)⟩, ⟨areaIndex (2,3,4),false,(140249/200000)⟩,
   ⟨areaIndex (2,4,5),false,(623539/1000000)⟩, ⟨areaIndex (1,2,5),true,(338647/1000000)⟩, ⟨areaIndex (0,2,5),true,(152307/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[9, 7, 120, 122, 119, 112, 19],⟨areaIndex (7,8,9),true,(103001/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[13, 113, 32, 6, 38, 123, 5],⟨areaIndex (2,7,8),true,(62347/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[69, 21, 33, 89, 41, 12, 135],⟨areaIndex (1,2,7),true,(877/5000)⟩⟩, .regular ⟨.polynomial 32,[139, 1],⟨areaIndex (0,2,3),true,(11321/15625)⟩⟩,
   .regular ⟨.polynomial 33,[140, 3],⟨areaIndex (0,3,9),true,(702851/1000000)⟩⟩, .regular ⟨.polynomial 34,[5, 149, 135],⟨areaIndex (0,1,3),true,(300027/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[32, 12, 33],⟨areaIndex (0,4,9),true,(91999/250000)⟩⟩, .regular ⟨.polynomial 36,[10, 143, 118],⟨areaIndex (0,5,7),true,(306119/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[5, 139, 133],⟨areaIndex (1,2,3),true,(1807/5000)⟩⟩, .regular ⟨.polynomial 38,[134, 31, 14],⟨areaIndex (2,3,4),true,(188723/500000)⟩⟩,
   .regular ⟨.polynomial 40,[132, 130, 17],⟨areaIndex (2,4,5),true,(300853/1000000)⟩⟩, .regular ⟨.polynomial 41,[131, 9, 122],⟨areaIndex (2,5,7),true,(155347/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(155347/500000)⟩, ⟨areaIndex (2,4,5),true,(300853/1000000)⟩, ⟨areaIndex (2,3,4),true,(188723/500000)⟩,
   ⟨areaIndex (1,2,3),true,(1807/5000)⟩, ⟨areaIndex (0,5,7),true,(306119/1000000)⟩, ⟨areaIndex (0,4,9),true,(91999/250000)⟩,
   ⟨areaIndex (0,1,3),true,(300027/1000000)⟩, ⟨areaIndex (0,3,9),true,(702851/1000000)⟩, ⟨areaIndex (0,2,3),true,(11321/15625)⟩,
   ⟨areaIndex (1,2,7),true,(877/5000)⟩, ⟨areaIndex (2,7,8),true,(62347/500000)⟩, ⟨areaIndex (7,8,9),true,(103001/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 42,[17, 43, 124],⟨areaIndex (3,4,9),true,(67547/200000)⟩⟩, .regular ⟨.polynomial 51,[165, 8, 7, 46, 121],⟨areaIndex (0,1,9),true,(112031/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[166, 138, 10, 147, 118],⟨areaIndex (0,2,9),true,(21911/200000)⟩⟩, .regular ⟨.polynomial 6,[11, 3, 26, 140, 79],⟨areaIndex (0,2,7),true,(26381/100000)⟩⟩,
   .regular ⟨.polynomial 7,[26, 140, 149, 142, 120],⟨areaIndex (2,5,9),true,(77221/500000)⟩⟩, .regular ⟨.polynomial 9,[162, 141, 12, 142, 125],⟨areaIndex (3,7,9),true,(26071/250000)⟩⟩,
   .regular ⟨.polynomial 43,[165, 0, 163, 5, 123],⟨areaIndex (3,4,7),true,(70583/500000)⟩⟩, .regular ⟨.polynomial 52,[168, 7, 11, 29, 78],⟨areaIndex (0,2,5),true,(32859/200000)⟩⟩,
   .regular ⟨.polynomial 44,[9, 136, 3, 137, 84],⟨areaIndex (4,5,9),true,(107571/500000)⟩⟩, .regular ⟨.polynomial 53,[166, 20, 157, 3, 39],⟨areaIndex (3,7,8),true,(951/10000)⟩⟩,
   .regular ⟨.polynomial 11,[7, 134, 15, 141, 40],⟨areaIndex (2,4,9),true,(1717/15625)⟩⟩, .regular ⟨.polynomial 12,[145, 18, 27, 170, 0, 167, 131],⟨areaIndex (4,8,9),true,(13141/125000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(13141/125000)⟩, ⟨areaIndex (2,4,9),true,(1717/15625)⟩, ⟨areaIndex (3,7,8),true,(951/10000)⟩,
   ⟨areaIndex (4,5,9),true,(107571/500000)⟩, ⟨areaIndex (0,2,5),true,(32859/200000)⟩, ⟨areaIndex (3,4,7),true,(70583/500000)⟩,
   ⟨areaIndex (3,7,9),true,(26071/250000)⟩, ⟨areaIndex (2,5,9),true,(77221/500000)⟩, ⟨areaIndex (0,2,7),true,(26381/100000)⟩,
   ⟨areaIndex (0,2,9),true,(21911/200000)⟩, ⟨areaIndex (0,1,9),true,(112031/1000000)⟩, ⟨areaIndex (3,4,9),true,(67547/200000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 45,[14, 27, 141, 49, 13, 168, 88],⟨areaIndex (0,4,8),true,(103429/1000000)⟩⟩, .regular ⟨.polynomial 13,[151, 161, 13, 169, 150, 28, 39],⟨areaIndex (0,2,8),true,(11421/50000)⟩⟩,
   .regular ⟨.polynomial 15,[43, 150, 138, 22, 19, 151, 34],⟨areaIndex (0,7,9),true,(182503/1000000)⟩⟩, .regular ⟨.polynomial 16,[139, 153, 146, 144, 4, 114, 94],⟨areaIndex (2,4,7),true,(72949/500000)⟩⟩,
   .regular ⟨.polynomial 17,[24, 139, 153, 31, 173, 148, 123],⟨areaIndex (3,5,8),true,(41501/200000)⟩⟩, .regular ⟨.polynomial 54,[23, 28, 45, 165, 15, 7, 134],⟨areaIndex (1,7,8),true,(96489/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[21, 49, 162, 149, 40, 12, 94],⟨areaIndex (1,7,9),true,(186163/1000000)⟩⟩, .regular ⟨.polynomial 19,[148, 150, 20, 13, 157, 143, 39],⟨areaIndex (5,7,9),true,(165009/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[176, 168, 10],⟨areaIndex (0,3,7),true,(2811/10000)⟩⟩, .regular ⟨.polynomial 48,[8, 169, 146],⟨areaIndex (0,4,7),true,(289429/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[98, 159, 22],⟨areaIndex (3,5,7),false,(251653/500000)⟩⟩, .regular ⟨.polynomial 24,[160, 33, 13],⟨areaIndex (2,3,8),true,(156397/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(156397/500000)⟩, ⟨areaIndex (3,5,7),false,(251653/500000)⟩, ⟨areaIndex (0,4,7),true,(289429/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(2811/10000)⟩, ⟨areaIndex (5,7,9),true,(165009/1000000)⟩, ⟨areaIndex (1,7,9),true,(186163/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(96489/1000000)⟩, ⟨areaIndex (3,5,8),true,(41501/200000)⟩, ⟨areaIndex (2,4,7),true,(72949/500000)⟩,
   ⟨areaIndex (0,7,9),true,(182503/1000000)⟩, ⟨areaIndex (0,2,8),true,(11421/50000)⟩, ⟨areaIndex (0,4,8),true,(103429/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 26,[17, 18, 148],⟨areaIndex (3,4,9),true,(6769/20000)⟩⟩, .regular ⟨.polynomial 50,[16],⟨areaIndex (3,4,9),false,(132999/200000)⟩⟩,
   .regular ⟨.polynomial 29,[29],⟨areaIndex (1,2,5),true,(1807/5000)⟩⟩, .regular ⟨.polynomial 31,[28],⟨areaIndex (2,3,4),false,(699147/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,0,2, true⟩,[148, 165, 7, 24, 148],⟨areaIndex (0,2,7),false,(100301/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,0,5, false⟩,[149, 166, 8, 25, 148, 147],⟨areaIndex (0,5,7),false,(150639/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,1,5, false⟩,[150, 167, 9, 26, 191, 144, 142],⟨areaIndex (1,5,7),false,(806331/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,3,5, false⟩,[151, 168, 10, 27, 189, 169],⟨areaIndex (3,5,7),true,(34943/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,3,9, true⟩,[152, 169, 11, 28, 39, 168],⟨areaIndex (3,7,9),true,(104507/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[153, 9, 189, 19, 187, 34, 162],⟨areaIndex (4,5,8),true,(28769/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,0,9, false⟩,[47, 24, 182, 190, 41, 19],⟨areaIndex (0,8,9),true,(174597/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,1,2, false⟩,[48, 25, 183, 191, 199, 38, 44],⟨areaIndex (1,2,8),true,(162179/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(162179/1000000)⟩, ⟨areaIndex (0,8,9),true,(174597/1000000)⟩, ⟨areaIndex (4,5,8),true,(28769/250000)⟩,
   ⟨areaIndex (3,7,9),true,(104507/1000000)⟩, ⟨areaIndex (3,5,7),true,(34943/125000)⟩, ⟨areaIndex (1,5,7),false,(806331/1000000)⟩,
   ⟨areaIndex (0,5,7),false,(150639/200000)⟩, ⟨areaIndex (0,2,7),false,(100301/200000)⟩, ⟨areaIndex (2,3,4),false,(699147/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(1807/5000)⟩, ⟨areaIndex (3,4,9),false,(132999/200000)⟩, ⟨areaIndex (3,4,9),true,(6769/20000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,3), 7,0,9, true⟩,[153, 3, 21, 15, 153],⟨areaIndex (0,7,9),false,(40153/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,3,4, false⟩,[154, 4, 22, 16, 196, 12],⟨areaIndex (3,4,7),true,(142369/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,2,9, false⟩,[8, 161, 186, 53, 35, 33, 169],⟨areaIndex (2,8,9),true,(10263/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,7,9, true⟩,[154, 173, 179, 3, 20, 170, 163],⟨areaIndex (7,8,9),true,(52083/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[54, 165, 22, 180, 201, 194, 44],⟨areaIndex (0,5,8),true,(24121/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,4, false⟩,[13, 3, 25, 178, 156, 154],⟨areaIndex (1,4,7),false,(143491/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,3, false⟩,[118, 10, 42, 179, 162, 200],⟨areaIndex (0,3,7),false,(468251/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[119, 26, 175, 19, 207, 49, 204],⟨areaIndex (0,1,8),true,(114227/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[18, 168, 11, 6, 20, 178, 5],⟨areaIndex (2,7,8),true,(629/5000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[124, 25, 12, 13, 48, 18, 190],⟨areaIndex (1,2,7),true,(1849/10000)⟩⟩,
   .regular ⟨.polynomial 32,[194, 1],⟨areaIndex (0,2,3),true,(14513/20000)⟩⟩, .regular ⟨.polynomial 33,[195, 7],⟨areaIndex (0,3,9),true,(44001/62500)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(44001/62500)⟩, ⟨areaIndex (0,2,3),true,(14513/20000)⟩, ⟨areaIndex (1,2,7),true,(1849/10000)⟩,
   ⟨areaIndex (2,7,8),true,(629/5000)⟩, ⟨areaIndex (0,1,8),true,(114227/1000000)⟩, ⟨areaIndex (0,3,7),false,(468251/1000000)⟩,
   ⟨areaIndex (1,4,7),false,(143491/200000)⟩, ⟨areaIndex (0,5,8),true,(24121/200000)⟩, ⟨areaIndex (7,8,9),true,(52083/500000)⟩,
   ⟨areaIndex (2,8,9),true,(10263/100000)⟩, ⟨areaIndex (3,4,7),true,(142369/1000000)⟩, ⟨areaIndex (0,7,9),false,(40153/100000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 34,[4, 204, 190],⟨areaIndex (0,1,3),true,(300227/1000000)⟩⟩, .regular ⟨.polynomial 35,[36, 14, 37],⟨areaIndex (0,4,9),true,(191577/500000)⟩⟩,
   .regular ⟨.polynomial 36,[9, 198, 173],⟨areaIndex (0,5,7),true,(61321/200000)⟩⟩, .regular ⟨.polynomial 37,[5, 194, 188],⟨areaIndex (1,2,3),true,(3709/10000)⟩⟩,
   .regular ⟨.polynomial 56,[195, 33, 19],⟨areaIndex (1,3,9),true,(38367/100000)⟩⟩, .regular ⟨.polynomial 38,[190, 37, 15],⟨areaIndex (2,3,4),true,(381267/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[188, 186, 20],⟨areaIndex (2,4,5),true,(75269/250000)⟩⟩, .regular ⟨.polynomial 41,[187, 10, 178],⟨areaIndex (2,5,7),true,(1559/5000)⟩⟩,
   .regular ⟨.polynomial 42,[18, 23, 180],⟨areaIndex (3,4,9),true,(84969/250000)⟩⟩, .regular ⟨.polynomial 51,[221, 9, 8, 54, 177],⟨areaIndex (0,1,9),true,(112339/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[222, 194, 11, 203, 174],⟨areaIndex (0,2,9),true,(109703/1000000)⟩⟩, .regular ⟨.polynomial 6,[12, 3, 51, 196, 135],⟨areaIndex (0,2,7),true,(266303/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(266303/1000000)⟩, ⟨areaIndex (0,2,9),true,(109703/1000000)⟩, ⟨areaIndex (0,1,9),true,(112339/1000000)⟩,
   ⟨areaIndex (3,4,9),true,(84969/250000)⟩, ⟨areaIndex (2,5,7),true,(1559/5000)⟩, ⟨areaIndex (2,4,5),true,(75269/250000)⟩,
   ⟨areaIndex (2,3,4),true,(381267/1000000)⟩, ⟨areaIndex (1,3,9),true,(38367/100000)⟩, ⟨areaIndex (1,2,3),true,(3709/10000)⟩,
   ⟨areaIndex (0,5,7),true,(61321/200000)⟩, ⟨areaIndex (0,4,9),true,(191577/500000)⟩, ⟨areaIndex (0,1,3),true,(300227/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 7,[33, 196, 205, 198, 176],⟨areaIndex (2,5,9),true,(39373/250000)⟩⟩, .regular ⟨.polynomial 9,[40, 197, 13, 198, 181],⟨areaIndex (3,7,9),true,(104631/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[221, 0, 41, 5, 179],⟨areaIndex (3,4,7),true,(142903/1000000)⟩⟩, .regular ⟨.polynomial 52,[224, 7, 12, 36, 32],⟨areaIndex (0,2,5),true,(173383/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[9, 192, 3, 193, 140],⟨areaIndex (4,5,9),true,(215603/1000000)⟩⟩, .regular ⟨.polynomial 53,[44, 25, 213, 3, 28],⟨areaIndex (3,7,8),true,(97157/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[7, 190, 16, 197, 29],⟨areaIndex (2,4,9),true,(14269/125000)⟩⟩, .regular ⟨.polynomial 12,[201, 19, 28, 226, 0, 223, 187],⟨areaIndex (4,8,9),true,(52941/500000)⟩⟩,
   .regular ⟨.polynomial 45,[14, 27, 197, 54, 13, 224, 144],⟨areaIndex (0,4,8),true,(104989/1000000)⟩⟩, .regular ⟨.polynomial 13,[207, 217, 13, 225, 206, 28, 46],⟨areaIndex (0,2,8),true,(230283/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[48, 206, 194, 23, 20, 207, 42],⟨areaIndex (0,7,9),true,(185991/1000000)⟩⟩, .regular ⟨.polynomial 16,[195, 209, 202, 200, 4, 39, 150],⟨areaIndex (2,4,7),true,(29537/200000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(29537/200000)⟩, ⟨areaIndex (0,7,9),true,(185991/1000000)⟩, ⟨areaIndex (0,2,8),true,(230283/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(104989/1000000)⟩, ⟨areaIndex (4,8,9),true,(52941/500000)⟩, ⟨areaIndex (2,4,9),true,(14269/125000)⟩,
   ⟨areaIndex (3,7,8),true,(97157/1000000)⟩, ⟨areaIndex (4,5,9),true,(215603/1000000)⟩, ⟨areaIndex (0,2,5),true,(173383/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(142903/1000000)⟩, ⟨areaIndex (3,7,9),true,(104631/1000000)⟩, ⟨areaIndex (2,5,9),true,(39373/250000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 17,[25, 195, 209, 31, 51, 204, 43],⟨areaIndex (3,5,8),true,(104529/500000)⟩⟩, .regular ⟨.polynomial 54,[24, 33, 20, 221, 15, 7, 190],⟨areaIndex (1,7,8),true,(98927/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[22, 54, 218, 205, 47, 12, 150],⟨areaIndex (1,7,9),true,(96309/500000)⟩⟩, .regular ⟨.polynomial 19,[204, 206, 20, 13, 213, 199, 47],⟨areaIndex (5,7,9),true,(165687/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[232, 224, 10],⟨areaIndex (0,3,7),true,(283157/1000000)⟩⟩, .regular ⟨.polynomial 48,[8, 225, 202],⟨areaIndex (0,4,7),true,(290989/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[154, 215, 22],⟨areaIndex (3,5,7),false,(2511/5000)⟩⟩, .regular ⟨.polynomial 24,[216, 34, 13],⟨areaIndex (2,3,8),true,(315957/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[17, 18, 204],⟨areaIndex (3,4,9),true,(170267/500000)⟩⟩, .regular ⟨.polynomial 50,[16],⟨areaIndex (3,4,9),false,(332267/500000)⟩⟩,
   .regular ⟨.polynomial 29,[30],⟨areaIndex (1,2,5),true,(3709/10000)⟩⟩, .regular ⟨.polynomial 31,[28],⟨areaIndex (2,3,4),false,(174731/250000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(174731/250000)⟩, ⟨areaIndex (1,2,5),true,(3709/10000)⟩, ⟨areaIndex (3,4,9),false,(332267/500000)⟩,
   ⟨areaIndex (3,4,9),true,(170267/500000)⟩, ⟨areaIndex (2,3,8),true,(315957/1000000)⟩, ⟨areaIndex (3,5,7),false,(2511/5000)⟩,
   ⟨areaIndex (0,4,7),true,(290989/1000000)⟩, ⟨areaIndex (0,3,7),true,(283157/1000000)⟩, ⟨areaIndex (5,7,9),true,(165687/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(96309/500000)⟩, ⟨areaIndex (1,7,8),true,(98927/1000000)⟩, ⟨areaIndex (3,5,8),true,(104529/500000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 7,0,2, true⟩,[204, 221, 7, 24, 204],⟨areaIndex (0,2,7),false,(62431/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,0,5, false⟩,[205, 222, 8, 25, 204, 203],⟨areaIndex (0,5,7),false,(15059/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,1,5, false⟩,[206, 223, 9, 26, 247, 200, 198],⟨areaIndex (1,5,7),false,(805827/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,3,5, false⟩,[207, 224, 10, 27, 245, 225],⟨areaIndex (3,5,7),true,(17591/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,3,9, true⟩,[208, 225, 11, 28, 40, 224],⟨areaIndex (3,7,9),true,(104849/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[209, 9, 245, 19, 243, 34, 218],⟨areaIndex (4,5,8),true,(1151/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,0,9, false⟩,[47, 24, 238, 246, 42, 19],⟨areaIndex (0,8,9),true,(35353/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,1,2, false⟩,[48, 25, 239, 247, 255, 39, 45],⟨areaIndex (1,2,8),true,(83223/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,0,9, true⟩,[209, 3, 21, 15, 209],⟨areaIndex (0,7,9),false,(399131/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,3,4, false⟩,[210, 4, 22, 16, 252, 12],⟨areaIndex (3,4,7),true,(144073/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,2,9, false⟩,[8, 217, 242, 53, 35, 33, 225],⟨areaIndex (2,8,9),true,(25757/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,7,9, true⟩,[210, 229, 235, 3, 20, 226, 219],⟨areaIndex (7,8,9),true,(5247/50000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(5247/50000)⟩, ⟨areaIndex (2,8,9),true,(25757/250000)⟩, ⟨areaIndex (3,4,7),true,(144073/1000000)⟩,
   ⟨areaIndex (0,7,9),false,(399131/1000000)⟩, ⟨areaIndex (1,2,8),true,(83223/500000)⟩, ⟨areaIndex (0,8,9),true,(35353/200000)⟩,
   ⟨areaIndex (4,5,8),true,(1151/10000)⟩, ⟨areaIndex (3,7,9),true,(104849/1000000)⟩, ⟨areaIndex (3,5,7),true,(17591/62500)⟩,
   ⟨areaIndex (1,5,7),false,(805827/1000000)⟩, ⟨areaIndex (0,5,7),false,(15059/20000)⟩, ⟨areaIndex (0,2,7),false,(62431/125000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[54, 221, 22, 236, 257, 250, 45],⟨areaIndex (0,5,8),true,(7543/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,4, false⟩,[13, 3, 25, 234, 212, 210],⟨areaIndex (1,4,7),false,(717251/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,3, false⟩,[174, 10, 42, 235, 218, 256],⟨areaIndex (0,3,7),false,(467183/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[175, 26, 231, 19, 263, 50, 260],⟨areaIndex (0,1,8),true,(14281/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[18, 224, 11, 6, 20, 234, 5],⟨areaIndex (2,7,8),true,(15797/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[180, 25, 12, 13, 49, 18, 246],⟨areaIndex (1,2,7),true,(188513/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[250, 1],⟨areaIndex (0,2,3),true,(363113/500000)⟩⟩, .regular ⟨.polynomial 33,[251, 7],⟨areaIndex (0,3,9),true,(70479/100000)⟩⟩,
   .regular ⟨.polynomial 34,[4, 260, 246],⟨areaIndex (0,1,3),true,(37531/125000)⟩⟩, .regular ⟨.polynomial 35,[36, 14, 37],⟨areaIndex (0,4,9),true,(96909/250000)⟩⟩,
   .regular ⟨.polynomial 36,[9, 254, 229],⟨areaIndex (0,5,7),true,(4792/15625)⟩⟩, .regular ⟨.polynomial 37,[5, 250, 244],⟨areaIndex (1,2,3),true,(374513/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(374513/1000000)⟩, ⟨areaIndex (0,5,7),true,(4792/15625)⟩, ⟨areaIndex (0,4,9),true,(96909/250000)⟩,
   ⟨areaIndex (0,1,3),true,(37531/125000)⟩, ⟨areaIndex (0,3,9),true,(70479/100000)⟩, ⟨areaIndex (0,2,3),true,(363113/500000)⟩,
   ⟨areaIndex (1,2,7),true,(188513/1000000)⟩, ⟨areaIndex (2,7,8),true,(15797/125000)⟩, ⟨areaIndex (0,1,8),true,(14281/125000)⟩,
   ⟨areaIndex (0,3,7),false,(467183/1000000)⟩, ⟨areaIndex (1,4,7),false,(717251/1000000)⟩, ⟨areaIndex (0,5,8),true,(7543/62500)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 56,[251, 33, 19],⟨areaIndex (1,3,9),true,(390467/1000000)⟩⟩, .regular ⟨.polynomial 38,[246, 37, 15],⟨areaIndex (2,3,4),true,(192379/500000)⟩⟩,
   .regular ⟨.polynomial 40,[244, 242, 20],⟨areaIndex (2,4,5),true,(3011/10000)⟩⟩, .regular ⟨.polynomial 41,[243, 10, 234],⟨areaIndex (2,5,7),true,(39047/125000)⟩⟩,
   .regular ⟨.polynomial 42,[18, 23, 236],⟨areaIndex (3,4,9),true,(170961/500000)⟩⟩, .regular ⟨.polynomial 51,[277, 9, 8, 54, 233],⟨areaIndex (0,1,9),true,(56237/500000)⟩⟩,
   .regular ⟨.polynomial 5,[278, 250, 11, 259, 230],⟨areaIndex (0,2,9),true,(109781/1000000)⟩⟩, .regular ⟨.polynomial 6,[12, 3, 51, 252, 191],⟨areaIndex (0,2,7),true,(133947/500000)⟩⟩,
   .regular ⟨.polynomial 7,[33, 252, 261, 254, 232],⟨areaIndex (2,5,9),true,(31753/200000)⟩⟩, .regular ⟨.polynomial 9,[40, 253, 13, 254, 237],⟨areaIndex (3,7,9),true,(26233/250000)⟩⟩,
   .regular ⟨.polynomial 43,[277, 0, 41, 5, 235],⟨areaIndex (3,4,7),true,(14459/100000)⟩⟩, .regular ⟨.polynomial 52,[280, 7, 12, 36, 32],⟨areaIndex (0,2,5),true,(177211/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(177211/1000000)⟩, ⟨areaIndex (3,4,7),true,(14459/100000)⟩, ⟨areaIndex (3,7,9),true,(26233/250000)⟩,
   ⟨areaIndex (2,5,9),true,(31753/200000)⟩, ⟨areaIndex (0,2,7),true,(133947/500000)⟩, ⟨areaIndex (0,2,9),true,(109781/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(56237/500000)⟩, ⟨areaIndex (3,4,9),true,(170961/500000)⟩, ⟨areaIndex (2,5,7),true,(39047/125000)⟩,
   ⟨areaIndex (2,4,5),true,(3011/10000)⟩, ⟨areaIndex (2,3,4),true,(192379/500000)⟩, ⟨areaIndex (1,3,9),true,(390467/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 44,[9, 248, 3, 249, 196],⟨areaIndex (4,5,9),true,(215749/1000000)⟩⟩, .regular ⟨.polynomial 53,[44, 25, 269, 3, 28],⟨areaIndex (3,7,8),true,(98897/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[7, 246, 16, 253, 29],⟨areaIndex (2,4,9),true,(115901/1000000)⟩⟩, .regular ⟨.polynomial 12,[257, 19, 28, 282, 0, 279, 243],⟨areaIndex (4,8,9),true,(6639/62500)⟩⟩,
   .regular ⟨.polynomial 45,[14, 27, 253, 54, 13, 280, 200],⟨areaIndex (0,4,8),true,(52841/500000)⟩⟩, .regular ⟨.polynomial 13,[263, 273, 13, 281, 262, 28, 46],⟨areaIndex (0,2,8),true,(3608/15625)⟩⟩,
   .regular ⟨.polynomial 15,[48, 262, 250, 23, 20, 263, 42],⟨areaIndex (0,7,9),true,(186931/1000000)⟩⟩, .regular ⟨.polynomial 16,[251, 265, 258, 256, 4, 39, 206],⟨areaIndex (2,4,7),true,(37147/250000)⟩⟩,
   .regular ⟨.polynomial 17,[25, 251, 265, 31, 51, 260, 43],⟨areaIndex (3,5,8),true,(8417/40000)⟩⟩, .regular ⟨.polynomial 54,[24, 33, 20, 277, 15, 7, 246],⟨areaIndex (1,7,8),true,(100293/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[22, 54, 274, 261, 47, 12, 206],⟨areaIndex (1,7,9),true,(97387/500000)⟩⟩, .regular ⟨.polynomial 19,[260, 262, 20, 13, 269, 255, 47],⟨areaIndex (5,7,9),true,(165873/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(165873/1000000)⟩, ⟨areaIndex (1,7,9),true,(97387/500000)⟩, ⟨areaIndex (1,7,8),true,(100293/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(8417/40000)⟩, ⟨areaIndex (2,4,7),true,(37147/250000)⟩, ⟨areaIndex (0,7,9),true,(186931/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(3608/15625)⟩, ⟨areaIndex (0,4,8),true,(52841/500000)⟩, ⟨areaIndex (4,8,9),true,(6639/62500)⟩,
   ⟨areaIndex (2,4,9),true,(115901/1000000)⟩, ⟨areaIndex (3,7,8),true,(98897/1000000)⟩, ⟨areaIndex (4,5,9),true,(215749/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 55,[288, 280, 10],⟨areaIndex (0,3,7),true,(284897/1000000)⟩⟩, .regular ⟨.polynomial 48,[8, 281, 258],⟨areaIndex (0,4,7),true,(145841/500000)⟩⟩,
   .regular ⟨.polynomial 23,[210, 271, 22],⟨areaIndex (3,5,7),false,(62703/125000)⟩⟩, .regular ⟨.polynomial 24,[272, 34, 13],⟨areaIndex (2,3,8),true,(318273/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[17, 18, 260],⟨areaIndex (3,4,9),true,(171261/500000)⟩⟩, .regular ⟨.polynomial 50,[16],⟨areaIndex (3,4,9),false,(166097/250000)⟩⟩,
   .regular ⟨.polynomial 29,[30],⟨areaIndex (1,2,5),true,(374513/1000000)⟩⟩, .regular ⟨.polynomial 31,[28],⟨areaIndex (2,3,4),false,(6989/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,0,5, false⟩,[260, 277, 7, 24, 259, 258],⟨areaIndex (0,5,7),false,(752743/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,1,5, false⟩,[261, 278, 8, 25, 302, 255, 253],⟨areaIndex (1,5,7),false,(805401/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,3,5, false⟩,[262, 279, 9, 26, 300, 280],⟨areaIndex (3,5,7),true,(141537/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,3,9, true⟩,[263, 280, 10, 27, 39, 279],⟨areaIndex (3,7,9),true,(26279/250000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(26279/250000)⟩, ⟨areaIndex (3,5,7),true,(141537/500000)⟩, ⟨areaIndex (1,5,7),false,(805401/1000000)⟩,
   ⟨areaIndex (0,5,7),false,(752743/1000000)⟩, ⟨areaIndex (2,3,4),false,(6989/10000)⟩, ⟨areaIndex (1,2,5),true,(374513/1000000)⟩,
   ⟨areaIndex (3,4,9),false,(166097/250000)⟩, ⟨areaIndex (3,4,9),true,(171261/500000)⟩, ⟨areaIndex (2,3,8),true,(318273/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(62703/125000)⟩, ⟨areaIndex (0,4,7),true,(145841/500000)⟩, ⟨areaIndex (0,3,7),true,(284897/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[264, 8, 300, 18, 298, 33, 273],⟨areaIndex (4,5,8),true,(57551/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,0,9, false⟩,[46, 23, 293, 301, 41, 18],⟨areaIndex (0,8,9),true,(17751/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,1,2, false⟩,[47, 24, 294, 302, 310, 38, 44],⟨areaIndex (1,2,8),true,(42013/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,0,9, true⟩,[264, 3, 20, 14, 264],⟨areaIndex (0,7,9),false,(99281/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,3,4, false⟩,[265, 4, 21, 15, 307, 11],⟨areaIndex (3,4,7),true,(91/625)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,2,9, false⟩,[8, 272, 297, 52, 34, 32, 280],⟨areaIndex (2,8,9),true,(51599/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,7,9, true⟩,[265, 284, 290, 3, 19, 281, 274],⟨areaIndex (7,8,9),true,(52599/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[53, 276, 21, 291, 312, 305, 44],⟨areaIndex (0,5,8),true,(120707/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,4, false⟩,[12, 3, 24, 289, 267, 265],⟨areaIndex (1,4,7),false,(717099/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,3, false⟩,[229, 10, 41, 290, 273, 311],⟨areaIndex (0,3,7),false,(466627/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[230, 25, 286, 18, 318, 49, 315],⟨areaIndex (0,1,8),true,(457/4000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[17, 279, 11, 6, 19, 289, 5],⟨areaIndex (2,7,8),true,(7923/62500)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(7923/62500)⟩, ⟨areaIndex (0,1,8),true,(457/4000)⟩, ⟨areaIndex (0,3,7),false,(466627/1000000)⟩,
   ⟨areaIndex (1,4,7),false,(717099/1000000)⟩, ⟨areaIndex (0,5,8),true,(120707/1000000)⟩, ⟨areaIndex (7,8,9),true,(52599/500000)⟩,
   ⟨areaIndex (2,8,9),true,(51599/500000)⟩, ⟨areaIndex (3,4,7),true,(91/625)⟩, ⟨areaIndex (0,7,9),false,(99281/250000)⟩,
   ⟨areaIndex (1,2,8),true,(42013/250000)⟩, ⟨areaIndex (0,8,9),true,(17751/100000)⟩, ⟨areaIndex (4,5,8),true,(57551/500000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[235, 24, 12, 13, 48, 17, 301],⟨areaIndex (1,2,7),true,(47479/250000)⟩⟩, .regular ⟨.polynomial 32,[305, 1],⟨areaIndex (0,2,3),true,(363309/500000)⟩⟩,
   .regular ⟨.polynomial 33,[306, 7],⟨areaIndex (0,3,9),true,(88131/125000)⟩⟩, .regular ⟨.polynomial 34,[4, 315, 301],⟨areaIndex (0,1,3),true,(1201/4000)⟩⟩,
   .regular ⟨.polynomial 35,[35, 14, 36],⟨areaIndex (0,4,9),true,(48677/125000)⟩⟩, .regular ⟨.polynomial 36,[9, 309, 284],⟨areaIndex (0,5,7),true,(306707/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[5, 305, 299],⟨areaIndex (1,2,3),true,(93979/250000)⟩⟩, .regular ⟨.polynomial 56,[306, 32, 19],⟨areaIndex (1,3,9),true,(39289/100000)⟩⟩,
   .regular ⟨.polynomial 38,[301, 36, 15],⟨areaIndex (2,3,4),true,(96797/250000)⟩⟩, .regular ⟨.polynomial 39,[302, 9, 43],⟨areaIndex (2,3,8),true,(63733/200000)⟩⟩,
   .regular ⟨.polynomial 40,[300, 298, 21],⟨areaIndex (2,4,5),true,(150551/500000)⟩⟩, .regular ⟨.polynomial 41,[299, 11, 290],⟨areaIndex (2,5,7),true,(4887/15625)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(4887/15625)⟩, ⟨areaIndex (2,4,5),true,(150551/500000)⟩, ⟨areaIndex (2,3,8),true,(63733/200000)⟩,
   ⟨areaIndex (2,3,4),true,(96797/250000)⟩, ⟨areaIndex (1,3,9),true,(39289/100000)⟩, ⟨areaIndex (1,2,3),true,(93979/250000)⟩,
   ⟨areaIndex (0,5,7),true,(306707/1000000)⟩, ⟨areaIndex (0,4,9),true,(48677/125000)⟩, ⟨areaIndex (0,1,3),true,(1201/4000)⟩,
   ⟨areaIndex (0,3,9),true,(88131/125000)⟩, ⟨areaIndex (0,2,3),true,(363309/500000)⟩, ⟨areaIndex (1,2,7),true,(47479/250000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 42,[19, 24, 292],⟨areaIndex (3,4,9),true,(85929/250000)⟩⟩, .regular ⟨.polynomial 51,[333, 10, 9, 54, 289],⟨areaIndex (0,1,9),true,(112529/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[334, 306, 12, 315, 286],⟨areaIndex (0,2,9),true,(109833/1000000)⟩⟩, .regular ⟨.polynomial 6,[13, 3, 51, 308, 247],⟨areaIndex (0,2,7),true,(53747/200000)⟩⟩,
   .regular ⟨.polynomial 57,[9, 304, 33, 6, 248],⟨areaIndex (1,2,8),true,(85063/500000)⟩⟩, .regular ⟨.polynomial 7,[34, 309, 318, 311, 289],⟨areaIndex (2,5,9),true,(159249/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[41, 310, 15, 311, 294],⟨areaIndex (3,7,9),true,(13143/125000)⟩⟩, .regular ⟨.polynomial 43,[334, 0, 42, 6, 292],⟨areaIndex (3,4,7),true,(73019/500000)⟩⟩,
   .regular ⟨.polynomial 52,[337, 8, 14, 37, 34],⟨areaIndex (0,2,5),true,(89367/500000)⟩⟩, .regular ⟨.polynomial 44,[10, 305, 3, 306, 253],⟨areaIndex (4,5,9),true,(1079/5000)⟩⟩,
   .regular ⟨.polynomial 53,[45, 27, 326, 3, 30],⟨areaIndex (3,7,8),true,(25023/250000)⟩⟩, .regular ⟨.polynomial 11,[8, 303, 18, 310, 31],⟨areaIndex (2,4,9),true,(29229/250000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(29229/250000)⟩, ⟨areaIndex (3,7,8),true,(25023/250000)⟩, ⟨areaIndex (4,5,9),true,(1079/5000)⟩,
   ⟨areaIndex (0,2,5),true,(89367/500000)⟩, ⟨areaIndex (3,4,7),true,(73019/500000)⟩, ⟨areaIndex (3,7,9),true,(13143/125000)⟩,
   ⟨areaIndex (2,5,9),true,(159249/1000000)⟩, ⟨areaIndex (1,2,8),true,(85063/500000)⟩, ⟨areaIndex (0,2,7),true,(53747/200000)⟩,
   ⟨areaIndex (0,2,9),true,(109833/1000000)⟩, ⟨areaIndex (0,1,9),true,(112529/1000000)⟩, ⟨areaIndex (3,4,9),true,(85929/250000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 12,[314, 21, 30, 339, 0, 336, 300],⟨areaIndex (4,8,9),true,(10639/100000)⟩⟩, .regular ⟨.polynomial 45,[16, 29, 310, 55, 14, 337, 257],⟨areaIndex (0,4,8),true,(53039/500000)⟩⟩,
   .regular ⟨.polynomial 13,[320, 330, 14, 338, 319, 30, 47],⟨areaIndex (0,2,8),true,(231253/1000000)⟩⟩, .regular ⟨.polynomial 15,[49, 319, 307, 25, 22, 320, 43],⟨areaIndex (0,7,9),true,(187319/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[308, 322, 315, 313, 4, 41, 263],⟨areaIndex (2,4,7),true,(149191/1000000)⟩⟩, .regular ⟨.polynomial 54,[25, 34, 21, 333, 15, 6, 302],⟨areaIndex (1,7,8),true,(12607/125000)⟩⟩,
   .regular ⟨.polynomial 47,[23, 54, 330, 317, 47, 11, 262],⟨areaIndex (1,7,9),true,(195613/1000000)⟩⟩, .regular ⟨.polynomial 19,[316, 318, 20, 12, 325, 311, 47],⟨areaIndex (5,7,9),true,(165971/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[344, 336, 9],⟨areaIndex (0,3,7),true,(71523/250000)⟩⟩, .regular ⟨.polynomial 48,[7, 337, 314],⟨areaIndex (0,4,7),true,(146039/500000)⟩⟩,
   .regular ⟨.polynomial 23,[266, 327, 22],⟨areaIndex (3,5,7),false,(31327/62500)⟩⟩, .regular ⟨.polynomial 24,[328, 35, 12],⟨areaIndex (2,3,8),true,(15993/50000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(15993/50000)⟩, ⟨areaIndex (3,5,7),false,(31327/62500)⟩, ⟨areaIndex (0,4,7),true,(146039/500000)⟩,
   ⟨areaIndex (0,3,7),true,(71523/250000)⟩, ⟨areaIndex (5,7,9),true,(165971/1000000)⟩, ⟨areaIndex (1,7,9),true,(195613/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(12607/125000)⟩, ⟨areaIndex (2,4,7),true,(149191/1000000)⟩, ⟨areaIndex (0,7,9),true,(187319/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(231253/1000000)⟩, ⟨areaIndex (0,4,8),true,(53039/500000)⟩, ⟨areaIndex (4,8,9),true,(10639/100000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 26,[16, 17, 316],⟨areaIndex (3,4,9),true,(172091/500000)⟩⟩, .regular ⟨.polynomial 50,[15],⟨areaIndex (3,4,9),false,(664337/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[31],⟨areaIndex (1,2,5),true,(93979/250000)⟩⟩, .regular ⟨.polynomial 31,[28],⟨areaIndex (2,3,4),false,(349449/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,0,5, false⟩,[316, 333, 7, 24, 315, 314],⟨areaIndex (0,5,7),false,(752601/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,1,5, false⟩,[317, 334, 8, 25, 358, 311, 309],⟨areaIndex (1,5,7),false,(805109/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,3,5, false⟩,[318, 335, 9, 26, 356, 336],⟨areaIndex (3,5,7),true,(35523/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,3,9, true⟩,[319, 336, 10, 27, 40, 335],⟨areaIndex (3,7,9),true,(105271/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[320, 8, 356, 17, 354, 33, 329],⟨areaIndex (4,5,8),true,(115103/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,0,9, false⟩,[47, 22, 349, 357, 42, 17],⟨areaIndex (0,8,9),true,(177851/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,0,9, true⟩,[319, 2, 18, 13, 319],⟨areaIndex (0,7,9),false,(197887/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,3,4, false⟩,[320, 3, 19, 14, 362, 10],⟨areaIndex (3,4,7),true,(36689/250000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(36689/250000)⟩, ⟨areaIndex (0,7,9),false,(197887/500000)⟩, ⟨areaIndex (0,8,9),true,(177851/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(115103/1000000)⟩, ⟨areaIndex (3,7,9),true,(105271/1000000)⟩, ⟨areaIndex (3,5,7),true,(35523/125000)⟩,
   ⟨areaIndex (1,5,7),false,(805109/1000000)⟩, ⟨areaIndex (0,5,7),false,(752601/1000000)⟩, ⟨areaIndex (2,3,4),false,(349449/500000)⟩,
   ⟨areaIndex (1,2,5),true,(93979/250000)⟩, ⟨areaIndex (3,4,9),false,(664337/1000000)⟩, ⟨areaIndex (3,4,9),true,(172091/500000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,5), 8,2,9, false⟩,[7, 327, 352, 52, 33, 30, 335],⟨areaIndex (2,8,9),true,(51633/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,7,9, true⟩,[320, 339, 345, 32, 18, 336, 329],⟨areaIndex (7,8,9),true,(105299/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[53, 331, 20, 346, 367, 360, 44],⟨areaIndex (0,5,8),true,(24143/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,4, false⟩,[11, 3, 22, 344, 322, 320],⟨areaIndex (1,4,7),false,(716987/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,3, false⟩,[284, 9, 40, 345, 328, 366],⟨areaIndex (0,3,7),false,(466249/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[15, 333, 9, 5, 17, 343, 4],⟨areaIndex (2,7,8),true,(5081/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[289, 22, 10, 11, 47, 15, 355],⟨areaIndex (1,2,7),true,(19049/100000)⟩⟩, .regular ⟨.polynomial 32,[359, 1],⟨areaIndex (0,2,3),true,(1163/1600)⟩⟩,
   .regular ⟨.polynomial 33,[360, 6],⟨areaIndex (0,3,9),true,(705149/1000000)⟩⟩, .regular ⟨.polynomial 35,[31, 11, 32],⟨areaIndex (0,4,9),true,(390319/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[7, 362, 337],⟨areaIndex (0,5,7),true,(61343/200000)⟩⟩, .regular ⟨.polynomial 37,[4, 358, 352],⟨areaIndex (1,2,3),true,(37649/100000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(37649/100000)⟩, ⟨areaIndex (0,5,7),true,(61343/200000)⟩, ⟨areaIndex (0,4,9),true,(390319/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(705149/1000000)⟩, ⟨areaIndex (0,2,3),true,(1163/1600)⟩, ⟨areaIndex (1,2,7),true,(19049/100000)⟩,
   ⟨areaIndex (2,7,8),true,(5081/40000)⟩, ⟨areaIndex (0,3,7),false,(466249/1000000)⟩, ⟨areaIndex (1,4,7),false,(716987/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(24143/200000)⟩, ⟨areaIndex (7,8,9),true,(105299/1000000)⟩, ⟨areaIndex (2,8,9),true,(51633/500000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 56,[359, 29, 16],⟨areaIndex (1,3,9),true,(98471/250000)⟩⟩, .regular ⟨.polynomial 38,[354, 32, 13],⟨areaIndex (2,3,4),true,(388947/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[355, 8, 39],⟨areaIndex (2,3,8),true,(320117/1000000)⟩⟩, .regular ⟨.polynomial 40,[353, 351, 18],⟨areaIndex (2,4,5),true,(301103/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[352, 10, 343],⟨areaIndex (2,5,7),true,(12521/40000)⟩⟩, .regular ⟨.polynomial 42,[17, 21, 345],⟨areaIndex (3,4,9),true,(345027/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[386, 9, 62, 51, 342],⟨areaIndex (0,1,9),true,(112557/1000000)⟩⟩, .regular ⟨.polynomial 5,[387, 359, 11, 368, 339],⟨areaIndex (0,2,9),true,(109867/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[12, 3, 47, 361, 300],⟨areaIndex (0,2,7),true,(134593/500000)⟩⟩, .regular ⟨.polynomial 57,[9, 357, 30, 6, 301],⟨areaIndex (1,2,8),true,(171279/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[31, 362, 371, 364, 342],⟨areaIndex (2,5,9),true,(159437/1000000)⟩⟩, .regular ⟨.polynomial 9,[38, 363, 14, 364, 347],⟨areaIndex (3,7,9),true,(52641/500000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(52641/500000)⟩, ⟨areaIndex (2,5,9),true,(159437/1000000)⟩, ⟨areaIndex (1,2,8),true,(171279/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(134593/500000)⟩, ⟨areaIndex (0,2,9),true,(109867/1000000)⟩, ⟨areaIndex (0,1,9),true,(112557/1000000)⟩,
   ⟨areaIndex (3,4,9),true,(345027/1000000)⟩, ⟨areaIndex (2,5,7),true,(12521/40000)⟩, ⟨areaIndex (2,4,5),true,(301103/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(320117/1000000)⟩, ⟨areaIndex (2,3,4),true,(388947/1000000)⟩, ⟨areaIndex (1,3,9),true,(98471/250000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 43,[387, 0, 39, 6, 345],⟨areaIndex (3,4,7),true,(29413/200000)⟩⟩, .regular ⟨.polynomial 52,[390, 8, 14, 34, 31],⟨areaIndex (0,2,5),true,(179367/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[10, 358, 3, 359, 306],⟨areaIndex (4,5,9),true,(10791/50000)⟩⟩, .regular ⟨.polynomial 53,[42, 25, 379, 3, 28],⟨areaIndex (3,7,8),true,(12607/125000)⟩⟩,
   .regular ⟨.polynomial 11,[8, 356, 18, 363, 29],⟨areaIndex (2,4,9),true,(23507/200000)⟩⟩, .regular ⟨.polynomial 12,[367, 20, 28, 392, 0, 389, 353],⟨areaIndex (4,8,9),true,(106479/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[16, 27, 363, 51, 14, 390, 310],⟨areaIndex (0,4,8),true,(106351/1000000)⟩⟩, .regular ⟨.polynomial 13,[373, 383, 14, 391, 372, 28, 44],⟨areaIndex (0,2,8),true,(231483/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[46, 372, 360, 24, 22, 373, 40],⟨areaIndex (0,7,9),true,(187527/1000000)⟩⟩, .regular ⟨.polynomial 16,[361, 375, 368, 366, 4, 38, 316],⟨areaIndex (2,4,7),true,(149579/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[78, 32, 21, 386, 15, 6, 355],⟨areaIndex (1,7,8),true,(809/8000)⟩⟩, .regular ⟨.polynomial 47,[23, 51, 383, 370, 44, 11, 315],⟨areaIndex (1,7,9),true,(97989/500000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(97989/500000)⟩, ⟨areaIndex (1,7,8),true,(809/8000)⟩, ⟨areaIndex (2,4,7),true,(149579/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(187527/1000000)⟩, ⟨areaIndex (0,2,8),true,(231483/1000000)⟩, ⟨areaIndex (0,4,8),true,(106351/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(106479/1000000)⟩, ⟨areaIndex (2,4,9),true,(23507/200000)⟩, ⟨areaIndex (3,7,8),true,(12607/125000)⟩,
   ⟨areaIndex (4,5,9),true,(10791/50000)⟩, ⟨areaIndex (0,2,5),true,(179367/1000000)⟩, ⟨areaIndex (3,4,7),true,(29413/200000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 19,[369, 371, 20, 12, 378, 364, 44],⟨areaIndex (5,7,9),true,(166031/1000000)⟩⟩, .regular ⟨.polynomial 55,[397, 389, 9],⟨areaIndex (0,3,7),true,(35857/125000)⟩⟩,
   .regular ⟨.polynomial 48,[7, 390, 367],⟨areaIndex (0,4,7),true,(292351/1000000)⟩⟩, .regular ⟨.polynomial 23,[319, 380, 22],⟨areaIndex (3,5,7),false,(20039/40000)⟩⟩,
   .regular ⟨.polynomial 24,[381, 34, 12],⟨areaIndex (2,3,8),true,(320881/1000000)⟩⟩, .regular ⟨.polynomial 26,[16, 17, 369],⟨areaIndex (3,4,9),true,(345347/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[15],⟨areaIndex (3,4,9),false,(664317/1000000)⟩⟩, .regular ⟨.polynomial 29,[31],⟨areaIndex (1,2,5),true,(37649/100000)⟩⟩,
   .regular ⟨.polynomial 31,[28],⟨areaIndex (2,3,4),false,(698897/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,0,5, false⟩,[369, 386, 7, 24, 368, 367],⟨areaIndex (0,5,7),false,(75251/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,1,5, false⟩,[370, 387, 8, 25, 411, 364, 362],⟨areaIndex (1,5,7),false,(402461/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,3,5, false⟩,[371, 388, 9, 26, 409, 389],⟨areaIndex (3,5,7),true,(56979/200000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(56979/200000)⟩, ⟨areaIndex (1,5,7),false,(402461/500000)⟩, ⟨areaIndex (0,5,7),false,(75251/100000)⟩,
   ⟨areaIndex (2,3,4),false,(698897/1000000)⟩, ⟨areaIndex (1,2,5),true,(37649/100000)⟩, ⟨areaIndex (3,4,9),false,(664317/1000000)⟩,
   ⟨areaIndex (3,4,9),true,(345347/1000000)⟩, ⟨areaIndex (2,3,8),true,(320881/1000000)⟩, ⟨areaIndex (3,5,7),false,(20039/40000)⟩,
   ⟨areaIndex (0,4,7),true,(292351/1000000)⟩, ⟨areaIndex (0,3,7),true,(35857/125000)⟩, ⟨areaIndex (5,7,9),true,(166031/1000000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 7,3,9, true⟩,[372, 389, 10, 27, 39, 388],⟨areaIndex (3,7,9),true,(105363/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,0,9, false⟩,[44, 21, 401, 409, 40, 16],⟨areaIndex (0,8,9),true,(22257/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,0,9, true⟩,[371, 1, 17, 12, 371],⟨areaIndex (0,7,9),false,(197459/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,3,4, false⟩,[372, 2, 18, 13, 414, 9],⟨areaIndex (3,4,7),true,(147533/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,2,9, false⟩,[6, 379, 404, 49, 32, 29, 387],⟨areaIndex (2,8,9),true,(20659/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,7,9, true⟩,[372, 391, 397, 31, 17, 388, 381],⟨areaIndex (7,8,9),true,(105343/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[50, 383, 19, 398, 419, 412, 43],⟨areaIndex (0,5,8),true,(1509/12500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,4, false⟩,[10, 3, 21, 396, 374, 372],⟨areaIndex (1,4,7),false,(716911/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,3, false⟩,[336, 8, 39, 397, 380, 418],⟨areaIndex (0,3,7),false,(466001/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[14, 385, 8, 5, 16, 395, 4],⟨areaIndex (2,7,8),true,(31797/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[341, 21, 9, 10, 46, 14, 407],⟨areaIndex (1,2,7),true,(190743/1000000)⟩⟩, .regular ⟨.polynomial 32,[411, 1],⟨areaIndex (0,2,3),true,(363519/500000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(363519/500000)⟩, ⟨areaIndex (1,2,7),true,(190743/1000000)⟩, ⟨areaIndex (2,7,8),true,(31797/250000)⟩,
   ⟨areaIndex (0,3,7),false,(466001/1000000)⟩, ⟨areaIndex (1,4,7),false,(716911/1000000)⟩, ⟨areaIndex (0,5,8),true,(1509/12500)⟩,
   ⟨areaIndex (7,8,9),true,(105343/1000000)⟩, ⟨areaIndex (2,8,9),true,(20659/200000)⟩, ⟨areaIndex (3,4,7),true,(147533/1000000)⟩,
   ⟨areaIndex (0,7,9),false,(197459/500000)⟩, ⟨areaIndex (0,8,9),true,(22257/125000)⟩, ⟨areaIndex (3,7,9),true,(105363/1000000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 33,[412, 6],⟨areaIndex (0,3,9),true,(705193/1000000)⟩⟩, .regular ⟨.polynomial 35,[30, 11, 31],⟨areaIndex (0,4,9),true,(195443/500000)⟩⟩,
   .regular ⟨.polynomial 36,[7, 414, 389],⟨areaIndex (0,5,7),true,(1917/6250)⟩⟩, .regular ⟨.polynomial 37,[4, 410, 404],⟨areaIndex (1,2,3),true,(376743/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[411, 28, 15],⟨areaIndex (1,3,9),true,(394341/1000000)⟩⟩, .regular ⟨.polynomial 38,[406, 31, 13],⟨areaIndex (2,3,4),true,(12191/31250)⟩⟩,
   .regular ⟨.polynomial 39,[407, 8, 38],⟨areaIndex (2,3,8),true,(80261/250000)⟩⟩, .regular ⟨.polynomial 41,[403, 9, 394],⟨areaIndex (2,5,7),true,(78297/250000)⟩⟩,
   .regular ⟨.polynomial 42,[16, 19, 396],⟨areaIndex (3,4,9),true,(43237/125000)⟩⟩, .regular ⟨.polynomial 51,[437, 8, 113, 49, 393],⟨areaIndex (0,1,9),true,(56287/500000)⟩⟩,
   .regular ⟨.polynomial 5,[438, 410, 10, 419, 390],⟨areaIndex (0,2,9),true,(109889/1000000)⟩⟩, .regular ⟨.polynomial 6,[11, 3, 45, 412, 351],⟨areaIndex (0,2,7),true,(134719/500000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(134719/500000)⟩, ⟨areaIndex (0,2,9),true,(109889/1000000)⟩, ⟨areaIndex (0,1,9),true,(56287/500000)⟩,
   ⟨areaIndex (3,4,9),true,(43237/125000)⟩, ⟨areaIndex (2,5,7),true,(78297/250000)⟩, ⟨areaIndex (2,3,8),true,(80261/250000)⟩,
   ⟨areaIndex (2,3,4),true,(12191/31250)⟩, ⟨areaIndex (1,3,9),true,(394341/1000000)⟩, ⟨areaIndex (1,2,3),true,(376743/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(1917/6250)⟩, ⟨areaIndex (0,4,9),true,(195443/500000)⟩, ⟨areaIndex (0,3,9),true,(705193/1000000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 57,[8, 408, 28, 5, 352],⟨areaIndex (1,2,8),true,(171893/1000000)⟩⟩, .regular ⟨.polynomial 7,[29, 413, 422, 415, 393],⟨areaIndex (2,5,9),true,(79757/500000)⟩⟩,
   .regular ⟨.polynomial 9,[36, 414, 13, 415, 398],⟨areaIndex (3,7,9),true,(105367/1000000)⟩⟩, .regular ⟨.polynomial 43,[438, 0, 37, 6, 396],⟨areaIndex (3,4,7),true,(73867/500000)⟩⟩,
   .regular ⟨.polynomial 52,[441, 8, 13, 32, 29],⟨areaIndex (0,2,5),true,(179649/1000000)⟩⟩, .regular ⟨.polynomial 44,[61, 409, 3, 410, 357],⟨areaIndex (4,5,9),true,(53957/250000)⟩⟩,
   .regular ⟨.polynomial 53,[40, 24, 430, 3, 27],⟨areaIndex (3,7,8),true,(10133/100000)⟩⟩, .regular ⟨.polynomial 11,[8, 407, 17, 414, 28],⟨areaIndex (2,4,9),true,(14741/125000)⟩⟩,
   .regular ⟨.polynomial 12,[418, 19, 27, 443, 0, 440, 404],⟨areaIndex (4,8,9),true,(106531/1000000)⟩⟩, .regular ⟨.polynomial 45,[15, 26, 414, 49, 65, 441, 361],⟨areaIndex (0,4,8),true,(26633/250000)⟩⟩,
   .regular ⟨.polynomial 13,[424, 434, 14, 442, 423, 27, 42],⟨areaIndex (0,2,8),true,(231633/1000000)⟩⟩, .regular ⟨.polynomial 15,[44, 423, 411, 23, 21, 424, 38],⟨areaIndex (0,7,9),true,(9383/50000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(9383/50000)⟩, ⟨areaIndex (0,2,8),true,(231633/1000000)⟩, ⟨areaIndex (0,4,8),true,(26633/250000)⟩,
   ⟨areaIndex (4,8,9),true,(106531/1000000)⟩, ⟨areaIndex (2,4,9),true,(14741/125000)⟩, ⟨areaIndex (3,7,8),true,(10133/100000)⟩,
   ⟨areaIndex (4,5,9),true,(53957/250000)⟩, ⟨areaIndex (0,2,5),true,(179649/1000000)⟩, ⟨areaIndex (3,4,7),true,(73867/500000)⟩,
   ⟨areaIndex (3,7,9),true,(105367/1000000)⟩, ⟨areaIndex (2,5,9),true,(79757/500000)⟩, ⟨areaIndex (1,2,8),true,(171893/1000000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 16,[412, 426, 419, 417, 4, 36, 367],⟨areaIndex (2,4,7),true,(37457/250000)⟩⟩, .regular ⟨.polynomial 54,[129, 31, 20, 437, 15, 6, 406],⟨areaIndex (1,7,8),true,(20253/200000)⟩⟩,
   .regular ⟨.polynomial 47,[22, 49, 434, 421, 42, 11, 366],⟨areaIndex (1,7,9),true,(24519/125000)⟩⟩, .regular ⟨.polynomial 19,[420, 422, 71, 12, 429, 415, 42],⟨areaIndex (5,7,9),true,(41517/250000)⟩⟩,
   .regular ⟨.polynomial 55,[448, 440, 9],⟨areaIndex (0,3,7),true,(28733/100000)⟩⟩, .regular ⟨.polynomial 48,[7, 441, 418],⟨areaIndex (0,4,7),true,(73133/250000)⟩⟩,
   .regular ⟨.polynomial 24,[431, 32, 11],⟨areaIndex (2,3,8),true,(160759/500000)⟩⟩, .regular ⟨.polynomial 26,[15, 16, 419],⟨areaIndex (3,4,9),true,(346101/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[14],⟨areaIndex (3,4,9),false,(664309/1000000)⟩⟩, .regular ⟨.polynomial 29,[29],⟨areaIndex (1,2,5),true,(376743/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,0,5, false⟩,[418, 435, 5, 22, 417, 416],⟨areaIndex (0,5,7),false,(752453/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,3,5, false⟩,[419, 436, 6, 23, 457, 437],⟨areaIndex (3,5,7),true,(57067/200000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(57067/200000)⟩, ⟨areaIndex (0,5,7),false,(752453/1000000)⟩, ⟨areaIndex (1,2,5),true,(376743/1000000)⟩,
   ⟨areaIndex (3,4,9),false,(664309/1000000)⟩, ⟨areaIndex (3,4,9),true,(346101/1000000)⟩, ⟨areaIndex (2,3,8),true,(160759/500000)⟩,
   ⟨areaIndex (0,4,7),true,(73133/250000)⟩, ⟨areaIndex (0,3,7),true,(28733/100000)⟩, ⟨areaIndex (5,7,9),true,(41517/250000)⟩,
   ⟨areaIndex (1,7,9),true,(24519/125000)⟩, ⟨areaIndex (1,7,8),true,(20253/200000)⟩, ⟨areaIndex (2,4,7),true,(37457/250000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 7,3,9, true⟩,[420, 437, 7, 24, 35, 436],⟨areaIndex (3,7,9),true,(52709/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,0,9, false⟩,[40, 18, 449, 457, 36, 13],⟨areaIndex (0,8,9),true,(178187/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,0,9, true⟩,[419, 1, 14, 9, 419],⟨areaIndex (0,7,9),false,(394389/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,3,4, false⟩,[420, 2, 15, 10, 462, 7],⟨areaIndex (3,4,7),true,(37007/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,2,9, false⟩,[5, 427, 452, 45, 29, 26, 435],⟨areaIndex (2,8,9),true,(25827/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,7,9, true⟩,[420, 439, 445, 28, 14, 436, 429],⟨areaIndex (7,8,9),true,(26341/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[46, 431, 16, 446, 467, 460, 39],⟨areaIndex (0,5,8),true,(30181/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,4, false⟩,[58, 3, 18, 444, 422, 420],⟨areaIndex (1,4,7),false,(11201/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,3, false⟩,[384, 8, 36, 445, 428, 466],⟨areaIndex (0,3,7),false,(465843/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[12, 433, 8, 5, 14, 443, 4],⟨areaIndex (2,7,8),true,(15911/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[389, 18, 9, 10, 42, 12, 455],⟨areaIndex (1,2,7),true,(190863/1000000)⟩⟩, .regular ⟨.polynomial 32,[459, 1],⟨areaIndex (0,2,3),true,(363569/500000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(363569/500000)⟩, ⟨areaIndex (1,2,7),true,(190863/1000000)⟩, ⟨areaIndex (2,7,8),true,(15911/125000)⟩,
   ⟨areaIndex (0,3,7),false,(465843/1000000)⟩, ⟨areaIndex (1,4,7),false,(11201/15625)⟩, ⟨areaIndex (0,5,8),true,(30181/250000)⟩,
   ⟨areaIndex (7,8,9),true,(26341/250000)⟩, ⟨areaIndex (2,8,9),true,(25827/250000)⟩, ⟨areaIndex (3,4,7),true,(37007/250000)⟩,
   ⟨areaIndex (0,7,9),false,(394389/1000000)⟩, ⟨areaIndex (0,8,9),true,(178187/1000000)⟩, ⟨areaIndex (3,7,9),true,(52709/500000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 33,[460, 6],⟨areaIndex (0,3,9),true,(352607/500000)⟩⟩, .regular ⟨.polynomial 35,[27, 11, 28],⟨areaIndex (0,4,9),true,(313/800)⟩⟩,
   .regular ⟨.polynomial 36,[7, 462, 437],⟨areaIndex (0,5,7),true,(76681/250000)⟩⟩, .regular ⟨.polynomial 37,[4, 458, 452],⟨areaIndex (1,2,3),true,(376863/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[459, 25, 15],⟨areaIndex (1,3,9),true,(39457/100000)⟩⟩, .regular ⟨.polynomial 38,[454, 28, 13],⟨areaIndex (2,3,4),true,(48857/125000)⟩⟩,
   .regular ⟨.polynomial 39,[455, 8, 35],⟨areaIndex (2,3,8),true,(160809/500000)⟩⟩, .regular ⟨.polynomial 41,[451, 9, 442],⟨areaIndex (2,5,7),true,(39161/125000)⟩⟩,
   .regular ⟨.polynomial 42,[16, 19, 444],⟨areaIndex (3,4,9),true,(173223/500000)⟩⟩, .regular ⟨.polynomial 51,[485, 8, 161, 46, 441],⟨areaIndex (0,1,9),true,(14073/125000)⟩⟩,
   .regular ⟨.polynomial 5,[486, 458, 10, 467, 438],⟨areaIndex (0,2,9),true,(109903/1000000)⟩⟩, .regular ⟨.polynomial 6,[11, 3, 42, 460, 399],⟨areaIndex (0,2,7),true,(134791/500000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(134791/500000)⟩, ⟨areaIndex (0,2,9),true,(109903/1000000)⟩, ⟨areaIndex (0,1,9),true,(14073/125000)⟩,
   ⟨areaIndex (3,4,9),true,(173223/500000)⟩, ⟨areaIndex (2,5,7),true,(39161/125000)⟩, ⟨areaIndex (2,3,8),true,(160809/500000)⟩,
   ⟨areaIndex (2,3,4),true,(48857/125000)⟩, ⟨areaIndex (1,3,9),true,(39457/100000)⟩, ⟨areaIndex (1,2,3),true,(376863/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(76681/250000)⟩, ⟨areaIndex (0,4,9),true,(313/800)⟩, ⟨areaIndex (0,3,9),true,(352607/500000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 57,[8, 456, 26, 5, 400],⟨areaIndex (1,2,8),true,(172233/1000000)⟩⟩, .regular ⟨.polynomial 7,[27, 461, 470, 463, 441],⟨areaIndex (2,5,9),true,(39887/250000)⟩⟩,
   .regular ⟨.polynomial 9,[33, 462, 13, 463, 446],⟨areaIndex (3,7,9),true,(5271/50000)⟩⟩, .regular ⟨.polynomial 43,[486, 0, 34, 6, 444],⟨areaIndex (3,4,7),true,(74077/500000)⟩⟩,
   .regular ⟨.polynomial 44,[108, 456, 2, 457, 404],⟨areaIndex (4,5,9),true,(215831/1000000)⟩⟩, .regular ⟨.polynomial 53,[36, 23, 477, 2, 26],⟨areaIndex (3,7,8),true,(101621/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[7, 454, 16, 461, 27],⟨areaIndex (2,4,9),true,(4727/40000)⟩⟩, .regular ⟨.polynomial 12,[465, 18, 26, 490, 0, 487, 451],⟨areaIndex (4,8,9),true,(53281/500000)⟩⟩,
   .regular ⟨.polynomial 45,[14, 25, 461, 45, 112, 488, 408],⟨areaIndex (0,4,8),true,(13331/125000)⟩⟩, .regular ⟨.polynomial 15,[39, 469, 457, 21, 19, 470, 84],⟨areaIndex (0,7,9),true,(93873/500000)⟩⟩,
   .regular ⟨.polynomial 54,[174, 28, 17, 482, 12, 4, 451],⟨areaIndex (1,7,8),true,(101343/1000000)⟩⟩, .regular ⟨.polynomial 47,[19, 43, 479, 466, 37, 8, 411],⟨areaIndex (1,7,9),true,(2453/12500)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(2453/12500)⟩, ⟨areaIndex (1,7,8),true,(101343/1000000)⟩, ⟨areaIndex (0,7,9),true,(93873/500000)⟩,
   ⟨areaIndex (0,4,8),true,(13331/125000)⟩, ⟨areaIndex (4,8,9),true,(53281/500000)⟩, ⟨areaIndex (2,4,9),true,(4727/40000)⟩,
   ⟨areaIndex (3,7,8),true,(101621/1000000)⟩, ⟨areaIndex (4,5,9),true,(215831/1000000)⟩, ⟨areaIndex (3,4,7),true,(74077/500000)⟩,
   ⟨areaIndex (3,7,9),true,(5271/50000)⟩, ⟨areaIndex (2,5,9),true,(39887/250000)⟩, ⟨areaIndex (1,2,8),true,(172233/1000000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 55,[492, 484, 6],⟨areaIndex (0,3,7),true,(287621/1000000)⟩⟩, .regular ⟨.polynomial 24,[474, 27, 7],⟨areaIndex (2,3,8),true,(321909/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[10, 11, 462],⟨areaIndex (3,4,9),true,(173287/500000)⟩⟩, .regular ⟨.polynomial 50,[10],⟨areaIndex (3,4,9),false,(332153/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,0,2, true⟩,[460, 477, 3, 16, 460],⟨areaIndex (0,2,7),false,(61873/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,0,5, false⟩,[461, 478, 4, 17, 460, 459],⟨areaIndex (0,5,7),false,(752419/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,3,5, false⟩,[462, 479, 5, 18, 500, 480],⟨areaIndex (3,5,7),true,(142803/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,3,9, true⟩,[463, 480, 6, 19, 30, 479],⟨areaIndex (3,7,9),true,(105451/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,0,9, false⟩,[35, 14, 492, 500, 31, 10],⟨areaIndex (0,8,9),true,(44567/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,0,9, true⟩,[462, 1, 11, 8, 462],⟨areaIndex (0,7,9),false,(78813/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,3,4, false⟩,[463, 2, 12, 9, 505, 7],⟨areaIndex (3,4,7),true,(29667/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,2,9, false⟩,[5, 470, 495, 40, 24, 21, 478],⟨areaIndex (2,8,9),true,(51657/500000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(51657/500000)⟩, ⟨areaIndex (3,4,7),true,(29667/200000)⟩, ⟨areaIndex (0,7,9),false,(78813/200000)⟩,
   ⟨areaIndex (0,8,9),true,(44567/250000)⟩, ⟨areaIndex (3,7,9),true,(105451/1000000)⟩, ⟨areaIndex (3,5,7),true,(142803/500000)⟩,
   ⟨areaIndex (0,5,7),false,(752419/1000000)⟩, ⟨areaIndex (0,2,7),false,(61873/125000)⟩, ⟨areaIndex (3,4,9),false,(332153/500000)⟩,
   ⟨areaIndex (3,4,9),true,(173287/500000)⟩, ⟨areaIndex (2,3,8),true,(321909/1000000)⟩, ⟨areaIndex (0,3,7),true,(287621/1000000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,4), 8,7,9, true⟩,[463, 482, 488, 23, 12, 479, 472],⟨areaIndex (7,8,9),true,(52687/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[41, 474, 14, 489, 510, 503, 34],⟨areaIndex (0,5,8),true,(60363/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[10, 474, 6, 3, 12, 484, 2],⟨areaIndex (2,7,8),true,(127349/1000000)⟩⟩, .regular ⟨.polynomial 32,[499, 0],⟨areaIndex (0,2,3),true,(727199/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[500, 3],⟨areaIndex (0,3,9),true,(88153/125000)⟩⟩, .regular ⟨.polynomial 35,[20, 8, 21],⟨areaIndex (0,4,9),true,(195739/500000)⟩⟩,
   .regular ⟨.polynomial 36,[4, 502, 477],⟨areaIndex (0,5,7),true,(153363/500000)⟩⟩, .regular ⟨.polynomial 56,[498, 19, 11],⟨areaIndex (1,3,9),true,(394691/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[488, 5, 479],⟨areaIndex (2,5,7),true,(313349/1000000)⟩⟩, .regular ⟨.polynomial 42,[10, 13, 481],⟨areaIndex (3,4,9),true,(173393/500000)⟩⟩,
   .regular ⟨.polynomial 5,[522, 494, 6, 503, 474],⟨areaIndex (0,2,9),true,(109911/1000000)⟩⟩, .regular ⟨.polynomial 9,[22, 495, 6, 496, 479],⟨areaIndex (3,7,9),true,(26363/250000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(26363/250000)⟩, ⟨areaIndex (0,2,9),true,(109911/1000000)⟩, ⟨areaIndex (3,4,9),true,(173393/500000)⟩,
   ⟨areaIndex (2,5,7),true,(313349/1000000)⟩, ⟨areaIndex (1,3,9),true,(394691/1000000)⟩, ⟨areaIndex (0,5,7),true,(153363/500000)⟩,
   ⟨areaIndex (0,4,9),true,(195739/500000)⟩, ⟨areaIndex (0,3,9),true,(88153/125000)⟩, ⟨areaIndex (0,2,3),true,(727199/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(127349/1000000)⟩, ⟨areaIndex (0,5,8),true,(60363/500000)⟩, ⟨areaIndex (7,8,9),true,(52687/500000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 43,[519, 0, 23, 2, 477],⟨areaIndex (3,4,7),true,(148413/1000000)⟩⟩, .regular ⟨.polynomial 58,[505, 3, 5, 490, 440],⟨areaIndex (1,3,4),true,(405193/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[25, 13, 510, 2, 16],⟨areaIndex (3,7,8),true,(101797/1000000)⟩⟩, .regular ⟨.polynomial 11,[4, 487, 9, 494, 17],⟨areaIndex (2,4,9),true,(14791/125000)⟩⟩,
   .regular ⟨.polynomial 16,[488, 502, 495, 493, 0, 21, 443],⟨areaIndex (2,4,7),true,(150079/1000000)⟩⟩, .regular ⟨.polynomial 17,[13, 488, 502, 15, 28, 497, 24],⟨areaIndex (3,5,8),true,(213351/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[522, 514, 3],⟨areaIndex (0,3,7),true,(287797/1000000)⟩⟩, .regular ⟨.polynomial 22,[504, 2, 6],⟨areaIndex (2,3,4),true,(97873/250000)⟩⟩,
   .regular ⟨.polynomial 23,[444, 505, 11],⟨areaIndex (3,5,7),false,(500651/1000000)⟩⟩, .regular ⟨.polynomial 24,[506, 18, 6],⟨areaIndex (2,3,8),true,(161073/500000)⟩⟩,
   .regular ⟨.polynomial 26,[9, 10, 494],⟨areaIndex (3,4,9),true,(69373/200000)⟩⟩, .regular ⟨.polynomial 59,[8, 11, 22],⟨areaIndex (3,8,9),true,(312623/1000000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(312623/1000000)⟩, ⟨areaIndex (3,4,9),true,(69373/200000)⟩, ⟨areaIndex (2,3,8),true,(161073/500000)⟩,
   ⟨areaIndex (3,5,7),false,(500651/1000000)⟩, ⟨areaIndex (2,3,4),true,(97873/250000)⟩, ⟨areaIndex (0,3,7),true,(287797/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(213351/1000000)⟩, ⟨areaIndex (2,4,7),true,(150079/1000000)⟩, ⟨areaIndex (2,4,9),true,(14791/125000)⟩,
   ⟨areaIndex (3,7,8),true,(101797/1000000)⟩, ⟨areaIndex (1,3,4),true,(405193/1000000)⟩, ⟨areaIndex (3,4,7),true,(148413/1000000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,3,5, true⟩,[448, 6, 504, 2, 448],⟨areaIndex (3,5,8),false,(245927/500000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (3,5,8),false,(245927/500000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(287797/1000000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(88153/125000)⟩,
   ⟨areaIndex (0,5,7),true,(153363/500000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,3,4),true,(405193/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (2,3,4),true,(97873/250000)⟩, ⟨areaIndex (2,3,4),false,(698897/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(313349/1000000)⟩,
   ⟨areaIndex (3,4,9),true,(69373/200000)⟩, ⟨areaIndex (3,5,7),false,(500651/1000000)⟩, ⟨areaIndex (3,5,8),false,(245927/500000)⟩,
   ⟨areaIndex (3,8,9),true,(312623/1000000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩]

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
  have hb30 := replay_sound hs hx hr hb29 steps29_checked
  have hb31 := replay_sound hs hx hr hb30 steps30_checked
  have hb32 := replay_sound hs hx hr hb31 steps31_checked
  have hb33 := replay_sound hs hx hr hb32 steps32_checked
  have hb34 := replay_sound hs hx hr hb33 steps33_checked
  have hb35 := replay_sound hs hx hr hb34 steps34_checked
  have hb36 := replay_sound hs hx hr hb35 steps35_checked
  have hb37 := replay_sound hs hx hr hb36 steps36_checked
  have hb38 := replay_sound hs hx hr hb37 steps37_checked
  have hb39 := replay_sound hs hx hr hb38 steps38_checked
  have hb40 := replay_sound hs hx hr hb39 steps39_checked
  have hb41 := replay_sound hs hx hr hb40 steps40_checked
  have hsub : exported.all (state40.contains) = true := by decide +kernel
  intro e he
  exact hb41 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmmmmpmmStage0
