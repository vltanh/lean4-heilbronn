module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_EF/rmpmpmmmm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmpmmmmStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(7689/10000)), ((21139/200000),(201211/500000)), ((226167/500000),(881577/1000000)), ((606061/1000000),(907/1000)), ((21139/200000),(881577/1000000)), ((606061/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((20401/62500),(788577/1000000)), ((119863/1000000),(117717/200000)), ((117341/500000),(907/1000)), ((370533/1000000),(907/1000)), ((125449/200000),(1)), ((119863/1000000),(737189/1000000))]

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
   Bracket.fact (1,7,8) true, Bracket.fact (2,7,8) false, Bracket.fact (7,8,9) false,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) true, Bracket.fact (5,7,8) true,
   Bracket.fact (1,4,7) false, Bracket.fact (1,4,8) false, Bracket.fact (0,4,7) false,
   Bracket.fact (1,5,7) false, Bracket.fact (0,4,8) false, Bracket.fact (1,5,8) false,
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (1,3,7) false,
   Bracket.fact (2,4,7) true, Bracket.fact (2,4,8) false, Bracket.fact (3,5,8) false,
   Bracket.fact (0,7,9) false, Bracket.fact (4,8,9) false, Bracket.fact (3,5,7) true,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (1,7,9) false,
   Bracket.fact (0,2,8) true, Bracket.fact (0,8,9) false, Bracket.fact (0,2,7) true,
   Bracket.fact (4,7,9) true, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(411279987123/500000000000)⟩, ⟨areaIndex (3,5,9),false,(164360643/200000000)⟩, ⟨areaIndex (3,4,9),false,(347/500)⟩,
   ⟨areaIndex (3,4,5),false,(393939/1000000)⟩, ⟨areaIndex (1,4,9),false,(178861/200000)⟩, ⟨areaIndex (1,4,5),false,(881577/1000000)⟩,
   ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,3,4),false,(178861/200000)⟩,
   ⟨areaIndex (1,2,5),false,(387941/500000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩,
   ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,3,4),false,(82874830239/100000000000)⟩,
   ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(279/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(279/1000)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,8,9),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,8),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(606061/1000000)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,4,5),true,(21139/200000)⟩, ⟨areaIndex (1,3,9),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(606061/1000000)⟩, ⟨areaIndex (1,3,4),true,(279/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,8),true,(279/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (0,8,9),true,(279/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(279/1000)⟩,
   ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩,
   ⟨areaIndex (0,2,4),true,(279/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(21139/200000)⟩,
   ⟨areaIndex (0,1,3),true,(17125169761/100000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (411279987123/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (164360643/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (3,4,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.2
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (393939/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (606061/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (21139/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (606061/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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

def relation0 : Relation := .plucker ⟨3,1,4,5,7⟩

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .plucker ⟨3,1,4,5,8⟩

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨3,1,4,5,9⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨3,2,4,5,8⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨3,4,5,7,8⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨3,4,5,8,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .six 1 3 0 2 4 7

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .six 1 3 2 4 5 7

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .six 1 3 2 5 7 8

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 2 7 3 4 5 9

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .affine (0,2,4,7)

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .affine (1,2,3,7)

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .affine (2,3,4,8)

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .affine (2,4,5,7)

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (3,4,7,8)

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (3,4,8,9)

def clause15 : Clause := [(relation15.index facts false).getD []]

def terms16 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause16 : Clause := [(terms16.index facts).getD []]

theorem clause16_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause16).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms16 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms16,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms17 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause17 : Clause := [(terms17.index facts).getD []]

theorem clause17_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause17).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms17 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms17,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms18 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause18 : Clause := [(terms18.index facts).getD []]

theorem clause18_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause18).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms18 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms18,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation19 : Relation := .fan (0,2,4) 7

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .fan (1,2,3) 7

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .fan (1,3,9) 7

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .fan (2,3,4) 8

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .fan (2,4,5) 7

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .fan (2,5,8) 7

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .fan (3,4,7) 8

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .fan (3,4,9) 8

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .plucker ⟨2,3,4,7,9⟩

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .plucker ⟨2,3,5,7,8⟩

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .plucker ⟨3,1,2,4,5⟩

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .plucker ⟨5,1,2,3,7⟩

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .six 1 3 2 4 7 9

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .six 2 5 1 3 4 7

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .six 2 5 1 3 7 8

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .six 3 8 0 2 4 5

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .six 4 8 1 3 5 7

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .affine (0,3,4,8)

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .affine (1,2,4,7)

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .affine (1,2,7,8)

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .affine (1,3,4,8)

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .affine (1,3,5,7)

def clause41 : Clause := [(relation41.index facts false).getD []]

def terms42 : SignedPoly := [((-1),[(1,4,5),(1,5,7)]), ((-1156/625),[(1,4,5)]), ((1156/625),[(4,5,7)])]

def clause42 : Clause := [(terms42.index facts).getD []]

theorem clause42_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause42).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms42 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 1) (b := 7)
        (c := 3) (d := 4) (e := 5) (by decide +kernel)
      have he0 := UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (1,3,7) false hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((38/125) : ℝ)^2 ≤ sarea (W 1) (W 7) (W 3) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (3,4,7) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((66/125) : ℝ)^2 ≤ sarea (W 7) (W 3) (W 4) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((66/125) : ℝ)^2 ≤ sarea (W 3) (W 4) (W 5) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (38/125)) (v := (66/125))
        (w := (66/125)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms42,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation43 : Relation := .fan (0,3,4) 8

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .fan (1,2,8) 7

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .fan (1,3,4) 8

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .fan (3,4,5) 8

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .plucker ⟨2,1,5,7,8⟩

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .plucker ⟨4,0,2,3,8⟩

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .plucker ⟨4,2,3,5,8⟩

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .plucker ⟨5,0,1,2,4⟩

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .six 2 4 1 3 5 7

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .six 4 8 2 3 5 9

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .affine (3,4,5,8)

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .plucker ⟨5,0,2,3,4⟩

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .six 1 8 0 2 7 9

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .fan (1,2,4) 7

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .six 1 4 0 2 7 9

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .six 4 8 1 2 3 9

def clause61 : Clause := [(relation61.index facts true).getD []]

def terms62 : SignedPoly := [((1),[(3,4,9),(3,4,7)]), ((-1023/1000),[(3,4,9)]), ((1023/1000),[(3,7,9)])]

def clause62 : Clause := [(terms62.index facts).getD []]

theorem clause62_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause62).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms62 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 9) (c := 2) (d := 7) (e := 4) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms62,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation63 : Relation := .six 2 7 1 3 4 9

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .plucker ⟨3,1,5,7,9⟩

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .plucker ⟨4,1,2,8,9⟩

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .plucker ⟨2,1,5,7,9⟩

def clause66 : Clause := [(relation66.index facts false).getD []]

def relation67 : Relation := .six 2 4 0 1 3 7

def clause67 : Clause := [(relation67.index facts false).getD []]

def relation68 : Relation := .six 2 5 1 3 4 9

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .affine (0,3,7,9)

def clause69 : Clause := [(relation69.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   clause16_holds S hs,
   clause17_holds S hs,
   clause18_holds S hs,
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   clause42_holds S hs,
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   clause62_holds S hs,
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[39, 22, 38, 23, 8],⟨areaIndex (3,5,7),true,(27261/125000)⟩⟩, .regular ⟨.polynomial 1,[41, 20, 40, 22, 4],⟨areaIndex (1,3,8),true,(104471/500000)⟩⟩,
   .regular ⟨.polynomial 2,[41, 22, 39, 25, 3],⟨areaIndex (1,3,4),true,(12019/40000)⟩⟩, .regular ⟨.polynomial 2,[42, 23, 40, 26, 11],⟨areaIndex (3,5,9),true,(69029/250000)⟩⟩,
   .regular ⟨.polynomial 3,[38, 23, 37, 25, 7],⟨areaIndex (2,3,8),true,(104471/500000)⟩⟩, .regular ⟨.polynomial 4,[27, 24, 26, 4, 8],⟨areaIndex (3,7,8),true,(117351/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[27, 2, 26, 25, 9],⟨areaIndex (3,8,9),true,(2621/20000)⟩⟩, .regular ⟨.polynomial 6,[61, 45, 37, 64, 59, 4, 18],⟨areaIndex (0,4,7),true,(100601/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[39, 46, 36, 5, 38, 47, 19],⟨areaIndex (4,5,7),true,(39717/250000)⟩⟩, .regular ⟨.polynomial 8,[37, 7, 35, 48, 36, 47, 20],⟨areaIndex (5,7,8),true,(73301/500000)⟩⟩,
   .regular ⟨.polynomial 9,[33, 35, 6, 40, 30, 38, 10],⟨areaIndex (2,3,7),true,(47153/500000)⟩⟩, .regular ⟨.polynomial 10,[63, 3, 41],⟨areaIndex (0,2,4),true,(286601/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(286601/1000000)⟩, ⟨areaIndex (2,3,7),true,(47153/500000)⟩, ⟨areaIndex (5,7,8),true,(73301/500000)⟩,
   ⟨areaIndex (4,5,7),true,(39717/250000)⟩, ⟨areaIndex (0,4,7),true,(100601/1000000)⟩, ⟨areaIndex (3,8,9),true,(2621/20000)⟩,
   ⟨areaIndex (3,7,8),true,(117351/1000000)⟩, ⟨areaIndex (2,3,8),true,(104471/500000)⟩, ⟨areaIndex (3,5,9),true,(69029/250000)⟩,
   ⟨areaIndex (1,3,4),true,(12019/40000)⟩, ⟨areaIndex (1,3,8),true,(104471/500000)⟩, ⟨areaIndex (3,5,7),true,(27261/125000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[55, 50, 1],⟨areaIndex (1,2,3),true,(140153/500000)⟩⟩, .regular ⟨.polynomial 12,[8, 42, 34],⟨areaIndex (2,3,4),true,(197471/500000)⟩⟩,
   .regular ⟨.polynomial 13,[44, 42, 5],⟨areaIndex (2,4,5),true,(86217/250000)⟩⟩, .regular ⟨.polynomial 14,[36, 9, 32],⟨areaIndex (3,4,7),true,(303351/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[37, 9, 32],⟨areaIndex (3,4,9),true,(6341/20000)⟩⟩, .regular ⟨.polynomial 16,[4],⟨areaIndex (1,2,5),true,(140153/500000)⟩⟩,
   .regular ⟨.polynomial 17,[41],⟨areaIndex (2,3,5),false,(721/1000)⟩⟩, .regular ⟨.polynomial 18,[5],⟨areaIndex (2,4,5),false,(302529/500000)⟩⟩,
   .regular ⟨.polynomial 18,[5],⟨areaIndex (2,3,4),false,(163783/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,8,9, true⟩,[36, 51, 13, 73, 65, 45, 37],⟨areaIndex (7,8,9),true,(112621/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,0,9, true⟩,[36, 43, 69, 71, 35, 34],⟨areaIndex (0,8,9),false,(154187/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[0, 1, 68, 69, 81, 65, 64],⟨areaIndex (1,2,7),true,(115437/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(115437/1000000)⟩, ⟨areaIndex (0,8,9),false,(154187/200000)⟩, ⟨areaIndex (7,8,9),true,(112621/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(163783/250000)⟩, ⟨areaIndex (2,4,5),false,(302529/500000)⟩, ⟨areaIndex (2,3,5),false,(721/1000)⟩,
   ⟨areaIndex (1,2,5),true,(140153/500000)⟩, ⟨areaIndex (3,4,9),true,(6341/20000)⟩, ⟨areaIndex (3,4,7),true,(303351/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(86217/250000)⟩, ⟨areaIndex (2,3,4),true,(197471/500000)⟩, ⟨areaIndex (1,2,3),true,(140153/500000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[35, 13, 62, 0, 80, 12, 74],⟨areaIndex (0,4,7),true,(39691/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[36, 14, 63, 1, 61, 10, 48],⟨areaIndex (4,5,7),true,(41643/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[7, 25, 54, 15, 7],⟨areaIndex (2,3,7),false,(51239/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[7, 1, 55, 57, 13, 60],⟨areaIndex (2,3,7),true,(76929/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[8, 2, 56, 58, 9, 51],⟨areaIndex (3,5,7),false,(18259/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[9, 3, 57, 59, 61, 12, 25],⟨areaIndex (3,7,9),true,(155583/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,1,5, false⟩,[33, 48, 49, 51, 37, 35],⟨areaIndex (1,5,8),false,(365389/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, false⟩,[34, 49, 50, 52, 17, 64],⟨areaIndex (2,3,8),true,(236313/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[35, 50, 51, 53, 13, 12],⟨areaIndex (2,5,8),false,(261709/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,3,7, true⟩,[36, 51, 52, 54, 17, 32],⟨areaIndex (3,7,8),true,(123099/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,3,9, true⟩,[37, 52, 53, 55, 17, 30],⟨areaIndex (3,8,9),true,(2188/15625)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[37, 51, 0, 56, 7, 65, 60],⟨areaIndex (2,7,8),true,(20231/200000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(20231/200000)⟩, ⟨areaIndex (3,8,9),true,(2188/15625)⟩, ⟨areaIndex (3,7,8),true,(123099/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(261709/500000)⟩, ⟨areaIndex (2,3,8),true,(236313/1000000)⟩, ⟨areaIndex (1,5,8),false,(365389/500000)⟩,
   ⟨areaIndex (3,7,9),true,(155583/1000000)⟩, ⟨areaIndex (3,5,7),false,(18259/40000)⟩, ⟨areaIndex (2,3,7),true,(76929/500000)⟩,
   ⟨areaIndex (2,3,7),false,(51239/125000)⟩, ⟨areaIndex (4,5,7),true,(41643/250000)⟩, ⟨areaIndex (0,4,7),true,(39691/250000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 19,[88, 11, 66],⟨areaIndex (0,2,4),true,(86191/250000)⟩⟩, .regular ⟨.polynomial 20,[13, 75, 9],⟨areaIndex (1,2,3),true,(72459/200000)⟩⟩,
   .regular ⟨.polynomial 21,[76, 73, 8],⟨areaIndex (1,3,9),true,(341583/1000000)⟩⟩, .regular ⟨.polynomial 22,[7, 68, 60],⟨areaIndex (2,3,4),true,(422313/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[70, 68, 14],⟨areaIndex (2,4,5),true,(88143/250000)⟩⟩, .regular ⟨.polynomial 24,[69, 5, 31],⟨areaIndex (2,5,8),true,(340757/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[63, 8, 59],⟨areaIndex (3,4,7),true,(309099/1000000)⟩⟩, .regular ⟨.polynomial 26,[64, 8, 59],⟨areaIndex (3,4,9),true,(20377/62500)⟩⟩,
   .regular ⟨.polynomial 27,[4, 69, 76, 74, 17],⟨areaIndex (2,4,9),true,(116913/1000000)⟩⟩, .regular ⟨.polynomial 28,[78, 9, 13, 73, 12],⟨areaIndex (2,3,7),true,(79557/500000)⟩⟩,
   .regular ⟨.polynomial 29,[8, 69, 85, 6, 27],⟨areaIndex (1,3,4),true,(30949/62500)⟩⟩, .regular ⟨.polynomial 0,[86, 4, 85, 70, 55],⟨areaIndex (3,5,7),true,(119243/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(119243/500000)⟩, ⟨areaIndex (1,3,4),true,(30949/62500)⟩, ⟨areaIndex (2,3,7),true,(79557/500000)⟩,
   ⟨areaIndex (2,4,9),true,(116913/1000000)⟩, ⟨areaIndex (3,4,9),true,(20377/62500)⟩, ⟨areaIndex (3,4,7),true,(309099/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(340757/1000000)⟩, ⟨areaIndex (2,4,5),true,(88143/250000)⟩, ⟨areaIndex (2,3,4),true,(422313/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(341583/1000000)⟩, ⟨areaIndex (1,2,3),true,(72459/200000)⟩, ⟨areaIndex (0,2,4),true,(86191/250000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 1,[1, 67, 87, 69, 51],⟨areaIndex (1,3,8),true,(129989/500000)⟩⟩, .regular ⟨.polynomial 3,[9, 68, 82, 70, 52],⟨areaIndex (2,3,8),true,(9711/40000)⟩⟩,
   .regular ⟨.polynomial 30,[83, 6, 82, 73, 29],⟨areaIndex (3,5,9),true,(341217/1000000)⟩⟩, .regular ⟨.polynomial 4,[8, 70, 72, 3, 54],⟨areaIndex (3,7,8),true,(16159/125000)⟩⟩,
   .regular ⟨.polynomial 5,[73, 1, 8, 71, 55],⟨areaIndex (3,8,9),true,(78761/500000)⟩⟩, .regular ⟨.polynomial 31,[35, 5, 92, 81, 34],⟨areaIndex (1,5,7),true,(170891/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[13, 92, 82, 7, 84, 93, 65],⟨areaIndex (4,5,7),true,(194819/1000000)⟩⟩, .regular ⟨.polynomial 32,[85, 16, 80, 8, 10, 93, 66],⟨areaIndex (4,7,9),true,(63899/500000)⟩⟩,
   .regular ⟨.polynomial 8,[84, 7, 20, 95, 14, 94, 67],⟨areaIndex (5,7,8),true,(168839/1000000)⟩⟩, .regular ⟨.polynomial 33,[10, 85, 14, 39, 95, 16, 38],⟨areaIndex (1,4,7),true,(229519/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[96, 16, 6, 40, 9, 86, 39],⟨areaIndex (1,7,8),true,(1996/15625)⟩⟩, .regular ⟨.polynomial 35,[22, 78, 107, 9, 112, 80, 39],⟨areaIndex (0,3,8),true,(104601/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(104601/1000000)⟩, ⟨areaIndex (1,7,8),true,(1996/15625)⟩, ⟨areaIndex (1,4,7),true,(229519/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(168839/1000000)⟩, ⟨areaIndex (4,7,9),true,(63899/500000)⟩, ⟨areaIndex (4,5,7),true,(194819/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(170891/1000000)⟩, ⟨areaIndex (3,8,9),true,(78761/500000)⟩, ⟨areaIndex (3,7,8),true,(16159/125000)⟩,
   ⟨areaIndex (3,5,9),true,(341217/1000000)⟩, ⟨areaIndex (2,3,8),true,(9711/40000)⟩, ⟨areaIndex (1,3,8),true,(129989/500000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 36,[99, 77, 6, 81, 98, 78, 31],⟨areaIndex (1,4,8),true,(177239/1000000)⟩⟩, .regular ⟨.polynomial 37,[1, 108, 82],⟨areaIndex (0,3,4),true,(290601/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[38, 100, 16],⟨areaIndex (1,2,3),true,(367551/1000000)⟩⟩, .regular ⟨.polynomial 38,[39, 5, 93],⟨areaIndex (1,2,4),true,(109489/250000)⟩⟩,
   .regular ⟨.polynomial 39,[40, 5, 28],⟨areaIndex (1,2,8),true,(21521/62500)⟩⟩, .regular ⟨.polynomial 40,[16, 4, 86],⟨areaIndex (1,3,4),true,(530217/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[105, 104, 37],⟨areaIndex (1,5,7),true,(121293/500000)⟩⟩, .regular ⟨.polynomial 12,[17, 96, 88],⟨areaIndex (2,3,4),true,(17151/40000)⟩⟩,
   .regular ⟨.polynomial 13,[98, 96, 13],⟨areaIndex (2,4,5),true,(380819/1000000)⟩⟩, .regular ⟨.polynomial 14,[90, 17, 86],⟨areaIndex (3,4,7),true,(39409/125000)⟩⟩,
   .regular ⟨.polynomial 15,[91, 17, 86],⟨areaIndex (3,4,9),true,(171761/500000)⟩⟩, .regular ⟨.polynomial 16,[8],⟨areaIndex (1,2,5),true,(367551/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(367551/1000000)⟩, ⟨areaIndex (3,4,9),true,(171761/500000)⟩, ⟨areaIndex (3,4,7),true,(39409/125000)⟩,
   ⟨areaIndex (2,4,5),true,(380819/1000000)⟩, ⟨areaIndex (2,3,4),true,(17151/40000)⟩, ⟨areaIndex (1,5,7),true,(121293/500000)⟩,
   ⟨areaIndex (1,3,4),true,(530217/1000000)⟩, ⟨areaIndex (1,2,8),true,(21521/62500)⟩, ⟨areaIndex (1,2,4),true,(109489/250000)⟩,
   ⟨areaIndex (1,2,3),true,(367551/1000000)⟩, ⟨areaIndex (0,3,4),true,(290601/1000000)⟩, ⟨areaIndex (1,4,8),true,(177239/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 18,[4],⟨areaIndex (2,4,5),false,(22849/40000)⟩⟩, .regular ⟨.polynomial 18,[4],⟨areaIndex (2,3,4),false,(619181/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[86, 18, 119, 49, 132, 10, 115],⟨areaIndex (1,2,7),true,(129449/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[86, 29, 113, 0, 131, 38, 13],⟨areaIndex (0,4,7),true,(172221/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,4, true⟩,[2, 97, 105, 26, 39, 14],⟨areaIndex (0,4,8),true,(9543/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,4,5, false⟩,[3, 98, 106, 27, 8, 100],⟨areaIndex (4,5,8),true,(99103/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[5, 23, 106, 108, 10, 111],⟨areaIndex (2,3,7),true,(168479/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[6, 24, 107, 109, 6],⟨areaIndex (4,5,7),false,(15409/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[47, 23, 44, 108, 8, 15],⟨areaIndex (1,2,7),true,(132213/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,1,5, false⟩,[48, 24, 45, 109, 90, 50],⟨areaIndex (1,5,7),false,(617923/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,5, true⟩,[49, 25, 46, 110, 63, 101],⟨areaIndex (3,5,7),false,(437031/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,3, false⟩,[86, 5, 102, 104, 17, 122],⟨areaIndex (1,3,8),true,(268249/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(268249/1000000)⟩, ⟨areaIndex (3,5,7),false,(437031/1000000)⟩, ⟨areaIndex (1,5,7),false,(617923/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(132213/1000000)⟩, ⟨areaIndex (4,5,7),false,(15409/40000)⟩, ⟨areaIndex (2,3,7),true,(168479/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(99103/1000000)⟩, ⟨areaIndex (0,4,8),true,(9543/100000)⟩, ⟨areaIndex (0,4,7),true,(172221/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(129449/1000000)⟩, ⟨areaIndex (2,3,4),false,(619181/1000000)⟩, ⟨areaIndex (2,4,5),false,(22849/40000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,1,7, false⟩,[87, 6, 103, 105, 122, 26, 17],⟨areaIndex (1,7,8),true,(80271/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, false⟩,[88, 7, 104, 106, 17, 118],⟨areaIndex (2,3,8),true,(244301/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[89, 8, 105, 107, 67, 13],⟨areaIndex (2,5,8),false,(51543/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,3,7, true⟩,[90, 9, 106, 108, 17, 39],⟨areaIndex (3,7,8),true,(130729/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,3,9, true⟩,[91, 10, 107, 109, 17, 37],⟨areaIndex (3,8,9),true,(161651/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[91, 105, 0, 110, 10, 119, 114],⟨areaIndex (2,7,8),true,(51557/500000)⟩⟩,
   .support 42 ⟨areaIndex (1,4,5), areaIndex (1,5,7), areaIndex (4,5,7), (1156/625)⟩ [10, 8] ⟨areaIndex (1,4,5),false,(57849/100000)⟩, .regular ⟨.polynomial 19,[143, 15, 121],⟨areaIndex (0,2,4),true,(358221/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[32, 15, 113],⟨areaIndex (0,3,4),true,(293031/1000000)⟩⟩, .regular ⟨.polynomial 44,[12, 8, 3],⟨areaIndex (1,2,8),true,(395869/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[10, 33, 115],⟨areaIndex (1,3,4),true,(67311/125000)⟩⟩, .regular ⟨.polynomial 22,[9, 124, 116],⟨areaIndex (2,3,4),true,(430301/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(430301/1000000)⟩, ⟨areaIndex (1,3,4),true,(67311/125000)⟩, ⟨areaIndex (1,2,8),true,(395869/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(293031/1000000)⟩, ⟨areaIndex (0,2,4),true,(358221/1000000)⟩, ⟨areaIndex (1,4,5),false,(57849/100000)⟩,
   ⟨areaIndex (2,7,8),true,(51557/500000)⟩, ⟨areaIndex (3,8,9),true,(161651/1000000)⟩, ⟨areaIndex (3,7,8),true,(130729/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(51543/100000)⟩, ⟨areaIndex (2,3,8),true,(244301/1000000)⟩, ⟨areaIndex (1,7,8),true,(80271/500000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 24,[124, 6, 39],⟨areaIndex (2,5,8),true,(364953/1000000)⟩⟩, .regular ⟨.polynomial 46,[118, 116, 19],⟨areaIndex (3,4,5),true,(285103/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[119, 10, 115],⟨areaIndex (3,4,7),true,(316729/1000000)⟩⟩, .regular ⟨.polynomial 26,[120, 10, 115],⟨areaIndex (3,4,9),true,(347651/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[28, 132, 141, 133, 111],⟨areaIndex (2,5,9),true,(130469/1000000)⟩⟩, .regular ⟨.polynomial 48,[29, 11, 7, 129, 14],⟨areaIndex (1,2,7),true,(144957/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[6, 130, 135, 132, 29],⟨areaIndex (2,3,7),true,(21091/125000)⟩⟩, .regular ⟨.polynomial 0,[142, 4, 141, 5, 111],⟨areaIndex (3,5,7),true,(61073/250000)⟩⟩,
   .regular ⟨.polynomial 1,[9, 123, 143, 125, 107],⟨areaIndex (1,3,8),true,(270201/1000000)⟩⟩, .regular ⟨.polynomial 3,[9, 124, 138, 126, 108],⟨areaIndex (2,3,8),true,(244661/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[139, 6, 138, 8, 32],⟨areaIndex (3,5,9),true,(191553/500000)⟩⟩, .regular ⟨.polynomial 4,[8, 126, 128, 3, 110],⟨areaIndex (3,7,8),true,(33111/250000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(33111/250000)⟩, ⟨areaIndex (3,5,9),true,(191553/500000)⟩, ⟨areaIndex (2,3,8),true,(244661/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(270201/1000000)⟩, ⟨areaIndex (3,5,7),true,(61073/250000)⟩, ⟨areaIndex (2,3,7),true,(21091/125000)⟩,
   ⟨areaIndex (1,2,7),true,(144957/1000000)⟩, ⟨areaIndex (2,5,9),true,(130469/1000000)⟩, ⟨areaIndex (3,4,9),true,(347651/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(316729/1000000)⟩, ⟨areaIndex (3,4,5),true,(285103/1000000)⟩, ⟨areaIndex (2,5,8),true,(364953/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 5,[129, 1, 8, 127, 111],⟨areaIndex (3,8,9),true,(34503/200000)⟩⟩, .regular ⟨.polynomial 50,[17, 130, 16, 138, 35],⟨areaIndex (0,4,8),true,(97817/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[41, 131, 139, 12, 36],⟨areaIndex (4,5,8),true,(5001/50000)⟩⟩, .regular ⟨.polynomial 52,[166, 42, 159, 39, 20],⟨areaIndex (0,2,5),true,(12031/100000)⟩⟩,
   .regular ⟨.polynomial 7,[43, 150, 140, 17, 142, 151, 123],⟨areaIndex (4,5,7),true,(25551/125000)⟩⟩, .regular ⟨.polynomial 8,[141, 8, 23, 152, 16, 151, 124],⟨areaIndex (5,7,8),true,(87581/500000)⟩⟩,
   .regular ⟨.polynomial 53,[153, 144, 47, 18, 152, 45, 124],⟨areaIndex (3,5,7),true,(63207/250000)⟩⟩, .regular ⟨.polynomial 53,[32, 125, 154, 145, 153, 46, 19],⟨areaIndex (1,5,7),false,(22989/40000)⟩⟩,
   .regular ⟨.polynomial 33,[21, 144, 17, 44, 154, 47, 97],⟨areaIndex (1,4,7),true,(280041/1000000)⟩⟩, .regular ⟨.polynomial 35,[25, 136, 165, 11, 5, 138, 44],⟨areaIndex (0,3,8),true,(117741/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[157, 135, 51, 139, 156, 7, 35],⟨areaIndex (1,4,8),true,(323/1600)⟩⟩, .regular ⟨.polynomial 54,[152, 135, 18, 140, 151, 8, 120],⟨areaIndex (2,4,8),true,(23667/250000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(23667/250000)⟩, ⟨areaIndex (1,4,8),true,(323/1600)⟩, ⟨areaIndex (0,3,8),true,(117741/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(280041/1000000)⟩, ⟨areaIndex (1,5,7),false,(22989/40000)⟩, ⟨areaIndex (3,5,7),true,(63207/250000)⟩,
   ⟨areaIndex (5,7,8),true,(87581/500000)⟩, ⟨areaIndex (4,5,7),true,(25551/125000)⟩, ⟨areaIndex (0,2,5),true,(12031/100000)⟩,
   ⟨areaIndex (4,5,8),true,(5001/50000)⟩, ⟨areaIndex (0,4,8),true,(97817/1000000)⟩, ⟨areaIndex (3,8,9),true,(34503/200000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 37,[2, 10, 141],⟨areaIndex (0,3,4),true,(154279/500000)⟩⟩, .regular ⟨.polynomial 11,[19, 159, 18],⟨areaIndex (1,2,3),true,(81337/200000)⟩⟩,
   .regular ⟨.polynomial 39,[20, 37, 32],⟨areaIndex (1,2,8),true,(408613/1000000)⟩⟩, .regular ⟨.polynomial 40,[18, 4, 144],⟨areaIndex (1,3,4),true,(141269/250000)⟩⟩,
   .regular ⟨.polynomial 41,[163, 162, 41],⟨areaIndex (1,5,7),true,(26203/100000)⟩⟩, .regular ⟨.polynomial 12,[19, 5, 146],⟨areaIndex (2,3,4),true,(432329/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[156, 154, 13],⟨areaIndex (2,4,5),true,(48801/125000)⟩⟩, .regular ⟨.polynomial 55,[148, 146, 16],⟨areaIndex (3,4,5),true,(14301/50000)⟩⟩,
   .regular ⟨.polynomial 14,[149, 20, 145],⟨areaIndex (3,4,7),true,(79611/250000)⟩⟩, .regular ⟨.polynomial 15,[150, 20, 145],⟨areaIndex (3,4,9),true,(71703/200000)⟩⟩,
   .regular ⟨.polynomial 16,[8],⟨areaIndex (1,2,5),true,(81337/200000)⟩⟩, .regular ⟨.polynomial 17,[3],⟨areaIndex (2,3,5),false,(35699/50000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(35699/50000)⟩, ⟨areaIndex (1,2,5),true,(81337/200000)⟩, ⟨areaIndex (3,4,9),true,(71703/200000)⟩,
   ⟨areaIndex (3,4,7),true,(79611/250000)⟩, ⟨areaIndex (3,4,5),true,(14301/50000)⟩, ⟨areaIndex (2,4,5),true,(48801/125000)⟩,
   ⟨areaIndex (2,3,4),true,(432329/1000000)⟩, ⟨areaIndex (1,5,7),true,(26203/100000)⟩, ⟨areaIndex (1,3,4),true,(141269/250000)⟩,
   ⟨areaIndex (1,2,8),true,(408613/1000000)⟩, ⟨areaIndex (1,2,3),true,(81337/200000)⟩, ⟨areaIndex (0,3,4),true,(154279/500000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 18,[6],⟨areaIndex (2,4,5),false,(567671/1000000)⟩⟩, .regular ⟨.polynomial 18,[6],⟨areaIndex (2,3,4),false,(76199/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[145, 31, 172, 32, 190, 42, 13],⟨areaIndex (0,4,7),true,(181907/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,4, true⟩,[1, 156, 15, 29, 43, 14],⟨areaIndex (0,4,8),true,(12821/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,9, true⟩,[2, 157, 16, 30, 177, 142, 140],⟨areaIndex (1,8,9),false,(357059/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,4,5, false⟩,[3, 158, 17, 31, 10, 9],⟨areaIndex (4,5,8),true,(103979/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[6, 23, 166, 35, 196, 195, 193],⟨areaIndex (0,1,7),true,(12899/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[6, 26, 167, 169, 13, 172],⟨areaIndex (2,3,7),true,(42529/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[7, 27, 168, 170, 6, 143],⟨areaIndex (3,4,7),false,(94879/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[8, 28, 169, 171, 8],⟨areaIndex (4,5,7),false,(381671/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[55, 28, 52, 170, 11, 19],⟨areaIndex (1,2,7),true,(31017/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,5, true⟩,[56, 29, 53, 171, 11, 162],⟨areaIndex (3,5,7),false,(425541/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(425541/1000000)⟩, ⟨areaIndex (1,2,7),true,(31017/200000)⟩, ⟨areaIndex (4,5,7),false,(381671/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(94879/200000)⟩, ⟨areaIndex (2,3,7),true,(42529/250000)⟩, ⟨areaIndex (0,1,7),true,(12899/125000)⟩,
   ⟨areaIndex (4,5,8),true,(103979/1000000)⟩, ⟨areaIndex (1,8,9),false,(357059/500000)⟩, ⟨areaIndex (0,4,8),true,(12821/125000)⟩,
   ⟨areaIndex (0,4,7),true,(181907/1000000)⟩, ⟨areaIndex (2,3,4),false,(76199/125000)⟩, ⟨areaIndex (2,4,5),false,(567671/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,1,3, false⟩,[147, 6, 163, 165, 20, 183],⟨areaIndex (1,3,8),true,(138239/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,7, false⟩,[148, 7, 164, 166, 183, 28, 20],⟨areaIndex (1,7,8),true,(8853/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, false⟩,[149, 8, 165, 167, 20, 179],⟨areaIndex (2,3,8),true,(12257/50000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[150, 9, 166, 168, 15, 14],⟨areaIndex (2,5,8),false,(255443/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,3,7, true⟩,[151, 10, 167, 169, 19, 33],⟨areaIndex (3,7,8),true,(8429/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,3,9, true⟩,[152, 11, 168, 170, 19, 42],⟨areaIndex (3,8,9),true,(175079/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,1, false⟩,[9, 167, 1, 171, 207, 206, 11],⟨areaIndex (0,1,8),true,(23449/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[153, 167, 1, 172, 11, 181, 176],⟨areaIndex (2,7,8),true,(103333/1000000)⟩⟩,
   .support 42 ⟨areaIndex (1,4,5), areaIndex (1,5,7), areaIndex (4,5,7), (1156/625)⟩ [10, 36] ⟨areaIndex (1,4,5),false,(138433/250000)⟩, .regular ⟨.polynomial 19,[205, 18, 183],⟨areaIndex (0,2,4),true,(367907/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[36, 18, 175],⟨areaIndex (0,3,4),true,(313309/1000000)⟩⟩, .regular ⟨.polynomial 44,[12, 9, 3],⟨areaIndex (1,2,8),true,(217739/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(217739/500000)⟩, ⟨areaIndex (0,3,4),true,(313309/1000000)⟩, ⟨areaIndex (0,2,4),true,(367907/1000000)⟩,
   ⟨areaIndex (1,4,5),false,(138433/250000)⟩, ⟨areaIndex (2,7,8),true,(103333/1000000)⟩, ⟨areaIndex (0,1,8),true,(23449/200000)⟩,
   ⟨areaIndex (3,8,9),true,(175079/1000000)⟩, ⟨areaIndex (3,7,8),true,(8429/62500)⟩, ⟨areaIndex (2,5,8),false,(255443/500000)⟩,
   ⟨areaIndex (2,3,8),true,(12257/50000)⟩, ⟨areaIndex (1,7,8),true,(8853/50000)⟩, ⟨areaIndex (1,3,8),true,(138239/500000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 45,[11, 37, 177],⟨areaIndex (1,3,4),true,(571353/1000000)⟩⟩, .regular ⟨.polynomial 22,[10, 37, 178],⟨areaIndex (2,3,4),true,(54101/125000)⟩⟩,
   .regular ⟨.polynomial 24,[186, 6, 44],⟨areaIndex (2,5,8),true,(74299/200000)⟩⟩, .regular ⟨.polynomial 46,[180, 178, 21],⟨areaIndex (3,4,5),true,(289979/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[181, 11, 177],⟨areaIndex (3,4,7),true,(10027/31250)⟩⟩, .regular ⟨.polynomial 26,[182, 11, 177],⟨areaIndex (3,4,9),true,(361079/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[31, 194, 203, 195, 173],⟨areaIndex (2,5,9),true,(135713/1000000)⟩⟩, .regular ⟨.polynomial 48,[32, 11, 7, 191, 15],⟨areaIndex (1,2,7),true,(16153/100000)⟩⟩,
   .regular ⟨.polynomial 49,[6, 192, 197, 194, 31],⟨areaIndex (2,3,7),true,(34039/200000)⟩⟩, .regular ⟨.polynomial 1,[8, 184, 204, 186, 168],⟨areaIndex (1,3,8),true,(6949/25000)⟩⟩,
   .regular ⟨.polynomial 3,[8, 185, 199, 187, 169],⟨areaIndex (2,3,8),true,(245253/1000000)⟩⟩, .regular ⟨.polynomial 30,[200, 5, 199, 7, 33],⟨areaIndex (3,5,9),true,(201613/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(201613/500000)⟩, ⟨areaIndex (2,3,8),true,(245253/1000000)⟩, ⟨areaIndex (1,3,8),true,(6949/25000)⟩,
   ⟨areaIndex (2,3,7),true,(34039/200000)⟩, ⟨areaIndex (1,2,7),true,(16153/100000)⟩, ⟨areaIndex (2,5,9),true,(135713/1000000)⟩,
   ⟨areaIndex (3,4,9),true,(361079/1000000)⟩, ⟨areaIndex (3,4,7),true,(10027/31250)⟩, ⟨areaIndex (3,4,5),true,(289979/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(74299/200000)⟩, ⟨areaIndex (2,3,4),true,(54101/125000)⟩, ⟨areaIndex (1,3,4),true,(571353/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 4,[7, 187, 189, 53, 171],⟨areaIndex (3,7,8),true,(27087/200000)⟩⟩, .regular ⟨.polynomial 5,[190, 1, 7, 188, 172],⟨areaIndex (3,8,9),true,(90217/500000)⟩⟩,
   .regular ⟨.polynomial 50,[16, 191, 15, 50, 36],⟨areaIndex (0,4,8),true,(6549/62500)⟩⟩, .regular ⟨.polynomial 51,[44, 192, 51, 11, 37],⟨areaIndex (4,5,8),true,(52297/500000)⟩⟩,
   .regular ⟨.polynomial 52,[227, 45, 220, 41, 19],⟨areaIndex (0,2,5),true,(8367/62500)⟩⟩, .regular ⟨.polynomial 56,[0, 13, 221, 206, 40],⟨areaIndex (0,3,5),true,(83837/500000)⟩⟩,
   .regular ⟨.polynomial 7,[47, 212, 202, 17, 204, 213, 185],⟨areaIndex (4,5,7),true,(210097/1000000)⟩⟩, .regular ⟨.polynomial 8,[203, 9, 23, 214, 16, 213, 186],⟨areaIndex (5,7,8),true,(17727/100000)⟩⟩,
   .regular ⟨.polynomial 57,[201, 25, 221, 20, 227, 30, 39],⟨areaIndex (0,2,7),true,(297/3125)⟩⟩, .regular ⟨.polynomial 53,[216, 207, 52, 19, 215, 50, 187],⟨areaIndex (3,5,7),true,(265607/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[34, 188, 217, 208, 216, 51, 20],⟨areaIndex (1,5,7),false,(274369/500000)⟩⟩, .regular ⟨.polynomial 33,[22, 207, 18, 48, 217, 52, 47],⟨areaIndex (1,4,7),true,(308039/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(308039/1000000)⟩, ⟨areaIndex (1,5,7),false,(274369/500000)⟩, ⟨areaIndex (3,5,7),true,(265607/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(297/3125)⟩, ⟨areaIndex (5,7,8),true,(17727/100000)⟩, ⟨areaIndex (4,5,7),true,(210097/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(83837/500000)⟩, ⟨areaIndex (0,2,5),true,(8367/62500)⟩, ⟨areaIndex (4,5,8),true,(52297/500000)⟩,
   ⟨areaIndex (0,4,8),true,(6549/62500)⟩, ⟨areaIndex (3,8,9),true,(90217/500000)⟩, ⟨areaIndex (3,7,8),true,(27087/200000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 35,[26, 199, 228, 13, 7, 201, 47],⟨areaIndex (0,3,8),true,(7649/62500)⟩⟩, .regular ⟨.polynomial 36,[220, 198, 56, 202, 219, 9, 37],⟨areaIndex (1,4,8),true,(8503/40000)⟩⟩,
   .regular ⟨.polynomial 54,[215, 198, 19, 203, 214, 10, 183],⟨areaIndex (2,4,8),true,(95779/1000000)⟩⟩, .regular ⟨.polynomial 10,[6, 48, 213],⟨areaIndex (0,2,4),true,(369947/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[3, 13, 205],⟨areaIndex (0,3,4),true,(40021/125000)⟩⟩, .regular ⟨.polynomial 11,[21, 223, 20],⟨areaIndex (1,2,3),true,(16989/40000)⟩⟩,
   .regular ⟨.polynomial 38,[22, 6, 216],⟨areaIndex (1,2,4),true,(562569/1000000)⟩⟩, .regular ⟨.polynomial 39,[23, 41, 35],⟨areaIndex (1,2,8),true,(441923/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[22, 6, 209],⟨areaIndex (1,3,4),true,(116707/200000)⟩⟩, .regular ⟨.polynomial 41,[227, 10, 45],⟨areaIndex (1,3,5),false,(881279/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[229, 228, 46],⟨areaIndex (1,5,7),true,(3419/12500)⟩⟩, .regular ⟨.polynomial 12,[24, 8, 212],⟨areaIndex (2,3,4),true,(27127/62500)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(27127/62500)⟩, ⟨areaIndex (1,5,7),true,(3419/12500)⟩, ⟨areaIndex (1,3,5),false,(881279/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(116707/200000)⟩, ⟨areaIndex (1,2,8),true,(441923/1000000)⟩, ⟨areaIndex (1,2,4),true,(562569/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(16989/40000)⟩, ⟨areaIndex (0,3,4),true,(40021/125000)⟩, ⟨areaIndex (0,2,4),true,(369947/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(95779/1000000)⟩, ⟨areaIndex (1,4,8),true,(8503/40000)⟩, ⟨areaIndex (0,3,8),true,(7649/62500)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 13,[222, 220, 17],⟨areaIndex (2,4,5),true,(396097/1000000)⟩⟩, .regular ⟨.polynomial 55,[214, 212, 21],⟨areaIndex (3,4,5),true,(145297/500000)⟩⟩,
   .regular ⟨.polynomial 14,[215, 25, 211],⟨areaIndex (3,4,7),true,(64287/200000)⟩⟩, .regular ⟨.polynomial 15,[216, 25, 211],⟨areaIndex (3,4,9),true,(183217/500000)⟩⟩,
   .regular ⟨.polynomial 16,[10],⟨areaIndex (1,2,5),true,(16989/40000)⟩⟩, .regular ⟨.polynomial 17,[3],⟨areaIndex (2,3,5),false,(354703/500000)⟩⟩,
   .regular ⟨.polynomial 18,[6],⟨areaIndex (2,4,5),false,(35373/62500)⟩⟩, .regular ⟨.polynomial 18,[6],⟨areaIndex (2,3,4),false,(603903/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[211, 35, 238, 36, 256, 16, 15],⟨areaIndex (0,4,7),true,(7641/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,4, true⟩,[1, 222, 18, 34, 17, 16],⟨areaIndex (0,4,8),true,(107749/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,4,5, false⟩,[2, 223, 19, 35, 9, 8],⟨areaIndex (4,5,8),true,(53543/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[4, 28, 231, 233, 11, 236],⟨areaIndex (2,3,7),true,(42727/250000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(42727/250000)⟩, ⟨areaIndex (4,5,8),true,(53543/500000)⟩, ⟨areaIndex (0,4,8),true,(107749/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(7641/40000)⟩, ⟨areaIndex (2,3,4),false,(603903/1000000)⟩, ⟨areaIndex (2,4,5),false,(35373/62500)⟩,
   ⟨areaIndex (2,3,5),false,(354703/500000)⟩, ⟨areaIndex (1,2,5),true,(16989/40000)⟩, ⟨areaIndex (3,4,9),true,(183217/500000)⟩,
   ⟨areaIndex (3,4,7),true,(64287/200000)⟩, ⟨areaIndex (3,4,5),true,(145297/500000)⟩, ⟨areaIndex (2,4,5),true,(396097/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[5, 29, 232, 234, 4, 207],⟨areaIndex (3,4,7),false,(470169/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[57, 29, 53, 233, 8, 17],⟨areaIndex (1,2,7),true,(10397/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,5, true⟩,[58, 30, 54, 234, 8, 225],⟨areaIndex (3,5,7),false,(419853/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,2, false⟩,[210, 4, 226, 228, 21, 20, 10],⟨areaIndex (1,2,8),true,(228633/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,1,3, false⟩,[211, 5, 227, 229, 19, 247],⟨areaIndex (1,3,8),true,(70209/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,7, false⟩,[212, 6, 228, 230, 247, 29, 18],⟨areaIndex (1,7,8),true,(93191/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, false⟩,[213, 7, 229, 231, 18, 243],⟨areaIndex (2,3,8),true,(122771/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[214, 8, 230, 232, 13, 12],⟨areaIndex (2,5,8),false,(50807/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,3,7, true⟩,[215, 9, 231, 233, 17, 34],⟨areaIndex (3,7,8),true,(138587/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,3,9, true⟩,[216, 10, 232, 234, 17, 45],⟨areaIndex (3,8,9),true,(181699/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[216, 230, 0, 235, 10, 244, 239],⟨areaIndex (2,7,8),true,(1293/12500)⟩⟩, .regular ⟨.polynomial 19,[38, 14, 245],⟨areaIndex (0,2,4),true,(75813/200000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(75813/200000)⟩, ⟨areaIndex (2,7,8),true,(1293/12500)⟩, ⟨areaIndex (3,8,9),true,(181699/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(138587/1000000)⟩, ⟨areaIndex (2,5,8),false,(50807/100000)⟩, ⟨areaIndex (2,3,8),true,(122771/500000)⟩,
   ⟨areaIndex (1,7,8),true,(93191/500000)⟩, ⟨areaIndex (1,3,8),true,(70209/250000)⟩, ⟨areaIndex (1,2,8),true,(228633/500000)⟩,
   ⟨areaIndex (3,5,7),false,(419853/1000000)⟩, ⟨areaIndex (1,2,7),true,(10397/62500)⟩, ⟨areaIndex (3,4,7),false,(470169/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 43,[35, 14, 237],⟨areaIndex (0,3,4),true,(323133/1000000)⟩⟩, .regular ⟨.polynomial 20,[11, 255, 13],⟨areaIndex (1,2,3),true,(21513/50000)⟩⟩,
   .regular ⟨.polynomial 58,[12, 38, 248],⟨areaIndex (1,2,4),true,(567391/1000000)⟩⟩, .regular ⟨.polynomial 45,[10, 37, 240],⟨areaIndex (1,3,4),true,(586411/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[9, 37, 241],⟨areaIndex (2,3,4),true,(434321/1000000)⟩⟩, .regular ⟨.polynomial 24,[249, 6, 45],⟨areaIndex (2,5,8),true,(37371/100000)⟩⟩,
   .regular ⟨.polynomial 46,[243, 241, 19],⟨areaIndex (3,4,5),true,(146543/500000)⟩⟩, .regular ⟨.polynomial 25,[244, 10, 240],⟨areaIndex (3,4,7),true,(324587/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[245, 10, 240],⟨areaIndex (3,4,9),true,(367699/1000000)⟩⟩, .regular ⟨.polynomial 48,[28, 10, 17, 253, 13],⟨areaIndex (1,2,7),true,(42543/250000)⟩⟩,
   .regular ⟨.polynomial 49,[5, 254, 259, 256, 27],⟨areaIndex (2,3,7),true,(34191/200000)⟩⟩, .regular ⟨.polynomial 1,[7, 246, 266, 248, 230],⟨areaIndex (1,3,8),true,(56303/200000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(56303/200000)⟩, ⟨areaIndex (2,3,7),true,(34191/200000)⟩, ⟨areaIndex (1,2,7),true,(42543/250000)⟩,
   ⟨areaIndex (3,4,9),true,(367699/1000000)⟩, ⟨areaIndex (3,4,7),true,(324587/1000000)⟩, ⟨areaIndex (3,4,5),true,(146543/500000)⟩,
   ⟨areaIndex (2,5,8),true,(37371/100000)⟩, ⟨areaIndex (2,3,4),true,(434321/1000000)⟩, ⟨areaIndex (1,3,4),true,(586411/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(567391/1000000)⟩, ⟨areaIndex (1,2,3),true,(21513/50000)⟩, ⟨areaIndex (0,3,4),true,(323133/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 3,[7, 247, 261, 249, 231],⟨areaIndex (2,3,8),true,(24561/100000)⟩⟩, .regular ⟨.polynomial 30,[262, 4, 261, 6, 29],⟨areaIndex (3,5,9),true,(414147/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[6, 249, 251, 52, 233],⟨areaIndex (3,7,8),true,(139331/1000000)⟩⟩, .regular ⟨.polynomial 5,[252, 1, 6, 250, 234],⟨areaIndex (3,8,9),true,(7383/40000)⟩⟩,
   .regular ⟨.polynomial 50,[16, 253, 15, 49, 32],⟨areaIndex (0,4,8),true,(13703/125000)⟩⟩, .regular ⟨.polynomial 51,[40, 254, 50, 10, 33],⟨areaIndex (4,5,8),true,(107481/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[289, 267, 60, 37, 44],⟨areaIndex (0,2,5),true,(28953/200000)⟩⟩, .regular ⟨.polynomial 56,[0, 12, 283, 268, 36],⟨areaIndex (0,3,5),true,(87277/500000)⟩⟩,
   .regular ⟨.polynomial 7,[43, 274, 264, 16, 266, 275, 247],⟨areaIndex (4,5,7),true,(212877/1000000)⟩⟩, .regular ⟨.polynomial 8,[265, 9, 22, 276, 15, 275, 248],⟨areaIndex (5,7,8),true,(22267/125000)⟩⟩,
   .regular ⟨.polynomial 60,[263, 294, 283, 19, 289, 58, 242],⟨areaIndex (0,2,7),true,(25507/250000)⟩⟩, .regular ⟨.polynomial 53,[278, 269, 48, 18, 277, 46, 249],⟨areaIndex (3,5,7),true,(17077/62500)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(17077/62500)⟩, ⟨areaIndex (0,2,7),true,(25507/250000)⟩, ⟨areaIndex (5,7,8),true,(22267/125000)⟩,
   ⟨areaIndex (4,5,7),true,(212877/1000000)⟩, ⟨areaIndex (0,3,5),true,(87277/500000)⟩, ⟨areaIndex (0,2,5),true,(28953/200000)⟩,
   ⟨areaIndex (4,5,8),true,(107481/1000000)⟩, ⟨areaIndex (0,4,8),true,(13703/125000)⟩, ⟨areaIndex (3,8,9),true,(7383/40000)⟩,
   ⟨areaIndex (3,7,8),true,(139331/1000000)⟩, ⟨areaIndex (3,5,9),true,(414147/1000000)⟩, ⟨areaIndex (2,3,8),true,(24561/100000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 53,[33, 250, 279, 270, 278, 47, 19],⟨areaIndex (1,5,7),false,(535447/1000000)⟩⟩, .regular ⟨.polynomial 33,[21, 269, 17, 44, 279, 48, 43],⟨areaIndex (1,4,7),true,(161567/500000)⟩⟩,
   .regular ⟨.polynomial 35,[26, 261, 290, 13, 7, 263, 43],⟨areaIndex (0,3,8),true,(63217/500000)⟩⟩, .regular ⟨.polynomial 61,[25, 259, 275, 61, 284, 264, 249],⟨areaIndex (2,4,8),true,(97213/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[283, 261, 53, 265, 282, 10, 37],⟨areaIndex (1,4,8),true,(2733/12500)⟩⟩, .regular ⟨.polynomial 10,[6, 44, 275],⟨areaIndex (0,2,4),true,(386053/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[3, 13, 267],⟨areaIndex (0,3,4),true,(164529/500000)⟩⟩, .regular ⟨.polynomial 11,[21, 285, 20],⟨areaIndex (1,2,3),true,(434127/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[22, 6, 278],⟨areaIndex (1,2,4),true,(293153/500000)⟩⟩, .regular ⟨.polynomial 39,[23, 39, 34],⟨areaIndex (1,2,8),true,(229997/500000)⟩⟩,
   .regular ⟨.polynomial 40,[22, 5, 271],⟨areaIndex (1,3,4),true,(118631/200000)⟩⟩, .regular ⟨.polynomial 41,[289, 10, 44],⟨areaIndex (1,3,5),false,(8623/10000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,3,5),false,(8623/10000)⟩, ⟨areaIndex (1,3,4),true,(118631/200000)⟩, ⟨areaIndex (1,2,8),true,(229997/500000)⟩,
   ⟨areaIndex (1,2,4),true,(293153/500000)⟩, ⟨areaIndex (1,2,3),true,(434127/1000000)⟩, ⟨areaIndex (0,3,4),true,(164529/500000)⟩,
   ⟨areaIndex (0,2,4),true,(386053/1000000)⟩, ⟨areaIndex (1,4,8),true,(2733/12500)⟩, ⟨areaIndex (2,4,8),true,(97213/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(63217/500000)⟩, ⟨areaIndex (1,4,7),true,(161567/500000)⟩, ⟨areaIndex (1,5,7),false,(535447/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 41,[291, 290, 45],⟨areaIndex (1,5,7),true,(34901/125000)⟩⟩, .regular ⟨.polynomial 12,[24, 9, 274],⟨areaIndex (2,3,4),true,(435823/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[284, 282, 17],⟨areaIndex (2,4,5),true,(398877/1000000)⟩⟩, .regular ⟨.polynomial 55,[276, 274, 21],⟨areaIndex (3,4,5),true,(293481/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[277, 25, 273],⟨areaIndex (3,4,7),true,(325331/1000000)⟩⟩, .regular ⟨.polynomial 15,[278, 25, 273],⟨areaIndex (3,4,9),true,(14823/40000)⟩⟩,
   .support 62 ⟨areaIndex (3,4,9), areaIndex (3,4,7), areaIndex (3,7,9), (1023/1000)⟩ [0, 53] ⟨areaIndex (3,7,9),true,(200259/1000000)⟩, .regular ⟨.polynomial 16,[11],⟨areaIndex (1,2,5),true,(434127/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[4],⟨areaIndex (2,3,5),false,(706519/1000000)⟩⟩, .regular ⟨.polynomial 18,[7],⟨areaIndex (2,4,5),false,(564177/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[7],⟨areaIndex (2,3,4),false,(601123/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[274, 36, 301, 37, 319, 17, 16],⟨areaIndex (0,4,7),true,(99017/500000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(99017/500000)⟩, ⟨areaIndex (2,3,4),false,(601123/1000000)⟩, ⟨areaIndex (2,4,5),false,(564177/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(706519/1000000)⟩, ⟨areaIndex (1,2,5),true,(434127/1000000)⟩, ⟨areaIndex (3,7,9),true,(200259/1000000)⟩,
   ⟨areaIndex (3,4,9),true,(14823/40000)⟩, ⟨areaIndex (3,4,7),true,(325331/1000000)⟩, ⟨areaIndex (3,4,5),true,(293481/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(398877/1000000)⟩, ⟨areaIndex (2,3,4),true,(435823/1000000)⟩, ⟨areaIndex (1,5,7),true,(34901/125000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,0,4, true⟩,[1, 285, 20, 35, 18, 17],⟨areaIndex (0,4,8),true,(112941/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,4,5, false⟩,[2, 286, 21, 36, 10, 9],⟨areaIndex (4,5,8),true,(109171/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[4, 29, 294, 296, 12, 299],⟨areaIndex (2,3,7),true,(85873/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[5, 30, 295, 297, 4, 270],⟨areaIndex (3,4,7),false,(467881/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[56, 30, 53, 296, 8, 18],⟨areaIndex (1,2,7),true,(34517/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,5, true⟩,[57, 31, 54, 297, 8, 288],⟨areaIndex (3,5,7),false,(52041/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,1,2, false⟩,[273, 4, 289, 291, 22, 21, 10],⟨areaIndex (1,2,8),true,(117513/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,3, false⟩,[274, 5, 290, 292, 20, 310],⟨areaIndex (1,3,8),true,(283107/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, false⟩,[275, 6, 291, 293, 18, 305],⟨areaIndex (2,3,8),true,(49193/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[276, 7, 292, 294, 12, 11],⟨areaIndex (2,5,8),false,(506123/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,3,7, true⟩,[277, 8, 293, 295, 17, 34],⟨areaIndex (3,7,8),true,(141307/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,3,9, true⟩,[278, 9, 294, 296, 17, 45],⟨areaIndex (3,8,9),true,(92627/500000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(92627/500000)⟩, ⟨areaIndex (3,7,8),true,(141307/1000000)⟩, ⟨areaIndex (2,5,8),false,(506123/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(49193/200000)⟩, ⟨areaIndex (1,3,8),true,(283107/1000000)⟩, ⟨areaIndex (1,2,8),true,(117513/250000)⟩,
   ⟨areaIndex (3,5,7),false,(52041/125000)⟩, ⟨areaIndex (1,2,7),true,(34517/200000)⟩, ⟨areaIndex (3,4,7),false,(467881/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(85873/500000)⟩, ⟨areaIndex (4,5,8),true,(109171/1000000)⟩, ⟨areaIndex (0,4,8),true,(112941/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[278, 292, 0, 297, 9, 306, 301],⟨areaIndex (2,7,8),true,(1618/15625)⟩⟩, .regular ⟨.polynomial 19,[38, 13, 307],⟨areaIndex (0,2,4),true,(196531/500000)⟩⟩,
   .regular ⟨.polynomial 43,[35, 13, 299],⟨areaIndex (0,3,4),true,(2659/8000)⟩⟩, .regular ⟨.polynomial 20,[10, 317, 12],⟨areaIndex (1,2,3),true,(437331/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[11, 38, 310],⟨areaIndex (1,2,4),true,(588719/1000000)⟩⟩, .regular ⟨.polynomial 45,[9, 36, 302],⟨areaIndex (1,3,4),true,(594747/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[320, 317, 23],⟨areaIndex (1,3,9),true,(386259/1000000)⟩⟩, .regular ⟨.polynomial 22,[10, 39, 304],⟨areaIndex (2,3,4),true,(218089/500000)⟩⟩,
   .regular ⟨.polynomial 24,[312, 7, 46],⟨areaIndex (2,5,8),true,(11709/31250)⟩⟩, .regular ⟨.polynomial 46,[306, 304, 19],⟨areaIndex (3,4,5),true,(295171/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[307, 11, 303],⟨areaIndex (3,4,7),true,(327307/1000000)⟩⟩, .regular ⟨.polynomial 26,[308, 11, 303],⟨areaIndex (3,4,9),true,(185627/500000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (3,4,9),true,(185627/500000)⟩, ⟨areaIndex (3,4,7),true,(327307/1000000)⟩, ⟨areaIndex (3,4,5),true,(295171/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(11709/31250)⟩, ⟨areaIndex (2,3,4),true,(218089/500000)⟩, ⟨areaIndex (1,3,9),true,(386259/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(594747/1000000)⟩, ⟨areaIndex (1,2,4),true,(588719/1000000)⟩, ⟨areaIndex (1,2,3),true,(437331/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(2659/8000)⟩, ⟨areaIndex (0,2,4),true,(196531/500000)⟩, ⟨areaIndex (2,7,8),true,(1618/15625)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 48,[28, 11, 17, 316, 14],⟨areaIndex (1,2,7),true,(175193/1000000)⟩⟩, .regular ⟨.polynomial 1,[7, 308, 328, 310, 292],⟨areaIndex (1,3,8),true,(283483/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[6, 309, 323, 311, 293],⟨areaIndex (2,3,8),true,(7689/31250)⟩⟩, .regular ⟨.polynomial 30,[324, 3, 323, 5, 28],⟨areaIndex (3,5,9),true,(419969/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[5, 311, 313, 52, 295],⟨areaIndex (3,7,8),true,(141773/1000000)⟩⟩, .regular ⟨.polynomial 5,[314, 1, 5, 312, 296],⟨areaIndex (3,8,9),true,(186789/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[16, 315, 15, 50, 31],⟨areaIndex (0,4,8),true,(57281/500000)⟩⟩, .regular ⟨.polynomial 51,[40, 316, 51, 9, 32],⟨areaIndex (4,5,8),true,(21889/200000)⟩⟩,
   .regular ⟨.polynomial 59,[351, 329, 60, 36, 44],⟨areaIndex (0,2,5),true,(153243/1000000)⟩⟩, .regular ⟨.polynomial 56,[0, 11, 345, 330, 35],⟨areaIndex (0,3,5),true,(180079/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[43, 336, 326, 16, 328, 337, 309],⟨areaIndex (4,5,7),true,(214367/1000000)⟩⟩, .regular ⟨.polynomial 8,[327, 9, 22, 338, 14, 337, 310],⟨areaIndex (5,7,8),true,(178629/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(178629/1000000)⟩, ⟨areaIndex (4,5,7),true,(214367/1000000)⟩, ⟨areaIndex (0,3,5),true,(180079/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(153243/1000000)⟩, ⟨areaIndex (4,5,8),true,(21889/200000)⟩, ⟨areaIndex (0,4,8),true,(57281/500000)⟩,
   ⟨areaIndex (3,8,9),true,(186789/1000000)⟩, ⟨areaIndex (3,7,8),true,(141773/1000000)⟩, ⟨areaIndex (3,5,9),true,(419969/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(7689/31250)⟩, ⟨areaIndex (1,3,8),true,(283483/1000000)⟩, ⟨areaIndex (1,2,7),true,(175193/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 60,[325, 356, 345, 19, 351, 58, 304],⟨areaIndex (0,2,7),true,(13227/125000)⟩⟩, .regular ⟨.polynomial 53,[340, 331, 48, 17, 339, 46, 311],⟨areaIndex (3,5,7),true,(277417/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[32, 312, 341, 332, 340, 47, 18],⟨areaIndex (1,5,7),false,(16447/31250)⟩⟩, .regular ⟨.polynomial 33,[21, 331, 16, 43, 341, 48, 42],⟨areaIndex (1,4,7),true,(82977/250000)⟩⟩,
   .regular ⟨.polynomial 63,[22, 329, 16, 15, 21, 334, 308],⟨areaIndex (2,3,7),true,(21843/125000)⟩⟩, .regular ⟨.polynomial 35,[27, 324, 353, 14, 8, 326, 43],⟨areaIndex (0,3,8),true,(32653/250000)⟩⟩,
   .regular ⟨.polynomial 61,[26, 322, 338, 61, 347, 327, 312],⟨areaIndex (2,4,8),true,(98949/1000000)⟩⟩, .regular ⟨.polynomial 36,[346, 324, 54, 328, 345, 11, 37],⟨areaIndex (1,4,8),true,(1111/5000)⟩⟩,
   .regular ⟨.polynomial 10,[7, 44, 338],⟨areaIndex (0,2,4),true,(7937/20000)⟩⟩, .regular ⟨.polynomial 37,[3, 14, 330],⟨areaIndex (0,3,4),true,(169087/500000)⟩⟩,
   .regular ⟨.polynomial 11,[21, 348, 5],⟨areaIndex (1,2,3),true,(442937/1000000)⟩⟩, .regular ⟨.polynomial 38,[22, 7, 341],⟨areaIndex (1,2,4),true,(600101/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(600101/1000000)⟩, ⟨areaIndex (1,2,3),true,(442937/1000000)⟩, ⟨areaIndex (0,3,4),true,(169087/500000)⟩,
   ⟨areaIndex (0,2,4),true,(7937/20000)⟩, ⟨areaIndex (1,4,8),true,(1111/5000)⟩, ⟨areaIndex (2,4,8),true,(98949/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(32653/250000)⟩, ⟨areaIndex (2,3,7),true,(21843/125000)⟩, ⟨areaIndex (1,4,7),true,(82977/250000)⟩,
   ⟨areaIndex (1,5,7),false,(16447/31250)⟩, ⟨areaIndex (3,5,7),true,(277417/1000000)⟩, ⟨areaIndex (0,2,7),true,(13227/125000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 40,[22, 4, 333],⟨areaIndex (1,3,4),true,(598683/1000000)⟩⟩, .regular ⟨.polynomial 41,[351, 10, 43],⟨areaIndex (1,3,5),false,(26551/31250)⟩⟩,
   .regular ⟨.polynomial 41,[353, 352, 44],⟨areaIndex (1,5,7),true,(282733/1000000)⟩⟩, .regular ⟨.polynomial 12,[24, 8, 336],⟨areaIndex (2,3,4),true,(437997/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[346, 344, 17],⟨areaIndex (2,4,5),true,(400367/1000000)⟩⟩, .regular ⟨.polynomial 55,[338, 336, 21],⟨areaIndex (3,4,5),true,(59089/200000)⟩⟩,
   .regular ⟨.polynomial 14,[339, 25, 335],⟨areaIndex (3,4,7),true,(327773/1000000)⟩⟩, .regular ⟨.polynomial 15,[340, 25, 335],⟨areaIndex (3,4,9),true,(372789/1000000)⟩⟩,
   .support 62 ⟨areaIndex (3,4,9), areaIndex (3,4,7), areaIndex (3,7,9), (1023/1000)⟩ [0, 52] ⟨areaIndex (3,7,9),true,(202289/1000000)⟩, .regular ⟨.polynomial 16,[10],⟨areaIndex (1,2,5),true,(442937/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[4],⟨areaIndex (2,3,5),false,(140911/200000)⟩⟩, .regular ⟨.polynomial 18,[7],⟨areaIndex (2,4,5),false,(562003/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(562003/1000000)⟩, ⟨areaIndex (2,3,5),false,(140911/200000)⟩, ⟨areaIndex (1,2,5),true,(442937/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(202289/1000000)⟩, ⟨areaIndex (3,4,9),true,(372789/1000000)⟩, ⟨areaIndex (3,4,7),true,(327773/1000000)⟩,
   ⟨areaIndex (3,4,5),true,(59089/200000)⟩, ⟨areaIndex (2,4,5),true,(400367/1000000)⟩, ⟨areaIndex (2,3,4),true,(437997/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(282733/1000000)⟩, ⟨areaIndex (1,3,5),false,(26551/31250)⟩, ⟨areaIndex (1,3,4),true,(598683/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 18,[7],⟨areaIndex (2,3,4),false,(599633/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[336, 20, 363, 36, 381, 16, 15],⟨areaIndex (0,4,7),true,(101699/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,4, true⟩,[1, 347, 19, 35, 17, 16],⟨areaIndex (0,4,8),true,(117353/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,4,5, false⟩,[2, 348, 20, 36, 10, 9],⟨areaIndex (4,5,8),true,(110847/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[5, 26, 356, 23, 5],⟨areaIndex (2,3,7),false,(167069/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[5, 30, 357, 359, 4, 332],⟨areaIndex (3,4,7),false,(7287/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[56, 30, 53, 358, 8, 59],⟨areaIndex (1,2,7),true,(44249/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,5, true⟩,[57, 31, 54, 359, 8, 350],⟨areaIndex (3,5,7),false,(206927/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,1,2, false⟩,[335, 4, 351, 353, 21, 20, 10],⟨areaIndex (1,2,8),true,(480039/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,3, false⟩,[336, 5, 352, 354, 20, 372],⟨areaIndex (1,3,8),true,(71103/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, false⟩,[337, 6, 353, 355, 18, 367],⟨areaIndex (2,3,8),true,(123239/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[338, 7, 354, 356, 12, 11],⟨areaIndex (2,5,8),false,(504573/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(504573/1000000)⟩, ⟨areaIndex (2,3,8),true,(123239/500000)⟩, ⟨areaIndex (1,3,8),true,(71103/250000)⟩,
   ⟨areaIndex (1,2,8),true,(480039/1000000)⟩, ⟨areaIndex (3,5,7),false,(206927/500000)⟩, ⟨areaIndex (1,2,7),true,(44249/250000)⟩,
   ⟨areaIndex (3,4,7),false,(7287/15625)⟩, ⟨areaIndex (2,3,7),false,(167069/500000)⟩, ⟨areaIndex (4,5,8),true,(110847/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(117353/1000000)⟩, ⟨areaIndex (0,4,7),true,(101699/500000)⟩, ⟨areaIndex (2,3,4),false,(599633/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,3,7, true⟩,[339, 8, 355, 357, 17, 34],⟨areaIndex (3,7,8),true,(142871/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,3,9, true⟩,[340, 9, 356, 358, 17, 45],⟨areaIndex (3,8,9),true,(11697/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[340, 354, 0, 359, 33, 368, 363],⟨areaIndex (2,7,8),true,(51977/500000)⟩⟩, .regular ⟨.polynomial 19,[38, 13, 369],⟨areaIndex (0,2,4),true,(201107/500000)⟩⟩,
   .regular ⟨.polynomial 43,[34, 13, 361],⟨areaIndex (0,3,4),true,(68193/200000)⟩⟩, .regular ⟨.polynomial 20,[10, 379, 36],⟨areaIndex (1,2,3),true,(22237/50000)⟩⟩,
   .regular ⟨.polynomial 58,[11, 38, 372],⟨areaIndex (1,2,4),true,(37619/62500)⟩⟩, .regular ⟨.polynomial 45,[9, 35, 364],⟨areaIndex (1,3,4),true,(149903/250000)⟩⟩,
   .regular ⟨.polynomial 22,[9, 37, 365],⟨areaIndex (2,3,4),true,(438427/1000000)⟩⟩, .regular ⟨.polynomial 24,[373, 6, 45],⟨areaIndex (2,5,8),true,(375583/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[367, 365, 18],⟨areaIndex (3,4,5),true,(296847/1000000)⟩⟩, .regular ⟨.polynomial 25,[368, 10, 364],⟨areaIndex (3,4,7),true,(328871/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(328871/1000000)⟩, ⟨areaIndex (3,4,5),true,(296847/1000000)⟩, ⟨areaIndex (2,5,8),true,(375583/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(438427/1000000)⟩, ⟨areaIndex (1,3,4),true,(149903/250000)⟩, ⟨areaIndex (1,2,4),true,(37619/62500)⟩,
   ⟨areaIndex (1,2,3),true,(22237/50000)⟩, ⟨areaIndex (0,3,4),true,(68193/200000)⟩, ⟨areaIndex (0,2,4),true,(201107/500000)⟩,
   ⟨areaIndex (2,7,8),true,(51977/500000)⟩, ⟨areaIndex (3,8,9),true,(11697/62500)⟩, ⟨areaIndex (3,7,8),true,(142871/1000000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 26,[369, 10, 364],⟨areaIndex (3,4,9),true,(11661/31250)⟩⟩, .regular ⟨.polynomial 48,[27, 10, 16, 377, 13],⟨areaIndex (1,2,7),true,(179733/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[5, 375, 382, 380, 21],⟨areaIndex (2,4,9),true,(147911/1000000)⟩⟩, .regular ⟨.polynomial 1,[7, 370, 390, 372, 354],⟨areaIndex (1,3,8),true,(284631/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[391, 31, 390, 60, 20],⟨areaIndex (1,3,9),true,(97653/250000)⟩⟩, .regular ⟨.polynomial 3,[8, 372, 386, 374, 356],⟨areaIndex (2,3,8),true,(246579/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[387, 5, 386, 7, 29],⟨areaIndex (3,5,9),true,(423191/1000000)⟩⟩, .regular ⟨.polynomial 4,[7, 374, 376, 53, 358],⟨areaIndex (3,7,8),true,(14313/100000)⟩⟩,
   .regular ⟨.polynomial 5,[377, 1, 7, 375, 359],⟨areaIndex (3,8,9),true,(93999/500000)⟩⟩, .regular ⟨.polynomial 50,[17, 378, 16, 50, 32],⟨areaIndex (0,4,8),true,(23729/200000)⟩⟩,
   .regular ⟨.polynomial 65,[15, 374, 50, 7, 362],⟨areaIndex (2,4,8),true,(49671/500000)⟩⟩, .regular ⟨.polynomial 51,[42, 380, 0, 12, 34],⟨areaIndex (4,5,8),true,(111273/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(111273/1000000)⟩, ⟨areaIndex (2,4,8),true,(49671/500000)⟩, ⟨areaIndex (0,4,8),true,(23729/200000)⟩,
   ⟨areaIndex (3,8,9),true,(93999/500000)⟩, ⟨areaIndex (3,7,8),true,(14313/100000)⟩, ⟨areaIndex (3,5,9),true,(423191/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(246579/1000000)⟩, ⟨areaIndex (1,3,9),true,(97653/250000)⟩, ⟨areaIndex (1,3,8),true,(284631/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(147911/1000000)⟩, ⟨areaIndex (1,2,7),true,(179733/1000000)⟩, ⟨areaIndex (3,4,9),true,(11661/31250)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 59,[415, 393, 62, 38, 46],⟨areaIndex (0,2,5),true,(160219/1000000)⟩⟩, .regular ⟨.polynomial 56,[0, 14, 409, 394, 37],⟨areaIndex (0,3,5),true,(184917/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[45, 400, 390, 18, 392, 401, 373],⟨areaIndex (4,5,7),true,(107609/500000)⟩⟩, .regular ⟨.polynomial 8,[391, 11, 24, 402, 17, 401, 374],⟨areaIndex (5,7,8),true,(89627/500000)⟩⟩,
   .regular ⟨.polynomial 60,[389, 420, 409, 21, 415, 60, 368],⟨areaIndex (0,2,7),true,(108099/1000000)⟩⟩, .regular ⟨.polynomial 53,[404, 395, 50, 20, 403, 48, 375],⟨areaIndex (3,5,7),true,(280397/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[34, 376, 405, 396, 404, 49, 21],⟨areaIndex (1,5,7),false,(51891/100000)⟩⟩, .regular ⟨.polynomial 33,[23, 395, 19, 45, 405, 50, 44],⟨areaIndex (1,4,7),true,(84687/250000)⟩⟩,
   .regular ⟨.polynomial 63,[24, 393, 19, 18, 15, 398, 372],⟨areaIndex (2,3,7),true,(11123/62500)⟩⟩, .regular ⟨.polynomial 35,[29, 388, 417, 15, 8, 390, 45],⟨areaIndex (0,3,8),true,(66937/500000)⟩⟩,
   .regular ⟨.polynomial 61,[28, 386, 402, 62, 411, 391, 376],⟨areaIndex (2,4,8),true,(50199/500000)⟩⟩, .regular ⟨.polynomial 36,[410, 388, 56, 392, 409, 11, 39],⟨areaIndex (1,4,8),true,(224731/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(224731/1000000)⟩, ⟨areaIndex (2,4,8),true,(50199/500000)⟩, ⟨areaIndex (0,3,8),true,(66937/500000)⟩,
   ⟨areaIndex (2,3,7),true,(11123/62500)⟩, ⟨areaIndex (1,4,7),true,(84687/250000)⟩, ⟨areaIndex (1,5,7),false,(51891/100000)⟩,
   ⟨areaIndex (3,5,7),true,(280397/1000000)⟩, ⟨areaIndex (0,2,7),true,(108099/1000000)⟩, ⟨areaIndex (5,7,8),true,(89627/500000)⟩,
   ⟨areaIndex (4,5,7),true,(107609/500000)⟩, ⟨areaIndex (0,3,5),true,(184917/1000000)⟩, ⟨areaIndex (0,2,5),true,(160219/1000000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 10,[7, 46, 402],⟨areaIndex (0,2,4),true,(404497/1000000)⟩⟩, .regular ⟨.polynomial 37,[3, 15, 394],⟨areaIndex (0,3,4),true,(345519/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[24, 412, 5],⟨areaIndex (1,2,3),true,(450701/1000000)⟩⟩, .regular ⟨.polynomial 38,[25, 7, 405],⟨areaIndex (1,2,4),true,(611481/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[24, 4, 397],⟨areaIndex (1,3,4),true,(301181/500000)⟩⟩, .regular ⟨.polynomial 41,[415, 10, 45],⟨areaIndex (1,3,5),false,(209941/250000)⟩⟩,
   .regular ⟨.polynomial 41,[417, 416, 46],⟨areaIndex (1,5,7),true,(285207/1000000)⟩⟩, .regular ⟨.polynomial 12,[25, 8, 400],⟨areaIndex (2,3,4),true,(439977/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[410, 408, 17],⟨areaIndex (2,4,5),true,(200609/500000)⟩⟩, .regular ⟨.polynomial 55,[402, 400, 21],⟨areaIndex (3,4,5),true,(297273/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[403, 26, 399],⟨areaIndex (3,4,7),true,(32913/100000)⟩⟩, .regular ⟨.polynomial 15,[404, 26, 399],⟨areaIndex (3,4,9),true,(186999/500000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (3,4,9),true,(186999/500000)⟩, ⟨areaIndex (3,4,7),true,(32913/100000)⟩, ⟨areaIndex (3,4,5),true,(297273/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(200609/500000)⟩, ⟨areaIndex (2,3,4),true,(439977/1000000)⟩, ⟨areaIndex (1,5,7),true,(285207/1000000)⟩,
   ⟨areaIndex (1,3,5),false,(209941/250000)⟩, ⟨areaIndex (1,3,4),true,(301181/500000)⟩, ⟨areaIndex (1,2,4),true,(611481/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(450701/1000000)⟩, ⟨areaIndex (0,3,4),true,(345519/1000000)⟩, ⟨areaIndex (0,2,4),true,(404497/1000000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.support 62 ⟨areaIndex (3,4,9), areaIndex (3,4,7), areaIndex (3,7,9), (1023/1000)⟩ [0, 54] ⟨areaIndex (3,7,9),true,(101749/500000)⟩, .regular ⟨.polynomial 16,[10],⟨areaIndex (1,2,5),true,(450701/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[4],⟨areaIndex (2,3,5),false,(702727/1000000)⟩⟩, .regular ⟨.polynomial 18,[7],⟨areaIndex (2,4,5),false,(560023/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[7],⟨areaIndex (2,3,4),false,(299391/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[400, 20, 427, 39, 445, 16, 15],⟨areaIndex (0,4,7),true,(103923/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,4, true⟩,[1, 411, 19, 36, 17, 16],⟨areaIndex (0,4,8),true,(120757/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,4,5, false⟩,[2, 412, 20, 37, 10, 9],⟨areaIndex (4,5,8),true,(112159/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[5, 26, 420, 23, 5],⟨areaIndex (2,3,7),false,(32933/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[5, 30, 421, 423, 4, 396],⟨areaIndex (3,4,7),false,(465329/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[58, 30, 55, 422, 8, 61],⟨areaIndex (1,2,7),true,(181333/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,5, true⟩,[59, 31, 56, 423, 8, 414],⟨areaIndex (3,5,7),false,(82257/200000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(82257/200000)⟩, ⟨areaIndex (1,2,7),true,(181333/1000000)⟩, ⟨areaIndex (3,4,7),false,(465329/1000000)⟩,
   ⟨areaIndex (2,3,7),false,(32933/100000)⟩, ⟨areaIndex (4,5,8),true,(112159/1000000)⟩, ⟨areaIndex (0,4,8),true,(120757/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(103923/500000)⟩, ⟨areaIndex (2,3,4),false,(299391/500000)⟩, ⟨areaIndex (2,4,5),false,(560023/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(702727/1000000)⟩, ⟨areaIndex (1,2,5),true,(450701/1000000)⟩, ⟨areaIndex (3,7,9),true,(101749/500000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,1,2, false⟩,[399, 4, 415, 417, 21, 20, 10],⟨areaIndex (1,2,8),true,(488657/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,3, false⟩,[400, 5, 416, 418, 20, 436],⟨areaIndex (1,3,8),true,(285281/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, false⟩,[401, 6, 417, 419, 18, 431],⟨areaIndex (2,3,8),true,(49389/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[402, 7, 418, 420, 12, 11],⟨areaIndex (2,5,8),false,(503141/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,3,7, true⟩,[403, 8, 419, 421, 17, 34],⟨areaIndex (3,7,8),true,(28779/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,3,9, true⟩,[404, 9, 420, 422, 17, 46],⟨areaIndex (3,8,9),true,(94099/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[404, 418, 0, 423, 33, 432, 427],⟨areaIndex (2,7,8),true,(52193/500000)⟩⟩, .regular ⟨.polynomial 19,[38, 13, 433],⟨areaIndex (0,2,4),true,(81789/200000)⟩⟩,
   .regular ⟨.polynomial 43,[34, 13, 425],⟨areaIndex (0,3,4),true,(347631/1000000)⟩⟩, .regular ⟨.polynomial 20,[10, 443, 36],⟨areaIndex (1,2,3),true,(452301/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[11, 38, 436],⟨areaIndex (1,2,4),true,(613081/1000000)⟩⟩, .regular ⟨.polynomial 45,[9, 35, 428],⟨areaIndex (1,3,4),true,(150753/250000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(150753/250000)⟩, ⟨areaIndex (1,2,4),true,(613081/1000000)⟩, ⟨areaIndex (1,2,3),true,(452301/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(347631/1000000)⟩, ⟨areaIndex (0,2,4),true,(81789/200000)⟩, ⟨areaIndex (2,7,8),true,(52193/500000)⟩,
   ⟨areaIndex (3,8,9),true,(94099/500000)⟩, ⟨areaIndex (3,7,8),true,(28779/200000)⟩, ⟨areaIndex (2,5,8),false,(503141/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(49389/200000)⟩, ⟨areaIndex (1,3,8),true,(285281/1000000)⟩, ⟨areaIndex (1,2,8),true,(488657/1000000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 22,[9, 37, 429],⟨areaIndex (2,3,4),true,(440343/1000000)⟩⟩, .regular ⟨.polynomial 24,[437, 6, 45],⟨areaIndex (2,5,8),true,(1177/3125)⟩⟩,
   .regular ⟨.polynomial 46,[431, 429, 18],⟨areaIndex (3,4,5),true,(298159/1000000)⟩⟩, .regular ⟨.polynomial 25,[432, 10, 428],⟨areaIndex (3,4,7),true,(65979/200000)⟩⟩,
   .regular ⟨.polynomial 26,[433, 10, 428],⟨areaIndex (3,4,9),true,(187099/500000)⟩⟩, .regular ⟨.polynomial 48,[27, 10, 16, 441, 13],⟨areaIndex (1,2,7),true,(183829/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[5, 439, 446, 444, 21],⟨areaIndex (2,4,9),true,(150611/1000000)⟩⟩, .regular ⟨.polynomial 1,[7, 434, 454, 436, 418],⟨areaIndex (1,3,8),true,(142717/500000)⟩⟩,
   .regular ⟨.polynomial 64,[455, 31, 454, 61, 20],⟨areaIndex (1,3,9),true,(197781/500000)⟩⟩, .regular ⟨.polynomial 3,[8, 436, 450, 438, 420],⟨areaIndex (2,3,8),true,(30879/125000)⟩⟩,
   .regular ⟨.polynomial 30,[451, 5, 450, 7, 29],⟨areaIndex (3,5,9),true,(85011/200000)⟩⟩, .regular ⟨.polynomial 4,[7, 438, 440, 53, 422],⟨areaIndex (3,7,8),true,(36019/250000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(36019/250000)⟩, ⟨areaIndex (3,5,9),true,(85011/200000)⟩, ⟨areaIndex (2,3,8),true,(30879/125000)⟩,
   ⟨areaIndex (1,3,9),true,(197781/500000)⟩, ⟨areaIndex (1,3,8),true,(142717/500000)⟩, ⟨areaIndex (2,4,9),true,(150611/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(183829/1000000)⟩, ⟨areaIndex (3,4,9),true,(187099/500000)⟩, ⟨areaIndex (3,4,7),true,(65979/200000)⟩,
   ⟨areaIndex (3,4,5),true,(298159/1000000)⟩, ⟨areaIndex (2,5,8),true,(1177/3125)⟩, ⟨areaIndex (2,3,4),true,(440343/1000000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 5,[441, 1, 7, 439, 423],⟨areaIndex (3,8,9),true,(37737/200000)⟩⟩, .regular ⟨.polynomial 50,[17, 442, 16, 50, 32],⟨areaIndex (0,4,8),true,(60901/500000)⟩⟩,
   .regular ⟨.polynomial 65,[15, 438, 50, 7, 426],⟨areaIndex (2,4,8),true,(50801/500000)⟩⟩, .regular ⟨.polynomial 51,[42, 444, 0, 12, 34],⟨areaIndex (4,5,8),true,(112907/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[479, 457, 62, 38, 46],⟨areaIndex (0,2,5),true,(166363/1000000)⟩⟩, .regular ⟨.polynomial 56,[0, 14, 473, 458, 37],⟨areaIndex (0,3,5),true,(189217/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[45, 464, 454, 18, 456, 465, 437],⟨areaIndex (4,5,7),true,(53947/250000)⟩⟩, .regular ⟨.polynomial 8,[455, 11, 24, 466, 17, 465, 438],⟨areaIndex (5,7,8),true,(4497/25000)⟩⟩,
   .regular ⟨.polynomial 60,[453, 484, 473, 21, 479, 60, 432],⟨areaIndex (0,2,7),true,(109973/1000000)⟩⟩, .regular ⟨.polynomial 53,[468, 459, 50, 20, 467, 48, 439],⟨areaIndex (3,5,7),true,(141301/500000)⟩⟩,
   .regular ⟨.polynomial 53,[34, 440, 469, 460, 468, 49, 21],⟨areaIndex (1,5,7),false,(255973/500000)⟩⟩, .regular ⟨.polynomial 33,[23, 459, 19, 45, 469, 50, 44],⟨areaIndex (1,4,7),true,(172241/500000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(172241/500000)⟩, ⟨areaIndex (1,5,7),false,(255973/500000)⟩, ⟨areaIndex (3,5,7),true,(141301/500000)⟩,
   ⟨areaIndex (0,2,7),true,(109973/1000000)⟩, ⟨areaIndex (5,7,8),true,(4497/25000)⟩, ⟨areaIndex (4,5,7),true,(53947/250000)⟩,
   ⟨areaIndex (0,3,5),true,(189217/1000000)⟩, ⟨areaIndex (0,2,5),true,(166363/1000000)⟩, ⟨areaIndex (4,5,8),true,(112907/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(50801/500000)⟩, ⟨areaIndex (0,4,8),true,(60901/500000)⟩, ⟨areaIndex (3,8,9),true,(37737/200000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 63,[24, 457, 19, 18, 15, 462, 436],⟨areaIndex (2,3,7),true,(180761/1000000)⟩⟩, .regular ⟨.polynomial 35,[29, 452, 481, 15, 8, 454, 45],⟨areaIndex (0,3,8),true,(136561/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[28, 450, 466, 62, 475, 455, 440],⟨areaIndex (2,4,8),true,(101731/1000000)⟩⟩, .regular ⟨.polynomial 36,[474, 452, 56, 456, 473, 11, 39],⟨areaIndex (1,4,8),true,(28383/125000)⟩⟩,
   .regular ⟨.polynomial 10,[7, 46, 466],⟨areaIndex (0,2,4),true,(410819/1000000)⟩⟩, .regular ⟨.polynomial 37,[3, 15, 458],⟨areaIndex (0,3,4),true,(351363/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[24, 476, 5],⟨areaIndex (1,2,3),true,(45759/100000)⟩⟩, .regular ⟨.polynomial 38,[25, 7, 469],⟨areaIndex (1,2,4),true,(621311/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[24, 4, 461],⟨areaIndex (1,3,4),true,(302749/500000)⟩⟩, .regular ⟨.polynomial 41,[479, 10, 45],⟨areaIndex (1,3,5),false,(830231/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[481, 480, 46],⟨areaIndex (1,5,7),true,(8993/31250)⟩⟩, .regular ⟨.polynomial 12,[25, 8, 464],⟨areaIndex (2,3,4),true,(441763/1000000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(441763/1000000)⟩, ⟨areaIndex (1,5,7),true,(8993/31250)⟩, ⟨areaIndex (1,3,5),false,(830231/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(302749/500000)⟩, ⟨areaIndex (1,2,4),true,(621311/1000000)⟩, ⟨areaIndex (1,2,3),true,(45759/100000)⟩,
   ⟨areaIndex (0,3,4),true,(351363/1000000)⟩, ⟨areaIndex (0,2,4),true,(410819/1000000)⟩, ⟨areaIndex (1,4,8),true,(28383/125000)⟩,
   ⟨areaIndex (2,4,8),true,(101731/1000000)⟩, ⟨areaIndex (0,3,8),true,(136561/1000000)⟩, ⟨areaIndex (2,3,7),true,(180761/1000000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 13,[474, 472, 17],⟨areaIndex (2,4,5),true,(100447/250000)⟩⟩, .regular ⟨.polynomial 55,[466, 464, 21],⟨areaIndex (3,4,5),true,(298907/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[467, 26, 463],⟨areaIndex (3,4,7),true,(82519/250000)⟩⟩, .regular ⟨.polynomial 15,[468, 26, 463],⟨areaIndex (3,4,9),true,(74937/200000)⟩⟩,
   .support 62 ⟨areaIndex (3,4,9), areaIndex (3,4,7), areaIndex (3,7,9), (1023/1000)⟩ [0, 54] ⟨areaIndex (3,7,9),true,(204253/1000000)⟩, .regular ⟨.polynomial 16,[10],⟨areaIndex (1,2,5),true,(45759/100000)⟩⟩,
   .regular ⟨.polynomial 17,[4],⟨areaIndex (2,3,5),false,(701093/1000000)⟩⟩, .regular ⟨.polynomial 18,[7],⟨areaIndex (2,4,5),false,(558237/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[7],⟨areaIndex (2,3,4),false,(149553/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[464, 20, 491, 39, 509, 16, 15],⟨areaIndex (0,4,7),true,(26457/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,4, true⟩,[1, 475, 19, 36, 17, 16],⟨areaIndex (0,4,8),true,(123619/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,4,5, false⟩,[2, 476, 20, 37, 10, 9],⟨areaIndex (4,5,8),true,(56647/500000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(56647/500000)⟩, ⟨areaIndex (0,4,8),true,(123619/1000000)⟩, ⟨areaIndex (0,4,7),true,(26457/125000)⟩,
   ⟨areaIndex (2,3,4),false,(149553/250000)⟩, ⟨areaIndex (2,4,5),false,(558237/1000000)⟩, ⟨areaIndex (2,3,5),false,(701093/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(45759/100000)⟩, ⟨areaIndex (3,7,9),true,(204253/1000000)⟩, ⟨areaIndex (3,4,9),true,(74937/200000)⟩,
   ⟨areaIndex (3,4,7),true,(82519/250000)⟩, ⟨areaIndex (3,4,5),true,(298907/1000000)⟩, ⟨areaIndex (2,4,5),true,(100447/250000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[5, 26, 484, 23, 5],⟨areaIndex (2,3,7),false,(325491/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[5, 30, 485, 487, 4, 460],⟨areaIndex (3,4,7),false,(232261/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[58, 30, 55, 486, 8, 61],⟨areaIndex (1,2,7),true,(92629/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,5, true⟩,[59, 31, 56, 487, 8, 478],⟨areaIndex (3,5,7),false,(408859/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,1,2, false⟩,[463, 4, 479, 481, 21, 20, 10],⟨areaIndex (1,2,8),true,(6203/12500)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,3, false⟩,[464, 5, 480, 482, 20, 500],⟨areaIndex (1,3,8),true,(286021/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, false⟩,[465, 6, 481, 483, 18, 495],⟨areaIndex (2,3,8),true,(247367/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[466, 7, 482, 484, 12, 11],⟨areaIndex (2,5,8),false,(15683/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,3,7, true⟩,[467, 8, 483, 485, 17, 34],⟨areaIndex (3,7,8),true,(144639/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,3,9, true⟩,[468, 9, 484, 486, 17, 46],⟨areaIndex (3,8,9),true,(118/625)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[468, 482, 0, 487, 33, 496, 491],⟨areaIndex (2,7,8),true,(2619/25000)⟩⟩, .regular ⟨.polynomial 19,[38, 13, 497],⟨areaIndex (0,2,4),true,(414629/1000000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(414629/1000000)⟩, ⟨areaIndex (2,7,8),true,(2619/25000)⟩, ⟨areaIndex (3,8,9),true,(118/625)⟩,
   ⟨areaIndex (3,7,8),true,(144639/1000000)⟩, ⟨areaIndex (2,5,8),false,(15683/31250)⟩, ⟨areaIndex (2,3,8),true,(247367/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(286021/1000000)⟩, ⟨areaIndex (1,2,8),true,(6203/12500)⟩, ⟨areaIndex (3,5,7),false,(408859/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(92629/500000)⟩, ⟨areaIndex (3,4,7),false,(232261/500000)⟩, ⟨areaIndex (2,3,7),false,(325491/1000000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 43,[34, 13, 489],⟨areaIndex (0,3,4),true,(17659/50000)⟩⟩, .regular ⟨.polynomial 58,[10, 37, 499],⟨areaIndex (1,2,4),true,(31137/50000)⟩⟩,
   .regular ⟨.polynomial 45,[8, 34, 491],⟨areaIndex (1,3,4),true,(121217/200000)⟩⟩, .regular ⟨.polynomial 22,[8, 36, 492],⟨areaIndex (2,3,4),true,(221049/500000)⟩⟩,
   .regular ⟨.polynomial 24,[500, 5, 44],⟨areaIndex (2,5,8),true,(9441/25000)⟩⟩, .regular ⟨.polynomial 46,[494, 492, 17],⟨areaIndex (3,4,5),true,(149647/500000)⟩⟩,
   .regular ⟨.polynomial 25,[495, 9, 491],⟨areaIndex (3,4,7),true,(330639/1000000)⟩⟩, .regular ⟨.polynomial 26,[496, 9, 491],⟨areaIndex (3,4,9),true,(937/2500)⟩⟩,
   .regular ⟨.polynomial 48,[26, 9, 15, 504, 12],⟨areaIndex (1,2,7),true,(93739/500000)⟩⟩, .regular ⟨.polynomial 27,[5, 502, 509, 507, 20],⟨areaIndex (2,4,9),true,(152889/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[7, 497, 517, 499, 481],⟨areaIndex (1,3,8),true,(286159/1000000)⟩⟩, .regular ⟨.polynomial 64,[518, 30, 517, 60, 19],⟨areaIndex (1,3,9),true,(99863/250000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(99863/250000)⟩, ⟨areaIndex (1,3,8),true,(286159/1000000)⟩, ⟨areaIndex (2,4,9),true,(152889/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(93739/500000)⟩, ⟨areaIndex (3,4,9),true,(937/2500)⟩, ⟨areaIndex (3,4,7),true,(330639/1000000)⟩,
   ⟨areaIndex (3,4,5),true,(149647/500000)⟩, ⟨areaIndex (2,5,8),true,(9441/25000)⟩, ⟨areaIndex (2,3,4),true,(221049/500000)⟩,
   ⟨areaIndex (1,3,4),true,(121217/200000)⟩, ⟨areaIndex (1,2,4),true,(31137/50000)⟩, ⟨areaIndex (0,3,4),true,(17659/50000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 3,[8, 499, 513, 501, 483],⟨areaIndex (2,3,8),true,(123723/500000)⟩⟩, .regular ⟨.polynomial 30,[514, 5, 513, 7, 28],⟨areaIndex (3,5,9),true,(213123/500000)⟩⟩,
   .regular ⟨.polynomial 4,[7, 501, 503, 52, 485],⟨areaIndex (3,7,8),true,(36193/250000)⟩⟩, .regular ⟨.polynomial 5,[504, 1, 7, 502, 486],⟨areaIndex (3,8,9),true,(47277/250000)⟩⟩,
   .regular ⟨.polynomial 50,[16, 505, 15, 49, 31],⟨areaIndex (0,4,8),true,(3113/25000)⟩⟩, .regular ⟨.polynomial 65,[15, 501, 49, 7, 489],⟨areaIndex (2,4,8),true,(51789/500000)⟩⟩,
   .regular ⟨.polynomial 51,[41, 507, 0, 12, 33],⟨areaIndex (4,5,8),true,(28571/250000)⟩⟩, .regular ⟨.polynomial 59,[542, 520, 61, 37, 45],⟨areaIndex (0,2,5),true,(172177/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[0, 14, 536, 521, 36],⟨areaIndex (0,3,5),true,(96639/500000)⟩⟩, .regular ⟨.polynomial 7,[44, 527, 517, 18, 519, 528, 500],⟨areaIndex (4,5,7),true,(54069/250000)⟩⟩,
   .regular ⟨.polynomial 8,[518, 11, 23, 529, 17, 528, 501],⟨areaIndex (5,7,8),true,(90219/500000)⟩⟩, .regular ⟨.polynomial 60,[516, 547, 536, 21, 542, 59, 495],⟨areaIndex (0,2,7),true,(55787/500000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(55787/500000)⟩, ⟨areaIndex (5,7,8),true,(90219/500000)⟩, ⟨areaIndex (4,5,7),true,(54069/250000)⟩,
   ⟨areaIndex (0,3,5),true,(96639/500000)⟩, ⟨areaIndex (0,2,5),true,(172177/1000000)⟩, ⟨areaIndex (4,5,8),true,(28571/250000)⟩,
   ⟨areaIndex (2,4,8),true,(51789/500000)⟩, ⟨areaIndex (0,4,8),true,(3113/25000)⟩, ⟨areaIndex (3,8,9),true,(47277/250000)⟩,
   ⟨areaIndex (3,7,8),true,(36193/250000)⟩, ⟨areaIndex (3,5,9),true,(213123/500000)⟩, ⟨areaIndex (2,3,8),true,(123723/500000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 53,[531, 522, 49, 20, 530, 47, 502],⟨areaIndex (3,5,7),true,(284779/1000000)⟩⟩, .regular ⟨.polynomial 53,[33, 503, 532, 523, 531, 48, 21],⟨areaIndex (1,5,7),false,(7899/15625)⟩⟩,
   .regular ⟨.polynomial 33,[23, 522, 19, 44, 532, 49, 43],⟨areaIndex (1,4,7),true,(43687/125000)⟩⟩, .regular ⟨.polynomial 63,[24, 520, 19, 18, 15, 525, 499],⟨areaIndex (2,3,7),true,(91569/500000)⟩⟩,
   .regular ⟨.polynomial 35,[28, 515, 544, 15, 8, 517, 44],⟨areaIndex (0,3,8),true,(69491/500000)⟩⟩, .regular ⟨.polynomial 36,[536, 514, 54, 518, 535, 10, 37],⟨areaIndex (1,4,8),true,(229309/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[6, 44, 528],⟨areaIndex (0,2,4),true,(41623/100000)⟩⟩, .regular ⟨.polynomial 37,[2, 14, 520],⟨areaIndex (0,3,4),true,(178251/500000)⟩⟩,
   .regular ⟨.polynomial 11,[23, 538, 4],⟨areaIndex (1,2,3),true,(7244/15625)⟩⟩, .regular ⟨.polynomial 38,[24, 6, 531],⟨areaIndex (1,2,4),true,(314987/500000)⟩⟩,
   .regular ⟨.polynomial 38,[512, 7, 532],⟨areaIndex (1,2,7),false,(166693/500000)⟩⟩, .regular ⟨.polynomial 40,[24, 5, 524],⟨areaIndex (1,3,4),true,(152117/250000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(152117/250000)⟩, ⟨areaIndex (1,2,7),false,(166693/500000)⟩, ⟨areaIndex (1,2,4),true,(314987/500000)⟩,
   ⟨areaIndex (1,2,3),true,(7244/15625)⟩, ⟨areaIndex (0,3,4),true,(178251/500000)⟩, ⟨areaIndex (0,2,4),true,(41623/100000)⟩,
   ⟨areaIndex (1,4,8),true,(229309/1000000)⟩, ⟨areaIndex (0,3,8),true,(69491/500000)⟩, ⟨areaIndex (2,3,7),true,(91569/500000)⟩,
   ⟨areaIndex (1,4,7),true,(43687/125000)⟩, ⟨areaIndex (1,5,7),false,(7899/15625)⟩, ⟨areaIndex (3,5,7),true,(284779/1000000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.polynomial 41,[542, 10, 44],⟨areaIndex (1,3,5),false,(164279/200000)⟩⟩, .regular ⟨.polynomial 41,[544, 543, 45],⟨areaIndex (1,5,7),true,(145101/500000)⟩⟩,
   .regular ⟨.polynomial 12,[25, 20, 527],⟨areaIndex (2,3,4),true,(55503/125000)⟩⟩, .regular ⟨.polynomial 13,[537, 535, 17],⟨areaIndex (2,4,5),true,(100569/250000)⟩⟩,
   .regular ⟨.polynomial 55,[529, 527, 21],⟨areaIndex (3,4,5),true,(75071/250000)⟩⟩, .regular ⟨.polynomial 14,[530, 26, 526],⟨areaIndex (3,4,7),true,(82693/250000)⟩⟩,
   .regular ⟨.polynomial 15,[531, 26, 526],⟨areaIndex (3,4,9),true,(93777/250000)⟩⟩, .support 62 ⟨areaIndex (3,4,9), areaIndex (3,4,7), areaIndex (3,7,9), (1023/1000)⟩ [0, 53] ⟨areaIndex (3,7,9),true,(204779/1000000)⟩,
   .regular ⟨.polynomial 16,[11],⟨areaIndex (1,2,5),true,(7244/15625)⟩⟩, .regular ⟨.polynomial 17,[4],⟨areaIndex (2,3,5),false,(174929/250000)⟩⟩,
   .regular ⟨.polynomial 18,[7],⟨areaIndex (2,4,5),false,(69497/125000)⟩⟩, .regular ⟨.polynomial 18,[7],⟨areaIndex (2,3,4),false,(149431/250000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(149431/250000)⟩, ⟨areaIndex (2,4,5),false,(69497/125000)⟩, ⟨areaIndex (2,3,5),false,(174929/250000)⟩,
   ⟨areaIndex (1,2,5),true,(7244/15625)⟩, ⟨areaIndex (3,7,9),true,(204779/1000000)⟩, ⟨areaIndex (3,4,9),true,(93777/250000)⟩,
   ⟨areaIndex (3,4,7),true,(82693/250000)⟩, ⟨areaIndex (3,4,5),true,(75071/250000)⟩, ⟨areaIndex (2,4,5),true,(100569/250000)⟩,
   ⟨areaIndex (2,3,4),true,(55503/125000)⟩, ⟨areaIndex (1,5,7),true,(145101/500000)⟩, ⟨areaIndex (1,3,5),false,(164279/200000)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[527, 20, 554, 39, 572, 17, 16],⟨areaIndex (0,4,7),true,(215061/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,4,5, false⟩,[1, 538, 31, 36, 9, 8],⟨areaIndex (4,5,8),true,(917/8000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[4, 25, 546, 22, 576, 575, 573],⟨areaIndex (0,1,7),true,(517/5000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[5, 26, 547, 23, 5],⟨areaIndex (2,3,7),false,(321937/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[5, 30, 548, 550, 4, 523],⟨areaIndex (3,4,7),false,(463653/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[57, 30, 54, 549, 8, 60],⟨areaIndex (1,2,7),true,(2949/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,5, true⟩,[58, 31, 55, 550, 8, 541],⟨areaIndex (3,5,7),false,(203377/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,2, false⟩,[526, 5, 542, 544, 22, 21, 10],⟨areaIndex (1,2,8),true,(502889/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,1,3, false⟩,[527, 6, 543, 545, 20, 563],⟨areaIndex (1,3,8),true,(143361/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, false⟩,[528, 7, 544, 546, 18, 558],⟨areaIndex (2,3,8),true,(247901/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[529, 8, 545, 547, 12, 11],⟨areaIndex (2,5,8),false,(125149/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,3,7, true⟩,[530, 9, 546, 548, 17, 34],⟨areaIndex (3,7,8),true,(145317/1000000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(145317/1000000)⟩, ⟨areaIndex (2,5,8),false,(125149/250000)⟩, ⟨areaIndex (2,3,8),true,(247901/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(143361/500000)⟩, ⟨areaIndex (1,2,8),true,(502889/1000000)⟩, ⟨areaIndex (3,5,7),false,(203377/500000)⟩,
   ⟨areaIndex (1,2,7),true,(2949/15625)⟩, ⟨areaIndex (3,4,7),false,(463653/1000000)⟩, ⟨areaIndex (2,3,7),false,(321937/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(517/5000)⟩, ⟨areaIndex (4,5,8),true,(917/8000)⟩, ⟨areaIndex (0,4,7),true,(215061/1000000)⟩] ++ state42

theorem steps43_checked : replay facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,3,9, true⟩,[531, 10, 547, 549, 17, 46],⟨areaIndex (3,8,9),true,(189181/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[531, 545, 0, 550, 33, 559, 554],⟨areaIndex (2,7,8),true,(105079/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[38, 13, 560],⟨areaIndex (0,2,4),true,(83927/200000)⟩⟩, .regular ⟨.polynomial 58,[9, 36, 561],⟨areaIndex (1,2,4),true,(9863/15625)⟩⟩,
   .regular ⟨.polynomial 45,[7, 34, 553],⟨areaIndex (1,3,4),true,(609031/1000000)⟩⟩, .regular ⟨.polynomial 22,[7, 47, 554],⟨areaIndex (2,3,4),true,(444479/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[562, 4, 43],⟨areaIndex (2,5,8),true,(378517/1000000)⟩⟩, .regular ⟨.polynomial 46,[556, 554, 17],⟨areaIndex (3,4,5),true,(481/1600)⟩⟩,
   .regular ⟨.polynomial 25,[557, 8, 553],⟨areaIndex (3,4,7),true,(331317/1000000)⟩⟩, .regular ⟨.polynomial 26,[558, 8, 553],⟨areaIndex (3,4,9),true,(375181/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[25, 8, 14, 566, 11],⟨areaIndex (1,2,7),true,(95371/500000)⟩⟩, .regular ⟨.polynomial 66,[26, 564, 580, 567, 36],⟨areaIndex (2,5,9),true,(155271/1000000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(155271/1000000)⟩, ⟨areaIndex (1,2,7),true,(95371/500000)⟩, ⟨areaIndex (3,4,9),true,(375181/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(331317/1000000)⟩, ⟨areaIndex (3,4,5),true,(481/1600)⟩, ⟨areaIndex (2,5,8),true,(378517/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(444479/1000000)⟩, ⟨areaIndex (1,3,4),true,(609031/1000000)⟩, ⟨areaIndex (1,2,4),true,(9863/15625)⟩,
   ⟨areaIndex (0,2,4),true,(83927/200000)⟩, ⟨areaIndex (2,7,8),true,(105079/1000000)⟩, ⟨areaIndex (3,8,9),true,(189181/1000000)⟩] ++ state43

theorem steps44_checked : replay facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.polynomial 27,[6, 565, 572, 570, 20],⟨areaIndex (2,4,9),true,(2426/15625)⟩⟩, .regular ⟨.polynomial 1,[8, 560, 580, 562, 544],⟨areaIndex (1,3,8),true,(57371/200000)⟩⟩,
   .regular ⟨.polynomial 64,[581, 30, 580, 60, 19],⟨areaIndex (1,3,9),true,(25161/62500)⟩⟩, .regular ⟨.polynomial 3,[9, 562, 576, 564, 546],⟨areaIndex (2,3,8),true,(31001/125000)⟩⟩,
   .regular ⟨.polynomial 30,[577, 6, 576, 8, 28],⟨areaIndex (3,5,9),true,(106797/250000)⟩⟩, .regular ⟨.polynomial 4,[8, 564, 566, 52, 548],⟨areaIndex (3,7,8),true,(72723/500000)⟩⟩,
   .regular ⟨.polynomial 5,[567, 1, 8, 565, 549],⟨areaIndex (3,8,9),true,(9471/50000)⟩⟩, .regular ⟨.polynomial 65,[15, 563, 49, 6, 551],⟨areaIndex (2,4,8),true,(105453/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[40, 569, 0, 12, 32],⟨areaIndex (4,5,8),true,(115627/1000000)⟩⟩, .regular ⟨.polynomial 59,[604, 582, 60, 36, 44],⟨areaIndex (0,2,5),true,(17771/100000)⟩⟩,
   .regular ⟨.polynomial 56,[0, 14, 598, 583, 35],⟨areaIndex (0,3,5),true,(49367/250000)⟩⟩, .regular ⟨.polynomial 7,[43, 589, 579, 18, 581, 590, 562],⟨areaIndex (4,5,7),true,(6773/31250)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(6773/31250)⟩, ⟨areaIndex (0,3,5),true,(49367/250000)⟩, ⟨areaIndex (0,2,5),true,(17771/100000)⟩,
   ⟨areaIndex (4,5,8),true,(115627/1000000)⟩, ⟨areaIndex (2,4,8),true,(105453/1000000)⟩, ⟨areaIndex (3,8,9),true,(9471/50000)⟩,
   ⟨areaIndex (3,7,8),true,(72723/500000)⟩, ⟨areaIndex (3,5,9),true,(106797/250000)⟩, ⟨areaIndex (2,3,8),true,(31001/125000)⟩,
   ⟨areaIndex (1,3,9),true,(25161/62500)⟩, ⟨areaIndex (1,3,8),true,(57371/200000)⟩, ⟨areaIndex (2,4,9),true,(2426/15625)⟩] ++ state44

theorem steps45_checked : replay facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step :=
  [.regular ⟨.polynomial 8,[580, 10, 22, 591, 17, 590, 563],⟨areaIndex (5,7,8),true,(180927/1000000)⟩⟩, .regular ⟨.polynomial 67,[610, 583, 591, 22, 34, 19, 563],⟨areaIndex (0,3,7),true,(6503/50000)⟩⟩,
   .regular ⟨.polynomial 53,[31, 564, 593, 584, 592, 46, 20],⟨areaIndex (1,5,7),false,(124763/250000)⟩⟩, .regular ⟨.polynomial 33,[22, 583, 18, 42, 593, 47, 41],⟨areaIndex (1,4,7),true,(353937/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[23, 16, 18, 43, 13, 48, 42],⟨areaIndex (1,4,9),true,(30759/50000)⟩⟩, .regular ⟨.polynomial 63,[24, 582, 19, 18, 14, 587, 561],⟨areaIndex (2,3,7),true,(92609/500000)⟩⟩,
   .regular ⟨.polynomial 36,[597, 575, 52, 579, 596, 9, 35],⟨areaIndex (1,4,8),true,(231357/1000000)⟩⟩, .regular ⟨.polynomial 69,[5, 604, 47],⟨areaIndex (0,3,9),true,(427839/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[21, 598, 2],⟨areaIndex (1,2,3),true,(2931/6250)⟩⟩, .regular ⟨.polynomial 38,[22, 5, 591],⟨areaIndex (1,2,4),true,(637679/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[20, 3, 583],⟨areaIndex (1,3,4),true,(152803/250000)⟩⟩, .regular ⟨.polynomial 41,[601, 8, 40],⟨areaIndex (1,3,5),false,(406403/500000)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (1,3,5),false,(406403/500000)⟩, ⟨areaIndex (1,3,4),true,(152803/250000)⟩, ⟨areaIndex (1,2,4),true,(637679/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(2931/6250)⟩, ⟨areaIndex (0,3,9),true,(427839/1000000)⟩, ⟨areaIndex (1,4,8),true,(231357/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(92609/500000)⟩, ⟨areaIndex (1,4,9),true,(30759/50000)⟩, ⟨areaIndex (1,4,7),true,(353937/1000000)⟩,
   ⟨areaIndex (1,5,7),false,(124763/250000)⟩, ⟨areaIndex (0,3,7),true,(6503/50000)⟩, ⟨areaIndex (5,7,8),true,(180927/1000000)⟩] ++ state45

theorem steps46_checked : replay facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step :=
  [.regular ⟨.polynomial 41,[603, 602, 41],⟨areaIndex (1,5,7),true,(292307/1000000)⟩⟩, .regular ⟨.polynomial 12,[21, 17, 586],⟨areaIndex (2,3,4),true,(446461/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[596, 594, 14],⟨areaIndex (2,4,5),true,(25171/62500)⟩⟩, .regular ⟨.polynomial 55,[588, 586, 18],⟨areaIndex (3,4,5),true,(301627/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[589, 22, 585],⟨areaIndex (3,4,7),true,(165723/500000)⟩⟩, .regular ⟨.polynomial 15,[590, 22, 585],⟨areaIndex (3,4,9),true,(18771/50000)⟩⟩,
   .support 62 ⟨areaIndex (3,4,9), areaIndex (3,4,7), areaIndex (3,7,9), (1023/1000)⟩ [0, 49] ⟨areaIndex (3,7,9),true,(51317/250000)⟩, .regular ⟨.polynomial 16,[10],⟨areaIndex (1,2,5),true,(2931/6250)⟩⟩,
   .regular ⟨.polynomial 17,[4],⟨areaIndex (2,3,5),false,(698373/1000000)⟩⟩, .regular ⟨.polynomial 18,[7],⟨areaIndex (2,4,5),false,(553539/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[7],⟨areaIndex (2,3,4),false,(37329/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,5, true⟩,[586, 17, 613, 36, 630, 25, 24],⟨areaIndex (0,5,7),true,(16633/125000)⟩⟩]

def state47 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(16633/125000)⟩, ⟨areaIndex (2,3,4),false,(37329/62500)⟩, ⟨areaIndex (2,4,5),false,(553539/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(698373/1000000)⟩, ⟨areaIndex (1,2,5),true,(2931/6250)⟩, ⟨areaIndex (3,7,9),true,(51317/250000)⟩,
   ⟨areaIndex (3,4,9),true,(18771/50000)⟩, ⟨areaIndex (3,4,7),true,(165723/500000)⟩, ⟨areaIndex (3,4,5),true,(301627/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(25171/62500)⟩, ⟨areaIndex (2,3,4),true,(446461/1000000)⟩, ⟨areaIndex (1,5,7),true,(292307/1000000)⟩] ++ state46

theorem steps47_checked : replay facts clauses state46 steps47 = some state47 := by decide +kernel

def steps48 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[1, 597, 28, 32, 1],⟨areaIndex (2,3,8),false,(398811/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,4,5, false⟩,[2, 598, 29, 33, 10, 9],⟨areaIndex (4,5,8),true,(23193/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[51, 25, 48, 606, 6, 54],⟨areaIndex (1,2,7),true,(23983/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,2, false⟩,[582, 1, 598, 600, 18, 17, 7],⟨areaIndex (1,2,8),true,(50879/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,1,7, false⟩,[583, 2, 599, 601, 618, 24, 15],⟨areaIndex (1,7,8),true,(201653/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, false⟩,[584, 3, 600, 602, 15, 614],⟨areaIndex (2,3,8),true,(62119/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,3,9, true⟩,[585, 4, 601, 603, 12, 37],⟨areaIndex (3,8,9),true,(189477/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[585, 599, 0, 604, 25, 613, 608],⟨areaIndex (2,7,8),true,(105357/1000000)⟩⟩]

def state48 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(105357/1000000)⟩, ⟨areaIndex (3,8,9),true,(189477/1000000)⟩, ⟨areaIndex (2,3,8),true,(62119/250000)⟩,
   ⟨areaIndex (1,7,8),true,(201653/1000000)⟩, ⟨areaIndex (1,2,8),true,(50879/100000)⟩, ⟨areaIndex (1,2,7),true,(23983/125000)⟩,
   ⟨areaIndex (4,5,8),true,(23193/200000)⟩, ⟨areaIndex (2,3,8),false,(398811/1000000)⟩] ++ state47

theorem steps48_checked : replay facts clauses state47 steps48 = some state48 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(6503/50000)⟩,
   ⟨areaIndex (0,3,9),true,(427839/1000000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(16633/125000)⟩,
   ⟨areaIndex (1,2,3),true,(2931/6250)⟩, ⟨areaIndex (1,2,4),true,(637679/1000000)⟩, ⟨areaIndex (1,2,5),true,(2931/6250)⟩,
   ⟨areaIndex (1,2,7),true,(23983/125000)⟩, ⟨areaIndex (1,2,8),true,(50879/100000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,3,4),true,(152803/250000)⟩, ⟨areaIndex (1,3,5),false,(406403/500000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,9),true,(25161/62500)⟩, ⟨areaIndex (1,4,7),true,(353937/1000000)⟩, ⟨areaIndex (1,4,9),true,(30759/50000)⟩,
   ⟨areaIndex (1,7,8),true,(201653/1000000)⟩, ⟨areaIndex (2,3,4),true,(446461/1000000)⟩, ⟨areaIndex (2,3,4),false,(37329/62500)⟩,
   ⟨areaIndex (2,3,5),false,(698373/1000000)⟩, ⟨areaIndex (2,3,8),true,(62119/250000)⟩, ⟨areaIndex (2,3,8),false,(398811/1000000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,5),false,(553539/1000000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(105453/1000000)⟩, ⟨areaIndex (2,7,8),true,(105357/1000000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(301627/1000000)⟩, ⟨areaIndex (3,4,7),true,(165723/500000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(18771/50000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(106797/250000)⟩,
   ⟨areaIndex (3,7,9),true,(51317/250000)⟩, ⟨areaIndex (3,8,9),true,(189477/1000000)⟩, ⟨areaIndex (4,5,8),true,(23193/200000)⟩,
   ⟨areaIndex (4,8,9),true,(93/1000)⟩]

theorem exported_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : ∀ e ∈ exported, e.Holds (areaVars W) := by
  have hx := S.domain.area_vars
  have hr := clauses_hold S hs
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
  have hb42 := replay_sound hs hx hr hb41 steps41_checked
  have hb43 := replay_sound hs hx hr hb42 steps42_checked
  have hb44 := replay_sound hs hx hr hb43 steps43_checked
  have hb45 := replay_sound hs hx hr hb44 steps44_checked
  have hb46 := replay_sound hs hx hr hb45 steps45_checked
  have hb47 := replay_sound hs hx hr hb46 steps46_checked
  have hb48 := replay_sound hs hx hr hb47 steps47_checked
  have hb49 := replay_sound hs hx hr hb48 steps48_checked
  have hsub : exported.all (state48.contains) = true := by decide +kernel
  intro e he
  exact hb49 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmpmmmmStage0
