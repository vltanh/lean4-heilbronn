module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_EF/rmpmpmmmp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmpmmmpStage0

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
   Bracket.fact (0,7,9) false, Bracket.fact (4,8,9) true, Bracket.fact (3,5,7) true,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (1,7,9) false,
   Bracket.fact (0,2,8) true, Bracket.fact (0,2,7) true, Bracket.fact (4,7,9) true,
   Bracket.fact (0,8,9) false, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(411279987123/500000000000)⟩, ⟨areaIndex (3,4,5),false,(393939/1000000)⟩, ⟨areaIndex (2,4,9),false,(803204457771/1000000000000)⟩,
   ⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (1,5,9),false,(194444438271/200000000000)⟩, ⟨areaIndex (1,4,9),false,(178861/200000)⟩,
   ⟨areaIndex (1,4,5),false,(881577/1000000)⟩, ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩, ⟨areaIndex (1,3,4),false,(178861/200000)⟩,
   ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩,
   ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,3,4),false,(82874830239/100000000000)⟩, ⟨areaIndex (0,1,4),false,(1541688559/2000000000)⟩,
   ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(279/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,9),true,(279/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(279/1000)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,8),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(279/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,3,5),true,(606061/1000000)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,9),true,(347/500)⟩, ⟨areaIndex (1,3,9),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(606061/1000000)⟩, ⟨areaIndex (1,3,4),true,(279/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,8),true,(279/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(347/500)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩,
   ⟨areaIndex (0,2,4),true,(279/1000)⟩, ⟨areaIndex (0,1,9),true,(93/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(21139/200000)⟩, ⟨areaIndex (0,1,3),true,(17125169761/100000000000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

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
   box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (393939/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (803204457771/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (194444438271/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (178861/200000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (1541688559/2000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (606061/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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

def relation0 : Relation := .plucker ⟨0,1,4,5,9⟩

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .plucker ⟨1,0,2,4,9⟩

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨3,1,4,5,7⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨3,1,4,5,8⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨3,1,4,5,9⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨3,2,4,5,8⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨3,4,5,7,8⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨4,0,1,5,9⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨4,0,2,8,9⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨4,1,2,8,9⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨9,0,1,4,7⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 0 9 1 3 4 7

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 0 9 1 3 5 7

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 1 3 0 4 7 9

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 1 3 2 4 5 7

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 1 3 2 5 7 8

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 2 4 1 3 7 9

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 3 5 4 7 8 9

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 3 8 0 4 5 9

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 4 9 0 1 3 7

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 4 9 1 3 5 7

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .six 5 8 0 3 4 9

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .six 7 8 0 1 4 9

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (0,3,4,8)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (0,3,7,9)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (0,4,8,9)

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (1,2,3,7)

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (1,3,4,8)

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (2,3,4,8)

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .affine (2,4,5,7)

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .affine (2,5,7,8)

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .affine (3,4,7,8)

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .affine (4,5,8,9)

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .affine (4,7,8,9)

def clause34 : Clause := [(relation34.index facts false).getD []]

def terms35 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms36 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause36 : Clause := [(terms36.index facts).getD []]

theorem clause36_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause36).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms36 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms36,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms37 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause37 : Clause := [(terms37.index facts).getD []]

theorem clause37_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause37).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms37 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms37,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms38 : SignedPoly := [((-1),[(1,4,5),(1,5,7)]), ((-1156/625),[(1,4,5)]), ((1156/625),[(4,5,7)])]

def clause38 : Clause := [(terms38.index facts).getD []]

theorem clause38_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause38).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms38 ?_ (by decide +kernel)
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
  norm_num [terms38,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms39 : SignedPoly := [((-10137/20000),[]), ((-1),[(0,4,9)]), ((-1),[(0,7,8)]), ((-1),[(4,7,8)])]

def clause39 : Clause := [(terms39.index facts).getD []]

theorem clause39_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause39).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms39 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 9 4 0 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms39,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms40 : SignedPoly := [((-10137/20000),[]), ((-1),[(1,4,9)]), ((-1),[(1,7,8)]), ((-1),[(4,7,8)])]

def clause40 : Clause := [(terms40.index facts).getD []]

theorem clause40_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause40).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms40 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 9 4 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms40,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation41 : Relation := .fan (0,2,4) 7

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .fan (1,2,3) 7

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .fan (2,3,4) 8

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .fan (2,4,5) 7

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .fan (3,4,7) 8

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .plucker ⟨3,1,2,4,5⟩

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .plucker ⟨5,0,1,2,4⟩

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .plucker ⟨5,1,2,3,7⟩

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .plucker ⟨7,0,3,4,9⟩

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .six 1 7 3 4 5 9

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .six 2 5 1 3 4 7

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .six 2 5 1 3 7 8

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .six 3 8 0 2 4 5

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .six 4 8 1 3 5 7

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .six 5 8 1 3 4 9

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .affine (0,7,8,9)

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .affine (1,3,5,7)

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .affine (1,4,8,9)

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .fan (1,3,4) 8

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .fan (3,4,5) 8

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .fan (4,5,9) 8

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .plucker ⟨4,2,3,5,8⟩

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .plucker ⟨7,0,1,4,9⟩

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .six 1 8 0 4 7 9

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .affine (1,4,7,9)

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .affine (3,4,5,8)

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .fan (1,4,9) 7

def clause67 : Clause := [(relation67.index facts false).getD []]

def relation68 : Relation := .fan (1,8,9) 7

def clause68 : Clause := [(relation68.index facts false).getD []]

def relation69 : Relation := .plucker ⟨1,4,7,8,9⟩

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .plucker ⟨7,0,1,4,8⟩

def clause70 : Clause := [(relation70.index facts true).getD []]

def relation71 : Relation := .plucker ⟨7,0,1,8,9⟩

def clause71 : Clause := [(relation71.index facts true).getD []]

def relation72 : Relation := .plucker ⟨7,1,4,8,9⟩

def clause72 : Clause := [(relation72.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   clause35_holds S hs,
   clause36_holds S hs,
   clause37_holds S hs,
   clause38_holds S hs,
   clause39_holds S hs,
   clause40_holds S hs,
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[54, 47, 52, 48, 14],⟨areaIndex (0,5,9),true,(94949/1000000)⟩⟩, .regular ⟨.polynomial 1,[58, 37, 56, 42, 10],⟨areaIndex (0,1,9),true,(47927/500000)⟩⟩,
   .regular ⟨.polynomial 2,[36, 30, 35, 33, 5],⟨areaIndex (2,3,7),true,(93367/1000000)⟩⟩, .regular ⟨.polynomial 3,[42, 27, 41, 28, 11],⟨areaIndex (3,5,7),true,(27261/125000)⟩⟩,
   .regular ⟨.polynomial 4,[44, 25, 43, 27, 5],⟨areaIndex (1,3,8),true,(104471/500000)⟩⟩, .regular ⟨.polynomial 5,[44, 27, 42, 30, 13],⟨areaIndex (3,5,9),true,(30013/200000)⟩⟩,
   .regular ⟨.polynomial 6,[40, 27, 39, 29, 7],⟨areaIndex (2,3,8),true,(104471/500000)⟩⟩, .regular ⟨.polynomial 7,[31, 28, 30, 3, 8],⟨areaIndex (3,7,8),true,(117351/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[63, 26, 56, 44, 19],⟨areaIndex (1,4,5),true,(26709/250000)⟩⟩, .regular ⟨.polynomial 9,[60, 24, 56, 39, 11],⟨areaIndex (0,4,8),true,(112659/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[54, 25, 46, 40, 12],⟨areaIndex (1,4,8),true,(112659/1000000)⟩⟩, .regular ⟨.polynomial 11,[9, 27, 56, 47, 22],⟨areaIndex (1,7,9),true,(103717/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(103717/1000000)⟩, ⟨areaIndex (1,4,8),true,(112659/1000000)⟩, ⟨areaIndex (0,4,8),true,(112659/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(26709/250000)⟩, ⟨areaIndex (3,7,8),true,(117351/1000000)⟩, ⟨areaIndex (2,3,8),true,(104471/500000)⟩,
   ⟨areaIndex (3,5,9),true,(30013/200000)⟩, ⟨areaIndex (1,3,8),true,(104471/500000)⟩, ⟨areaIndex (3,5,7),true,(27261/125000)⟩,
   ⟨areaIndex (2,3,7),true,(93367/1000000)⟩, ⟨areaIndex (0,1,9),true,(47927/500000)⟩, ⟨areaIndex (0,5,9),true,(94949/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[52, 57, 36, 10, 50, 59, 24],⟨areaIndex (1,4,7),true,(29787/200000)⟩⟩, .regular ⟨.polynomial 13,[52, 58, 9, 11, 51, 12, 25],⟨areaIndex (1,5,7),true,(109381/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[30, 70, 59, 54, 61, 52, 21],⟨areaIndex (0,4,7),true,(9821/50000)⟩⟩, .regular ⟨.polynomial 15,[47, 53, 43, 55, 46, 54, 25],⟨areaIndex (4,5,7),true,(15599/100000)⟩⟩,
   .regular ⟨.polynomial 16,[44, 11, 42, 55, 43, 54, 26],⟨areaIndex (5,7,8),true,(73301/500000)⟩⟩, .regular ⟨.polynomial 17,[55, 46, 5, 51, 54, 48, 26],⟨areaIndex (3,7,9),true,(104179/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[35, 12, 33, 14, 34, 39, 19],⟨areaIndex (7,8,9),true,(76389/500000)⟩⟩, .regular ⟨.polynomial 19,[67, 39, 18, 42, 66, 40, 19],⟨areaIndex (0,3,8),true,(49857/500000)⟩⟩,
   .regular ⟨.polynomial 20,[76, 36, 58, 67, 73, 42, 25],⟨areaIndex (0,3,7),true,(135267/1000000)⟩⟩, .regular ⟨.polynomial 21,[60, 37, 7, 43, 59, 39, 26],⟨areaIndex (3,5,7),true,(229463/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[44, 68, 69, 43, 71, 41, 35],⟨areaIndex (5,8,9),true,(119623/1000000)⟩⟩, .regular ⟨.polynomial 23,[78, 4, 70, 58, 21, 40, 28],⟨areaIndex (0,7,8),true,(50097/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(50097/500000)⟩, ⟨areaIndex (5,8,9),true,(119623/1000000)⟩, ⟨areaIndex (3,5,7),true,(229463/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(135267/1000000)⟩, ⟨areaIndex (0,3,8),true,(49857/500000)⟩, ⟨areaIndex (7,8,9),true,(76389/500000)⟩,
   ⟨areaIndex (3,7,9),true,(104179/1000000)⟩, ⟨areaIndex (5,7,8),true,(73301/500000)⟩, ⟨areaIndex (4,5,7),true,(15599/100000)⟩,
   ⟨areaIndex (0,4,7),true,(9821/50000)⟩, ⟨areaIndex (1,5,7),true,(109381/1000000)⟩, ⟨areaIndex (1,4,7),true,(29787/200000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[4, 14, 47],⟨areaIndex (0,3,4),true,(305373/1000000)⟩⟩, .regular ⟨.polynomial 25,[4, 70, 7],⟨areaIndex (0,3,9),true,(166223/500000)⟩⟩,
   .regular ⟨.polynomial 26,[16, 37, 41],⟨areaIndex (0,8,9),false,(337239/500000)⟩⟩, .regular ⟨.polynomial 27,[70, 65, 24],⟨areaIndex (1,2,3),true,(279367/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[23, 17, 51],⟨areaIndex (1,3,4),true,(414601/1000000)⟩⟩, .regular ⟨.polynomial 29,[22, 59, 52],⟨areaIndex (2,3,4),true,(197471/500000)⟩⟩,
   .regular ⟨.polynomial 30,[61, 58, 14],⟨areaIndex (2,4,5),true,(34199/100000)⟩⟩, .regular ⟨.polynomial 31,[59, 57, 14],⟨areaIndex (2,5,8),true,(166301/500000)⟩⟩,
   .regular ⟨.polynomial 32,[55, 24, 49],⟨areaIndex (3,4,7),true,(303351/1000000)⟩⟩, .regular ⟨.polynomial 33,[52, 48, 10],⟨areaIndex (4,5,9),true,(305623/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[51, 49, 15],⟨areaIndex (4,7,9),true,(169389/500000)⟩⟩, .regular ⟨.polynomial 35,[7],⟨areaIndex (1,2,5),true,(279367/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(279367/1000000)⟩, ⟨areaIndex (4,7,9),true,(169389/500000)⟩, ⟨areaIndex (4,5,9),true,(305623/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(303351/1000000)⟩, ⟨areaIndex (2,5,8),true,(166301/500000)⟩, ⟨areaIndex (2,4,5),true,(34199/100000)⟩,
   ⟨areaIndex (2,3,4),true,(197471/500000)⟩, ⟨areaIndex (1,3,4),true,(414601/1000000)⟩, ⟨areaIndex (1,2,3),true,(279367/1000000)⟩,
   ⟨areaIndex (0,8,9),false,(337239/500000)⟩, ⟨areaIndex (0,3,9),true,(166223/500000)⟩, ⟨areaIndex (0,3,4),true,(305373/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 36,[61],⟨areaIndex (2,3,5),false,(721/1000)⟩⟩, .regular ⟨.polynomial 37,[7],⟨areaIndex (2,4,5),false,(302529/500000)⟩⟩,
   .regular ⟨.polynomial 37,[7],⟨areaIndex (2,3,4),false,(65801/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,0,4, false⟩,[50, 4, 84, 24, 50],⟨areaIndex (0,4,7),false,(448359/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,4, false⟩,[51, 5, 85, 25, 95, 45],⟨areaIndex (1,4,7),false,(414893/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,5, false⟩,[52, 6, 86, 26, 95, 47, 45],⟨areaIndex (1,5,7),false,(4421/8000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,9, false⟩,[53, 7, 87, 27, 40, 78],⟨areaIndex (1,7,9),true,(110227/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,3,9, true⟩,[54, 8, 88, 28, 17, 65],⟨areaIndex (3,7,9),true,(13779/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[17, 25, 89, 20, 101, 86, 85],⟨areaIndex (1,2,7),true,(59323/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[55, 42, 83, 0, 36, 14, 70],⟨areaIndex (4,5,7),true,(167781/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,2,3, false⟩,[55, 77, 33, 1, 18, 16],⟨areaIndex (2,3,7),true,(93879/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,4, true⟩,[54, 3, 4, 85, 102, 22, 94],⟨areaIndex (0,4,7),true,(53671/250000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(53671/250000)⟩, ⟨areaIndex (2,3,7),true,(93879/1000000)⟩, ⟨areaIndex (4,5,7),true,(167781/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(59323/500000)⟩, ⟨areaIndex (3,7,9),true,(13779/100000)⟩, ⟨areaIndex (1,7,9),true,(110227/1000000)⟩,
   ⟨areaIndex (1,5,7),false,(4421/8000)⟩, ⟨areaIndex (1,4,7),false,(414893/1000000)⟩, ⟨areaIndex (0,4,7),false,(448359/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(65801/100000)⟩, ⟨areaIndex (2,4,5),false,(302529/500000)⟩, ⟨areaIndex (2,3,5),false,(721/1000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,3), 7,1,4, true⟩,[55, 4, 5, 86, 19, 84],⟨areaIndex (1,4,7),true,(156607/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,5, true⟩,[54, 14, 6, 0, 103, 97, 48],⟨areaIndex (0,5,7),true,(93341/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[13, 28, 78, 3, 107, 106, 104],⟨areaIndex (0,1,7),true,(103093/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[14, 29, 79, 4, 15, 90],⟨areaIndex (1,5,7),true,(41771/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[14, 6, 80, 83, 22, 85],⟨areaIndex (2,3,7),true,(76929/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[15, 7, 81, 84, 14, 54],⟨areaIndex (3,4,7),false,(516283/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[16, 8, 82, 85, 17, 79],⟨areaIndex (3,5,7),false,(18259/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[17, 9, 83, 86, 17],⟨areaIndex (4,5,7),false,(209529/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[57, 75, 77, 79, 35, 8, 6],⟨areaIndex (0,7,8),true,(26377/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,7, false⟩,[58, 76, 78, 80, 95, 8, 5],⟨areaIndex (1,7,8),true,(25101/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, false⟩,[59, 77, 79, 81, 28, 91],⟨areaIndex (2,3,8),true,(236313/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,3,7, true⟩,[60, 78, 80, 82, 26, 37],⟨areaIndex (3,7,8),true,(25157/200000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(25157/200000)⟩, ⟨areaIndex (2,3,8),true,(236313/1000000)⟩, ⟨areaIndex (1,7,8),true,(25101/200000)⟩,
   ⟨areaIndex (0,7,8),true,(26377/200000)⟩, ⟨areaIndex (4,5,7),false,(209529/500000)⟩, ⟨areaIndex (3,5,7),false,(18259/40000)⟩,
   ⟨areaIndex (3,4,7),false,(516283/1000000)⟩, ⟨areaIndex (2,3,7),true,(76929/500000)⟩, ⟨areaIndex (1,5,7),true,(41771/250000)⟩,
   ⟨areaIndex (0,1,7),true,(103093/1000000)⟩, ⟨areaIndex (0,5,7),true,(93341/1000000)⟩, ⟨areaIndex (1,4,7),true,(156607/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,7), 8,0,1, false⟩,[6, 77, 0, 83, 116, 115, 9],⟨areaIndex (0,1,8),true,(29001/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,5, true⟩,[7, 78, 1, 84, 100, 52, 9],⟨areaIndex (1,5,8),true,(41523/200000)⟩⟩,
   .support 38 ⟨areaIndex (1,4,5), areaIndex (1,5,7), areaIndex (4,5,7), (1156/625)⟩ [6, 20] ⟨areaIndex (1,4,5),false,(298807/500000)⟩, .regular ⟨.polynomial 39,[6, 80],⟨areaIndex (0,4,9),true,(146347/200000)⟩⟩,
   .regular ⟨.polynomial 40,[6, 81],⟨areaIndex (1,4,9),true,(145071/200000)⟩⟩, .regular ⟨.polynomial 41,[115, 17, 96],⟨areaIndex (0,2,4),true,(100171/250000)⟩⟩,
   .regular ⟨.polynomial 42,[21, 104, 13],⟨areaIndex (1,2,3),true,(5711/15625)⟩⟩, .regular ⟨.polynomial 43,[8, 97, 90],⟨areaIndex (2,3,4),true,(422313/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[99, 96, 22],⟨areaIndex (2,4,5),true,(353781/1000000)⟩⟩, .regular ⟨.polynomial 45,[92, 9, 86],⟨areaIndex (3,4,7),true,(62357/200000)⟩⟩,
   .regular ⟨.polynomial 1,[127, 5, 125, 111, 79],⟨areaIndex (0,1,9),true,(24903/250000)⟩⟩, .regular ⟨.polynomial 2,[3, 99, 104, 102, 33],⟨areaIndex (2,3,7),true,(31613/200000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(31613/200000)⟩, ⟨areaIndex (0,1,9),true,(24903/250000)⟩, ⟨areaIndex (3,4,7),true,(62357/200000)⟩,
   ⟨areaIndex (2,4,5),true,(353781/1000000)⟩, ⟨areaIndex (2,3,4),true,(422313/1000000)⟩, ⟨areaIndex (1,2,3),true,(5711/15625)⟩,
   ⟨areaIndex (0,2,4),true,(100171/250000)⟩, ⟨areaIndex (1,4,9),true,(145071/200000)⟩, ⟨areaIndex (0,4,9),true,(146347/200000)⟩,
   ⟨areaIndex (1,4,5),false,(298807/500000)⟩, ⟨areaIndex (1,5,8),true,(41523/200000)⟩, ⟨areaIndex (0,1,8),true,(29001/250000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 46,[5, 97, 111, 4, 35],⟨areaIndex (1,3,4),true,(19857/40000)⟩⟩, .regular ⟨.polynomial 3,[112, 3, 111, 98, 81],⟨areaIndex (3,5,7),true,(120153/500000)⟩⟩,
   .regular ⟨.polynomial 4,[1, 95, 113, 97, 75],⟨areaIndex (1,3,8),true,(260271/1000000)⟩⟩, .regular ⟨.polynomial 6,[7, 96, 108, 98, 76],⟨areaIndex (2,3,8),true,(9711/40000)⟩⟩,
   .regular ⟨.polynomial 7,[6, 97, 99, 2, 77],⟨areaIndex (3,7,8),true,(4073/31250)⟩⟩, .regular ⟨.polynomial 47,[131, 8, 125, 41, 14],⟨areaIndex (0,2,5),true,(98529/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[42, 4, 117, 106, 41],⟨areaIndex (1,5,7),true,(85643/500000)⟩⟩, .regular ⟨.polynomial 49,[58, 44, 124, 9, 39],⟨areaIndex (3,7,9),true,(83439/500000)⟩⟩,
   .regular ⟨.polynomial 11,[9, 45, 125, 15, 91],⟨areaIndex (1,7,9),true,(114987/1000000)⟩⟩, .regular ⟨.polynomial 14,[46, 137, 126, 8, 17, 119, 88],⟨areaIndex (0,4,7),true,(3823/15625)⟩⟩,
   .regular ⟨.polynomial 14,[47, 138, 127, 9, 18, 120, 42],⟨areaIndex (1,3,9),true,(76829/200000)⟩⟩, .regular ⟨.polynomial 15,[14, 121, 111, 10, 114, 122, 93],⟨areaIndex (4,5,7),true,(48787/250000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(48787/250000)⟩, ⟨areaIndex (1,3,9),true,(76829/200000)⟩, ⟨areaIndex (0,4,7),true,(3823/15625)⟩,
   ⟨areaIndex (1,7,9),true,(114987/1000000)⟩, ⟨areaIndex (3,7,9),true,(83439/500000)⟩, ⟨areaIndex (1,5,7),true,(85643/500000)⟩,
   ⟨areaIndex (0,2,5),true,(98529/1000000)⟩, ⟨areaIndex (3,7,8),true,(4073/31250)⟩, ⟨areaIndex (2,3,8),true,(9711/40000)⟩,
   ⟨areaIndex (1,3,8),true,(260271/1000000)⟩, ⟨areaIndex (3,5,7),true,(120153/500000)⟩, ⟨areaIndex (1,3,4),true,(19857/40000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 50,[109, 3, 50, 122, 106, 5, 43],⟨areaIndex (3,5,9),true,(7369/40000)⟩⟩, .regular ⟨.polynomial 51,[12, 113, 15, 49, 123, 16, 48],⟨areaIndex (1,4,7),true,(230473/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[124, 54, 9, 50, 11, 114, 49],⟨areaIndex (1,7,8),true,(63487/500000)⟩⟩, .regular ⟨.polynomial 18,[104, 2, 102, 13, 52, 108, 88],⟨areaIndex (7,8,9),true,(180199/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[22, 109, 136, 12, 10, 111, 50],⟨areaIndex (0,3,8),true,(57023/500000)⟩⟩, .regular ⟨.polynomial 54,[128, 106, 10, 112, 127, 108, 34],⟨areaIndex (1,4,8),true,(4433/25000)⟩⟩,
   .regular ⟨.polynomial 20,[146, 55, 128, 26, 39, 112, 95],⟨areaIndex (0,3,7),true,(151687/1000000)⟩⟩, .regular ⟨.polynomial 21,[130, 56, 12, 113, 129, 57, 96],⟨areaIndex (3,5,7),true,(13959/50000)⟩⟩,
   .regular ⟨.polynomial 55,[114, 30, 27, 113, 9, 111, 100],⟨areaIndex (5,8,9),true,(17121/125000)⟩⟩, .regular ⟨.polynomial 23,[148, 5, 29, 6, 22, 110, 98],⟨areaIndex (0,7,8),true,(33887/250000)⟩⟩,
   .regular ⟨.polynomial 25,[3, 139, 14],⟨areaIndex (0,3,9),true,(82313/200000)⟩⟩, .regular ⟨.polynomial 56,[1, 140, 7],⟨areaIndex (0,8,9),true,(408747/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(408747/1000000)⟩, ⟨areaIndex (0,3,9),true,(82313/200000)⟩, ⟨areaIndex (0,7,8),true,(33887/250000)⟩,
   ⟨areaIndex (5,8,9),true,(17121/125000)⟩, ⟨areaIndex (3,5,7),true,(13959/50000)⟩, ⟨areaIndex (0,3,7),true,(151687/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(4433/25000)⟩, ⟨areaIndex (0,3,8),true,(57023/500000)⟩, ⟨areaIndex (7,8,9),true,(180199/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(63487/500000)⟩, ⟨areaIndex (1,4,7),true,(230473/1000000)⟩, ⟨areaIndex (3,5,9),true,(7369/40000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 27,[51, 134, 24],⟨areaIndex (1,2,3),true,(369711/1000000)⟩⟩, .regular ⟨.polynomial 28,[22, 7, 120],⟨areaIndex (1,3,4),true,(530591/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[137, 136, 43],⟨areaIndex (1,5,7),true,(121293/500000)⟩⟩, .regular ⟨.polynomial 58,[9, 104, 114],⟨areaIndex (1,8,9),false,(124797/200000)⟩⟩,
   .regular ⟨.polynomial 29,[24, 130, 123],⟨areaIndex (2,3,4),true,(17151/40000)⟩⟩, .regular ⟨.polynomial 30,[132, 129, 17],⟨areaIndex (2,4,5),true,(95287/250000)⟩⟩,
   .regular ⟨.polynomial 32,[125, 25, 119],⟨areaIndex (3,4,7),true,(19771/62500)⟩⟩, .regular ⟨.polynomial 34,[120, 118, 15],⟨areaIndex (4,7,9),true,(366199/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[7],⟨areaIndex (1,2,5),true,(369711/1000000)⟩⟩, .regular ⟨.polynomial 37,[4],⟨areaIndex (2,4,5),false,(22849/40000)⟩⟩,
   .regular ⟨.polynomial 37,[4],⟨areaIndex (2,3,4),false,(154713/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,0,4, false⟩,[118, 3, 152, 25, 118],⟨areaIndex (0,4,7),false,(210469/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,4,7),false,(210469/500000)⟩, ⟨areaIndex (2,3,4),false,(154713/250000)⟩, ⟨areaIndex (2,4,5),false,(22849/40000)⟩,
   ⟨areaIndex (1,2,5),true,(369711/1000000)⟩, ⟨areaIndex (4,7,9),true,(366199/1000000)⟩, ⟨areaIndex (3,4,7),true,(19771/62500)⟩,
   ⟨areaIndex (2,4,5),true,(95287/250000)⟩, ⟨areaIndex (2,3,4),true,(17151/40000)⟩, ⟨areaIndex (1,8,9),false,(124797/200000)⟩,
   ⟨areaIndex (1,5,7),true,(121293/500000)⟩, ⟨areaIndex (1,3,4),true,(530591/1000000)⟩, ⟨areaIndex (1,2,3),true,(369711/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,4), 7,1,4, false⟩,[119, 4, 153, 26, 163, 113],⟨areaIndex (1,4,7),false,(191869/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,9, false⟩,[120, 5, 154, 27, 38, 44],⟨areaIndex (1,7,9),true,(11809/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,3,9, true⟩,[121, 6, 155, 28, 15, 132],⟨areaIndex (3,7,9),true,(90533/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[118, 0, 1, 149, 50, 22, 15],⟨areaIndex (0,7,8),true,(153483/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,4,5, false⟩,[5, 135, 142, 36, 10, 137],⟨areaIndex (4,5,8),true,(19841/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[7, 29, 141, 144, 6, 114],⟨areaIndex (3,4,7),false,(481481/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[8, 30, 142, 145, 77, 139],⟨areaIndex (3,5,7),false,(55101/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,3, false⟩,[116, 2, 136, 138, 17, 154],⟨areaIndex (1,3,8),true,(268337/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,1,7, false⟩,[117, 3, 137, 139, 154, 30, 17],⟨areaIndex (1,7,8),true,(2512/15625)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, false⟩,[118, 4, 138, 140, 16, 150],⟨areaIndex (2,3,8),true,(244301/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,3,7, true⟩,[119, 5, 139, 141, 15, 26],⟨areaIndex (3,7,8),true,(140587/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,1, false⟩,[5, 136, 0, 142, 175, 174, 68],⟨areaIndex (0,1,8),true,(117017/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(117017/1000000)⟩, ⟨areaIndex (3,7,8),true,(140587/1000000)⟩, ⟨areaIndex (2,3,8),true,(244301/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(2512/15625)⟩, ⟨areaIndex (1,3,8),true,(268337/1000000)⟩, ⟨areaIndex (3,5,7),false,(55101/125000)⟩,
   ⟨areaIndex (3,4,7),false,(481481/1000000)⟩, ⟨areaIndex (4,5,8),true,(19841/200000)⟩, ⟨areaIndex (0,7,8),true,(153483/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(90533/500000)⟩, ⟨areaIndex (1,7,9),true,(11809/100000)⟩, ⟨areaIndex (1,4,7),false,(191869/500000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 39,[8, 137],⟨areaIndex (0,4,9),true,(753333/1000000)⟩⟩, .regular ⟨.polynomial 59,[5, 31, 144],⟨areaIndex (1,3,4),true,(538657/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[4, 152, 145],⟨areaIndex (2,3,4),true,(430301/1000000)⟩⟩, .regular ⟨.polynomial 60,[146, 144, 10],⟨areaIndex (3,4,5),true,(57041/200000)⟩⟩,
   .regular ⟨.polynomial 45,[147, 5, 141],⟨areaIndex (3,4,7),true,(326587/1000000)⟩⟩, .regular ⟨.polynomial 61,[12, 140, 32],⟨areaIndex (4,5,9),true,(329173/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[3, 154, 159, 157, 20],⟨areaIndex (2,3,7),true,(21091/125000)⟩⟩, .regular ⟨.polynomial 6,[4, 148, 160, 150, 128],⟨areaIndex (2,3,8),true,(244661/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[26, 151, 158, 4, 21],⟨areaIndex (4,5,8),true,(50069/500000)⟩⟩, .regular ⟨.polynomial 63,[78, 25, 174, 43, 21],⟨areaIndex (1,7,9),true,(70303/500000)⟩⟩,
   .regular ⟨.polynomial 15,[28, 168, 158, 8, 161, 169, 140],⟨areaIndex (4,5,7),true,(102237/500000)⟩⟩, .regular ⟨.polynomial 50,[7, 1, 5, 169, 153, 32, 22],⟨areaIndex (3,5,9),true,(243069/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(243069/1000000)⟩, ⟨areaIndex (4,5,7),true,(102237/500000)⟩, ⟨areaIndex (1,7,9),true,(70303/500000)⟩,
   ⟨areaIndex (4,5,8),true,(50069/500000)⟩, ⟨areaIndex (2,3,8),true,(244661/1000000)⟩, ⟨areaIndex (2,3,7),true,(21091/125000)⟩,
   ⟨areaIndex (4,5,9),true,(329173/1000000)⟩, ⟨areaIndex (3,4,7),true,(326587/1000000)⟩, ⟨areaIndex (3,4,5),true,(57041/200000)⟩,
   ⟨areaIndex (2,3,4),true,(430301/1000000)⟩, ⟨areaIndex (1,3,4),true,(538657/1000000)⟩, ⟨areaIndex (0,4,9),true,(753333/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 64,[28, 12, 177, 42, 11, 15, 32],⟨areaIndex (0,4,7),true,(72299/250000)⟩⟩, .regular ⟨.polynomial 51,[11, 161, 8, 28, 171, 31, 96],⟨areaIndex (1,4,7),true,(286109/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[151, 2, 149, 42, 30, 155, 135],⟨areaIndex (7,8,9),true,(104871/500000)⟩⟩, .regular ⟨.polynomial 21,[174, 31, 36, 157, 173, 9, 140],⟨areaIndex (3,5,7),true,(307627/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[175, 174, 21],⟨areaIndex (1,5,7),true,(258253/1000000)⟩⟩, .regular ⟨.polynomial 65,[3, 7, 33],⟨areaIndex (1,4,9),true,(396457/500000)⟩⟩,
   .regular ⟨.polynomial 65,[4, 143, 8],⟨areaIndex (4,7,9),false,(46759/100000)⟩⟩, .regular ⟨.polynomial 30,[170, 167, 8],⟨areaIndex (2,4,5),true,(195237/500000)⟩⟩,
   .regular ⟨.polynomial 66,[163, 161, 11],⟨areaIndex (3,4,5),true,(143069/500000)⟩⟩, .regular ⟨.polynomial 34,[158, 156, 6],⟨areaIndex (4,7,9),true,(197871/500000)⟩⟩,
   .regular ⟨.polynomial 36,[1],⟨areaIndex (2,3,5),false,(356931/500000)⟩⟩, .regular ⟨.polynomial 37,[3],⟨areaIndex (2,3,4),false,(304763/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(304763/500000)⟩, ⟨areaIndex (2,3,5),false,(356931/500000)⟩, ⟨areaIndex (4,7,9),true,(197871/500000)⟩,
   ⟨areaIndex (3,4,5),true,(143069/500000)⟩, ⟨areaIndex (2,4,5),true,(195237/500000)⟩, ⟨areaIndex (4,7,9),false,(46759/100000)⟩,
   ⟨areaIndex (1,4,9),true,(396457/500000)⟩, ⟨areaIndex (1,5,7),true,(258253/1000000)⟩, ⟨areaIndex (3,5,7),true,(307627/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(104871/500000)⟩, ⟨areaIndex (1,4,7),true,(286109/1000000)⟩, ⟨areaIndex (0,4,7),true,(72299/250000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,4), 7,0,4, false⟩,[155, 2, 189, 11, 155],⟨areaIndex (0,4,7),false,(78279/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,4, false⟩,[156, 3, 190, 12, 200, 150],⟨areaIndex (1,4,7),false,(87543/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,1,9, true⟩,[151, 4, 16, 12, 151],⟨areaIndex (1,7,9),false,(106227/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,4,5, false⟩,[3, 170, 177, 19, 7, 6],⟨areaIndex (4,5,8),true,(20647/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[5, 12, 176, 21, 205, 204, 202],⟨areaIndex (0,1,7),true,(51597/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,7, false⟩,[150, 1, 170, 172, 187, 15, 12],⟨areaIndex (1,7,8),true,(177601/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,7,9), 8,0,7, true⟩,[11, 15, 165, 167, 5, 195],⟨areaIndex (0,7,8),false,(27151/125000)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,1,4, true⟩,[12, 16, 166, 168, 17, 13],⟨areaIndex (1,4,8),true,(214609/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,7,9), 8,1,9, true⟩,[13, 17, 167, 169, 157, 5],⟨areaIndex (1,8,9),false,(29041/50000)⟩⟩, .regular ⟨.polynomial 67,[19, 23, 11],⟨areaIndex (1,4,9),true,(822457/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[1, 4, 19],⟨areaIndex (1,7,9),false,(193477/1000000)⟩⟩, .regular ⟨.polynomial 69,[3, 25, 1, 5, 2],⟨areaIndex (1,4,7),true,(3793/12500)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(3793/12500)⟩, ⟨areaIndex (1,7,9),false,(193477/1000000)⟩, ⟨areaIndex (1,4,9),true,(822457/1000000)⟩,
   ⟨areaIndex (1,8,9),false,(29041/50000)⟩, ⟨areaIndex (1,4,8),true,(214609/1000000)⟩, ⟨areaIndex (0,7,8),false,(27151/125000)⟩,
   ⟨areaIndex (1,7,8),true,(177601/1000000)⟩, ⟨areaIndex (0,1,7),true,(51597/500000)⟩, ⟨areaIndex (4,5,8),true,(20647/200000)⟩,
   ⟨areaIndex (1,7,9),false,(106227/500000)⟩, ⟨areaIndex (1,4,7),false,(87543/250000)⟩, ⟨areaIndex (0,4,7),false,(78279/200000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 70,[5, 10, 7, 173, 6],⟨areaIndex (0,4,7),false,(93557/250000)⟩⟩, .regular ⟨.polynomial 63,[8, 15, 202, 1, 0],⟨areaIndex (1,7,9),true,(92267/500000)⟩⟩,
   .regular ⟨.polynomial 63,[1, 3, 9, 16, 203],⟨areaIndex (1,4,7),false,(339423/1000000)⟩⟩, .regular ⟨.polynomial 71,[8, 4, 204, 9, 10],⟨areaIndex (7,8,9),false,(15449/62500)⟩⟩,
   .regular ⟨.polynomial 72,[10, 18, 2, 177, 0],⟨areaIndex (1,4,7),true,(44221/125000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(44221/125000)⟩, ⟨areaIndex (7,8,9),false,(15449/62500)⟩, ⟨areaIndex (1,4,7),false,(339423/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(92267/500000)⟩, ⟨areaIndex (0,4,7),false,(93557/250000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

theorem excluded (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : False := by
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
  exact false_of_endpoints (l := 0) (u := 2)
    (index := areaIndex (1,4,7)) (low := (44221/125000))
    (high := (339423/1000000)) hb14
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmpmmmpStage0
