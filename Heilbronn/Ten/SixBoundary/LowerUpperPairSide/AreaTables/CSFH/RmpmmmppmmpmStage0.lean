module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage CS_FH/rmpmmmppmmpm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmmmppmmpmStage0

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(621477/1000000)), ((21139/200000),(201211/500000)), ((492549/1000000),(881577/1000000)), ((606061/1000000),(907/1000)), ((21139/200000),(32457/40000)), ((606061/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((2609/6250),(881851/1000000)), ((11539/62500),(682119/1000000)), ((39739/200000),(758473/1000000)), ((53647/125000),(444261/500000)), ((159939/200000),(1)), ((119863/1000000),(297513/500000))]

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
   Bracket.fact (5,7,9) true, Bracket.fact (5,8,9) false, Bracket.fact (0,4,7) false,
   Bracket.fact (1,4,7) false, Bracket.fact (3,5,7) true, Bracket.fact (1,8,9) false,
   Bracket.fact (1,3,8) true, Bracket.fact (1,7,9) false, Bracket.fact (0,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(161153073/200000000)⟩, ⟨areaIndex (2,5,9),false,(400265230637/500000000000)⟩, ⟨areaIndex (2,3,9),false,(399433457787/1000000000000)⟩,
   ⟨areaIndex (2,3,5),false,(954192943/1000000000)⟩, ⟨areaIndex (1,4,9),false,(178861/200000)⟩, ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩,
   ⟨areaIndex (1,2,9),false,(115417490733/250000000000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩,
   ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,3,4),false,(82874830239/100000000000)⟩,
   ⟨areaIndex (0,1,3),false,(368188868353/500000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(279/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(279/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(279/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,4,9),true,(279/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(279/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩,
   ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,4,9),true,(347/500)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(606061/1000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,8,9),true,(279/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(279/1000)⟩,
   ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,1,8),true,(93/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(21139/200000)⟩, ⟨areaIndex (0,1,3),true,(17125169761/100000000000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (161153073/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (400265230637/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,9) false false
      [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3])] (399433457787/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (954192943/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (368188868353/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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

def relation1 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨1,0,2,4,9⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨4,1,2,8,9⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨5,2,3,8,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨9,0,1,2,4⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨9,0,4,7,8⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .six 1 2 0 4 8 9

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .six 1 3 0 5 7 9

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 4 9 0 1 3 7

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 4 9 0 1 3 8

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 5 9 2 3 4 7

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 7 8 1 2 3 5

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .affine (0,3,7,9)

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (0,4,7,9)

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (0,4,8,9)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (0,5,7,9)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (1,2,4,8)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (1,3,4,8)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (1,4,7,8)

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .affine (2,3,4,7)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (2,4,5,8)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (2,4,7,9)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (4,5,8,9)

def clause23 : Clause := [(relation23.index facts false).getD []]

def terms24 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms25 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms25 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms26 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms27 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms27,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms28 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms29 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation30 : Relation := .fan (0,4,7) 8

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .fan (0,5,9) 7

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .fan (0,8,9) 7

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .fan (1,2,3) 7

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .fan (1,2,4) 8

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .fan (2,3,4) 7

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .fan (2,4,9) 7

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .fan (2,5,9) 7

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .fan (3,5,9) 8

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .fan (4,5,9) 8

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .six 2 4 3 5 7 8

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .affine (3,5,7,8)

def clause41 : Clause := [(relation41.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   clause24_holds S hbox hs,
   clause25_holds S hbox hs,
   clause26_holds S hbox hs,
   clause27_holds S hs,
   clause28_holds S hs,
   clause29_holds S hs,
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[9, 52, 17],⟨areaIndex (0,8,9),false,(694137/1000000)⟩⟩, .regular ⟨.polynomial 1,[61, 44, 58, 47, 13],⟨areaIndex (1,2,5),true,(111777/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[62, 42, 60, 46, 9],⟨areaIndex (0,1,9),true,(47927/500000)⟩⟩, .regular ⟨.polynomial 3,[44, 35, 43, 36, 10],⟨areaIndex (4,8,9),true,(116627/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[41, 18, 35, 28, 4],⟨areaIndex (2,5,8),true,(112301/1000000)⟩⟩, .regular ⟨.polynomial 5,[2, 37, 56, 49, 9],⟨areaIndex (0,2,9),true,(102073/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[57, 19, 54, 2, 5],⟨areaIndex (4,7,9),true,(108607/1000000)⟩⟩, .regular ⟨.polynomial 7,[59, 51, 3, 67, 54, 52, 16],⟨areaIndex (1,2,8),true,(1728/15625)⟩⟩,
   .regular ⟨.polynomial 8,[23, 67, 56, 51, 58, 50, 13],⟨areaIndex (0,5,7),true,(139553/1000000)⟩⟩, .regular ⟨.polynomial 9,[68, 2, 51, 60, 65, 35, 13],⟨areaIndex (0,3,7),true,(51319/500000)⟩⟩,
   .regular ⟨.polynomial 10,[69, 6, 64, 50, 65, 36, 19],⟨areaIndex (1,3,8),true,(105851/1000000)⟩⟩, .regular ⟨.polynomial 11,[49, 26, 45, 34, 47, 30, 12],⟨areaIndex (3,4,7),true,(24309/250000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(24309/250000)⟩, ⟨areaIndex (1,3,8),true,(105851/1000000)⟩, ⟨areaIndex (0,3,7),true,(51319/500000)⟩,
   ⟨areaIndex (0,5,7),true,(139553/1000000)⟩, ⟨areaIndex (1,2,8),true,(1728/15625)⟩, ⟨areaIndex (4,7,9),true,(108607/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(102073/1000000)⟩, ⟨areaIndex (2,5,8),true,(112301/1000000)⟩, ⟨areaIndex (4,8,9),true,(116627/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(47927/500000)⟩, ⟨areaIndex (1,2,5),true,(111777/1000000)⟩, ⟨areaIndex (0,8,9),false,(694137/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[58, 28, 55, 42, 10, 34, 15],⟨areaIndex (1,7,8),true,(24289/250000)⟩⟩, .regular ⟨.polynomial 13,[3, 61, 34],⟨areaIndex (0,3,9),true,(144319/500000)⟩⟩,
   .regular ⟨.polynomial 14,[23, 62, 7],⟨areaIndex (0,4,7),false,(67853/100000)⟩⟩, .regular ⟨.polynomial 15,[67, 24, 11],⟨areaIndex (0,8,9),false,(67051/100000)⟩⟩,
   .regular ⟨.polynomial 16,[7, 64, 31],⟨areaIndex (0,5,9),true,(325553/1000000)⟩⟩, .regular ⟨.polynomial 17,[9, 58, 50],⟨areaIndex (1,2,4),true,(18537/62500)⟩⟩,
   .regular ⟨.polynomial 18,[7, 59, 45],⟨areaIndex (1,3,4),true,(291851/1000000)⟩⟩, .regular ⟨.polynomial 19,[60, 6, 37],⟨areaIndex (1,4,7),true,(70789/250000)⟩⟩,
   .regular ⟨.polynomial 20,[56, 54, 8],⟨areaIndex (2,3,4),true,(70809/250000)⟩⟩, .regular ⟨.polynomial 21,[54, 16, 41],⟨areaIndex (2,4,5),true,(298301/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[56, 51, 15],⟨areaIndex (2,4,9),true,(294607/1000000)⟩⟩, .regular ⟨.polynomial 23,[43, 19, 37],⟨areaIndex (4,5,9),true,(302627/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(302627/1000000)⟩, ⟨areaIndex (2,4,9),true,(294607/1000000)⟩, ⟨areaIndex (2,4,5),true,(298301/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(70809/250000)⟩, ⟨areaIndex (1,4,7),true,(70789/250000)⟩, ⟨areaIndex (1,3,4),true,(291851/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(18537/62500)⟩, ⟨areaIndex (0,5,9),true,(325553/1000000)⟩, ⟨areaIndex (0,8,9),false,(67051/100000)⟩,
   ⟨areaIndex (0,4,7),false,(67853/100000)⟩, ⟨areaIndex (0,3,9),true,(144319/500000)⟩, ⟨areaIndex (1,7,8),true,(24289/250000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[2],⟨areaIndex (2,4,9),false,(701699/1000000)⟩⟩, .regular ⟨.polynomial 24,[2],⟨areaIndex (2,4,5),false,(705393/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[2],⟨areaIndex (2,5,9),false,(697373/1000000)⟩⟩, .regular ⟨.polynomial 26,[55],⟨areaIndex (3,5,9),false,(787137/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[74],⟨areaIndex (1,2,5),true,(279/1000)⟩⟩, .regular ⟨.polynomial 28,[57],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 28,[67],⟨areaIndex (3,4,5),false,(153/500)⟩⟩, .regular ⟨.polynomial 29,[9],⟨areaIndex (2,3,4),false,(701699/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[43, 59, 84, 86, 88, 74, 12],⟨areaIndex (1,7,8),true,(57169/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[43, 54, 81, 23, 93, 79, 77],⟨areaIndex (1,2,7),true,(4599/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[19, 52, 83, 86, 20, 60, 55],⟨areaIndex (3,8,9),true,(59907/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[44, 31, 82, 87, 95, 17, 79],⟨areaIndex (1,2,8),true,(157537/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(157537/1000000)⟩, ⟨areaIndex (3,8,9),true,(59907/500000)⟩, ⟨areaIndex (1,2,7),true,(4599/40000)⟩,
   ⟨areaIndex (1,7,8),true,(57169/500000)⟩, ⟨areaIndex (2,3,4),false,(701699/1000000)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(279/1000)⟩, ⟨areaIndex (3,5,9),false,(787137/1000000)⟩,
   ⟨areaIndex (2,5,9),false,(697373/1000000)⟩, ⟨areaIndex (2,4,5),false,(705393/1000000)⟩, ⟨areaIndex (2,4,9),false,(701699/1000000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,8), 7,4,9, true⟩,[20, 49, 84, 85, 87, 32],⟨areaIndex (4,7,9),true,(56217/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,0,9, true⟩,[44, 70, 78, 1, 34, 31, 46],⟨areaIndex (0,8,9),false,(645421/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,1,9, true⟩,[45, 71, 79, 2, 82, 42],⟨areaIndex (1,8,9),false,(668769/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,2,3, true⟩,[46, 72, 80, 3, 47, 7],⟨areaIndex (2,3,8),false,(616669/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,2,9, true⟩,[47, 73, 81, 4, 46, 15],⟨areaIndex (2,8,9),false,(588821/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,4,9, true⟩,[48, 74, 82, 5, 81, 18],⟨areaIndex (4,8,9),true,(118497/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[47, 63, 81, 84, 97, 96, 89],⟨areaIndex (0,7,8),true,(117573/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,5, true⟩,[47, 6, 82, 23, 100, 96, 26],⟨areaIndex (0,5,7),true,(166631/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[5, 57, 83, 11, 25, 71, 70],⟨areaIndex (3,4,7),true,(30163/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,4,9, true⟩,[6, 58, 84, 12, 85, 3],⟨areaIndex (4,7,9),true,(112987/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[14, 1, 80, 82, 83, 24],⟨areaIndex (2,5,7),true,(26303/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[15, 2, 81, 83, 17, 75],⟨areaIndex (3,5,7),false,(130851/200000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(130851/200000)⟩, ⟨areaIndex (2,5,7),true,(26303/200000)⟩, ⟨areaIndex (4,7,9),true,(112987/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(30163/250000)⟩, ⟨areaIndex (0,5,7),true,(166631/1000000)⟩, ⟨areaIndex (0,7,8),true,(117573/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(118497/1000000)⟩, ⟨areaIndex (2,8,9),false,(588821/1000000)⟩, ⟨areaIndex (2,3,8),false,(616669/1000000)⟩,
   ⟨areaIndex (1,8,9),false,(668769/1000000)⟩, ⟨areaIndex (0,8,9),false,(645421/1000000)⟩, ⟨areaIndex (4,7,9),true,(56217/500000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[16, 3, 82, 84, 22, 17],⟨areaIndex (4,5,7),false,(55897/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[19, 73, 44, 84, 109, 108, 106],⟨areaIndex (0,1,8),true,(3209/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[10, 72, 80, 86, 110, 109, 0],⟨areaIndex (0,1,7),true,(53131/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[10, 64, 80, 81, 30, 78, 77],⟨areaIndex (3,4,7),true,(61523/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[4, 68, 74, 76, 111, 109, 1],⟨areaIndex (0,1,8),true,(13251/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,2,9, true⟩,[25, 67, 18, 77, 55, 26],⟨areaIndex (2,8,9),false,(289889/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[5, 70, 72, 74, 36, 25, 20],⟨areaIndex (1,2,8),true,(86241/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[6, 71, 73, 75, 81, 78, 76],⟨areaIndex (3,8,9),true,(61973/500000)⟩⟩,
   .regular ⟨.polynomial 30,[108, 13, 74],⟨areaIndex (0,4,7),true,(303573/1000000)⟩⟩, .regular ⟨.polynomial 31,[13, 105, 72],⟨areaIndex (0,5,9),true,(352631/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[15, 106, 71],⟨areaIndex (0,8,9),true,(303573/1000000)⟩⟩, .regular ⟨.polynomial 33,[25, 101, 95],⟨areaIndex (1,2,3),true,(12039/40000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(12039/40000)⟩, ⟨areaIndex (0,8,9),true,(303573/1000000)⟩, ⟨areaIndex (0,5,9),true,(352631/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(303573/1000000)⟩, ⟨areaIndex (3,8,9),true,(61973/500000)⟩, ⟨areaIndex (1,2,8),true,(86241/500000)⟩,
   ⟨areaIndex (2,8,9),false,(289889/500000)⟩, ⟨areaIndex (0,1,8),true,(13251/125000)⟩, ⟨areaIndex (3,4,7),true,(61523/500000)⟩,
   ⟨areaIndex (0,1,7),true,(53131/500000)⟩, ⟨areaIndex (0,1,8),true,(3209/31250)⟩, ⟨areaIndex (4,5,7),false,(55897/100000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 34,[5, 101, 93],⟨areaIndex (1,2,4),true,(179241/500000)⟩⟩, .regular ⟨.polynomial 35,[97, 95, 9],⟨areaIndex (2,3,4),true,(154523/500000)⟩⟩,
   .regular ⟨.polynomial 36,[96, 91, 16],⟨areaIndex (2,4,9),true,(298987/1000000)⟩⟩, .regular ⟨.polynomial 37,[16, 92, 78],⟨areaIndex (2,5,9),true,(63503/200000)⟩⟩,
   .regular ⟨.polynomial 38,[88, 8, 78],⟨areaIndex (3,5,9),true,(154973/500000)⟩⟩, .regular ⟨.polynomial 39,[85, 23, 79],⟨areaIndex (4,5,9),true,(304497/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[107, 3, 106, 99, 73],⟨areaIndex (4,8,9),true,(59511/500000)⟩⟩, .regular ⟨.polynomial 4,[104, 81, 3, 91, 39],⟨areaIndex (2,5,8),true,(11951/100000)⟩⟩,
   .regular ⟨.polynomial 5,[65, 5, 119, 112, 72],⟨areaIndex (0,2,9),true,(13027/125000)⟩⟩, .regular ⟨.polynomial 6,[120, 82, 117, 2, 31],⟨areaIndex (4,7,9),true,(117149/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[8, 85, 104, 5, 106, 4, 43],⟨areaIndex (3,4,7),true,(61577/500000)⟩⟩, .regular ⟨.polynomial 12,[11, 87, 114, 101, 42, 93, 41],⟨areaIndex (1,7,8),true,(121611/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(121611/1000000)⟩, ⟨areaIndex (3,4,7),true,(61577/500000)⟩, ⟨areaIndex (4,7,9),true,(117149/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(13027/125000)⟩, ⟨areaIndex (2,5,8),true,(11951/100000)⟩, ⟨areaIndex (4,8,9),true,(59511/500000)⟩,
   ⟨areaIndex (4,5,9),true,(304497/1000000)⟩, ⟨areaIndex (3,5,9),true,(154973/500000)⟩, ⟨areaIndex (2,5,9),true,(63503/200000)⟩,
   ⟨areaIndex (2,4,9),true,(298987/1000000)⟩, ⟨areaIndex (2,3,4),true,(154523/500000)⟩, ⟨areaIndex (1,2,4),true,(179241/500000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 19,[113, 0, 90],⟨areaIndex (1,4,7),true,(307611/1000000)⟩⟩, .regular ⟨.polynomial 20,[109, 107, 2],⟨areaIndex (2,3,4),true,(154577/500000)⟩⟩,
   .regular ⟨.polynomial 21,[107, 6, 94],⟨areaIndex (2,4,5),true,(30551/100000)⟩⟩, .regular ⟨.polynomial 22,[109, 104, 5],⟨areaIndex (2,4,9),true,(303149/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[96, 9, 90],⟨areaIndex (4,5,9),true,(152511/500000)⟩⟩, .regular ⟨.polynomial 25,[0],⟨areaIndex (2,5,9),false,(347489/500000)⟩⟩,
   .regular ⟨.polynomial 27,[18],⟨areaIndex (1,2,5),true,(12039/40000)⟩⟩, .regular ⟨.polynomial 29,[5],⟨areaIndex (2,4,5),false,(345423/500000)⟩⟩,
   .regular ⟨.polynomial 29,[5],⟨areaIndex (2,3,4),false,(69449/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[90, 11, 129, 24, 141, 20, 125],⟨areaIndex (1,2,7),true,(30263/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[91, 15, 23, 134, 142, 21, 126],⟨areaIndex (1,2,8),true,(23071/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,0,9, true⟩,[90, 116, 124, 0, 80, 14, 92],⟨areaIndex (0,8,9),false,(161291/250000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,8,9),false,(161291/250000)⟩, ⟨areaIndex (1,2,8),true,(23071/125000)⟩, ⟨areaIndex (1,2,7),true,(30263/250000)⟩,
   ⟨areaIndex (2,3,4),false,(69449/100000)⟩, ⟨areaIndex (2,4,5),false,(345423/500000)⟩, ⟨areaIndex (1,2,5),true,(12039/40000)⟩,
   ⟨areaIndex (2,5,9),false,(347489/500000)⟩, ⟨areaIndex (4,5,9),true,(152511/500000)⟩, ⟨areaIndex (2,4,9),true,(303149/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(30551/100000)⟩, ⟨areaIndex (2,3,4),true,(154577/500000)⟩, ⟨areaIndex (1,4,7),true,(307611/1000000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,4), 8,2,3, true⟩,[91, 117, 125, 1, 92, 3],⟨areaIndex (2,3,8),false,(152797/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,4,9, true⟩,[92, 118, 126, 2, 125, 9],⟨areaIndex (4,8,9),true,(119521/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[91, 107, 125, 128, 33, 140, 27],⟨areaIndex (0,7,8),true,(61269/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,5, true⟩,[91, 17, 126, 14, 144, 140, 29],⟨areaIndex (0,5,7),true,(5697/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[7, 17, 122, 124, 125, 13],⟨areaIndex (2,5,7),true,(26769/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[8, 18, 123, 125, 59, 117],⟨areaIndex (3,5,7),false,(40727/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[9, 19, 124, 126, 10, 59],⟨areaIndex (4,5,7),false,(546799/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[6, 113, 121, 127, 151, 150, 38],⟨areaIndex (0,1,7),true,(53443/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[38, 105, 121, 122, 18, 119, 118],⟨areaIndex (3,4,7),true,(15959/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[3, 109, 115, 117, 152, 150, 1],⟨areaIndex (0,1,8),true,(106149/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,2,9, true⟩,[66, 108, 38, 118, 96, 16],⟨areaIndex (2,8,9),false,(577949/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[4, 111, 113, 115, 34, 16, 13],⟨areaIndex (1,2,8),true,(38407/200000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(38407/200000)⟩, ⟨areaIndex (2,8,9),false,(577949/1000000)⟩, ⟨areaIndex (0,1,8),true,(106149/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(15959/125000)⟩, ⟨areaIndex (0,1,7),true,(53443/500000)⟩, ⟨areaIndex (4,5,7),false,(546799/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(40727/62500)⟩, ⟨areaIndex (2,5,7),true,(26769/200000)⟩, ⟨areaIndex (0,5,7),true,(5697/31250)⟩,
   ⟨areaIndex (0,7,8),true,(61269/500000)⟩, ⟨areaIndex (4,8,9),true,(119521/1000000)⟩, ⟨areaIndex (2,3,8),false,(152797/250000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[5, 112, 114, 116, 122, 31, 117],⟨areaIndex (3,8,9),true,(64949/500000)⟩⟩, .regular ⟨.polynomial 30,[149, 10, 115],⟨areaIndex (0,4,7),true,(154269/500000)⟩⟩,
   .regular ⟨.polynomial 31,[10, 146, 113],⟨areaIndex (0,5,9),true,(23019/62500)⟩⟩, .regular ⟨.polynomial 32,[12, 147, 112],⟨areaIndex (0,8,9),true,(154269/500000)⟩⟩,
   .regular ⟨.polynomial 33,[18, 142, 136],⟨areaIndex (1,2,3),true,(76763/250000)⟩⟩, .regular ⟨.polynomial 34,[5, 142, 134],⟨areaIndex (1,2,4),true,(75607/200000)⟩⟩,
   .regular ⟨.polynomial 35,[138, 136, 9],⟨areaIndex (2,3,4),true,(39209/125000)⟩⟩, .regular ⟨.polynomial 37,[14, 132, 118],⟨areaIndex (2,5,9),true,(63969/200000)⟩⟩,
   .regular ⟨.polynomial 38,[128, 7, 118],⟨areaIndex (3,5,9),true,(157949/500000)⟩⟩, .regular ⟨.polynomial 39,[125, 19, 119],⟨areaIndex (4,5,9),true,(305521/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[143, 120, 2, 130, 78],⟨areaIndex (2,5,8),true,(23957/200000)⟩⟩, .regular ⟨.polynomial 5,[104, 31, 158, 151, 111],⟨areaIndex (0,2,9),true,(52331/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(52331/500000)⟩, ⟨areaIndex (2,5,8),true,(23957/200000)⟩, ⟨areaIndex (4,5,9),true,(305521/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(157949/500000)⟩, ⟨areaIndex (2,5,9),true,(63969/200000)⟩, ⟨areaIndex (2,3,4),true,(39209/125000)⟩,
   ⟨areaIndex (1,2,4),true,(75607/200000)⟩, ⟨areaIndex (1,2,3),true,(76763/250000)⟩, ⟨areaIndex (0,8,9),true,(154269/500000)⟩,
   ⟨areaIndex (0,5,9),true,(23019/62500)⟩, ⟨areaIndex (0,4,7),true,(154269/500000)⟩, ⟨areaIndex (3,8,9),true,(64949/500000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 6,[159, 121, 156, 22, 24],⟨areaIndex (4,7,9),true,(29317/250000)⟩⟩, .regular ⟨.polynomial 12,[8, 125, 152, 139, 30, 131, 79],⟨areaIndex (1,7,8),true,(124487/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[151, 0, 128],⟨areaIndex (1,4,7),true,(310487/1000000)⟩⟩, .regular ⟨.polynomial 21,[144, 4, 131],⟨areaIndex (2,4,5),true,(61157/200000)⟩⟩,
   .regular ⟨.polynomial 22,[146, 141, 3],⟨areaIndex (2,4,9),true,(75817/250000)⟩⟩, .regular ⟨.polynomial 25,[7],⟨areaIndex (2,5,9),false,(694479/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[13],⟨areaIndex (1,2,5),true,(76763/250000)⟩⟩, .regular ⟨.polynomial 29,[12],⟨areaIndex (2,4,5),false,(85791/125000)⟩⟩,
   .regular ⟨.polynomial 29,[4],⟨areaIndex (2,3,4),false,(138843/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[126, 8, 165, 19, 177, 15, 161],⟨areaIndex (1,2,7),true,(61559/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[127, 32, 18, 170, 178, 16, 162],⟨areaIndex (1,2,8),true,(4823/25000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,0,9, true⟩,[126, 152, 160, 0, 116, 11, 128],⟨areaIndex (0,8,9),false,(64511/100000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,8,9),false,(64511/100000)⟩, ⟨areaIndex (1,2,8),true,(4823/25000)⟩, ⟨areaIndex (1,2,7),true,(61559/500000)⟩,
   ⟨areaIndex (2,3,4),false,(138843/200000)⟩, ⟨areaIndex (2,4,5),false,(85791/125000)⟩, ⟨areaIndex (1,2,5),true,(76763/250000)⟩,
   ⟨areaIndex (2,5,9),false,(694479/1000000)⟩, ⟨areaIndex (2,4,9),true,(75817/250000)⟩, ⟨areaIndex (2,4,5),true,(61157/200000)⟩,
   ⟨areaIndex (1,4,7),true,(310487/1000000)⟩, ⟨areaIndex (1,7,8),true,(124487/1000000)⟩, ⟨areaIndex (4,7,9),true,(29317/250000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,4), 8,2,3, true⟩,[127, 153, 161, 1, 128, 3],⟨areaIndex (2,3,8),false,(610979/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,4,9, true⟩,[128, 154, 162, 2, 161, 8],⟨areaIndex (4,8,9),true,(7471/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[127, 143, 161, 164, 28, 176, 22],⟨areaIndex (0,7,8),true,(30803/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,5, true⟩,[127, 14, 162, 12, 180, 176, 24],⟨areaIndex (0,5,7),true,(9429/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[7, 31, 158, 160, 161, 12],⟨areaIndex (2,5,7),true,(26787/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[8, 32, 159, 161, 95, 153],⟨areaIndex (3,5,7),false,(651531/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[9, 33, 160, 162, 10, 95],⟨areaIndex (4,5,7),false,(108687/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[6, 149, 157, 163, 187, 186, 33],⟨areaIndex (0,1,7),true,(3341/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[33, 141, 157, 158, 25, 155, 154],⟨areaIndex (3,4,7),true,(128509/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[3, 145, 151, 153, 188, 186, 1],⟨areaIndex (0,1,8),true,(21231/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,2,9, true⟩,[102, 144, 33, 154, 132, 16],⟨areaIndex (2,8,9),false,(577567/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[4, 147, 149, 151, 29, 16, 13],⟨areaIndex (1,2,8),true,(9911/50000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(9911/50000)⟩, ⟨areaIndex (2,8,9),false,(577567/1000000)⟩, ⟨areaIndex (0,1,8),true,(21231/200000)⟩,
   ⟨areaIndex (3,4,7),true,(128509/1000000)⟩, ⟨areaIndex (0,1,7),true,(3341/31250)⟩, ⟨areaIndex (4,5,7),false,(108687/200000)⟩,
   ⟨areaIndex (3,5,7),false,(651531/1000000)⟩, ⟨areaIndex (2,5,7),true,(26787/200000)⟩, ⟨areaIndex (0,5,7),true,(9429/50000)⟩,
   ⟨areaIndex (0,7,8),true,(30803/250000)⟩, ⟨areaIndex (4,8,9),true,(7471/62500)⟩, ⟨areaIndex (2,3,8),false,(610979/1000000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[5, 148, 150, 152, 158, 27, 153],⟨areaIndex (3,8,9),true,(26229/200000)⟩⟩, .regular ⟨.polynomial 30,[185, 10, 151],⟨areaIndex (0,4,7),true,(77303/250000)⟩⟩,
   .regular ⟨.polynomial 31,[10, 182, 149],⟨areaIndex (0,5,9),true,(18729/50000)⟩⟩, .regular ⟨.polynomial 32,[12, 183, 148],⟨areaIndex (0,8,9),true,(77303/250000)⟩⟩,
   .regular ⟨.polynomial 33,[18, 178, 172],⟨areaIndex (1,2,3),true,(154559/500000)⟩⟩, .regular ⟨.polynomial 34,[5, 178, 170],⟨areaIndex (1,2,4),true,(19211/50000)⟩⟩,
   .regular ⟨.polynomial 35,[174, 172, 9],⟨areaIndex (2,3,4),true,(314509/1000000)⟩⟩, .regular ⟨.polynomial 37,[14, 168, 154],⟨areaIndex (2,5,9),true,(63987/200000)⟩⟩,
   .regular ⟨.polynomial 38,[164, 7, 154],⟨areaIndex (3,5,9),true,(63429/200000)⟩⟩, .regular ⟨.polynomial 39,[161, 19, 155],⟨areaIndex (4,5,9),true,(4774/15625)⟩⟩,
   .regular ⟨.polynomial 4,[179, 156, 2, 166, 114],⟨areaIndex (2,5,8),true,(29949/250000)⟩⟩, .regular ⟨.polynomial 6,[194, 156, 191, 21, 23],⟨areaIndex (4,7,9),true,(733/6250)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(733/6250)⟩, ⟨areaIndex (2,5,8),true,(29949/250000)⟩, ⟨areaIndex (4,5,9),true,(4774/15625)⟩,
   ⟨areaIndex (3,5,9),true,(63429/200000)⟩, ⟨areaIndex (2,5,9),true,(63987/200000)⟩, ⟨areaIndex (2,3,4),true,(314509/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(19211/50000)⟩, ⟨areaIndex (1,2,3),true,(154559/500000)⟩, ⟨areaIndex (0,8,9),true,(77303/250000)⟩,
   ⟨areaIndex (0,5,9),true,(18729/50000)⟩, ⟨areaIndex (0,4,7),true,(77303/250000)⟩, ⟨areaIndex (3,8,9),true,(26229/200000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 40,[169, 177, 160, 5, 168, 178, 28],⟨areaIndex (3,7,8),true,(2907/31250)⟩⟩, .regular ⟨.polynomial 12,[8, 161, 188, 175, 30, 0, 115],⟨areaIndex (1,7,8),true,(12533/100000)⟩⟩,
   .regular ⟨.polynomial 19,[187, 0, 164],⟨areaIndex (1,4,7),true,(31133/100000)⟩⟩, .regular ⟨.polynomial 21,[180, 4, 167],⟨areaIndex (2,4,5),true,(76449/250000)⟩⟩,
   .regular ⟨.polynomial 22,[182, 177, 4],⟨areaIndex (2,4,9),true,(3791/12500)⟩⟩, .regular ⟨.polynomial 41,[173, 4, 165],⟨areaIndex (3,5,7),true,(17439/62500)⟩⟩,
   .regular ⟨.polynomial 25,[8],⟨areaIndex (2,5,9),false,(10851/15625)⟩⟩, .regular ⟨.polynomial 27,[14],⟨areaIndex (1,2,5),true,(154559/500000)⟩⟩,
   .regular ⟨.polynomial 29,[13],⟨areaIndex (2,4,5),false,(685491/1000000)⟩⟩, .regular ⟨.polynomial 29,[5],⟨areaIndex (2,3,4),false,(173551/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[163, 10, 202, 20, 214, 16, 198],⟨areaIndex (1,2,7),true,(123771/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,4,9, true⟩,[162, 188, 196, 23, 195, 6],⟨areaIndex (4,8,9),true,(119537/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(119537/1000000)⟩, ⟨areaIndex (1,2,7),true,(123771/1000000)⟩, ⟨areaIndex (2,3,4),false,(173551/250000)⟩,
   ⟨areaIndex (2,4,5),false,(685491/1000000)⟩, ⟨areaIndex (1,2,5),true,(154559/500000)⟩, ⟨areaIndex (2,5,9),false,(10851/15625)⟩,
   ⟨areaIndex (3,5,7),true,(17439/62500)⟩, ⟨areaIndex (2,4,9),true,(3791/12500)⟩, ⟨areaIndex (2,4,5),true,(76449/250000)⟩,
   ⟨areaIndex (1,4,7),true,(31133/100000)⟩, ⟨areaIndex (1,7,8),true,(12533/100000)⟩, ⟨areaIndex (3,7,8),true,(2907/31250)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[161, 177, 195, 198, 26, 210, 20],⟨areaIndex (0,7,8),true,(61651/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,5, true⟩,[161, 13, 196, 10, 214, 210, 22],⟨areaIndex (0,5,7),true,(7641/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[4, 29, 192, 194, 5, 127],⟨areaIndex (4,5,7),false,(27141/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[28, 172, 188, 189, 20, 186, 185],⟨areaIndex (3,4,7),true,(128667/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,2,9, true⟩,[132, 174, 27, 184, 162, 9],⟨areaIndex (2,8,9),false,(144389/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[2, 177, 179, 181, 23, 9, 6],⟨areaIndex (1,2,8),true,(50037/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[3, 178, 180, 182, 188, 21, 183],⟨areaIndex (3,8,9),true,(65701/500000)⟩⟩, .regular ⟨.polynomial 30,[215, 6, 181],⟨areaIndex (0,4,7),true,(154651/500000)⟩⟩,
   .regular ⟨.polynomial 31,[6, 212, 179],⟨areaIndex (0,5,9),true,(15081/40000)⟩⟩, .regular ⟨.polynomial 32,[8, 213, 178],⟨areaIndex (0,8,9),true,(154651/500000)⟩⟩,
   .regular ⟨.polynomial 33,[11, 208, 202],⟨areaIndex (1,2,3),true,(309771/1000000)⟩⟩, .regular ⟨.polynomial 34,[5, 208, 200],⟨areaIndex (1,2,4),true,(96537/250000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(96537/250000)⟩, ⟨areaIndex (1,2,3),true,(309771/1000000)⟩, ⟨areaIndex (0,8,9),true,(154651/500000)⟩,
   ⟨areaIndex (0,5,9),true,(15081/40000)⟩, ⟨areaIndex (0,4,7),true,(154651/500000)⟩, ⟨areaIndex (3,8,9),true,(65701/500000)⟩,
   ⟨areaIndex (1,2,8),true,(50037/250000)⟩, ⟨areaIndex (2,8,9),false,(144389/250000)⟩, ⟨areaIndex (3,4,7),true,(128667/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(27141/50000)⟩, ⟨areaIndex (0,5,7),true,(7641/40000)⟩, ⟨areaIndex (0,7,8),true,(61651/500000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 35,[204, 202, 8],⟨areaIndex (2,3,4),true,(314667/1000000)⟩⟩, .regular ⟨.polynomial 39,[189, 13, 183],⟨areaIndex (4,5,9),true,(305537/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[167, 21, 221, 214, 174],⟨areaIndex (0,2,9),true,(26169/250000)⟩⟩, .regular ⟨.polynomial 40,[21, 204, 187, 2, 195, 205, 18],⟨areaIndex (3,7,8),true,(46581/500000)⟩⟩,
   .regular ⟨.polynomial 12,[5, 188, 215, 202, 20, 0, 142],⟨areaIndex (1,7,8),true,(15707/125000)⟩⟩, .regular ⟨.polynomial 19,[214, 0, 191],⟨areaIndex (1,4,7),true,(38957/125000)⟩⟩,
   .regular ⟨.polynomial 41,[198, 2, 190],⟨areaIndex (3,5,7),true,(139581/500000)⟩⟩, .regular ⟨.polynomial 25,[5],⟨areaIndex (2,5,9),false,(694463/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[9],⟨areaIndex (1,2,5),true,(309771/1000000)⟩⟩, .regular ⟨.polynomial 29,[8],⟨areaIndex (2,4,5),false,(685333/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[187, 34, 226, 14, 238, 10, 222],⟨areaIndex (1,2,7),true,(4959/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,0,9, true⟩,[186, 212, 220, 17, 176, 8, 188],⟨areaIndex (0,8,9),false,(161277/250000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,8,9),false,(161277/250000)⟩, ⟨areaIndex (1,2,7),true,(4959/40000)⟩, ⟨areaIndex (2,4,5),false,(685333/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(309771/1000000)⟩, ⟨areaIndex (2,5,9),false,(694463/1000000)⟩, ⟨areaIndex (3,5,7),true,(139581/500000)⟩,
   ⟨areaIndex (1,4,7),true,(38957/125000)⟩, ⟨areaIndex (1,7,8),true,(15707/125000)⟩, ⟨areaIndex (3,7,8),true,(46581/500000)⟩,
   ⟨areaIndex (0,2,9),true,(26169/250000)⟩, ⟨areaIndex (4,5,9),true,(305537/1000000)⟩, ⟨areaIndex (2,3,4),true,(314667/1000000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[185, 201, 219, 222, 50, 234, 14],⟨areaIndex (0,7,8),true,(61657/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,5, true⟩,[185, 37, 220, 7, 238, 234, 16],⟨areaIndex (0,5,7),true,(191979/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[28, 22, 216, 218, 4, 151],⟨areaIndex (4,5,7),false,(33919/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[22, 196, 212, 213, 14, 210, 209],⟨areaIndex (3,4,7),true,(128693/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,2,9, true⟩,[156, 198, 21, 208, 186, 8],⟨areaIndex (2,8,9),false,(115511/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[2, 201, 203, 205, 17, 8, 6],⟨areaIndex (1,2,8),true,(10037/50000)⟩⟩,
   .regular ⟨.polynomial 30,[238, 5, 204],⟨areaIndex (0,4,7),true,(154657/500000)⟩⟩, .regular ⟨.polynomial 31,[5, 235, 202],⟨areaIndex (0,5,9),true,(377979/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[7, 236, 201],⟨areaIndex (0,8,9),true,(154657/500000)⟩⟩, .regular ⟨.polynomial 33,[10, 231, 225],⟨areaIndex (1,2,3),true,(12399/40000)⟩⟩,
   .regular ⟨.polynomial 34,[4, 231, 223],⟨areaIndex (1,2,4),true,(19337/50000)⟩⟩, .regular ⟨.polynomial 35,[227, 225, 7],⟨areaIndex (2,3,4),true,(314693/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(314693/1000000)⟩, ⟨areaIndex (1,2,4),true,(19337/50000)⟩, ⟨areaIndex (1,2,3),true,(12399/40000)⟩,
   ⟨areaIndex (0,8,9),true,(154657/500000)⟩, ⟨areaIndex (0,5,9),true,(377979/1000000)⟩, ⟨areaIndex (0,4,7),true,(154657/500000)⟩,
   ⟨areaIndex (1,2,8),true,(10037/50000)⟩, ⟨areaIndex (2,8,9),false,(115511/200000)⟩, ⟨areaIndex (3,4,7),true,(128693/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(33919/62500)⟩, ⟨areaIndex (0,5,7),true,(191979/1000000)⟩, ⟨areaIndex (0,7,8),true,(61657/500000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 6,[243, 205, 240, 36, 12],⟨areaIndex (4,7,9),true,(117281/1000000)⟩⟩, .regular ⟨.polynomial 40,[18, 226, 209, 1, 217, 227, 15],⟨areaIndex (3,7,8),true,(46603/500000)⟩⟩,
   .regular ⟨.polynomial 12,[4, 210, 237, 224, 17, 0, 164],⟨areaIndex (1,7,8),true,(125759/1000000)⟩⟩, .regular ⟨.polynomial 19,[236, 0, 213],⟨areaIndex (1,4,7),true,(311759/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[220, 2, 212],⟨areaIndex (3,5,7),true,(139603/500000)⟩⟩, .regular ⟨.polynomial 27,[7],⟨areaIndex (1,2,5),true,(12399/40000)⟩⟩,
   .regular ⟨.polynomial 29,[6],⟨areaIndex (2,4,5),false,(685307/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[208, 6, 247, 12, 259, 8, 243],⟨areaIndex (1,2,7),true,(62019/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[205, 221, 239, 242, 70, 254, 11],⟨areaIndex (0,7,8),true,(24663/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,5, true⟩,[205, 8, 240, 5, 258, 254, 13],⟨areaIndex (0,5,7),true,(38469/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[48, 18, 236, 238, 3, 171],⟨areaIndex (4,5,7),false,(108537/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[18, 216, 232, 233, 11, 230, 229],⟨areaIndex (3,4,7),true,(128697/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(128697/1000000)⟩, ⟨areaIndex (4,5,7),false,(108537/200000)⟩, ⟨areaIndex (0,5,7),true,(38469/200000)⟩,
   ⟨areaIndex (0,7,8),true,(24663/200000)⟩, ⟨areaIndex (1,2,7),true,(62019/500000)⟩, ⟨areaIndex (2,4,5),false,(685307/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(12399/40000)⟩, ⟨areaIndex (3,5,7),true,(139603/500000)⟩, ⟨areaIndex (1,4,7),true,(311759/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(125759/1000000)⟩, ⟨areaIndex (3,7,8),true,(46603/500000)⟩, ⟨areaIndex (4,7,9),true,(117281/1000000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[1, 220, 222, 224, 13, 6, 4],⟨areaIndex (1,2,8),true,(200921/1000000)⟩⟩, .regular ⟨.polynomial 30,[257, 4, 223],⟨areaIndex (0,4,7),true,(61863/200000)⟩⟩,
   .regular ⟨.polynomial 31,[4, 254, 221],⟨areaIndex (0,5,9),true,(75669/200000)⟩⟩, .regular ⟨.polynomial 32,[6, 255, 220],⟨areaIndex (0,8,9),true,(61863/200000)⟩⟩,
   .regular ⟨.polynomial 33,[8, 250, 244],⟨areaIndex (1,2,3),true,(155019/500000)⟩⟩, .regular ⟨.polynomial 34,[4, 250, 242],⟨areaIndex (1,2,4),true,(386921/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[246, 244, 6],⟨areaIndex (2,3,4),true,(314697/1000000)⟩⟩, .regular ⟨.polynomial 40,[14, 244, 227, 0, 235, 245, 12],⟨areaIndex (3,7,8),true,(2913/31250)⟩⟩,
   .regular ⟨.polynomial 12,[3, 228, 255, 242, 14, 0, 182],⟨areaIndex (1,7,8),true,(12579/100000)⟩⟩, .regular ⟨.polynomial 19,[254, 0, 231],⟨areaIndex (1,4,7),true,(31179/100000)⟩⟩,
   .regular ⟨.polynomial 41,[238, 2, 230],⟨areaIndex (3,5,7),true,(17451/62500)⟩⟩, .regular ⟨.polynomial 27,[6],⟨areaIndex (1,2,5),true,(155019/500000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(155019/500000)⟩, ⟨areaIndex (3,5,7),true,(17451/62500)⟩, ⟨areaIndex (1,4,7),true,(31179/100000)⟩,
   ⟨areaIndex (1,7,8),true,(12579/100000)⟩, ⟨areaIndex (3,7,8),true,(2913/31250)⟩, ⟨areaIndex (2,3,4),true,(314697/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(386921/1000000)⟩, ⟨areaIndex (1,2,3),true,(155019/500000)⟩, ⟨areaIndex (0,8,9),true,(61863/200000)⟩,
   ⟨areaIndex (0,5,9),true,(75669/200000)⟩, ⟨areaIndex (0,4,7),true,(61863/200000)⟩, ⟨areaIndex (1,2,8),true,(200921/1000000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 29,[5],⟨areaIndex (2,4,5),false,(685303/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[226, 24, 265, 11, 277, 7, 261],⟨areaIndex (1,2,7),true,(124057/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[223, 239, 257, 260, 88, 272, 10],⟨areaIndex (0,7,8),true,(30829/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,5, true⟩,[223, 26, 258, 5, 276, 272, 12],⟨areaIndex (0,5,7),true,(96241/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[66, 16, 254, 256, 3, 189],⟨areaIndex (4,5,7),false,(271341/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[36, 234, 250, 251, 10, 248, 247],⟨areaIndex (3,4,7),true,(64349/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[1, 238, 240, 242, 12, 6, 4],⟨areaIndex (1,2,8),true,(12561/62500)⟩⟩, .regular ⟨.polynomial 30,[275, 4, 241],⟨areaIndex (0,4,7),true,(77329/250000)⟩⟩,
   .regular ⟨.polynomial 31,[4, 272, 239],⟨areaIndex (0,5,9),true,(189241/500000)⟩⟩, .regular ⟨.polynomial 33,[7, 267, 261],⟨areaIndex (1,2,3),true,(310057/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[3, 267, 259],⟨areaIndex (1,2,4),true,(12093/31250)⟩⟩, .regular ⟨.polynomial 35,[263, 261, 5],⟨areaIndex (2,3,4),true,(157349/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(157349/500000)⟩, ⟨areaIndex (1,2,4),true,(12093/31250)⟩, ⟨areaIndex (1,2,3),true,(310057/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(189241/500000)⟩, ⟨areaIndex (0,4,7),true,(77329/250000)⟩, ⟨areaIndex (1,2,8),true,(12561/62500)⟩,
   ⟨areaIndex (3,4,7),true,(64349/500000)⟩, ⟨areaIndex (4,5,7),false,(271341/500000)⟩, ⟨areaIndex (0,5,7),true,(96241/500000)⟩,
   ⟨areaIndex (0,7,8),true,(30829/250000)⟩, ⟨areaIndex (1,2,7),true,(124057/1000000)⟩, ⟨areaIndex (2,4,5),false,(685303/1000000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 40,[13, 261, 244, 0, 252, 262, 11],⟨areaIndex (3,7,8),true,(46609/500000)⟩⟩, .regular ⟨.polynomial 12,[3, 245, 272, 259, 13, 0, 199],⟨areaIndex (1,7,8),true,(125799/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[271, 0, 248],⟨areaIndex (1,4,7),true,(311799/1000000)⟩⟩, .regular ⟨.polynomial 41,[255, 2, 247],⟨areaIndex (3,5,7),true,(139609/500000)⟩⟩,
   .regular ⟨.polynomial 27,[6],⟨areaIndex (1,2,5),true,(310057/1000000)⟩⟩, .regular ⟨.polynomial 29,[5],⟨areaIndex (2,4,5),false,(342651/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[243, 41, 282, 10, 294, 7, 278],⟨areaIndex (1,2,7),true,(124063/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,5, true⟩,[239, 42, 274, 4, 292, 288, 10],⟨areaIndex (0,5,7),true,(192533/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[82, 14, 270, 272, 2, 205],⟨areaIndex (4,5,7),false,(542681/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[0, 253, 255, 257, 10, 4, 2],⟨areaIndex (1,2,8),true,(6281/31250)⟩⟩,
   .regular ⟨.polynomial 31,[2, 286, 253],⟨areaIndex (0,5,9),true,(378533/1000000)⟩⟩, .regular ⟨.polynomial 33,[4, 281, 275],⟨areaIndex (1,2,3),true,(310063/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(310063/1000000)⟩, ⟨areaIndex (0,5,9),true,(378533/1000000)⟩, ⟨areaIndex (1,2,8),true,(6281/31250)⟩,
   ⟨areaIndex (4,5,7),false,(542681/1000000)⟩, ⟨areaIndex (0,5,7),true,(192533/1000000)⟩, ⟨areaIndex (1,2,7),true,(124063/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(342651/500000)⟩, ⟨areaIndex (1,2,5),true,(310057/1000000)⟩, ⟨areaIndex (3,5,7),true,(139609/500000)⟩,
   ⟨areaIndex (1,4,7),true,(311799/1000000)⟩, ⟨areaIndex (1,7,8),true,(125799/1000000)⟩, ⟨areaIndex (3,7,8),true,(46609/500000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 34,[2, 281, 273],⟨areaIndex (1,2,4),true,(24187/62500)⟩⟩, .regular ⟨.polynomial 40,[9, 274, 257, 13, 265, 275, 7],⟨areaIndex (3,7,8),true,(93219/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[2, 258, 285, 272, 9, 0, 212],⟨areaIndex (1,7,8),true,(62901/500000)⟩⟩, .regular ⟨.polynomial 19,[284, 0, 261],⟨areaIndex (1,4,7),true,(155901/500000)⟩⟩,
   .regular ⟨.polynomial 41,[268, 2, 260],⟨areaIndex (3,5,7),true,(279219/1000000)⟩⟩, .regular ⟨.polynomial 27,[5],⟨areaIndex (1,2,5),true,(310063/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[255, 53, 294, 22, 306, 5, 290],⟨areaIndex (1,2,7),true,(3877/31250)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,5, true⟩,[251, 54, 286, 3, 304, 300, 8],⟨areaIndex (0,5,7),true,(192551/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[11, 264, 266, 268, 7, 2, 1],⟨areaIndex (1,2,8),true,(200997/1000000)⟩⟩, .regular ⟨.polynomial 31,[1, 297, 264],⟨areaIndex (0,5,9),true,(378551/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[3, 292, 286],⟨areaIndex (1,2,3),true,(19379/62500)⟩⟩, .regular ⟨.polynomial 34,[2, 292, 284],⟨areaIndex (1,2,4),true,(386997/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(386997/1000000)⟩, ⟨areaIndex (1,2,3),true,(19379/62500)⟩, ⟨areaIndex (0,5,9),true,(378551/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(200997/1000000)⟩, ⟨areaIndex (0,5,7),true,(192551/1000000)⟩, ⟨areaIndex (1,2,7),true,(3877/31250)⟩,
   ⟨areaIndex (1,2,5),true,(310063/1000000)⟩, ⟨areaIndex (3,5,7),true,(279219/1000000)⟩, ⟨areaIndex (1,4,7),true,(155901/500000)⟩,
   ⟨areaIndex (1,7,8),true,(62901/500000)⟩, ⟨areaIndex (3,7,8),true,(93219/1000000)⟩, ⟨areaIndex (1,2,4),true,(24187/62500)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 12,[1, 268, 295, 282, 6, 10, 222],⟨areaIndex (1,7,8),true,(125803/1000000)⟩⟩, .regular ⟨.polynomial 19,[294, 0, 271],⟨areaIndex (1,4,7),true,(311803/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(311803/1000000)⟩, ⟨areaIndex (1,7,8),true,(125803/1000000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(378551/1000000)⟩, ⟨areaIndex (1,2,4),true,(386997/1000000)⟩, ⟨areaIndex (1,4,7),true,(311803/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(157349/500000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(279219/1000000)⟩]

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
  have hsub : exported.all (state21.contains) = true := by decide +kernel
  intro e he
  exact hb22 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmmmppmmpmStage0
