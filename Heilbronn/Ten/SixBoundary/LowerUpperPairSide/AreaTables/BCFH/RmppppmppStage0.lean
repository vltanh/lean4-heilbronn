module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_FH/rmppppmpp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmppppmppStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(588433/1000000)), ((21139/200000),(536261/1000000)), ((347/500),(881577/1000000)), ((597739/1000000),(907/1000)), ((347/500),(881577/1000000)), ((597739/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((127331/500000),(330141/500000)), ((212863/1000000),(25761/40000)), ((210423/1000000),(67121/125000)), ((16827/31250),(441997/500000)), ((418487/500000),(1)), ((119863/1000000),(565663/1000000))]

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
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true,
   Bracket.fact (2,4,7) true, Bracket.fact (2,4,8) true, Bracket.fact (1,5,7) false,
   Bracket.fact (1,5,8) false, Bracket.fact (4,7,9) true, Bracket.fact (4,8,9) true,
   Bracket.fact (0,2,7) true, Bracket.fact (0,2,8) true, Bracket.fact (0,3,7) false,
   Bracket.fact (0,3,8) true, Bracket.fact (0,4,8) true, Bracket.fact (1,3,7) true,
   Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) false, Bracket.fact (1,4,7) true,
   Bracket.fact (5,7,9) true, Bracket.fact (0,4,7) false, Bracket.fact (1,7,9) false,
   Bracket.fact (0,8,9) false, Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true,
   Bracket.fact (1,4,8) true, Bracket.fact (3,5,7) true]

def seeds : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(349285061/500000000)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (2,3,5),false,(467729/500000)⟩,
   ⟨areaIndex (1,4,5),false,(881577/1000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,2,8),false,(171468758177/250000000000)⟩,
   ⟨areaIndex (1,2,5),false,(387941/500000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩,
   ⟨areaIndex (0,8,9),false,(764131/1000000)⟩, ⟨areaIndex (0,5,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,5),false,(775908536049/1000000000000)⟩,
   ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,2,8),false,(738002909971/1000000000000)⟩, ⟨areaIndex (0,2,5),false,(775908536049/1000000000000)⟩,
   ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (0,1,4),false,(184864082457/250000000000)⟩, ⟨areaIndex (0,1,3),false,(759268057987/1000000000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩,
   ⟨areaIndex (2,5,8),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,4),true,(118423/1000000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,4,8),true,(279/1000)⟩,
   ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(347/500)⟩, ⟨areaIndex (1,3,4),true,(37634347/250000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(279/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),true,(157739/1000000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,2,8),true,(279/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩,
   ⟨areaIndex (0,2,4),true,(347/500)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (349285061/500000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (467729/500000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,2,8) true false
      [((1),[2, 11]), ((-1),[1, 11])] (171468758177/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,8,9) false false
      [((-1),[10, 13]), ((1),[0, 10]), ((1),[11, 12]), ((-1),[0, 12])] (764131/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,8) true false
      [((1),[2, 11]), ((-1),[0, 2]), ((1),[0, 10])] (738002909971/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (184864082457/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (759268057987/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (118423/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (37634347/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,2,4) true true
      [((-1),[2]), ((1),[1])] (157739/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (347/500) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (1,4,5) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (2,3,5) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (2,4,5) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨1,0,2,4,5⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨2,0,1,4,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨4,0,2,3,8⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨5,1,2,4,8⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨5,2,3,4,8⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨8,0,2,4,5⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 0 4 2 3 5 8

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 1 7 2 4 5 8

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 2 5 0 3 4 7

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 2 5 0 3 4 8

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 2 5 1 3 4 7

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 2 7 1 4 5 8

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 7 8 2 3 4 5

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .affine (0,1,4,7)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (0,3,5,8)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (3,5,7,8)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (4,5,7,8)

def clause22 : Clause := [(relation22.index facts true).getD []]

def terms23 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms24 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms25 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms25 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms26 : SignedPoly := [((-10137/20000),[]), ((1),[(2,4,5)]), ((1),[(2,7,8)]), ((1),[(4,7,8)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation27 : Relation := .fan (0,3,5) 8

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .fan (0,3,9) 7

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .fan (1,2,8) 7

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .fan (1,4,8) 7

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .fan (2,5,9) 7

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .fan (3,5,7) 8

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .plucker ⟨5,0,2,3,8⟩

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .plucker ⟨8,1,2,4,5⟩

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .six 1 7 2 3 4 5

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .affine (0,4,5,8)

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .affine (1,4,5,8)

def clause37 : Clause := [(relation37.index facts true).getD []]

def terms38 : SignedPoly := [((1),[(1,2,8),(1,4,8)]), ((-1023/1000),[(1,2,8)]), ((1023/1000),[(1,2,4)])]

def clause38 : Clause := [(terms38.index facts).getD []]

theorem clause38_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause38).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms38 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 2) (c := 3) (d := 4) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms38,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms39 : SignedPoly := [((1),[(1,2,8),(1,3,8)]), ((-1023/1000),[(1,2,8)]), ((1023/1000),[(1,2,3)])]

def clause39 : Clause := [(terms39.index facts).getD []]

theorem clause39_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause39).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms39 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 2) (c := 9) (d := 3) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms39,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation40 : Relation := .six 2 5 0 4 7 8

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .plucker ⟨2,0,1,5,8⟩

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .fan (4,5,7) 8

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .plucker ⟨4,1,2,5,8⟩

def clause43 : Clause := [(relation43.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   clause23_holds S hs,
   clause24_holds S hs,
   clause25_holds S hs,
   clause26_holds S hs,
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   clause38_holds S hs,
   clause39_holds S hs,
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[3, 38, 22],⟨areaIndex (1,5,8),false,(509577/1000000)⟩⟩, .regular ⟨.polynomial 1,[3, 31, 24],⟨areaIndex (2,3,8),false,(281729/500000)⟩⟩,
   .regular ⟨.polynomial 2,[3, 32, 24],⟨areaIndex (2,4,8),false,(509577/1000000)⟩⟩, .regular ⟨.polynomial 3,[60, 52, 59, 57, 19],⟨areaIndex (0,2,5),true,(30593/250000)⟩⟩,
   .regular ⟨.polynomial 4,[61, 44, 60, 49, 20],⟨areaIndex (1,2,5),true,(107121/1000000)⟩⟩, .regular ⟨.polynomial 5,[62, 37, 59, 47, 12],⟨areaIndex (0,2,9),true,(23583/250000)⟩⟩,
   .regular ⟨.polynomial 6,[1, 40, 48, 41, 6],⟨areaIndex (1,2,3),true,(26663/250000)⟩⟩, .regular ⟨.polynomial 7,[43, 36, 41, 40, 9],⟨areaIndex (2,4,9),true,(52157/500000)⟩⟩,
   .regular ⟨.polynomial 8,[62, 33, 56, 44, 5],⟨areaIndex (0,3,4),true,(14827/100000)⟩⟩, .regular ⟨.polynomial 9,[4, 31, 49, 39, 10],⟨areaIndex (1,5,8),true,(28867/125000)⟩⟩,
   .regular ⟨.polynomial 10,[43, 33, 40, 37, 12],⟨areaIndex (4,5,8),true,(24183/250000)⟩⟩, .regular ⟨.polynomial 11,[63, 0, 59, 41, 8],⟨areaIndex (0,5,8),true,(2597/25000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(2597/25000)⟩, ⟨areaIndex (4,5,8),true,(24183/250000)⟩, ⟨areaIndex (1,5,8),true,(28867/125000)⟩,
   ⟨areaIndex (0,3,4),true,(14827/100000)⟩, ⟨areaIndex (2,4,9),true,(52157/500000)⟩, ⟨areaIndex (1,2,3),true,(26663/250000)⟩,
   ⟨areaIndex (0,2,9),true,(23583/250000)⟩, ⟨areaIndex (1,2,5),true,(107121/1000000)⟩, ⟨areaIndex (0,2,5),true,(30593/250000)⟩,
   ⟨areaIndex (2,4,8),false,(509577/1000000)⟩, ⟨areaIndex (2,3,8),false,(281729/500000)⟩, ⟨areaIndex (1,5,8),false,(509577/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[47, 60, 35, 66, 42, 3, 10],⟨areaIndex (0,4,5),true,(302509/1000000)⟩⟩, .regular ⟨.polynomial 13,[46, 50, 2, 57, 43, 52, 10],⟨areaIndex (1,5,7),true,(19523/100000)⟩⟩,
   .regular ⟨.polynomial 14,[5, 45, 40, 10, 65, 47, 16],⟨areaIndex (0,4,7),true,(95901/1000000)⟩⟩, .regular ⟨.polynomial 15,[6, 45, 40, 11, 63, 50, 16],⟨areaIndex (0,3,8),true,(26609/200000)⟩⟩,
   .regular ⟨.polynomial 16,[57, 47, 42, 11, 55, 51, 17],⟨areaIndex (1,3,7),true,(100393/1000000)⟩⟩, .regular ⟨.polynomial 17,[57, 45, 6, 61, 55, 48, 16],⟨areaIndex (2,4,7),true,(19523/100000)⟩⟩,
   .regular ⟨.polynomial 18,[54, 38, 45, 46, 53, 39, 19],⟨areaIndex (3,7,8),true,(19103/200000)⟩⟩, .regular ⟨.polynomial 19,[74, 4, 58],⟨areaIndex (0,1,4),true,(281901/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[4, 8, 43],⟨areaIndex (0,3,5),true,(13197/40000)⟩⟩, .regular ⟨.polynomial 21,[44, 2, 41],⟨areaIndex (3,5,7),true,(56303/200000)⟩⟩,
   .regular ⟨.polynomial 22,[11, 43, 42],⟨areaIndex (4,5,7),true,(70683/250000)⟩⟩, .regular ⟨.polynomial 23,[10],⟨areaIndex (0,2,5),true,(302509/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(302509/1000000)⟩, ⟨areaIndex (4,5,7),true,(70683/250000)⟩, ⟨areaIndex (3,5,7),true,(56303/200000)⟩,
   ⟨areaIndex (0,3,5),true,(13197/40000)⟩, ⟨areaIndex (0,1,4),true,(281901/1000000)⟩, ⟨areaIndex (3,7,8),true,(19103/200000)⟩,
   ⟨areaIndex (2,4,7),true,(19523/100000)⟩, ⟨areaIndex (1,3,7),true,(100393/1000000)⟩, ⟨areaIndex (0,3,8),true,(26609/200000)⟩,
   ⟨areaIndex (0,4,7),true,(95901/1000000)⟩, ⟨areaIndex (1,5,7),true,(19523/100000)⟩, ⟨areaIndex (0,4,5),true,(302509/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[51],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,4,8, false⟩,[42, 8, 76, 80, 73, 63, 50],⟨areaIndex (4,7,8),true,(57891/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[41, 8, 11, 79, 76, 60, 50],⟨areaIndex (3,7,9),true,(13419/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[40, 55, 74, 80, 18, 63, 52],⟨areaIndex (3,4,7),true,(1612/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[39, 17, 16, 76, 79, 0, 6],⟨areaIndex (3,7,8),true,(29239/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[38, 47, 75, 76, 86, 72, 71],⟨areaIndex (1,2,7),true,(115637/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,3,4, false⟩,[35, 58, 67, 0, 71, 66, 55],⟨areaIndex (3,4,7),true,(13031/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,9, false⟩,[34, 8, 17, 70, 73, 23, 60],⟨areaIndex (2,7,9),true,(115127/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[35, 21, 22, 70, 25, 68, 67],⟨areaIndex (2,3,8),true,(147809/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[8, 56, 63, 0, 9, 12],⟨areaIndex (0,5,8),true,(26501/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,9, true⟩,[9, 57, 64, 1, 28, 46, 44],⟨areaIndex (0,8,9),false,(187903/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,2, true⟩,[10, 58, 65, 2, 43, 41],⟨areaIndex (1,2,8),false,(671139/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,2,8),false,(671139/1000000)⟩, ⟨areaIndex (0,8,9),false,(187903/250000)⟩, ⟨areaIndex (0,5,8),true,(26501/200000)⟩,
   ⟨areaIndex (2,3,8),true,(147809/500000)⟩, ⟨areaIndex (2,7,9),true,(115127/1000000)⟩, ⟨areaIndex (3,4,7),true,(13031/125000)⟩,
   ⟨areaIndex (1,2,7),true,(115637/1000000)⟩, ⟨areaIndex (3,7,8),true,(29239/250000)⟩, ⟨areaIndex (3,4,7),true,(1612/15625)⟩,
   ⟨areaIndex (3,7,9),true,(13419/100000)⟩, ⟨areaIndex (4,7,8),true,(57891/500000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[11, 59, 66, 3, 29, 40],⟨areaIndex (1,3,8),false,(573123/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,4, true⟩,[12, 60, 67, 4, 82, 78, 40],⟨areaIndex (1,4,8),false,(114381/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[13, 61, 68, 5, 74, 39],⟨areaIndex (2,4,8),false,(483577/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[14, 62, 69, 6, 72, 66],⟨areaIndex (4,5,8),true,(99767/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[41, 17, 71, 22, 97, 20, 96],⟨areaIndex (0,1,7),true,(112927/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[42, 18, 72, 23, 95, 17],⟨areaIndex (0,2,7),true,(35051/250000)⟩⟩,
   .regular ⟨.polynomial 25,[70, 13],⟨areaIndex (2,3,5),true,(358403/500000)⟩⟩, .regular ⟨.polynomial 26,[71, 17],⟨areaIndex (2,4,5),true,(44727/62500)⟩⟩,
   .regular ⟨.polynomial 27,[28, 10, 67],⟨areaIndex (0,3,5),true,(7171/20000)⟩⟩, .regular ⟨.polynomial 28,[96, 91, 18],⟨areaIndex (0,3,9),true,(32019/100000)⟩⟩,
   .regular ⟨.polynomial 29,[16, 83, 74],⟨areaIndex (1,2,8),true,(301637/1000000)⟩⟩, .regular ⟨.polynomial 0,[50, 85, 7],⟨areaIndex (1,5,8),false,(50281/100000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,5,8),false,(50281/100000)⟩, ⟨areaIndex (1,2,8),true,(301637/1000000)⟩, ⟨areaIndex (0,3,9),true,(32019/100000)⟩,
   ⟨areaIndex (0,3,5),true,(7171/20000)⟩, ⟨areaIndex (2,4,5),true,(44727/62500)⟩, ⟨areaIndex (2,3,5),true,(358403/500000)⟩,
   ⟨areaIndex (0,2,7),true,(35051/250000)⟩, ⟨areaIndex (0,1,7),true,(112927/1000000)⟩, ⟨areaIndex (4,5,8),true,(99767/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(483577/1000000)⟩, ⟨areaIndex (1,4,8),false,(114381/250000)⟩, ⟨areaIndex (1,3,8),false,(573123/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 30,[87, 85, 22],⟨areaIndex (1,4,8),true,(150891/500000)⟩⟩, .regular ⟨.polynomial 31,[80, 17, 68],⟨areaIndex (2,5,9),true,(301127/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[73, 21, 70],⟨areaIndex (3,5,7),true,(75739/250000)⟩⟩, .regular ⟨.polynomial 5,[108, 43, 105, 93, 58],⟨areaIndex (0,2,9),true,(11961/125000)⟩⟩,
   .regular ⟨.polynomial 7,[88, 2, 86, 8, 27],⟨areaIndex (2,4,9),true,(56347/500000)⟩⟩, .regular ⟨.polynomial 8,[107, 78, 101, 89, 14],⟨areaIndex (0,3,4),true,(78121/500000)⟩⟩,
   .regular ⟨.polynomial 33,[30, 77, 9, 84, 29],⟨areaIndex (0,5,8),true,(14131/100000)⟩⟩, .regular ⟨.polynomial 10,[11, 78, 85, 82, 30],⟨areaIndex (4,5,8),true,(20397/200000)⟩⟩,
   .regular ⟨.polynomial 34,[9, 0, 7, 86, 17],⟨areaIndex (1,5,8),true,(237727/1000000)⟩⟩, .regular ⟨.polynomial 35,[93, 43, 84, 27, 14, 96, 58],⟨areaIndex (1,3,7),true,(57021/500000)⟩⟩,
   .regular ⟨.polynomial 13,[14, 95, 2, 28, 88, 97, 19],⟨areaIndex (1,5,7),true,(215671/1000000)⟩⟩, .regular ⟨.polynomial 14,[5, 90, 28, 35, 110, 15, 34],⟨areaIndex (0,4,7),true,(124167/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(124167/1000000)⟩, ⟨areaIndex (1,5,7),true,(215671/1000000)⟩, ⟨areaIndex (1,3,7),true,(57021/500000)⟩,
   ⟨areaIndex (1,5,8),true,(237727/1000000)⟩, ⟨areaIndex (4,5,8),true,(20397/200000)⟩, ⟨areaIndex (0,5,8),true,(14131/100000)⟩,
   ⟨areaIndex (0,3,4),true,(78121/500000)⟩, ⟨areaIndex (2,4,9),true,(56347/500000)⟩, ⟨areaIndex (0,2,9),true,(11961/125000)⟩,
   ⟨areaIndex (3,5,7),true,(75739/250000)⟩, ⟨areaIndex (2,5,9),true,(301127/1000000)⟩, ⟨areaIndex (1,4,8),true,(150891/500000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 15,[6, 90, 85, 36, 108, 17, 61],⟨areaIndex (0,3,8),true,(156977/1000000)⟩⟩, .regular ⟨.polynomial 17,[101, 89, 5, 31, 12, 92, 13],⟨areaIndex (2,4,7),true,(41527/200000)⟩⟩,
   .regular ⟨.polynomial 19,[21, 2, 101],⟨areaIndex (0,1,4),true,(165047/500000)⟩⟩, .regular ⟨.polynomial 20,[2, 8, 86],⟨areaIndex (0,3,5),true,(391287/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[112, 9, 8],⟨areaIndex (0,4,5),true,(67259/200000)⟩⟩, .regular ⟨.polynomial 37,[68, 16, 9],⟨areaIndex (1,5,8),false,(47781/100000)⟩⟩,
   .regular ⟨.polynomial 22,[10, 40, 86],⟨areaIndex (4,5,7),true,(310767/1000000)⟩⟩, .support 38 ⟨areaIndex (1,2,8), areaIndex (1,4,8), areaIndex (1,2,4), (1023/1000)⟩ [20, 29] ⟨areaIndex (1,2,4),true,(166733/1000000)⟩,
   .support 39 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [21, 31] ⟨areaIndex (1,2,3),true,(16581/125000)⟩, .regular ⟨.polynomial 23,[4],⟨areaIndex (0,2,5),true,(67259/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,4,8, false⟩,[87, 12, 121, 29, 118, 21, 95],⟨areaIndex (4,7,8),true,(29643/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[86, 9, 11, 29, 25, 105, 95],⟨areaIndex (3,7,9),true,(146509/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(146509/1000000)⟩, ⟨areaIndex (4,7,8),true,(29643/250000)⟩, ⟨areaIndex (0,2,5),true,(67259/200000)⟩,
   ⟨areaIndex (1,2,3),true,(16581/125000)⟩, ⟨areaIndex (1,2,4),true,(166733/1000000)⟩, ⟨areaIndex (4,5,7),true,(310767/1000000)⟩,
   ⟨areaIndex (1,5,8),false,(47781/100000)⟩, ⟨areaIndex (0,4,5),true,(67259/200000)⟩, ⟨areaIndex (0,3,5),true,(391287/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(165047/500000)⟩, ⟨areaIndex (2,4,7),true,(41527/200000)⟩, ⟨areaIndex (0,3,8),true,(156977/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[83, 16, 17, 120, 123, 41, 21],⟨areaIndex (3,7,8),true,(120213/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[38, 91, 119, 120, 130, 26, 115],⟨areaIndex (1,2,7),true,(23763/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,3,4, false⟩,[38, 102, 111, 0, 115, 110, 99],⟨areaIndex (3,4,7),true,(20899/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,9, false⟩,[78, 8, 16, 114, 117, 22, 25],⟨areaIndex (2,7,9),true,(119773/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[79, 20, 19, 27, 7, 112, 33],⟨areaIndex (2,3,8),true,(324907/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[52, 100, 107, 0, 7, 13],⟨areaIndex (0,5,8),true,(30969/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,9, true⟩,[53, 101, 108, 1, 26, 90, 88],⟨areaIndex (0,8,9),false,(751473/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[54, 102, 109, 2, 10, 83],⟨areaIndex (1,3,8),false,(285229/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,4, true⟩,[55, 103, 110, 3, 12, 121, 83],⟨areaIndex (1,4,8),false,(228301/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[82, 14, 112, 19, 138, 18, 137],⟨areaIndex (0,1,7),true,(118011/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[83, 15, 113, 20, 136, 12],⟨areaIndex (0,2,7),true,(76209/500000)⟩⟩, .regular ⟨.polynomial 25,[111, 10],⟨areaIndex (2,3,5),true,(720063/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(720063/1000000)⟩, ⟨areaIndex (0,2,7),true,(76209/500000)⟩, ⟨areaIndex (0,1,7),true,(118011/1000000)⟩,
   ⟨areaIndex (1,4,8),false,(228301/500000)⟩, ⟨areaIndex (1,3,8),false,(285229/500000)⟩, ⟨areaIndex (0,8,9),false,(751473/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(30969/200000)⟩, ⟨areaIndex (2,3,8),true,(324907/1000000)⟩, ⟨areaIndex (2,7,9),true,(119773/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(20899/200000)⟩, ⟨areaIndex (1,2,7),true,(23763/200000)⟩, ⟨areaIndex (3,7,8),true,(120213/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 26,[112, 13],⟨areaIndex (2,4,5),true,(359211/500000)⟩⟩, .regular ⟨.polynomial 27,[24, 7, 108],⟨areaIndex (0,3,5),true,(202411/500000)⟩⟩,
   .regular ⟨.polynomial 28,[137, 132, 14],⟨areaIndex (0,3,9),true,(332509/1000000)⟩⟩, .regular ⟨.polynomial 29,[13, 124, 115],⟨areaIndex (1,2,8),true,(60963/200000)⟩⟩,
   .regular ⟨.polynomial 30,[127, 125, 17],⟨areaIndex (1,4,8),true,(76143/250000)⟩⟩, .regular ⟨.polynomial 31,[120, 13, 108],⟨areaIndex (2,5,9),true,(305773/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[113, 17, 110],⟨areaIndex (3,5,7),true,(306213/1000000)⟩⟩, .regular ⟨.polynomial 5,[148, 38, 145, 133, 98],⟨areaIndex (0,2,9),true,(96693/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[128, 2, 126, 7, 67],⟨areaIndex (2,4,9),true,(113587/1000000)⟩⟩, .regular ⟨.polynomial 33,[23, 116, 7, 123, 68],⟨areaIndex (0,5,8),true,(4969/31250)⟩⟩,
   .regular ⟨.polynomial 10,[9, 117, 124, 121, 69],⟨areaIndex (4,5,8),true,(102271/1000000)⟩⟩, .regular ⟨.polynomial 34,[7, 0, 6, 125, 56],⟨areaIndex (1,5,8),true,(240187/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(240187/1000000)⟩, ⟨areaIndex (4,5,8),true,(102271/1000000)⟩, ⟨areaIndex (0,5,8),true,(4969/31250)⟩,
   ⟨areaIndex (2,4,9),true,(113587/1000000)⟩, ⟨areaIndex (0,2,9),true,(96693/1000000)⟩, ⟨areaIndex (3,5,7),true,(306213/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(305773/1000000)⟩, ⟨areaIndex (1,4,8),true,(76143/250000)⟩, ⟨areaIndex (1,2,8),true,(60963/200000)⟩,
   ⟨areaIndex (0,3,9),true,(332509/1000000)⟩, ⟨areaIndex (0,3,5),true,(202411/500000)⟩, ⟨areaIndex (2,4,5),true,(359211/500000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 35,[132, 37, 123, 22, 12, 135, 97],⟨areaIndex (1,3,7),true,(58733/500000)⟩⟩, .regular ⟨.polynomial 13,[12, 134, 2, 23, 127, 136, 58],⟨areaIndex (1,5,7),true,(216949/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[44, 129, 23, 28, 149, 13, 73],⟨areaIndex (0,4,7),true,(32107/250000)⟩⟩, .regular ⟨.polynomial 15,[45, 129, 124, 29, 147, 15, 100],⟨areaIndex (0,3,8),true,(32177/200000)⟩⟩,
   .regular ⟨.polynomial 40,[1, 130, 29, 30, 148, 131, 101],⟨areaIndex (0,7,8),true,(95687/1000000)⟩⟩, .regular ⟨.polynomial 17,[141, 129, 6, 27, 12, 132, 35],⟨areaIndex (2,4,7),true,(219791/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[20, 3, 141],⟨areaIndex (0,1,4),true,(339439/1000000)⟩⟩, .regular ⟨.polynomial 20,[3, 9, 126],⟨areaIndex (0,3,5),true,(412893/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[152, 10, 9],⟨areaIndex (0,4,5),true,(354279/1000000)⟩⟩, .regular ⟨.polynomial 37,[108, 16, 10],⟨areaIndex (1,5,8),false,(237367/500000)⟩⟩,
   .regular ⟨.polynomial 22,[11, 35, 126],⟨areaIndex (4,5,7),true,(313843/1000000)⟩⟩, .support 38 ⟨areaIndex (1,2,8), areaIndex (1,4,8), areaIndex (1,2,4), (1023/1000)⟩ [19, 26] ⟨areaIndex (1,2,4),true,(33753/200000)⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(33753/200000)⟩, ⟨areaIndex (4,5,7),true,(313843/1000000)⟩, ⟨areaIndex (1,5,8),false,(237367/500000)⟩,
   ⟨areaIndex (0,4,5),true,(354279/1000000)⟩, ⟨areaIndex (0,3,5),true,(412893/1000000)⟩, ⟨areaIndex (0,1,4),true,(339439/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(219791/1000000)⟩, ⟨areaIndex (0,7,8),true,(95687/1000000)⟩, ⟨areaIndex (0,3,8),true,(32177/200000)⟩,
   ⟨areaIndex (0,4,7),true,(32107/250000)⟩, ⟨areaIndex (1,5,7),true,(216949/1000000)⟩, ⟨areaIndex (1,3,7),true,(58733/500000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.support 39 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [20, 28] ⟨areaIndex (1,2,3),true,(3371/25000)⟩, .regular ⟨.polynomial 23,[4],⟨areaIndex (0,2,5),true,(354279/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,4,8, false⟩,[127, 13, 161, 28, 158, 21, 135],⟨areaIndex (4,7,8),true,(59457/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[126, 9, 12, 28, 24, 145, 135],⟨areaIndex (3,7,9),true,(152713/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[123, 17, 18, 160, 163, 37, 21],⟨areaIndex (3,7,8),true,(120911/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[34, 131, 159, 12, 170, 25, 155],⟨areaIndex (1,2,7),true,(119213/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,9, false⟩,[117, 7, 16, 153, 156, 21, 24],⟨areaIndex (2,7,9),true,(1883/15625)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,0,2, true⟩,[118, 20, 19, 26, 172, 130, 129],⟨areaIndex (0,2,8),false,(732011/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[119, 21, 20, 27, 7, 152, 32],⟨areaIndex (2,3,8),true,(65637/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[92, 140, 147, 0, 7, 13],⟨areaIndex (0,5,8),true,(32667/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,9, true⟩,[93, 141, 148, 1, 26, 130, 128],⟨areaIndex (0,8,9),false,(75137/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[94, 142, 149, 2, 10, 123],⟨areaIndex (1,3,8),false,(570233/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,3,8),false,(570233/1000000)⟩, ⟨areaIndex (0,8,9),false,(75137/100000)⟩, ⟨areaIndex (0,5,8),true,(32667/200000)⟩,
   ⟨areaIndex (2,3,8),true,(65637/200000)⟩, ⟨areaIndex (0,2,8),false,(732011/1000000)⟩, ⟨areaIndex (2,7,9),true,(1883/15625)⟩,
   ⟨areaIndex (1,2,7),true,(119213/1000000)⟩, ⟨areaIndex (3,7,8),true,(120911/1000000)⟩, ⟨areaIndex (3,7,9),true,(152713/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(59457/500000)⟩, ⟨areaIndex (0,2,5),true,(354279/1000000)⟩, ⟨areaIndex (1,2,3),true,(3371/25000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,1,4, true⟩,[95, 143, 150, 3, 12, 161, 123],⟨areaIndex (1,4,8),false,(228197/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[122, 14, 152, 19, 178, 18, 177],⟨areaIndex (0,1,7),true,(118997/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[123, 15, 153, 20, 176, 12],⟨areaIndex (0,2,7),true,(161539/1000000)⟩⟩, .regular ⟨.polynomial 25,[151, 10],⟨areaIndex (2,3,5),true,(720761/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[152, 13],⟨areaIndex (2,4,5),true,(179691/250000)⟩⟩, .regular ⟨.polynomial 27,[25, 7, 148],⟨areaIndex (0,3,5),true,(20861/50000)⟩⟩,
   .regular ⟨.polynomial 28,[177, 172, 14],⟨areaIndex (0,3,9),true,(338713/1000000)⟩⟩, .regular ⟨.polynomial 29,[13, 164, 155],⟨areaIndex (1,2,8),true,(305213/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[167, 165, 17],⟨areaIndex (1,4,8),true,(152457/500000)⟩⟩, .regular ⟨.polynomial 31,[160, 14, 148],⟨areaIndex (2,5,9),true,(19157/62500)⟩⟩,
   .regular ⟨.polynomial 32,[153, 17, 150],⟨areaIndex (3,5,7),true,(306911/1000000)⟩⟩, .regular ⟨.polynomial 5,[188, 38, 185, 173, 138],⟨areaIndex (0,2,9),true,(121/1250)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(121/1250)⟩, ⟨areaIndex (3,5,7),true,(306911/1000000)⟩, ⟨areaIndex (2,5,9),true,(19157/62500)⟩,
   ⟨areaIndex (1,4,8),true,(152457/500000)⟩, ⟨areaIndex (1,2,8),true,(305213/1000000)⟩, ⟨areaIndex (0,3,9),true,(338713/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(20861/50000)⟩, ⟨areaIndex (2,4,5),true,(179691/250000)⟩, ⟨areaIndex (2,3,5),true,(720761/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(161539/1000000)⟩, ⟨areaIndex (0,1,7),true,(118997/1000000)⟩, ⟨areaIndex (1,4,8),false,(228197/500000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 41,[189, 162, 22, 4, 16],⟨areaIndex (1,2,5),true,(183163/1000000)⟩⟩, .regular ⟨.polynomial 7,[169, 3, 167, 8, 108],⟨areaIndex (2,4,9),true,(56859/500000)⟩⟩,
   .regular ⟨.polynomial 33,[24, 157, 8, 164, 109],⟨areaIndex (0,5,8),true,(82333/500000)⟩⟩, .regular ⟨.polynomial 9,[2, 40, 175, 165, 136],⟨areaIndex (1,5,8),true,(60221/250000)⟩⟩,
   .regular ⟨.polynomial 10,[11, 159, 166, 163, 111],⟨areaIndex (4,5,8),true,(51153/500000)⟩⟩, .regular ⟨.polynomial 35,[173, 39, 164, 23, 13, 176, 138],⟨areaIndex (1,3,7),true,(58877/500000)⟩⟩,
   .regular ⟨.polynomial 13,[13, 175, 1, 24, 168, 177, 99],⟨areaIndex (1,5,7),true,(217107/1000000)⟩⟩, .regular ⟨.polynomial 14,[85, 170, 64, 29, 190, 14, 114],⟨areaIndex (0,4,7),true,(26107/200000)⟩⟩,
   .regular ⟨.polynomial 15,[86, 170, 165, 30, 188, 16, 141],⟨areaIndex (0,3,8),true,(20357/125000)⟩⟩, .regular ⟨.polynomial 40,[1, 171, 30, 31, 189, 172, 142],⟨areaIndex (0,7,8),true,(9891/100000)⟩⟩,
   .regular ⟨.polynomial 17,[182, 170, 5, 28, 13, 173, 36],⟨areaIndex (2,4,7),true,(221377/1000000)⟩⟩, .regular ⟨.polynomial 19,[21, 3, 182],⟨areaIndex (0,1,4),true,(85633/250000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(85633/250000)⟩, ⟨areaIndex (2,4,7),true,(221377/1000000)⟩, ⟨areaIndex (0,7,8),true,(9891/100000)⟩,
   ⟨areaIndex (0,3,8),true,(20357/125000)⟩, ⟨areaIndex (0,4,7),true,(26107/200000)⟩, ⟨areaIndex (1,5,7),true,(217107/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(58877/500000)⟩, ⟨areaIndex (4,5,8),true,(51153/500000)⟩, ⟨areaIndex (1,5,8),true,(60221/250000)⟩,
   ⟨areaIndex (0,5,8),true,(82333/500000)⟩, ⟨areaIndex (2,4,9),true,(56859/500000)⟩, ⟨areaIndex (1,2,5),true,(183163/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 20,[3, 9, 167],⟨areaIndex (0,3,5),true,(210261/500000)⟩⟩, .regular ⟨.polynomial 36,[193, 10, 8],⟨areaIndex (0,4,5),true,(89993/250000)⟩⟩,
   .regular ⟨.polynomial 37,[149, 17, 9],⟨areaIndex (1,5,8),false,(474357/1000000)⟩⟩, .regular ⟨.polynomial 22,[10, 36, 167],⟨areaIndex (4,5,7),true,(15711/50000)⟩⟩,
   .support 38 ⟨areaIndex (1,2,8), areaIndex (1,4,8), areaIndex (1,2,4), (1023/1000)⟩ [20, 27] ⟨areaIndex (1,2,4),true,(169047/1000000)⟩, .support 39 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [21, 29] ⟨areaIndex (1,2,3),true,(135083/1000000)⟩,
   .regular ⟨.polynomial 23,[4],⟨areaIndex (0,2,5),true,(89993/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,4,8, false⟩,[168, 13, 202, 29, 199, 22, 176],⟨areaIndex (4,7,8),true,(29739/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[167, 9, 12, 29, 25, 186, 176],⟨areaIndex (3,7,9),true,(77351/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[164, 16, 18, 201, 204, 78, 22],⟨areaIndex (3,7,8),true,(60539/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[35, 172, 200, 12, 211, 26, 196],⟨areaIndex (1,2,7),true,(59633/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,0,2, true⟩,[158, 18, 19, 26, 212, 170, 169],⟨areaIndex (0,2,8),false,(731931/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,2,8),false,(731931/1000000)⟩, ⟨areaIndex (1,2,7),true,(59633/500000)⟩, ⟨areaIndex (3,7,8),true,(60539/500000)⟩,
   ⟨areaIndex (3,7,9),true,(77351/500000)⟩, ⟨areaIndex (4,7,8),true,(29739/250000)⟩, ⟨areaIndex (0,2,5),true,(89993/250000)⟩,
   ⟨areaIndex (1,2,3),true,(135083/1000000)⟩, ⟨areaIndex (1,2,4),true,(169047/1000000)⟩, ⟨areaIndex (4,5,7),true,(15711/50000)⟩,
   ⟨areaIndex (1,5,8),false,(474357/1000000)⟩, ⟨areaIndex (0,4,5),true,(89993/250000)⟩, ⟨areaIndex (0,3,5),true,(210261/500000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[159, 19, 20, 27, 6, 192, 32],⟨areaIndex (2,3,8),true,(328689/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[132, 180, 187, 0, 6, 12],⟨areaIndex (0,5,8),true,(33253/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,9, true⟩,[133, 181, 188, 1, 26, 170, 168],⟨areaIndex (0,8,9),false,(751359/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[134, 182, 189, 2, 9, 163],⟨areaIndex (1,3,8),false,(17819/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,4, true⟩,[135, 183, 190, 3, 11, 201, 163],⟨areaIndex (1,4,8),false,(91273/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[162, 13, 192, 18, 218, 17, 217],⟨areaIndex (0,1,7),true,(119323/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[163, 14, 193, 19, 216, 11],⟨areaIndex (0,2,7),true,(81803/500000)⟩⟩, .regular ⟨.polynomial 25,[191, 9],⟨areaIndex (2,3,5),true,(22529/31250)⟩⟩,
   .regular ⟨.polynomial 26,[192, 12],⟨areaIndex (2,4,5),true,(359403/500000)⟩⟩, .regular ⟨.polynomial 27,[24, 7, 188],⟨areaIndex (0,3,5),true,(422121/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[217, 212, 13],⟨areaIndex (0,3,9),true,(170351/500000)⟩⟩, .regular ⟨.polynomial 29,[12, 204, 195],⟨areaIndex (1,2,8),true,(152633/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(152633/500000)⟩, ⟨areaIndex (0,3,9),true,(170351/500000)⟩, ⟨areaIndex (0,3,5),true,(422121/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(359403/500000)⟩, ⟨areaIndex (2,3,5),true,(22529/31250)⟩, ⟨areaIndex (0,2,7),true,(81803/500000)⟩,
   ⟨areaIndex (0,1,7),true,(119323/1000000)⟩, ⟨areaIndex (1,4,8),false,(91273/200000)⟩, ⟨areaIndex (1,3,8),false,(17819/31250)⟩,
   ⟨areaIndex (0,8,9),false,(751359/1000000)⟩, ⟨areaIndex (0,5,8),true,(33253/200000)⟩, ⟨areaIndex (2,3,8),true,(328689/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 30,[207, 205, 16],⟨areaIndex (1,4,8),true,(76239/250000)⟩⟩, .regular ⟨.polynomial 32,[192, 15, 189],⟨areaIndex (3,5,7),true,(153539/500000)⟩⟩,
   .regular ⟨.polynomial 5,[227, 36, 224, 212, 177],⟨areaIndex (0,2,9),true,(19363/200000)⟩⟩, .regular ⟨.polynomial 41,[228, 201, 20, 3, 15],⟨areaIndex (1,2,5),true,(185583/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[21, 195, 6, 202, 147],⟨areaIndex (0,5,8),true,(166757/1000000)⟩⟩, .regular ⟨.polynomial 9,[1, 36, 213, 203, 174],⟨areaIndex (1,5,8),true,(60293/250000)⟩⟩,
   .regular ⟨.polynomial 10,[9, 197, 204, 201, 149],⟨areaIndex (4,5,8),true,(10231/100000)⟩⟩, .regular ⟨.polynomial 35,[211, 36, 202, 20, 11, 214, 176],⟨areaIndex (1,3,7),true,(58899/500000)⟩⟩,
   .regular ⟨.polynomial 13,[11, 213, 1, 21, 206, 215, 137],⟨areaIndex (1,5,7),true,(217127/1000000)⟩⟩, .regular ⟨.polynomial 14,[123, 208, 102, 26, 228, 12, 152],⟨areaIndex (0,4,7),true,(26239/200000)⟩⟩,
   .regular ⟨.polynomial 15,[124, 208, 203, 27, 226, 14, 179],⟨areaIndex (0,3,8),true,(81737/500000)⟩⟩, .regular ⟨.polynomial 40,[1, 209, 27, 28, 227, 210, 180],⟨areaIndex (0,7,8),true,(1561/15625)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(1561/15625)⟩, ⟨areaIndex (0,3,8),true,(81737/500000)⟩, ⟨areaIndex (0,4,7),true,(26239/200000)⟩,
   ⟨areaIndex (1,5,7),true,(217127/1000000)⟩, ⟨areaIndex (1,3,7),true,(58899/500000)⟩, ⟨areaIndex (4,5,8),true,(10231/100000)⟩,
   ⟨areaIndex (1,5,8),true,(60293/250000)⟩, ⟨areaIndex (0,5,8),true,(166757/1000000)⟩, ⟨areaIndex (1,2,5),true,(185583/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(19363/200000)⟩, ⟨areaIndex (3,5,7),true,(153539/500000)⟩, ⟨areaIndex (1,4,8),true,(76239/250000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 17,[220, 208, 5, 25, 11, 211, 33],⟨areaIndex (2,4,7),true,(221573/1000000)⟩⟩, .regular ⟨.polynomial 19,[19, 3, 220],⟨areaIndex (0,1,4),true,(171759/500000)⟩⟩,
   .regular ⟨.polynomial 20,[3, 9, 205],⟨areaIndex (0,3,5),true,(423231/1000000)⟩⟩, .regular ⟨.polynomial 36,[231, 10, 8],⟨areaIndex (0,4,5),true,(362067/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[187, 15, 9],⟨areaIndex (1,5,8),false,(474311/1000000)⟩⟩, .regular ⟨.polynomial 22,[10, 33, 205],⟨areaIndex (4,5,7),true,(157133/500000)⟩⟩,
   .support 38 ⟨areaIndex (1,2,8), areaIndex (1,4,8), areaIndex (1,2,4), (1023/1000)⟩ [18, 25] ⟨areaIndex (1,2,4),true,(33817/200000)⟩, .support 39 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [19, 27] ⟨areaIndex (1,2,3),true,(67557/500000)⟩,
   .regular ⟨.polynomial 23,[4],⟨areaIndex (0,2,5),true,(362067/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,4,8, false⟩,[206, 13, 240, 27, 237, 20, 214],⟨areaIndex (4,7,8),true,(118961/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[205, 9, 12, 27, 23, 224, 214],⟨areaIndex (3,7,9),true,(19407/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[35, 219, 11, 28, 137, 227, 216],⟨areaIndex (3,4,7),true,(20901/200000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(20901/200000)⟩, ⟨areaIndex (3,7,9),true,(19407/125000)⟩, ⟨areaIndex (4,7,8),true,(118961/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(362067/1000000)⟩, ⟨areaIndex (1,2,3),true,(67557/500000)⟩, ⟨areaIndex (1,2,4),true,(33817/200000)⟩,
   ⟨areaIndex (4,5,7),true,(157133/500000)⟩, ⟨areaIndex (1,5,8),false,(474311/1000000)⟩, ⟨areaIndex (0,4,5),true,(362067/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(423231/1000000)⟩, ⟨areaIndex (0,1,4),true,(171759/500000)⟩, ⟨areaIndex (2,4,7),true,(221573/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[203, 17, 19, 240, 243, 0, 22],⟨areaIndex (3,7,8),true,(121131/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[34, 211, 239, 13, 250, 25, 235],⟨areaIndex (1,2,7),true,(119273/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,0,2, true⟩,[197, 19, 20, 25, 251, 209, 208],⟨areaIndex (0,2,8),false,(365961/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[198, 20, 21, 26, 7, 231, 31],⟨areaIndex (2,3,8),true,(328779/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[171, 219, 226, 0, 7, 13],⟨areaIndex (0,5,8),true,(167313/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,9, true⟩,[172, 220, 227, 1, 26, 209, 207],⟨areaIndex (0,8,9),false,(751357/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[173, 221, 228, 2, 10, 202],⟨areaIndex (1,3,8),false,(114041/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,4, true⟩,[174, 222, 229, 3, 12, 240, 202],⟨areaIndex (1,4,8),false,(456361/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[201, 14, 231, 19, 257, 18, 256],⟨areaIndex (0,1,7),true,(119427/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[202, 15, 232, 20, 255, 12],⟨areaIndex (0,2,7),true,(41053/250000)⟩⟩,
   .regular ⟨.polynomial 25,[230, 9],⟨areaIndex (2,3,5),true,(720981/1000000)⟩⟩, .regular ⟨.polynomial 26,[231, 13],⟨areaIndex (2,4,5),true,(718811/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(718811/1000000)⟩, ⟨areaIndex (2,3,5),true,(720981/1000000)⟩, ⟨areaIndex (0,2,7),true,(41053/250000)⟩,
   ⟨areaIndex (0,1,7),true,(119427/1000000)⟩, ⟨areaIndex (1,4,8),false,(456361/1000000)⟩, ⟨areaIndex (1,3,8),false,(114041/200000)⟩,
   ⟨areaIndex (0,8,9),false,(751357/1000000)⟩, ⟨areaIndex (0,5,8),true,(167313/1000000)⟩, ⟨areaIndex (2,3,8),true,(328779/1000000)⟩,
   ⟨areaIndex (0,2,8),false,(365961/500000)⟩, ⟨areaIndex (1,2,7),true,(119273/1000000)⟩, ⟨areaIndex (3,7,8),true,(121131/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 27,[25, 7, 227],⟨areaIndex (0,3,5),true,(423787/1000000)⟩⟩, .regular ⟨.polynomial 28,[256, 251, 14],⟨areaIndex (0,3,9),true,(42657/125000)⟩⟩,
   .regular ⟨.polynomial 29,[12, 243, 234],⟨areaIndex (1,2,8),true,(305273/1000000)⟩⟩, .regular ⟨.polynomial 30,[246, 244, 17],⟨areaIndex (1,4,8),true,(304961/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[231, 15, 228],⟨areaIndex (3,5,7),true,(307131/1000000)⟩⟩, .regular ⟨.polynomial 41,[266, 239, 20, 2, 14],⟨areaIndex (1,2,5),true,(93231/500000)⟩⟩,
   .regular ⟨.polynomial 33,[21, 233, 5, 240, 185],⟨areaIndex (0,5,8),true,(41871/250000)⟩⟩, .regular ⟨.polynomial 9,[1, 36, 251, 241, 212],⟨areaIndex (1,5,8),true,(9651/40000)⟩⟩,
   .regular ⟨.polynomial 10,[8, 235, 242, 239, 187],⟨areaIndex (4,5,8),true,(102311/1000000)⟩⟩, .regular ⟨.polynomial 35,[249, 36, 240, 19, 10, 252, 214],⟨areaIndex (1,3,7),true,(117807/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[160, 245, 22, 25, 265, 10, 189],⟨areaIndex (0,4,7),true,(131441/1000000)⟩⟩, .regular ⟨.polynomial 15,[161, 245, 240, 26, 263, 12, 216],⟨areaIndex (0,3,8),true,(1637/10000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(1637/10000)⟩, ⟨areaIndex (0,4,7),true,(131441/1000000)⟩, ⟨areaIndex (1,3,7),true,(117807/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(102311/1000000)⟩, ⟨areaIndex (1,5,8),true,(9651/40000)⟩, ⟨areaIndex (0,5,8),true,(41871/250000)⟩,
   ⟨areaIndex (1,2,5),true,(93231/500000)⟩, ⟨areaIndex (3,5,7),true,(307131/1000000)⟩, ⟨areaIndex (1,4,8),true,(304961/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(305273/1000000)⟩, ⟨areaIndex (0,3,9),true,(42657/125000)⟩, ⟨areaIndex (0,3,5),true,(423787/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 40,[1, 246, 26, 27, 264, 247, 217],⟨areaIndex (0,7,8),true,(50133/500000)⟩⟩, .regular ⟨.polynomial 17,[257, 245, 4, 23, 9, 248, 32],⟨areaIndex (2,4,7),true,(221597/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[17, 3, 257],⟨areaIndex (0,1,4),true,(85967/250000)⟩⟩, .regular ⟨.polynomial 20,[3, 8, 242],⟨areaIndex (0,3,5),true,(53023/125000)⟩⟩,
   .regular ⟨.polynomial 36,[268, 9, 7],⟨areaIndex (0,4,5),true,(72559/200000)⟩⟩, .regular ⟨.polynomial 37,[224, 13, 8],⟨areaIndex (1,5,8),false,(94861/200000)⟩⟩,
   .regular ⟨.polynomial 22,[9, 32, 242],⟨areaIndex (4,5,7),true,(9821/31250)⟩⟩, .support 38 ⟨areaIndex (1,2,8), areaIndex (1,4,8), areaIndex (1,2,4), (1023/1000)⟩ [16, 23] ⟨areaIndex (1,2,4),true,(16909/100000)⟩,
   .support 39 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [17, 25] ⟨areaIndex (1,2,3),true,(67559/500000)⟩, .regular ⟨.polynomial 23,[4],⟨areaIndex (0,2,5),true,(72559/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,4,8, false⟩,[243, 12, 277, 25, 274, 18, 251],⟨areaIndex (4,7,8),true,(59481/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[242, 9, 12, 25, 21, 261, 251],⟨areaIndex (3,7,9),true,(77701/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(77701/500000)⟩, ⟨areaIndex (4,7,8),true,(59481/500000)⟩, ⟨areaIndex (0,2,5),true,(72559/200000)⟩,
   ⟨areaIndex (1,2,3),true,(67559/500000)⟩, ⟨areaIndex (1,2,4),true,(16909/100000)⟩, ⟨areaIndex (4,5,7),true,(9821/31250)⟩,
   ⟨areaIndex (1,5,8),false,(94861/200000)⟩, ⟨areaIndex (0,4,5),true,(72559/200000)⟩, ⟨areaIndex (0,3,5),true,(53023/125000)⟩,
   ⟨areaIndex (0,1,4),true,(85967/250000)⟩, ⟨areaIndex (2,4,7),true,(221597/1000000)⟩, ⟨areaIndex (0,7,8),true,(50133/500000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[33, 256, 11, 26, 174, 264, 253],⟨areaIndex (3,4,7),true,(52259/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[240, 16, 18, 277, 280, 0, 20],⟨areaIndex (3,7,8),true,(121151/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[32, 248, 276, 13, 287, 23, 272],⟨areaIndex (1,2,7),true,(59637/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,0,2, true⟩,[234, 18, 19, 23, 288, 246, 245],⟨areaIndex (0,2,8),false,(9149/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[235, 19, 20, 24, 7, 268, 29],⟨areaIndex (2,3,8),true,(328801/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[208, 256, 263, 0, 7, 13],⟨areaIndex (0,5,8),true,(167681/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[235, 11, 265, 16, 291, 15, 290],⟨areaIndex (0,1,7),true,(14933/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[236, 12, 266, 17, 289, 9],⟨areaIndex (0,2,7),true,(32881/200000)⟩⟩,
   .regular ⟨.polynomial 25,[264, 6],⟨areaIndex (2,3,5),true,(721001/1000000)⟩⟩, .regular ⟨.polynomial 26,[265, 10],⟨areaIndex (2,4,5),true,(179703/250000)⟩⟩,
   .regular ⟨.polynomial 27,[22, 4, 261],⟨areaIndex (0,3,5),true,(424381/1000000)⟩⟩, .regular ⟨.polynomial 28,[290, 285, 11],⟨areaIndex (0,3,9),true,(170701/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(170701/500000)⟩, ⟨areaIndex (0,3,5),true,(424381/1000000)⟩, ⟨areaIndex (2,4,5),true,(179703/250000)⟩,
   ⟨areaIndex (2,3,5),true,(721001/1000000)⟩, ⟨areaIndex (0,2,7),true,(32881/200000)⟩, ⟨areaIndex (0,1,7),true,(14933/125000)⟩,
   ⟨areaIndex (0,5,8),true,(167681/1000000)⟩, ⟨areaIndex (2,3,8),true,(328801/1000000)⟩, ⟨areaIndex (0,2,8),false,(9149/12500)⟩,
   ⟨areaIndex (1,2,7),true,(59637/500000)⟩, ⟨areaIndex (3,7,8),true,(121151/1000000)⟩, ⟨areaIndex (3,4,7),true,(52259/500000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 29,[9, 277, 268],⟨areaIndex (1,2,8),true,(152637/500000)⟩⟩, .regular ⟨.polynomial 30,[280, 278, 14],⟨areaIndex (1,4,8),true,(152481/500000)⟩⟩,
   .regular ⟨.polynomial 32,[265, 12, 262],⟨areaIndex (3,5,7),true,(307151/1000000)⟩⟩, .regular ⟨.polynomial 42,[30, 16, 263],⟨areaIndex (4,5,7),true,(314273/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[301, 274, 18, 3, 12],⟨areaIndex (1,2,5),true,(186767/1000000)⟩⟩, .regular ⟨.polynomial 43,[21, 32, 3, 7, 248],⟨areaIndex (2,4,8),true,(6707/25000)⟩⟩,
   .regular ⟨.polynomial 33,[20, 269, 7, 276, 221],⟨areaIndex (0,5,8),true,(83871/500000)⟩⟩, .regular ⟨.polynomial 9,[2, 34, 287, 277, 248],⟨areaIndex (1,5,8),true,(241311/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[10, 285, 35, 17, 278, 287, 209],⟨areaIndex (1,5,7),true,(217131/1000000)⟩⟩, .regular ⟨.polynomial 14,[195, 280, 20, 23, 300, 11, 224],⟨areaIndex (0,4,7),true,(131531/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[196, 280, 275, 24, 298, 13, 251],⟨areaIndex (0,3,8),true,(163779/1000000)⟩⟩, .regular ⟨.polynomial 40,[1, 281, 24, 25, 299, 282, 252],⟨areaIndex (0,7,8),true,(100393/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(100393/1000000)⟩, ⟨areaIndex (0,3,8),true,(163779/1000000)⟩, ⟨areaIndex (0,4,7),true,(131531/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(217131/1000000)⟩, ⟨areaIndex (1,5,8),true,(241311/1000000)⟩, ⟨areaIndex (0,5,8),true,(83871/500000)⟩,
   ⟨areaIndex (2,4,8),true,(6707/25000)⟩, ⟨areaIndex (1,2,5),true,(186767/1000000)⟩, ⟨areaIndex (4,5,7),true,(314273/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(307151/1000000)⟩, ⟨areaIndex (1,4,8),true,(152481/500000)⟩, ⟨areaIndex (1,2,8),true,(152637/500000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 17,[292, 280, 39, 21, 10, 283, 30],⟨areaIndex (2,4,7),true,(221601/1000000)⟩⟩, .regular ⟨.polynomial 19,[18, 3, 292],⟨areaIndex (0,1,4),true,(68799/200000)⟩⟩,
   .regular ⟨.polynomial 20,[3, 7, 277],⟨areaIndex (0,3,5),true,(424521/1000000)⟩⟩, .regular ⟨.polynomial 36,[303, 8, 42],⟨areaIndex (0,4,5),true,(363053/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[0],⟨areaIndex (0,2,5),true,(363053/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[272, 4, 7, 21, 17, 291, 281],⟨areaIndex (3,7,9),true,(1943/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[26, 286, 6, 22, 204, 294, 283],⟨areaIndex (3,4,7),true,(52261/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[270, 46, 12, 307, 310, 0, 16],⟨areaIndex (3,7,8),true,(60579/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[263, 47, 12, 18, 35, 296, 23],⟨areaIndex (2,3,8),true,(328809/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[236, 284, 291, 0, 4, 6],⟨areaIndex (0,5,8),true,(167811/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[263, 18, 293, 9, 319, 8, 318],⟨areaIndex (0,1,7),true,(59739/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[264, 19, 294, 10, 317, 6],⟨areaIndex (0,2,7),true,(20559/125000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(20559/125000)⟩, ⟨areaIndex (0,1,7),true,(59739/500000)⟩, ⟨areaIndex (0,5,8),true,(167811/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(328809/1000000)⟩, ⟨areaIndex (3,7,8),true,(60579/500000)⟩, ⟨areaIndex (3,4,7),true,(52261/500000)⟩,
   ⟨areaIndex (3,7,9),true,(1943/12500)⟩, ⟨areaIndex (0,2,5),true,(363053/1000000)⟩, ⟨areaIndex (0,4,5),true,(363053/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(424521/1000000)⟩, ⟨areaIndex (0,1,4),true,(68799/200000)⟩, ⟨areaIndex (2,4,7),true,(221601/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 25,[292, 4],⟨areaIndex (2,3,5),true,(45063/62500)⟩⟩, .regular ⟨.polynomial 27,[14, 3, 288],⟨areaIndex (0,3,5),true,(42459/100000)⟩⟩,
   .regular ⟨.polynomial 28,[317, 312, 8],⟨areaIndex (0,3,9),true,(1067/3125)⟩⟩, .regular ⟨.polynomial 32,[290, 7, 287],⟨areaIndex (3,5,7),true,(153579/500000)⟩⟩,
   .regular ⟨.polynomial 41,[325, 298, 11, 27, 36],⟨areaIndex (1,2,5),true,(299/1600)⟩⟩, .regular ⟨.polynomial 33,[12, 292, 3, 299, 244],⟨areaIndex (0,5,8),true,(167833/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[1, 57, 310, 300, 271],⟨areaIndex (1,5,8),true,(241323/1000000)⟩⟩, .regular ⟨.polynomial 14,[217, 302, 12, 14, 322, 33, 246],⟨areaIndex (0,4,7),true,(65781/500000)⟩⟩,
   .regular ⟨.polynomial 15,[218, 302, 297, 15, 320, 7, 273],⟨areaIndex (0,3,8),true,(163807/1000000)⟩⟩, .regular ⟨.polynomial 40,[1, 303, 46, 16, 321, 304, 274],⟨areaIndex (0,7,8),true,(50219/500000)⟩⟩,
   .regular ⟨.polynomial 19,[11, 2, 313],⟨areaIndex (0,1,4),true,(8601/25000)⟩⟩, .regular ⟨.polynomial 20,[2, 5, 298],⟨areaIndex (0,3,5),true,(1327/3125)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(1327/3125)⟩, ⟨areaIndex (0,1,4),true,(8601/25000)⟩, ⟨areaIndex (0,7,8),true,(50219/500000)⟩,
   ⟨areaIndex (0,3,8),true,(163807/1000000)⟩, ⟨areaIndex (0,4,7),true,(65781/500000)⟩, ⟨areaIndex (1,5,8),true,(241323/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(167833/1000000)⟩, ⟨areaIndex (1,2,5),true,(299/1600)⟩, ⟨areaIndex (3,5,7),true,(153579/500000)⟩,
   ⟨areaIndex (0,3,9),true,(1067/3125)⟩, ⟨areaIndex (0,3,5),true,(42459/100000)⟩, ⟨areaIndex (2,3,5),true,(45063/62500)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 36,[324, 6, 63],⟨areaIndex (0,4,5),true,(45393/125000)⟩⟩, .regular ⟨.polynomial 23,[0],⟨areaIndex (0,2,5),true,(45393/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[293, 25, 6, 14, 11, 312, 302],⟨areaIndex (3,7,9),true,(3109/20000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[47, 307, 5, 15, 225, 315, 304],⟨areaIndex (3,4,7),true,(26131/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[291, 67, 10, 328, 331, 0, 12],⟨areaIndex (3,7,8),true,(121161/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[284, 68, 10, 39, 56, 317, 16],⟨areaIndex (2,3,8),true,(328811/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[257, 305, 312, 0, 4, 6],⟨areaIndex (0,5,8),true,(167857/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[284, 39, 314, 30, 340, 8, 339],⟨areaIndex (0,1,7),true,(59741/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[285, 40, 315, 31, 338, 6],⟨areaIndex (0,2,7),true,(32899/200000)⟩⟩, .regular ⟨.polynomial 25,[313, 4],⟨areaIndex (2,3,5),true,(721011/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[13, 3, 309],⟨areaIndex (0,3,5),true,(53083/125000)⟩⟩, .regular ⟨.polynomial 28,[338, 333, 8],⟨areaIndex (0,3,9),true,(6829/20000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(6829/20000)⟩, ⟨areaIndex (0,3,5),true,(53083/125000)⟩, ⟨areaIndex (2,3,5),true,(721011/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(32899/200000)⟩, ⟨areaIndex (0,1,7),true,(59741/500000)⟩, ⟨areaIndex (0,5,8),true,(167857/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(328811/1000000)⟩, ⟨areaIndex (3,7,8),true,(121161/1000000)⟩, ⟨areaIndex (3,4,7),true,(26131/250000)⟩,
   ⟨areaIndex (3,7,9),true,(3109/20000)⟩, ⟨areaIndex (0,2,5),true,(45393/125000)⟩, ⟨areaIndex (0,4,5),true,(45393/125000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 32,[311, 7, 308],⟨areaIndex (3,5,7),true,(307161/1000000)⟩⟩, .regular ⟨.polynomial 41,[346, 319, 11, 48, 57],⟨areaIndex (1,2,5),true,(186913/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[12, 313, 3, 320, 265],⟨areaIndex (0,5,8),true,(33573/200000)⟩⟩, .regular ⟨.polynomial 9,[1, 78, 331, 321, 292],⟨areaIndex (1,5,8),true,(15083/62500)⟩⟩,
   .regular ⟨.polynomial 14,[238, 323, 12, 14, 343, 54, 267],⟨areaIndex (0,4,7),true,(131573/1000000)⟩⟩, .regular ⟨.polynomial 15,[239, 323, 318, 15, 341, 7, 294],⟨areaIndex (0,3,8),true,(163817/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[10, 1, 333],⟨areaIndex (0,1,4),true,(68811/200000)⟩⟩, .regular ⟨.polynomial 20,[1, 4, 318],⟨areaIndex (0,3,5),true,(212341/500000)⟩⟩,
   .regular ⟨.polynomial 36,[344, 5, 83],⟨areaIndex (0,4,5),true,(45397/125000)⟩⟩, .regular ⟨.polynomial 23,[0],⟨areaIndex (0,2,5),true,(45397/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[313, 45, 5, 13, 10, 332, 322],⟨areaIndex (3,7,9),true,(38863/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[310, 86, 8, 347, 350, 19, 10],⟨areaIndex (3,7,8),true,(60581/500000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(60581/500000)⟩, ⟨areaIndex (3,7,9),true,(38863/250000)⟩, ⟨areaIndex (0,2,5),true,(45397/125000)⟩,
   ⟨areaIndex (0,4,5),true,(45397/125000)⟩, ⟨areaIndex (0,3,5),true,(212341/500000)⟩, ⟨areaIndex (0,1,4),true,(68811/200000)⟩,
   ⟨areaIndex (0,3,8),true,(163817/1000000)⟩, ⟨areaIndex (0,4,7),true,(131573/1000000)⟩, ⟨areaIndex (1,5,8),true,(15083/62500)⟩,
   ⟨areaIndex (0,5,8),true,(33573/200000)⟩, ⟨areaIndex (1,2,5),true,(186913/1000000)⟩, ⟨areaIndex (3,5,7),true,(307161/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[303, 87, 8, 58, 75, 336, 14],⟨areaIndex (2,3,8),true,(82203/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[276, 324, 331, 0, 3, 5],⟨areaIndex (0,5,8),true,(167873/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[303, 58, 333, 49, 359, 7, 358],⟨areaIndex (0,1,7),true,(29871/250000)⟩⟩, .regular ⟨.polynomial 25,[331, 3],⟨areaIndex (2,3,5),true,(180253/250000)⟩⟩,
   .regular ⟨.polynomial 27,[10, 2, 327],⟨areaIndex (0,3,5),true,(42469/100000)⟩⟩, .regular ⟨.polynomial 28,[356, 351, 6],⟨areaIndex (0,3,9),true,(85363/250000)⟩⟩,
   .regular ⟨.polynomial 33,[8, 329, 1, 336, 281],⟨areaIndex (0,5,8),true,(41969/250000)⟩⟩, .regular ⟨.polynomial 14,[253, 338, 27, 9, 358, 69, 282],⟨areaIndex (0,4,7),true,(131577/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[254, 338, 333, 10, 356, 4, 309],⟨areaIndex (0,3,8),true,(163821/1000000)⟩⟩, .regular ⟨.polynomial 19,[6, 1, 348],⟨areaIndex (0,1,4),true,(344061/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[1, 3, 333],⟨areaIndex (0,3,5),true,(424697/1000000)⟩⟩, .regular ⟨.polynomial 36,[359, 4, 98],⟨areaIndex (0,4,5),true,(363187/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(363187/1000000)⟩, ⟨areaIndex (0,3,5),true,(424697/1000000)⟩, ⟨areaIndex (0,1,4),true,(344061/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(163821/1000000)⟩, ⟨areaIndex (0,4,7),true,(131577/1000000)⟩, ⟨areaIndex (0,5,8),true,(41969/250000)⟩,
   ⟨areaIndex (0,3,9),true,(85363/250000)⟩, ⟨areaIndex (0,3,5),true,(42469/100000)⟩, ⟨areaIndex (2,3,5),true,(180253/250000)⟩,
   ⟨areaIndex (0,1,7),true,(29871/250000)⟩, ⟨areaIndex (0,5,8),true,(167873/1000000)⟩, ⟨areaIndex (2,3,8),true,(82203/250000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 23,[0],⟨areaIndex (0,2,5),true,(363187/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[314, 69, 344, 60, 367, 0],⟨areaIndex (0,2,7),true,(32901/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[315, 101, 344, 68, 371, 4, 370],⟨areaIndex (0,1,8),true,(34491/200000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(34491/200000)⟩, ⟨areaIndex (0,2,7),true,(32901/200000)⟩, ⟨areaIndex (0,2,5),true,(363187/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,8),true,(34491/200000)⟩, ⟨areaIndex (0,2,5),true,(363187/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(32901/200000)⟩, ⟨areaIndex (0,3,5),true,(424697/1000000)⟩, ⟨areaIndex (0,3,9),true,(85363/250000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(152637/500000)⟩, ⟨areaIndex (1,4,8),true,(152481/500000)⟩,
   ⟨areaIndex (1,5,7),true,(217131/1000000)⟩, ⟨areaIndex (2,3,5),true,(180253/250000)⟩, ⟨areaIndex (2,4,7),true,(221601/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(483577/1000000)⟩, ⟨areaIndex (4,5,7),true,(314273/1000000)⟩, ⟨areaIndex (4,5,8),true,(102311/1000000)⟩]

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
  have hsub : exported.all (state26.contains) = true := by decide +kernel
  intro e he
  exact hb27 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmppppmppStage0
