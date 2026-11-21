module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage SE_FH/rmpppmpm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEFH.RmpppmpmStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(341761/500000)), ((21139/200000),(589857/1000000)), ((93/250),(881577/1000000)), ((83193/200000),(907/1000)), ((79249/250000),(881577/1000000)), ((436341/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((421369/1000000),(907/1000)), ((119863/1000000),(793217/1000000)), ((21133/200000),(645551/1000000)), ((10339/31250),(907/1000)), ((71/100),(1)), ((119863/1000000),(288731/500000))]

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
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true,
   Bracket.fact (5,7,9) false, Bracket.fact (5,8,9) false, Bracket.fact (0,2,7) true,
   Bracket.fact (0,7,9) false, Bracket.fact (1,7,9) false, Bracket.fact (1,5,7) false,
   Bracket.fact (0,2,8) true, Bracket.fact (0,8,9) false, Bracket.fact (1,8,9) false,
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true,
   Bracket.fact (0,4,8) true, Bracket.fact (1,3,7) true, Bracket.fact (2,4,7) false,
   Bracket.fact (3,5,8) true, Bracket.fact (4,7,9) false, Bracket.fact (0,4,7) false,
   Bracket.fact (1,3,8) true, Bracket.fact (1,4,8) true, Bracket.fact (2,4,8) true,
   Bracket.fact (4,8,9) true, Bracket.fact (3,5,7) true, Bracket.fact (1,4,7) false]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(421329362903/500000000000)⟩, ⟨areaIndex (3,5,9),false,(814107/1000000)⟩, ⟨areaIndex (3,4,9),false,(141146929887/250000000000)⟩,
   ⟨areaIndex (2,3,9),false,(123580509/250000000)⟩, ⟨areaIndex (2,3,5),false,(241351/250000)⟩, ⟨areaIndex (2,3,4),false,(169472157/250000000)⟩,
   ⟨areaIndex (1,5,9),false,(95533984609/100000000000)⟩, ⟨areaIndex (1,4,5),false,(881577/1000000)⟩, ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩,
   ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,4,5),false,(775908536049/1000000000000)⟩,
   ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,2,3),false,(440267532403/500000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩,
   ⟨areaIndex (4,5,9),true,(279/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(347/500)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(279/1000)⟩, ⟨areaIndex (3,4,9),true,(279/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,9),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(79249/250000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (1,5,9),true,(61562673177/500000000000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩,
   ⟨areaIndex (1,3,4),true,(279/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,5),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(279/1000)⟩,
   ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩,
   ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,8),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩,
   ⟨areaIndex (0,2,4),true,(41800444489/125000000000)⟩, ⟨areaIndex (0,2,3),true,(279/1000)⟩, ⟨areaIndex (0,1,9),true,(93/1000)⟩,
   ⟨areaIndex (0,1,8),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(279/1000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (421329362903/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (814107/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,9) true false
      [((1),[4, 13]), ((-1),[3, 4]), ((-1),[13]), ((-1),[12]), ((1),[]), ((1),[3, 12])] (141146929887/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,9) false false
      [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3])] (123580509/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (241351/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (169472157/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (95533984609/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cap_seed hs (1,2,3) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.1
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (775908536049/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (440267532403/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (79249/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,5,9) false true
      [((-1),[1, 13]), ((-1),[5, 12]), ((1),[1, 5])] (61562673177/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (41800444489/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (1,3,5) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (3,4,9) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (3,5,9) 7

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨3,0,4,5,9⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨3,1,2,5,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨3,1,5,7,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨5,0,1,3,9⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨5,1,2,3,9⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨7,3,4,5,9⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨9,1,2,3,5⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 0 2 1 3 5 9

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 0 2 3 4 7 9

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 0 4 2 3 5 9

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 0 8 1 3 4 5

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 0 8 1 3 5 9

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 0 8 3 4 5 9

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 1 3 4 5 7 9

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 2 3 4 5 7 9

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 3 5 0 2 4 8

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .six 3 5 1 2 4 9

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .six 4 7 1 3 5 9

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .six 4 7 2 3 5 9

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .six 4 8 0 1 3 5

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .six 4 8 0 3 5 9

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .six 4 9 0 1 3 7

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .six 4 9 1 3 5 7

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .six 4 9 2 3 5 7

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .six 5 8 1 3 4 7

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .six 5 8 3 4 7 9

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .six 7 8 1 3 5 9

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .six 7 9 0 2 3 4

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .affine (0,1,3,7)

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .affine (0,2,3,7)

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .affine (0,3,5,8)

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .affine (0,3,7,9)

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .affine (1,3,4,7)

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .affine (1,3,7,8)

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .affine (1,4,5,8)

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .affine (2,3,4,7)

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .affine (2,3,5,9)

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .affine (2,4,5,8)

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .affine (3,4,7,9)

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .affine (3,5,8,9)

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .affine (4,5,8,9)

def clause46 : Clause := [(relation46.index facts false).getD []]

def terms47 : SignedPoly := [((1),[(1,3,8),(3,8,9)]), ((-1023/1000),[(1,3,8)]), ((-1023/1000),[(1,8,9)])]

def clause47 : Clause := [(terms47.index facts).getD []]

theorem clause47_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause47).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms47 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 8) (b := 1) (c := 2) (d := 9) (e := 3) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms47,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms48 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause48 : Clause := [(terms48.index facts).getD []]

theorem clause48_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause48).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms48 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms48,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms49 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause49 : Clause := [(terms49.index facts).getD []]

theorem clause49_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause49).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms49 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms49,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms50 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause50 : Clause := [(terms50.index facts).getD []]

theorem clause50_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause50).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms50 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms50,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms51 : SignedPoly := [((1),[(1,5,9),(1,7,9)]), ((1156/625),[(1,5,9)]), ((-1156/625),[(1,5,7)])]

def clause51 : Clause := [(terms51.index facts).getD []]

theorem clause51_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause51).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms51 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 9) (b := 7)
        (c := 4) (d := 5) (e := 1) (by decide +kernel)
      have he0 := UpperPairSidePair.cost_seed S.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (4,7,9) false hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((38/125) : ℝ)^2 ≤ sarea (W 9) (W 7) (W 4) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (4,5,7) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((66/125) : ℝ)^2 ≤ sarea (W 7) (W 4) (W 5) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := UpperPairSidePair.cost_seed S.domain hs (1,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (1,4,5) true hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((66/125) : ℝ)^2 ≤ sarea (W 4) (W 5) (W 1) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (38/125)) (v := (66/125))
        (w := (66/125)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms51,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms52 : SignedPoly := [((1),[(2,5,9),(2,7,9)]), ((77841/40000),[(2,5,9)]), ((-77841/40000),[(2,5,7)])]

def clause52 : Clause := [(terms52.index facts).getD []]

theorem clause52_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause52).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms52 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 9) (b := 7)
        (c := 4) (d := 5) (e := 2) (by decide +kernel)
      have he0 := UpperPairSidePair.cost_seed S.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (4,7,9) false hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((38/125) : ℝ)^2 ≤ sarea (W 9) (W 7) (W 4) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (4,5,7) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((66/125) : ℝ)^2 ≤ sarea (W 7) (W 4) (W 5) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := box_seed hbox hs (2,4,5) true true
          [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (79249/250000) (by decide) (by decide +kernel) (by decide +kernel)
          (by
            norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
            all_goals ring)
          (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (2,4,5) true hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((563/1000) : ℝ)^2 ≤ sarea (W 4) (W 5) (W 2) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (38/125)) (v := (66/125))
        (w := (563/1000)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms52,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms53 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((-1),[(1,7,8)]), ((-1),[(5,7,8)])]

def clause53 : Clause := [(terms53.index facts).getD []]

theorem clause53_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause53).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms53 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms53,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms54 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((-1),[(2,7,8)]), ((-1),[(5,7,8)])]

def clause54 : Clause := [(terms54.index facts).getD []]

theorem clause54_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause54).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms54 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms54,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms55 : SignedPoly := [((-10137/20000),[]), ((1),[(3,5,9)]), ((-1),[(5,7,8)]), ((-1),[(7,8,9)])]

def clause55 : Clause := [(terms55.index facts).getD []]

theorem clause55_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause55).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms55 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 9 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms55,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation56 : Relation := .fan (0,1,3) 7

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .fan (0,2,3) 7

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .fan (0,3,5) 8

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .fan (0,4,5) 8

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .fan (1,4,5) 8

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .fan (3,5,7) 8

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .fan (4,5,7) 8

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .fan (4,5,9) 8

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .plucker ⟨1,0,3,4,5⟩

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .plucker ⟨2,0,1,3,5⟩

def clause65 : Clause := [(relation65.index facts false).getD []]

def relation66 : Relation := .plucker ⟨3,0,2,5,9⟩

def clause66 : Clause := [(relation66.index facts false).getD []]

def relation67 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause67 : Clause := [(relation67.index facts false).getD []]

def relation68 : Relation := .plucker ⟨4,0,2,3,5⟩

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .plucker ⟨5,0,2,3,4⟩

def clause69 : Clause := [(relation69.index facts false).getD []]

def relation70 : Relation := .plucker ⟨5,0,2,3,9⟩

def clause70 : Clause := [(relation70.index facts true).getD []]

def relation71 : Relation := .plucker ⟨5,0,3,7,8⟩

def clause71 : Clause := [(relation71.index facts false).getD []]

def relation72 : Relation := .plucker ⟨5,1,3,7,8⟩

def clause72 : Clause := [(relation72.index facts false).getD []]

def relation73 : Relation := .plucker ⟨5,3,7,8,9⟩

def clause73 : Clause := [(relation73.index facts true).getD []]

def relation74 : Relation := .six 2 4 3 5 7 8

def clause74 : Clause := [(relation74.index facts false).getD []]

def relation75 : Relation := .six 2 5 0 3 4 8

def clause75 : Clause := [(relation75.index facts true).getD []]

def relation76 : Relation := .six 2 7 1 4 5 9

def clause76 : Clause := [(relation76.index facts true).getD []]

def relation77 : Relation := .six 4 8 0 2 3 5

def clause77 : Clause := [(relation77.index facts true).getD []]

def relation78 : Relation := .six 7 9 0 2 3 5

def clause78 : Clause := [(relation78.index facts true).getD []]

def relation79 : Relation := .affine (0,4,5,8)

def clause79 : Clause := [(relation79.index facts true).getD []]

def relation80 : Relation := .affine (3,5,7,8)

def clause80 : Clause := [(relation80.index facts true).getD []]

def terms81 : SignedPoly := [((1),[(1,3,4),(3,4,8)]), ((-20164/15625),[(1,3,4)]), ((20164/15625),[(1,3,8)])]

def clause81 : Clause := [(terms81.index facts).getD []]

theorem clause81_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause81).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms81 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 4) (b := 8)
        (c := 0) (d := 1) (e := 3) (by decide +kernel)
      have he0 := UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (0,4,8) true hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((38/125) : ℝ)^2 ≤ sarea (W 4) (W 8) (W 0) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (0,1,8) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((38/125) : ℝ)^2 ≤ sarea (W 8) (W 0) (W 1) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (0,1,3) true hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((66/125) : ℝ)^2 ≤ sarea (W 0) (W 1) (W 3) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (38/125)) (v := (38/125))
        (w := (66/125)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms81,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation82 : Relation := .fan (0,3,9) 7

def clause82 : Clause := [(relation82.index facts false).getD []]

def relation83 : Relation := .fan (2,3,4) 7

def clause83 : Clause := [(relation83.index facts true).getD []]

def relation84 : Relation := .plucker ⟨7,2,4,5,9⟩

def clause84 : Clause := [(relation84.index facts false).getD []]

def relation85 : Relation := .plucker ⟨8,0,2,4,5⟩

def clause85 : Clause := [(relation85.index facts false).getD []]

def relation86 : Relation := .plucker ⟨9,2,4,5,7⟩

def clause86 : Clause := [(relation86.index facts true).getD []]

def relation87 : Relation := .six 3 5 2 4 7 9

def clause87 : Clause := [(relation87.index facts false).getD []]

def relation88 : Relation := .six 5 7 1 2 3 9

def clause88 : Clause := [(relation88.index facts true).getD []]

def relation89 : Relation := .affine (1,3,4,8)

def clause89 : Clause := [(relation89.index facts false).getD []]

def relation90 : Relation := .affine (2,3,5,7)

def clause90 : Clause := [(relation90.index facts true).getD []]

def relation91 : Relation := .affine (2,5,7,9)

def clause91 : Clause := [(relation91.index facts false).getD []]

def relation92 : Relation := .affine (3,5,7,9)

def clause92 : Clause := [(relation92.index facts false).getD []]

def terms93 : SignedPoly := [((1),[(1,5,7),(5,7,9)]), ((1023/1000),[(1,5,7)]), ((-1023/1000),[(1,5,9)])]

def clause93 : Clause := [(terms93.index facts).getD []]

theorem clause93_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause93).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms93 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 1) (c := 2) (d := 9) (e := 7) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms93,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms94 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause94 : Clause := [(terms94.index facts).getD []]

theorem clause94_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause94).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms94 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms94,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation95 : Relation := .fan (2,3,5) 7

def clause95 : Clause := [(relation95.index facts true).getD []]

def relation96 : Relation := .plucker ⟨1,2,3,5,9⟩

def clause96 : Clause := [(relation96.index facts false).getD []]

def relation97 : Relation := .plucker ⟨7,2,3,4,5⟩

def clause97 : Clause := [(relation97.index facts false).getD []]

def relation98 : Relation := .plucker ⟨7,2,3,4,9⟩

def clause98 : Clause := [(relation98.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90, clause91, clause92, clause93, clause94, clause95, clause96, clause97, clause98]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   clause47_holds S hs,
   clause48_holds S hs,
   clause49_holds S hs,
   clause50_holds S hs,
   clause51_holds S hs,
   clause52_holds S hbox hs,
   clause53_holds S hs,
   clause54_holds S hs,
   clause55_holds S hs,
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 true (by decide) (by decide +kernel),
   clause81_holds S hs,
   UpperPairSidePair.equation_clause hs relation82 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation86 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation87 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation88 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation89 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation90 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation91 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation92 false (by decide) (by decide +kernel),
   clause93_holds S hs,
   clause94_holds S hs,
   UpperPairSidePair.equation_clause hs relation95 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation96 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation97 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation98 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[9, 37, 25],⟨areaIndex (1,5,7),false,(618171/1000000)⟩⟩, .regular ⟨.polynomial 1,[3, 22, 18],⟨areaIndex (3,4,7),false,(94647/250000)⟩⟩,
   .regular ⟨.polynomial 2,[3, 23, 17],⟨areaIndex (3,5,7),false,(628107/1000000)⟩⟩, .regular ⟨.polynomial 2,[4, 28, 24],⟨areaIndex (5,7,9),false,(442107/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[46, 37, 44, 39, 14],⟨areaIndex (2,5,9),true,(52731/500000)⟩⟩, .regular ⟨.polynomial 4,[40, 36, 39, 37, 10],⟨areaIndex (2,5,7),true,(138699/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[56, 32, 54, 34, 7],⟨areaIndex (0,3,4),true,(63743/500000)⟩⟩, .regular ⟨.polynomial 6,[51, 30, 45, 40, 11],⟨areaIndex (1,3,9),true,(133709/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[45, 31, 0, 33, 17],⟨areaIndex (3,7,9),true,(102857/1000000)⟩⟩, .regular ⟨.polynomial 8,[67, 32, 59, 45, 18],⟨areaIndex (0,5,9),true,(799/8000)⟩⟩,
   .regular ⟨.polynomial 9,[52, 33, 48, 5, 14],⟨areaIndex (1,5,9),true,(35667/250000)⟩⟩, .regular ⟨.polynomial 10,[46, 27, 5, 35, 8],⟨areaIndex (2,5,8),true,(30823/250000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(30823/250000)⟩, ⟨areaIndex (1,5,9),true,(35667/250000)⟩, ⟨areaIndex (0,5,9),true,(799/8000)⟩,
   ⟨areaIndex (3,7,9),true,(102857/1000000)⟩, ⟨areaIndex (1,3,9),true,(133709/1000000)⟩, ⟨areaIndex (0,3,4),true,(63743/500000)⟩,
   ⟨areaIndex (2,5,7),true,(138699/1000000)⟩, ⟨areaIndex (2,5,9),true,(52731/500000)⟩, ⟨areaIndex (5,7,9),false,(442107/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(628107/1000000)⟩, ⟨areaIndex (3,4,7),false,(94647/250000)⟩, ⟨areaIndex (1,5,7),false,(618171/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[37, 29, 3, 32, 8],⟨areaIndex (3,4,7),true,(123599/1000000)⟩⟩, .regular ⟨.polynomial 12,[53, 36, 2, 46, 21],⟨areaIndex (2,5,9),true,(22107/200000)⟩⟩,
   .regular ⟨.polynomial 13,[52, 65, 37, 74, 6, 67, 27],⟨areaIndex (1,5,9),true,(160719/1000000)⟩⟩, .regular ⟨.polynomial 14,[2, 66, 32, 70, 6, 69, 17],⟨areaIndex (0,2,7),true,(63619/500000)⟩⟩,
   .regular ⟨.polynomial 15,[39, 70, 2, 9, 49, 63, 20],⟨areaIndex (0,4,9),true,(140933/500000)⟩⟩, .regular ⟨.polynomial 16,[56, 62, 45, 74, 55, 63, 24],⟨areaIndex (0,3,8),true,(22491/200000)⟩⟩,
   .regular ⟨.polynomial 17,[41, 75, 3, 0, 10, 63, 27],⟨areaIndex (0,8,9),true,(47997/500000)⟩⟩, .regular ⟨.polynomial 18,[47, 0, 42, 65, 45, 64, 19],⟨areaIndex (0,3,8),true,(117979/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[40, 12, 37, 58, 38, 57, 16],⟨areaIndex (1,3,4),true,(9033/31250)⟩⟩, .regular ⟨.polynomial 20,[41, 54, 38, 56, 39, 55, 26],⟨areaIndex (5,7,9),true,(85881/500000)⟩⟩,
   .regular ⟨.polynomial 21,[76, 46, 68, 57, 74, 50, 34],⟨areaIndex (2,4,8),true,(118493/1000000)⟩⟩, .regular ⟨.polynomial 22,[66, 46, 53, 61, 63, 51, 27],⟨areaIndex (1,4,9),true,(35667/250000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(35667/250000)⟩, ⟨areaIndex (2,4,8),true,(118493/1000000)⟩, ⟨areaIndex (5,7,9),true,(85881/500000)⟩,
   ⟨areaIndex (1,3,4),true,(9033/31250)⟩, ⟨areaIndex (0,3,8),true,(117979/1000000)⟩, ⟨areaIndex (0,8,9),true,(47997/500000)⟩,
   ⟨areaIndex (0,3,8),true,(22491/200000)⟩, ⟨areaIndex (0,4,9),true,(140933/500000)⟩, ⟨areaIndex (0,2,7),true,(63619/500000)⟩,
   ⟨areaIndex (1,5,9),true,(160719/1000000)⟩, ⟨areaIndex (2,5,9),true,(22107/200000)⟩, ⟨areaIndex (3,4,7),true,(123599/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[62, 41, 9, 11, 16, 44, 25],⟨areaIndex (1,4,7),true,(149503/1000000)⟩⟩, .regular ⟨.polynomial 24,[60, 42, 11, 12, 58, 45, 26],⟨areaIndex (2,4,7),true,(31983/250000)⟩⟩,
   .regular ⟨.polynomial 25,[85, 45, 64, 72, 84, 53, 38],⟨areaIndex (1,4,8),true,(112639/1000000)⟩⟩, .regular ⟨.polynomial 26,[50, 73, 17, 54, 75, 46, 39],⟨areaIndex (4,8,9),true,(22673/200000)⟩⟩,
   .regular ⟨.polynomial 27,[87, 45, 65, 11, 77, 4, 30],⟨areaIndex (0,1,7),true,(115887/1000000)⟩⟩, .regular ⟨.polynomial 28,[67, 46, 54, 5, 66, 47, 31],⟨areaIndex (1,5,7),true,(28847/125000)⟩⟩,
   .regular ⟨.polynomial 29,[65, 47, 55, 60, 64, 48, 32],⟨areaIndex (2,5,7),true,(206231/1000000)⟩⟩, .regular ⟨.polynomial 30,[10, 47, 6, 55, 68, 50, 29],⟨areaIndex (1,5,8),true,(130577/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[49, 56, 23, 51, 58, 48, 30],⟨areaIndex (5,8,9),true,(14581/125000)⟩⟩, .regular ⟨.polynomial 32,[71, 47, 18, 55, 25, 49, 34],⟨areaIndex (1,7,8),true,(112913/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[89, 51, 27, 63, 88, 25, 39],⟨areaIndex (0,7,9),true,(21301/200000)⟩⟩, .regular ⟨.polynomial 34,[6, 84, 72],⟨areaIndex (0,1,3),true,(301887/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(301887/1000000)⟩, ⟨areaIndex (0,7,9),true,(21301/200000)⟩, ⟨areaIndex (1,7,8),true,(112913/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(14581/125000)⟩, ⟨areaIndex (1,5,8),true,(130577/1000000)⟩, ⟨areaIndex (2,5,7),true,(206231/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(28847/125000)⟩, ⟨areaIndex (0,1,7),true,(115887/1000000)⟩, ⟨areaIndex (4,8,9),true,(22673/200000)⟩,
   ⟨areaIndex (1,4,8),true,(112639/1000000)⟩, ⟨areaIndex (2,4,7),true,(31983/250000)⟩, ⟨areaIndex (1,4,7),true,(149503/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 35,[20, 85, 70],⟨areaIndex (0,2,3),true,(156619/500000)⟩⟩, .regular ⟨.polynomial 36,[17, 82, 61],⟨areaIndex (0,3,5),true,(303979/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[87, 3, 29],⟨areaIndex (0,3,9),true,(151181/500000)⟩⟩, .regular ⟨.polynomial 38,[76, 14, 26],⟨areaIndex (1,3,4),true,(183051/500000)⟩⟩,
   .regular ⟨.polynomial 39,[77, 6, 62],⟨areaIndex (1,3,8),true,(298913/1000000)⟩⟩, .regular ⟨.polynomial 40,[14, 9, 60],⟨areaIndex (1,4,5),true,(42027/125000)⟩⟩,
   .regular ⟨.polynomial 41,[76, 16, 29],⟨areaIndex (2,3,4),true,(344531/1000000)⟩⟩, .regular ⟨.polynomial 42,[47, 46, 66],⟨areaIndex (2,5,9),false,(765727/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[21, 32, 63],⟨areaIndex (2,4,5),true,(66957/200000)⟩⟩, .regular ⟨.polynomial 44,[32, 36, 62],⟨areaIndex (3,4,9),true,(9983/31250)⟩⟩,
   .regular ⟨.polynomial 45,[70, 47, 13],⟨areaIndex (3,8,9),false,(604459/1000000)⟩⟩, .regular ⟨.polynomial 46,[66, 19, 14],⟨areaIndex (4,5,9),true,(323013/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(323013/1000000)⟩, ⟨areaIndex (3,8,9),false,(604459/1000000)⟩, ⟨areaIndex (3,4,9),true,(9983/31250)⟩,
   ⟨areaIndex (2,4,5),true,(66957/200000)⟩, ⟨areaIndex (2,5,9),false,(765727/1000000)⟩, ⟨areaIndex (2,3,4),true,(344531/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(42027/125000)⟩, ⟨areaIndex (1,3,8),true,(298913/1000000)⟩, ⟨areaIndex (1,3,4),true,(183051/500000)⟩,
   ⟨areaIndex (0,3,9),true,(151181/500000)⟩, ⟨areaIndex (0,3,5),true,(303979/1000000)⟩, ⟨areaIndex (0,2,3),true,(156619/500000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.support 47 ⟨areaIndex (1,3,8), areaIndex (3,8,9), areaIndex (1,8,9), (1023/1000)⟩ [7, 1] ⟨areaIndex (1,8,9),true,(61147/500000)⟩, .regular ⟨.polynomial 48,[96],⟨areaIndex (0,2,5),true,(279/1000)⟩⟩,
   .regular ⟨.polynomial 49,[78],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 50,[8],⟨areaIndex (2,4,5),false,(655469/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[7],⟨areaIndex (2,3,4),false,(133043/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[66, 87, 102, 37, 99, 30, 80],⟨areaIndex (4,7,8),true,(23923/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[65, 73, 99, 100, 18, 14, 92],⟨areaIndex (1,3,8),true,(178291/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[66, 74, 100, 101, 18, 12, 90],⟨areaIndex (2,3,8),true,(181313/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[67, 75, 101, 102, 105, 43, 81],⟨areaIndex (3,7,8),true,(118961/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[68, 76, 102, 103, 18, 11, 80],⟨areaIndex (3,8,9),true,(43919/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[67, 83, 28, 95, 98, 91, 44],⟨areaIndex (2,7,9),true,(47323/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[68, 83, 27, 4, 99, 92, 45],⟨areaIndex (2,8,9),true,(49657/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(49657/500000)⟩, ⟨areaIndex (2,7,9),true,(47323/500000)⟩, ⟨areaIndex (3,8,9),true,(43919/125000)⟩,
   ⟨areaIndex (3,7,8),true,(118961/1000000)⟩, ⟨areaIndex (2,3,8),true,(181313/500000)⟩, ⟨areaIndex (1,3,8),true,(178291/500000)⟩,
   ⟨areaIndex (4,7,8),true,(23923/250000)⟩, ⟨areaIndex (2,3,4),false,(133043/200000)⟩, ⟨areaIndex (2,4,5),false,(655469/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (0,2,5),true,(279/1000)⟩, ⟨areaIndex (1,8,9),true,(61147/500000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[7, 47, 34, 94, 10, 22, 107],⟨areaIndex (0,5,7),true,(283803/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[10, 86, 30, 95, 121, 25, 119],⟨areaIndex (0,1,7),true,(8781/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,5, false⟩,[11, 87, 31, 96, 11],⟨areaIndex (2,5,7),false,(107/200)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[11, 82, 51, 40, 4, 80, 41],⟨areaIndex (7,8,9),true,(107471/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,0,2, false⟩,[66, 81, 55, 51, 27, 118, 115],⟨areaIndex (0,2,7),true,(173257/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,1,5, true⟩,[67, 82, 56, 52, 103, 23, 50],⟨areaIndex (1,5,7),true,(140267/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,1,8, true⟩,[68, 83, 57, 53, 11, 39, 17],⟨areaIndex (1,7,8),true,(30987/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[69, 84, 58, 54, 102, 22, 53],⟨areaIndex (2,5,7),true,(123749/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[70, 85, 59, 55, 12, 45, 8],⟨areaIndex (2,7,8),true,(146181/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,3,5, true⟩,[71, 86, 60, 56, 97, 70],⟨areaIndex (3,5,7),false,(514749/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,5,9, false⟩,[72, 87, 61, 57, 93, 22],⟨areaIndex (5,7,9),true,(173163/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[1, 87, 14, 95, 35, 129, 9],⟨areaIndex (0,1,8),true,(3483/25000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(3483/25000)⟩, ⟨areaIndex (5,7,9),true,(173163/1000000)⟩, ⟨areaIndex (3,5,7),false,(514749/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(146181/1000000)⟩, ⟨areaIndex (2,5,7),true,(123749/500000)⟩, ⟨areaIndex (1,7,8),true,(30987/200000)⟩,
   ⟨areaIndex (1,5,7),true,(140267/500000)⟩, ⟨areaIndex (0,2,7),true,(173257/1000000)⟩, ⟨areaIndex (7,8,9),true,(107471/1000000)⟩,
   ⟨areaIndex (2,5,7),false,(107/200)⟩, ⟨areaIndex (0,1,7),true,(8781/62500)⟩, ⟨areaIndex (0,5,7),true,(283803/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,0,5, true⟩,[2, 88, 15, 96, 34, 11],⟨areaIndex (0,5,8),true,(53097/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[3, 89, 16, 97, 111, 7],⟨areaIndex (1,5,8),true,(176069/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,4, true⟩,[4, 90, 17, 98, 31, 22, 48],⟨areaIndex (2,4,8),false,(333261/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,5,9, false⟩,[5, 91, 18, 99, 98, 4],⟨areaIndex (5,8,9),true,(15667/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,9, true⟩,[77, 5, 67, 101, 84, 82],⟨areaIndex (1,7,9),false,(287233/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,2,9, true⟩,[78, 6, 68, 102, 80, 33],⟨areaIndex (2,7,9),false,(445579/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,3,9, false⟩,[79, 2, 20, 102, 79],⟨areaIndex (3,8,9),false,(564437/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,0,1, false⟩,[0, 15, 70, 22, 43, 7, 135],⟨areaIndex (0,1,7),true,(141213/1000000)⟩⟩,
   .support 51 ⟨areaIndex (1,5,9), areaIndex (1,7,9), areaIndex (1,5,7), (1156/625)⟩ [79, 3] ⟨areaIndex (1,5,9),false,(448333/500000)⟩, .support 52 ⟨areaIndex (2,5,9), areaIndex (2,7,9), areaIndex (2,5,7), (77841/40000)⟩ [18, 3] ⟨areaIndex (2,5,9),false,(173469/250000)⟩,
   .regular ⟨.polynomial 53,[15, 98],⟨areaIndex (1,3,5),true,(150957/200000)⟩⟩, .regular ⟨.polynomial 54,[14, 99],⟨areaIndex (2,3,5),true,(746031/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(746031/1000000)⟩, ⟨areaIndex (1,3,5),true,(150957/200000)⟩, ⟨areaIndex (2,5,9),false,(173469/250000)⟩,
   ⟨areaIndex (1,5,9),false,(448333/500000)⟩, ⟨areaIndex (0,1,7),true,(141213/1000000)⟩, ⟨areaIndex (3,8,9),false,(564437/1000000)⟩,
   ⟨areaIndex (2,7,9),false,(445579/1000000)⟩, ⟨areaIndex (1,7,9),false,(287233/500000)⟩, ⟨areaIndex (5,8,9),true,(15667/100000)⟩,
   ⟨areaIndex (2,4,8),false,(333261/1000000)⟩, ⟨areaIndex (1,5,8),true,(176069/1000000)⟩, ⟨areaIndex (0,5,8),true,(53097/500000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 55,[100, 20],⟨areaIndex (3,5,9),true,(707321/1000000)⟩⟩, .regular ⟨.polynomial 56,[5, 134, 122],⟨areaIndex (0,1,3),true,(327213/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[21, 135, 120],⟨areaIndex (0,2,3),true,(359257/1000000)⟩⟩, .regular ⟨.polynomial 58,[67, 14, 111],⟨areaIndex (0,3,5),true,(317173/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[134, 15, 107],⟨areaIndex (0,4,5),true,(146097/500000)⟩⟩, .regular ⟨.polynomial 60,[62, 15, 108],⟨areaIndex (1,4,5),true,(95427/250000)⟩⟩,
   .regular ⟨.polynomial 61,[114, 33, 106],⟨areaIndex (3,5,7),true,(304961/1000000)⟩⟩, .regular ⟨.polynomial 2,[92, 0, 82],⟨areaIndex (5,7,9),false,(406289/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[111, 38, 108],⟨areaIndex (4,5,7),true,(70423/250000)⟩⟩, .regular ⟨.polynomial 63,[112, 65, 17],⟨areaIndex (4,5,9),true,(72607/200000)⟩⟩,
   .regular ⟨.polynomial 64,[8, 4, 152, 54, 103],⟨areaIndex (0,1,4),true,(6421/40000)⟩⟩, .regular ⟨.polynomial 65,[155, 11, 45, 139, 108],⟨areaIndex (1,2,5),true,(108261/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(108261/1000000)⟩, ⟨areaIndex (0,1,4),true,(6421/40000)⟩, ⟨areaIndex (4,5,9),true,(72607/200000)⟩,
   ⟨areaIndex (4,5,7),true,(70423/250000)⟩, ⟨areaIndex (5,7,9),false,(406289/1000000)⟩, ⟨areaIndex (3,5,7),true,(304961/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(95427/250000)⟩, ⟨areaIndex (0,4,5),true,(146097/500000)⟩, ⟨areaIndex (0,3,5),true,(317173/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(359257/1000000)⟩, ⟨areaIndex (0,1,3),true,(327213/1000000)⟩, ⟨areaIndex (3,5,9),true,(707321/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 3,[0, 129, 136, 12, 14],⟨areaIndex (1,2,3),true,(229/2000)⟩⟩, .regular ⟨.polynomial 3,[1, 130, 137, 13, 107],⟨areaIndex (2,5,9),true,(1431/12500)⟩⟩,
   .regular ⟨.polynomial 66,[11, 13, 10, 131, 47],⟨areaIndex (0,3,9),true,(312687/1000000)⟩⟩, .regular ⟨.polynomial 67,[2, 8, 136, 15, 108],⟨areaIndex (2,3,7),true,(52667/500000)⟩⟩,
   .regular ⟨.polynomial 6,[3, 15, 17, 133, 49],⟨areaIndex (1,3,9),true,(41671/250000)⟩⟩, .regular ⟨.polynomial 7,[138, 16, 0, 10, 110],⟨areaIndex (3,7,9),true,(11777/100000)⟩⟩,
   .regular ⟨.polynomial 68,[156, 130, 13, 59, 50],⟨areaIndex (0,3,4),true,(20103/100000)⟩⟩, .regular ⟨.polynomial 69,[53, 131, 14, 19, 51],⟨areaIndex (0,3,5),true,(372149/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[116, 52, 54, 132, 20],⟨areaIndex (0,4,5),false,(184629/250000)⟩⟩, .regular ⟨.polynomial 70,[55, 20, 1, 7, 54],⟨areaIndex (0,5,9),true,(264549/1000000)⟩⟩,
   .regular ⟨.polynomial 71,[2, 122, 45, 130, 36],⟨areaIndex (0,5,8),true,(118511/1000000)⟩⟩, .regular ⟨.polynomial 9,[11, 22, 24, 9, 56],⟨areaIndex (1,5,9),true,(89847/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,5,9),true,(89847/500000)⟩, ⟨areaIndex (0,5,8),true,(118511/1000000)⟩, ⟨areaIndex (0,5,9),true,(264549/1000000)⟩,
   ⟨areaIndex (0,4,5),false,(184629/250000)⟩, ⟨areaIndex (0,3,5),true,(372149/1000000)⟩, ⟨areaIndex (0,3,4),true,(20103/100000)⟩,
   ⟨areaIndex (3,7,9),true,(11777/100000)⟩, ⟨areaIndex (1,3,9),true,(41671/250000)⟩, ⟨areaIndex (2,3,7),true,(52667/500000)⟩,
   ⟨areaIndex (0,3,9),true,(312687/1000000)⟩, ⟨areaIndex (2,5,9),true,(1431/12500)⟩, ⟨areaIndex (1,2,3),true,(229/2000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 72,[25, 124, 42, 132, 38],⟨areaIndex (1,5,8),true,(187051/1000000)⟩⟩, .regular ⟨.polynomial 10,[25, 125, 41, 133, 39],⟨areaIndex (2,5,8),true,(179501/1000000)⟩⟩,
   .regular ⟨.polynomial 73,[134, 39, 25, 126, 40],⟨areaIndex (5,8,9),true,(159077/1000000)⟩⟩, .regular ⟨.polynomial 11,[20, 128, 9, 18, 19],⟨areaIndex (3,4,7),true,(151459/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[152, 27, 4, 145, 120],⟨areaIndex (2,5,9),true,(58593/500000)⟩⟩, .regular ⟨.polynomial 13,[30, 164, 28, 173, 12, 63, 126],⟨areaIndex (1,5,9),true,(103619/500000)⟩⟩,
   .regular ⟨.polynomial 20,[21, 147, 131, 30, 20, 14, 61],⟨areaIndex (5,7,9),true,(40233/200000)⟩⟩, .regular ⟨.polynomial 74,[24, 92, 131, 72, 139, 89, 63],⟨areaIndex (3,7,8),true,(30541/250000)⟩⟩,
   .regular ⟨.polynomial 75,[13, 6, 143, 66, 162, 32, 64],⟨areaIndex (0,3,8),true,(100243/500000)⟩⟩, .regular ⟨.polynomial 76,[27, 58, 23, 158, 3, 91, 54],⟨areaIndex (1,4,9),true,(18019/100000)⟩⟩,
   .regular ⟨.polynomial 23,[35, 135, 4, 6, 17, 25, 119],⟨areaIndex (1,4,7),true,(182453/1000000)⟩⟩, .regular ⟨.polynomial 24,[35, 136, 6, 7, 152, 26, 120],⟨areaIndex (2,4,7),true,(34801/250000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(34801/250000)⟩, ⟨areaIndex (1,4,7),true,(182453/1000000)⟩, ⟨areaIndex (1,4,9),true,(18019/100000)⟩,
   ⟨areaIndex (0,3,8),true,(100243/500000)⟩, ⟨areaIndex (3,7,8),true,(30541/250000)⟩, ⟨areaIndex (5,7,9),true,(40233/200000)⟩,
   ⟨areaIndex (1,5,9),true,(103619/500000)⟩, ⟨areaIndex (2,5,9),true,(58593/500000)⟩, ⟨areaIndex (3,4,7),true,(151459/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(159077/1000000)⟩, ⟨areaIndex (2,5,8),true,(179501/1000000)⟩, ⟨areaIndex (1,5,8),true,(187051/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 25,[34, 139, 37, 166, 178, 147, 132],⟨areaIndex (1,4,8),true,(31039/250000)⟩⟩, .regular ⟨.polynomial 77,[34, 140, 37, 167, 71, 148, 46],⟨areaIndex (0,3,5),true,(3863/10000)⟩⟩,
   .regular ⟨.polynomial 77,[35, 141, 38, 168, 72, 149, 134],⟨areaIndex (2,4,8),true,(146271/1000000)⟩⟩, .regular ⟨.polynomial 26,[38, 169, 17, 150, 24, 142, 135],⟨areaIndex (4,8,9),true,(135733/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[41, 141, 33, 6, 161, 30, 126],⟨areaIndex (1,5,7),true,(140729/500000)⟩⟩, .regular ⟨.polynomial 78,[38, 10, 3, 66, 75, 23, 74],⟨areaIndex (0,7,9),true,(156217/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[61, 175, 26],⟨areaIndex (0,2,3),true,(371591/1000000)⟩⟩, .regular ⟨.polynomial 36,[10, 20, 151],⟨areaIndex (0,3,5),true,(411997/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[177, 2, 26],⟨areaIndex (0,3,9),true,(366987/1000000)⟩⟩, .regular ⟨.polynomial 79,[175, 22, 148],⟨areaIndex (0,4,5),true,(304511/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[167, 11, 18],⟨areaIndex (1,3,4),true,(13341/31250)⟩⟩, .regular ⟨.polynomial 39,[168, 64, 15],⟨areaIndex (1,3,8),true,(370099/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(370099/1000000)⟩, ⟨areaIndex (1,3,4),true,(13341/31250)⟩, ⟨areaIndex (0,4,5),true,(304511/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(366987/1000000)⟩, ⟨areaIndex (0,3,5),true,(411997/1000000)⟩, ⟨areaIndex (0,2,3),true,(371591/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(156217/1000000)⟩, ⟨areaIndex (1,5,7),true,(140729/500000)⟩, ⟨areaIndex (4,8,9),true,(135733/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(146271/1000000)⟩, ⟨areaIndex (0,3,5),true,(3863/10000)⟩, ⟨areaIndex (1,4,8),true,(31039/250000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 40,[11, 23, 151],⟨areaIndex (1,4,5),true,(404207/1000000)⟩⟩, .regular ⟨.polynomial 41,[33, 13, 21],⟨areaIndex (2,3,4),true,(395997/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[11, 24, 153],⟨areaIndex (2,4,5),true,(104693/250000)⟩⟩, .regular ⟨.polynomial 44,[23, 33, 152],⟨areaIndex (3,4,9),true,(362229/1000000)⟩⟩,
   .regular ⟨.polynomial 80,[160, 20, 152],⟨areaIndex (3,5,7),true,(77041/250000)⟩⟩, .regular ⟨.polynomial 45,[161, 138, 26],⟨areaIndex (3,8,9),false,(56203/100000)⟩⟩,
   .support 47 ⟨areaIndex (1,3,8), areaIndex (3,8,9), areaIndex (1,8,9), (1023/1000)⟩ [6, 0] ⟨areaIndex (1,8,9),true,(10423/62500)⟩, .regular ⟨.polynomial 48,[9],⟨areaIndex (0,2,5),true,(304511/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[56],⟨areaIndex (3,4,5),false,(253969/1000000)⟩⟩, .regular ⟨.polynomial 50,[7],⟨areaIndex (2,4,5),false,(604003/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[7],⟨areaIndex (2,3,4),false,(145307/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[156, 43, 192, 78, 189, 20, 170],⟨areaIndex (4,7,8),true,(49313/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(49313/500000)⟩, ⟨areaIndex (2,3,4),false,(145307/250000)⟩, ⟨areaIndex (2,4,5),false,(604003/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(253969/1000000)⟩, ⟨areaIndex (0,2,5),true,(304511/1000000)⟩, ⟨areaIndex (1,8,9),true,(10423/62500)⟩,
   ⟨areaIndex (3,8,9),false,(56203/100000)⟩, ⟨areaIndex (3,5,7),true,(77041/250000)⟩, ⟨areaIndex (3,4,9),true,(362229/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(104693/250000)⟩, ⟨areaIndex (2,3,4),true,(395997/1000000)⟩, ⟨areaIndex (1,4,5),true,(404207/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[39, 163, 37, 190, 58, 13, 61],⟨areaIndex (1,3,8),true,(79411/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[40, 164, 38, 191, 18, 11, 61],⟨areaIndex (2,3,8),true,(21133/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[41, 165, 39, 192, 195, 34, 9],⟨areaIndex (3,7,8),true,(32369/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[42, 166, 40, 193, 18, 11, 62],⟨areaIndex (3,8,9),true,(101571/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,1,5, false⟩,[157, 11, 23, 185, 157],⟨areaIndex (1,5,7),false,(589007/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,3, false⟩,[158, 12, 24, 186, 52, 65],⟨areaIndex (2,3,7),true,(13213/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[159, 13, 25, 187, 190, 183, 37],⟨areaIndex (2,7,9),true,(95271/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,3,9, true⟩,[160, 14, 26, 188, 50, 66],⟨areaIndex (3,7,9),true,(118309/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[161, 176, 43, 7, 192, 185, 39],⟨areaIndex (2,8,9),true,(51349/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[10, 41, 33, 3, 213, 67, 58],⟨areaIndex (0,1,7),true,(80687/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[11, 42, 34, 4, 14, 26, 24],⟨areaIndex (0,5,7),true,(330253/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[12, 43, 35, 5, 71, 20],⟨areaIndex (2,5,7),true,(254833/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(254833/1000000)⟩, ⟨areaIndex (0,5,7),true,(330253/1000000)⟩, ⟨areaIndex (0,1,7),true,(80687/500000)⟩,
   ⟨areaIndex (2,8,9),true,(51349/500000)⟩, ⟨areaIndex (3,7,9),true,(118309/1000000)⟩, ⟨areaIndex (2,7,9),true,(95271/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(13213/125000)⟩, ⟨areaIndex (1,5,7),false,(589007/1000000)⟩, ⟨areaIndex (3,8,9),true,(101571/250000)⟩,
   ⟨areaIndex (3,7,8),true,(32369/250000)⟩, ⟨areaIndex (2,3,8),true,(21133/50000)⟩, ⟨areaIndex (1,3,8),true,(79411/200000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[13, 44, 36, 6, 13],⟨areaIndex (3,4,7),false,(1051/3125)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[14, 45, 37, 7, 15, 16],⟨areaIndex (4,5,7),false,(102581/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,9, true⟩,[107, 21, 2, 8, 198, 166, 77],⟨areaIndex (1,7,9),false,(506267/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,4, false⟩,[108, 22, 3, 9, 16, 24],⟨areaIndex (2,4,7),false,(267207/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,5, false⟩,[109, 23, 4, 10, 109],⟨areaIndex (2,5,7),false,(123283/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[19, 180, 51, 38, 10, 178, 46],⟨areaIndex (7,8,9),true,(119543/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,1,5, true⟩,[164, 179, 10, 50, 79, 29, 48],⟨areaIndex (1,5,7),true,(67741/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,1,8, true⟩,[165, 180, 11, 51, 18, 42, 24],⟨areaIndex (1,7,8),true,(180539/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[166, 181, 12, 52, 80, 29, 51],⟨areaIndex (2,5,7),true,(283967/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[167, 182, 13, 53, 19, 42, 12],⟨areaIndex (2,7,8),true,(164533/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,3,5, true⟩,[168, 183, 14, 54, 194, 167],⟨areaIndex (3,5,7),false,(244961/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,4, true⟩,[0, 183, 20, 191, 33, 25, 47],⟨areaIndex (2,4,8),false,(273097/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(273097/1000000)⟩, ⟨areaIndex (3,5,7),false,(244961/500000)⟩, ⟨areaIndex (2,7,8),true,(164533/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(283967/1000000)⟩, ⟨areaIndex (1,7,8),true,(180539/1000000)⟩, ⟨areaIndex (1,5,7),true,(67741/200000)⟩,
   ⟨areaIndex (7,8,9),true,(119543/1000000)⟩, ⟨areaIndex (2,5,7),false,(123283/250000)⟩, ⟨areaIndex (2,4,7),false,(267207/1000000)⟩,
   ⟨areaIndex (1,7,9),false,(506267/1000000)⟩, ⟨areaIndex (4,5,7),false,(102581/250000)⟩, ⟨areaIndex (3,4,7),false,(1051/3125)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,5,9, false⟩,[1, 184, 21, 192, 83, 53],⟨areaIndex (5,8,9),true,(86227/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,0,2, false⟩,[170, 54, 17, 32, 42, 29, 220],⟨areaIndex (0,2,7),true,(192577/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,2,9, true⟩,[171, 55, 18, 33, 173, 88],⟨areaIndex (2,7,9),false,(190957/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,0,2, false⟩,[172, 2, 23, 195, 44, 31, 222],⟨areaIndex (0,2,8),true,(25757/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,1,3, true⟩,[173, 3, 24, 196, 181, 71],⟨areaIndex (1,3,8),false,(648267/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, true⟩,[15, 189, 29, 192, 43, 18],⟨areaIndex (0,5,8),true,(143869/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,4, true⟩,[16, 190, 30, 193, 33, 17],⟨areaIndex (3,4,8),false,(2403/10000)⟩⟩, .support 81 ⟨areaIndex (1,3,4), areaIndex (3,4,8), areaIndex (1,3,8), (20164/15625)⟩ [2, 0] ⟨areaIndex (1,3,4),false,(3983/5000)⟩,
   .support 51 ⟨areaIndex (1,5,9), areaIndex (1,7,9), areaIndex (1,5,7), (1156/625)⟩ [27, 17] ⟨areaIndex (1,5,9),false,(810989/1000000)⟩, .support 52 ⟨areaIndex (2,5,9), areaIndex (2,7,9), areaIndex (2,5,7), (77841/40000)⟩ [16, 6] ⟨areaIndex (2,5,9),false,(306771/500000)⟩,
   .regular ⟨.polynomial 53,[14, 194],⟨areaIndex (1,3,5),true,(780389/1000000)⟩⟩, .regular ⟨.polynomial 54,[13, 195],⟨areaIndex (2,3,5),true,(764383/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(764383/1000000)⟩, ⟨areaIndex (1,3,5),true,(780389/1000000)⟩, ⟨areaIndex (2,5,9),false,(306771/500000)⟩,
   ⟨areaIndex (1,5,9),false,(810989/1000000)⟩, ⟨areaIndex (1,3,4),false,(3983/5000)⟩, ⟨areaIndex (3,4,8),false,(2403/10000)⟩,
   ⟨areaIndex (0,5,8),true,(143869/1000000)⟩, ⟨areaIndex (1,3,8),false,(648267/1000000)⟩, ⟨areaIndex (0,2,8),true,(25757/100000)⟩,
   ⟨areaIndex (2,7,9),false,(190957/500000)⟩, ⟨areaIndex (0,2,7),true,(192577/1000000)⟩, ⟨areaIndex (5,8,9),true,(86227/500000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 55,[196, 18],⟨areaIndex (3,5,9),true,(719393/1000000)⟩⟩, .regular ⟨.polynomial 56,[27, 230, 218],⟨areaIndex (0,1,3),true,(173687/500000)⟩⟩,
   .regular ⟨.polynomial 57,[12, 231, 32],⟨areaIndex (0,2,3),true,(391281/1000000)⟩⟩, .regular ⟨.polynomial 82,[232, 57, 31],⟨areaIndex (0,3,9),true,(183763/500000)⟩⟩,
   .regular ⟨.polynomial 59,[230, 10, 203],⟨areaIndex (0,4,5),true,(329869/1000000)⟩⟩, .regular ⟨.polynomial 83,[35, 65, 73],⟨areaIndex (2,3,4),true,(396367/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[210, 39, 202],⟨areaIndex (3,5,7),true,(78869/250000)⟩⟩, .regular ⟨.polynomial 2,[188, 0, 35],⟨areaIndex (5,7,9),false,(190161/500000)⟩⟩,
   .regular ⟨.polynomial 62,[207, 44, 204],⟨areaIndex (4,5,7),true,(142313/500000)⟩⟩, .regular ⟨.polynomial 63,[208, 65, 20],⟨areaIndex (4,5,9),true,(401187/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[250, 10, 50, 93, 203],⟨areaIndex (1,2,5),true,(120329/1000000)⟩⟩, .regular ⟨.polynomial 3,[0, 224, 231, 11, 13],⟨areaIndex (1,2,3),true,(134103/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(134103/1000000)⟩, ⟨areaIndex (1,2,5),true,(120329/1000000)⟩, ⟨areaIndex (4,5,9),true,(401187/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(142313/500000)⟩, ⟨areaIndex (5,7,9),false,(190161/500000)⟩, ⟨areaIndex (3,5,7),true,(78869/250000)⟩,
   ⟨areaIndex (2,3,4),true,(396367/1000000)⟩, ⟨areaIndex (0,4,5),true,(329869/1000000)⟩, ⟨areaIndex (0,3,9),true,(183763/500000)⟩,
   ⟨areaIndex (0,2,3),true,(391281/1000000)⟩, ⟨areaIndex (0,1,3),true,(173687/500000)⟩, ⟨areaIndex (3,5,9),true,(719393/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 3,[1, 225, 232, 12, 202],⟨areaIndex (2,5,9),true,(29639/250000)⟩⟩, .regular ⟨.polynomial 67,[1, 6, 230, 13, 202],⟨areaIndex (2,3,7),true,(114519/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[2, 13, 15, 227, 143],⟨areaIndex (1,3,9),true,(93191/500000)⟩⟩, .regular ⟨.polynomial 7,[232, 14, 0, 8, 204],⟨areaIndex (3,7,9),true,(2539/20000)⟩⟩,
   .regular ⟨.polynomial 69,[56, 224, 11, 16, 54],⟨areaIndex (0,3,5),true,(92869/200000)⟩⟩, .regular ⟨.polynomial 69,[209, 55, 57, 225, 17],⟨areaIndex (0,4,5),false,(329211/500000)⟩⟩,
   .regular ⟨.polynomial 70,[58, 17, 1, 5, 147],⟨areaIndex (0,5,9),true,(15111/50000)⟩⟩, .regular ⟨.polynomial 72,[20, 215, 36, 223, 32],⟨areaIndex (1,5,8),true,(212433/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[20, 216, 35, 224, 33],⟨areaIndex (2,5,8),true,(49751/250000)⟩⟩, .regular ⟨.polynomial 84,[36, 218, 50, 12, 13],⟨areaIndex (2,4,7),true,(140737/1000000)⟩⟩,
   .regular ⟨.polynomial 84,[42, 14, 37, 219, 13],⟨areaIndex (2,7,9),false,(132131/500000)⟩⟩, .regular ⟨.polynomial 11,[16, 220, 7, 14, 15],⟨areaIndex (3,4,7),true,(3443/20000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(3443/20000)⟩, ⟨areaIndex (2,7,9),false,(132131/500000)⟩, ⟨areaIndex (2,4,7),true,(140737/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(49751/250000)⟩, ⟨areaIndex (1,5,8),true,(212433/1000000)⟩, ⟨areaIndex (0,5,9),true,(15111/50000)⟩,
   ⟨areaIndex (0,4,5),false,(329211/500000)⟩, ⟨areaIndex (0,3,5),true,(92869/200000)⟩, ⟨areaIndex (3,7,9),true,(2539/20000)⟩,
   ⟨areaIndex (1,3,9),true,(93191/500000)⟩, ⟨areaIndex (2,3,7),true,(114519/1000000)⟩, ⟨areaIndex (2,5,9),true,(29639/250000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 85,[32, 223, 250, 3, 36],⟨areaIndex (0,5,8),true,(3887/25000)⟩⟩, .regular ⟨.polynomial 12,[245, 24, 91, 238, 213],⟨areaIndex (2,5,9),true,(6121/50000)⟩⟩,
   .regular ⟨.polynomial 86,[0, 223, 55, 16, 18],⟨areaIndex (2,4,9),true,(130433/1000000)⟩⟩, .regular ⟨.polynomial 13,[28, 258, 26, 267, 12, 67, 220],⟨areaIndex (1,5,9),true,(111429/500000)⟩⟩,
   .regular ⟨.polynomial 19,[20, 32, 225, 29, 18, 245, 19],⟨areaIndex (1,3,9),false,(678357/1000000)⟩⟩, .regular ⟨.polynomial 20,[20, 242, 226, 29, 19, 15, 66],⟨areaIndex (5,7,9),true,(246893/1000000)⟩⟩,
   .regular ⟨.polynomial 74,[23, 87, 226, 24, 234, 8, 68],⟨areaIndex (3,7,8),true,(159097/1000000)⟩⟩, .regular ⟨.polynomial 87,[228, 31, 60, 239, 4, 24, 212],⟨areaIndex (2,4,7),true,(148747/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[33, 229, 4, 8, 17, 23, 213],⟨areaIndex (1,4,7),true,(40287/200000)⟩⟩, .regular ⟨.polynomial 25,[31, 232, 34, 259, 271, 240, 225],⟨areaIndex (1,4,8),true,(4031/31250)⟩⟩,
   .regular ⟨.polynomial 77,[31, 233, 34, 260, 74, 241, 46],⟨areaIndex (0,3,5),true,(99449/200000)⟩⟩, .regular ⟨.polynomial 77,[32, 234, 35, 261, 75, 242, 227],⟨areaIndex (2,4,8),true,(154289/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(154289/1000000)⟩, ⟨areaIndex (0,3,5),true,(99449/200000)⟩, ⟨areaIndex (1,4,8),true,(4031/31250)⟩,
   ⟨areaIndex (1,4,7),true,(40287/200000)⟩, ⟨areaIndex (2,4,7),true,(148747/1000000)⟩, ⟨areaIndex (3,7,8),true,(159097/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(246893/1000000)⟩, ⟨areaIndex (1,3,9),false,(678357/1000000)⟩, ⟨areaIndex (1,5,9),true,(111429/500000)⟩,
   ⟨areaIndex (2,4,9),true,(130433/1000000)⟩, ⟨areaIndex (2,5,9),true,(6121/50000)⟩, ⟨areaIndex (0,5,8),true,(3887/25000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 26,[35, 262, 17, 243, 32, 235, 228],⟨areaIndex (4,8,9),true,(146783/1000000)⟩⟩, .regular ⟨.polynomial 88,[25, 7, 250, 54, 257, 30, 56],⟨areaIndex (1,3,9),true,(11907/62500)⟩⟩,
   .regular ⟨.polynomial 78,[35, 8, 3, 67, 78, 22, 167],⟨areaIndex (0,7,9),true,(201361/1000000)⟩⟩, .regular ⟨.polynomial 37,[268, 0, 23],⟨areaIndex (0,3,9),true,(421311/1000000)⟩⟩,
   .regular ⟨.polynomial 79,[266, 15, 239],⟨areaIndex (0,4,5),true,(8537/25000)⟩⟩, .regular ⟨.polynomial 89,[48, 7, 46],⟨areaIndex (1,3,4),false,(30383/40000)⟩⟩,
   .regular ⟨.polynomial 40,[8, 22, 241],⟨areaIndex (1,4,5),true,(17377/40000)⟩⟩, .regular ⟨.polynomial 41,[29, 11, 19],⟨areaIndex (2,3,4),true,(54427/125000)⟩⟩,
   .regular ⟨.polynomial 90,[173, 30, 37],⟨areaIndex (2,5,7),false,(95401/200000)⟩⟩, .regular ⟨.polynomial 43,[9, 24, 244],⟨areaIndex (2,4,5),true,(446293/1000000)⟩⟩,
   .regular ⟨.polynomial 91,[1, 23, 16],⟨areaIndex (2,5,9),false,(247187/500000)⟩⟩, .regular ⟨.polynomial 44,[23, 31, 244],⟨areaIndex (3,4,9),true,(3921/10000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (3,4,9),true,(3921/10000)⟩, ⟨areaIndex (2,5,9),false,(247187/500000)⟩, ⟨areaIndex (2,4,5),true,(446293/1000000)⟩,
   ⟨areaIndex (2,5,7),false,(95401/200000)⟩, ⟨areaIndex (2,3,4),true,(54427/125000)⟩, ⟨areaIndex (1,4,5),true,(17377/40000)⟩,
   ⟨areaIndex (1,3,4),false,(30383/40000)⟩, ⟨areaIndex (0,4,5),true,(8537/25000)⟩, ⟨areaIndex (0,3,9),true,(421311/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(201361/1000000)⟩, ⟨areaIndex (1,3,9),true,(11907/62500)⟩, ⟨areaIndex (4,8,9),true,(146783/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 80,[252, 17, 244],⟨areaIndex (3,5,7),true,(345097/1000000)⟩⟩, .regular ⟨.polynomial 92,[230, 33, 19],⟨areaIndex (3,5,7),false,(55033/125000)⟩⟩,
   .regular ⟨.polynomial 92,[1, 231, 34],⟨areaIndex (5,7,9),false,(17103/50000)⟩⟩, .support 93 ⟨areaIndex (1,5,7), areaIndex (5,7,9), areaIndex (1,5,9), (1023/1000)⟩ [68, 0] ⟨areaIndex (1,5,9),true,(56363/250000)⟩,
   .regular ⟨.polynomial 94,[40],⟨areaIndex (1,2,5),true,(134103/1000000)⟩⟩, .regular ⟨.polynomial 48,[12],⟨areaIndex (0,2,5),true,(8537/25000)⟩⟩,
   .regular ⟨.polynomial 50,[10],⟨areaIndex (2,4,5),false,(70573/125000)⟩⟩, .regular ⟨.polynomial 50,[9],⟨areaIndex (2,3,4),false,(553707/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[38, 255, 31, 282, 16, 8, 55],⟨areaIndex (3,8,9),true,(88491/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[15, 33, 24, 274, 277, 270, 30],⟨areaIndex (2,7,9),true,(97583/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,1,5, false⟩,[247, 9, 75, 275, 247],⟨areaIndex (1,5,7),false,(276037/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,3, false⟩,[248, 10, 76, 276, 47, 59],⟨areaIndex (2,3,7),true,(118531/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(118531/1000000)⟩, ⟨areaIndex (1,5,7),false,(276037/500000)⟩, ⟨areaIndex (2,7,9),true,(97583/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(88491/200000)⟩, ⟨areaIndex (2,3,4),false,(553707/1000000)⟩, ⟨areaIndex (2,4,5),false,(70573/125000)⟩,
   ⟨areaIndex (0,2,5),true,(8537/25000)⟩, ⟨areaIndex (1,2,5),true,(134103/1000000)⟩, ⟨areaIndex (1,5,9),true,(56363/250000)⟩,
   ⟨areaIndex (5,7,9),false,(17103/50000)⟩, ⟨areaIndex (3,5,7),false,(55033/125000)⟩, ⟨areaIndex (3,5,7),true,(345097/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 7,3,9, true⟩,[249, 11, 77, 277, 22, 59],⟨areaIndex (3,7,9),true,(26793/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[5, 37, 29, 1, 8, 62, 18],⟨areaIndex (1,5,7),true,(372009/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[6, 38, 30, 2, 62, 16],⟨areaIndex (2,5,7),true,(300879/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,9, true⟩,[192, 14, 0, 3, 283, 34, 66],⟨areaIndex (1,7,9),false,(1322/3125)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,4, false⟩,[193, 15, 1, 4, 8, 18],⟨areaIndex (2,4,7),false,(212347/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,5, false⟩,[194, 16, 2, 5, 194],⟨areaIndex (2,5,7),false,(110843/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, false⟩,[195, 17, 3, 6, 22, 274],⟨areaIndex (3,4,7),true,(177821/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,4,7, true⟩,[12, 266, 46, 31, 35, 58],⟨areaIndex (4,7,8),true,(25571/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[13, 267, 47, 32, 10, 265, 38],⟨areaIndex (7,8,9),true,(13581/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[251, 266, 8, 2, 69, 23, 43],⟨areaIndex (2,5,7),true,(305013/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[20, 266, 39, 274, 71, 8],⟨areaIndex (1,5,8),true,(60857/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[21, 267, 40, 275, 71, 1],⟨areaIndex (2,5,8),true,(45179/200000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(45179/200000)⟩, ⟨areaIndex (1,5,8),true,(60857/250000)⟩, ⟨areaIndex (2,5,7),true,(305013/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(13581/100000)⟩, ⟨areaIndex (4,7,8),true,(25571/250000)⟩, ⟨areaIndex (3,4,7),true,(177821/1000000)⟩,
   ⟨areaIndex (2,5,7),false,(110843/250000)⟩, ⟨areaIndex (2,4,7),false,(212347/1000000)⟩, ⟨areaIndex (1,7,9),false,(1322/3125)⟩,
   ⟨areaIndex (2,5,7),true,(300879/1000000)⟩, ⟨areaIndex (1,5,7),true,(372009/1000000)⟩, ⟨areaIndex (3,7,9),true,(26793/200000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,5,9, false⟩,[22, 268, 41, 276, 71, 42],⟨areaIndex (5,8,9),true,(40823/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,5,9, true⟩,[254, 43, 12, 24, 254],⟨areaIndex (5,7,9),false,(67009/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,3,9, false⟩,[255, 1, 17, 278, 255],⟨areaIndex (3,8,9),false,(8078/15625)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,1,5, true⟩,[0, 6, 14, 44, 76, 4, 23],⟨areaIndex (1,5,7),true,(375887/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,2,5, true⟩,[1, 7, 15, 45, 76, 4, 50],⟨areaIndex (2,5,7),true,(317871/1000000)⟩⟩, .support 51 ⟨areaIndex (1,5,9), areaIndex (1,7,9), areaIndex (1,5,7), (1156/625)⟩ [18, 13] ⟨areaIndex (1,5,9),false,(71579/100000)⟩,
   .regular ⟨.polynomial 0,[295, 2, 29],⟨areaIndex (1,3,5),true,(25437/31250)⟩⟩, .regular ⟨.polynomial 95,[19, 2, 30],⟨areaIndex (2,3,5),true,(781499/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[279, 12, 276],⟨areaIndex (4,5,7),true,(72071/250000)⟩⟩, .regular ⟨.polynomial 63,[280, 44, 8],⟨areaIndex (4,5,9),true,(221949/500000)⟩⟩,
   .regular ⟨.polynomial 96,[29, 44, 302, 3, 4],⟨areaIndex (1,2,3),true,(2829/20000)⟩⟩, .regular ⟨.polynomial 65,[323, 3, 29, 0, 276],⟨areaIndex (1,2,5),true,(27479/200000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(27479/200000)⟩, ⟨areaIndex (1,2,3),true,(2829/20000)⟩, ⟨areaIndex (4,5,9),true,(221949/500000)⟩,
   ⟨areaIndex (4,5,7),true,(72071/250000)⟩, ⟨areaIndex (2,3,5),true,(781499/1000000)⟩, ⟨areaIndex (1,3,5),true,(25437/31250)⟩,
   ⟨areaIndex (1,5,9),false,(71579/100000)⟩, ⟨areaIndex (2,5,7),true,(317871/1000000)⟩, ⟨areaIndex (1,5,7),true,(375887/1000000)⟩,
   ⟨areaIndex (3,8,9),false,(8078/15625)⟩, ⟨areaIndex (5,7,9),false,(67009/200000)⟩, ⟨areaIndex (5,8,9),true,(40823/200000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 3,[0, 297, 304, 4, 37],⟨areaIndex (1,2,3),true,(172859/1000000)⟩⟩, .regular ⟨.polynomial 67,[0, 36, 302, 5, 274],⟨areaIndex (2,3,7),true,(66823/500000)⟩⟩,
   .regular ⟨.polynomial 97,[0, 5, 54, 37, 20],⟨areaIndex (3,4,7),true,(101337/500000)⟩⟩, .regular ⟨.polynomial 98,[1, 284, 29, 0, 22],⟨areaIndex (3,7,9),true,(151669/1000000)⟩⟩,
   .regular ⟨.polynomial 84,[11, 285, 30, 7, 14],⟨areaIndex (2,4,7),true,(43049/250000)⟩⟩, .regular ⟨.polynomial 20,[8, 302, 286, 9, 7, 3, 33],⟨areaIndex (5,7,9),true,(286821/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[9, 303, 287, 10, 8, 4, 16],⟨areaIndex (2,3,4),true,(47401/100000)⟩⟩, .regular ⟨.polynomial 74,[42, 55, 287, 0, 295, 2, 36],⟨areaIndex (3,7,8),true,(12547/62500)⟩⟩,
   .regular ⟨.polynomial 80,[296, 0, 288],⟨areaIndex (3,5,7),true,(6043/15625)⟩⟩, .regular ⟨.polynomial 92,[274, 5, 3],⟨areaIndex (3,5,7),false,(375617/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(375617/1000000)⟩, ⟨areaIndex (3,5,7),true,(6043/15625)⟩, ⟨areaIndex (3,7,8),true,(12547/62500)⟩,
   ⟨areaIndex (2,3,4),true,(47401/100000)⟩, ⟨areaIndex (5,7,9),true,(286821/1000000)⟩, ⟨areaIndex (2,4,7),true,(43049/250000)⟩,
   ⟨areaIndex (3,7,9),true,(151669/1000000)⟩, ⟨areaIndex (3,4,7),true,(101337/500000)⟩, ⟨areaIndex (2,3,7),true,(66823/500000)⟩,
   ⟨areaIndex (1,2,3),true,(172859/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

theorem excluded (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : False := by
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
  exact false_of_endpoints (l := 1) (u := 0)
    (index := areaIndex (3,5,7)) (low := (6043/15625))
    (high := (375617/1000000)) hb23
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEFH.RmpppmpmStage0
