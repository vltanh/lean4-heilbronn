module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage CS_FH/rmpppmmmm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpppmmmmStage0

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(341761/500000)), ((21139/200000),(589857/1000000)), ((93/250),(881577/1000000)), ((83193/200000),(907/1000)), ((79249/250000),(881577/1000000)), ((436341/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((421369/1000000),(907/1000)), ((119863/1000000),(793217/1000000)), ((21133/200000),(17069/25000)), ((515429/1000000),(907/1000)), ((71/100),(1)), ((119863/1000000),(157/250))]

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
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (0,4,8) true,
   Bracket.fact (1,3,7) true, Bracket.fact (2,4,7) false, Bracket.fact (3,5,8) false,
   Bracket.fact (0,7,9) false, Bracket.fact (5,7,9) false, Bracket.fact (0,4,7) false,
   Bracket.fact (1,7,9) false, Bracket.fact (0,8,9) false, Bracket.fact (1,8,9) false,
   Bracket.fact (1,3,8) true, Bracket.fact (1,4,8) true, Bracket.fact (2,4,8) true,
   Bracket.fact (3,5,7) true, Bracket.fact (1,4,7) false, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(421329362903/500000000000)⟩, ⟨areaIndex (3,4,5),false,(72702751619/125000000000)⟩, ⟨areaIndex (2,4,9),false,(41408907/62500000)⟩,
   ⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (2,3,4),false,(169472157/250000000)⟩, ⟨areaIndex (1,8,9),false,(32446139/40000000)⟩,
   ⟨areaIndex (1,4,9),false,(868977828237/1000000000000)⟩, ⟨areaIndex (1,4,5),false,(881577/1000000)⟩, ⟨areaIndex (1,3,4),false,(161282235907/200000000000)⟩,
   ⟨areaIndex (0,5,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,5),false,(775908536049/1000000000000)⟩,
   ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,8,9),true,(279/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,5,9),true,(347/500)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(279/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(279/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,5,9),true,(61562673177/500000000000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩,
   ⟨areaIndex (1,4,5),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(53040259221/125000000000)⟩,
   ⟨areaIndex (1,3,4),true,(279/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,5),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩, ⟨areaIndex (0,8,9),true,(279/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(279/1000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩,
   ⟨areaIndex (0,2,4),true,(41800444489/125000000000)⟩, ⟨areaIndex (0,2,3),true,(279/1000)⟩, ⟨areaIndex (0,1,9),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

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
   box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (72702751619/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (41408907/62500000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (169472157/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,8,9) false false
      [((-1),[10, 13]), ((1),[1, 13]), ((1),[11, 12]), ((-1),[1, 11])] (32446139/40000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (868977828237/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (161282235907/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,5,9) false true
      [((-1),[1, 13]), ((-1),[5, 12]), ((1),[1, 5])] (61562673177/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (53040259221/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (41800444489/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (4,5,9) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨4,0,2,3,5⟩

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨4,0,2,5,9⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨4,0,5,8,9⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨5,0,1,4,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨5,1,3,4,8⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨8,0,4,5,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨9,4,5,7,8⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .six 1 3 2 4 5 7

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .six 2 4 0 1 3 7

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 2 4 0 7 8 9

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 2 4 1 3 5 7

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 2 4 5 7 8 9

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 3 7 0 4 5 9

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 5 8 0 2 4 9

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (0,4,5,8)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (1,4,5,8)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (2,4,7,9)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (3,5,7,9)

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .affine (5,7,8,9)

def clause19 : Clause := [(relation19.index facts false).getD []]

def terms20 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause20 : Clause := [(terms20.index facts).getD []]

theorem clause20_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause20).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms20 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms20,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms21 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause21 : Clause := [(terms21.index facts).getD []]

theorem clause21_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause21).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms21 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms21,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms22 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,4,9)]), ((-1),[(4,5,9)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms23 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms24 : SignedPoly := [((1),[(1,3,5),(3,5,9)]), ((-1023/1000),[(1,3,5)]), ((-1023/1000),[(1,5,9)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 1) (c := 2) (d := 9) (e := 3) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms25 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms25 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms26 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms27 : SignedPoly := [((-10137/20000),[]), ((1),[(4,5,9)]), ((1),[(4,7,8)]), ((1),[(7,8,9)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 9 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms27,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation28 : Relation := .fan (0,4,5) 8

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .fan (1,4,5) 8

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .fan (2,4,9) 7

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .fan (2,8,9) 7

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .fan (5,8,9) 7

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .plucker ⟨2,0,4,5,9⟩

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .plucker ⟨2,0,5,8,9⟩

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .plucker ⟨2,1,4,5,9⟩

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .plucker ⟨4,1,2,5,9⟩

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .plucker ⟨5,0,2,4,9⟩

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .plucker ⟨5,0,4,8,9⟩

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .plucker ⟨8,0,2,4,9⟩

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .plucker ⟨9,0,1,2,4⟩

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .plucker ⟨9,0,1,4,5⟩

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .plucker ⟨9,0,2,4,5⟩

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .plucker ⟨9,1,2,4,5⟩

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .six 0 2 1 4 5 9

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .six 2 7 0 4 5 9

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .six 4 7 0 2 5 9

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .six 4 7 1 2 5 9

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .six 7 9 0 2 4 5

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .six 7 9 0 4 5 8

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .affine (0,2,5,9)

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .affine (0,4,7,8)

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .affine (0,4,7,9)

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .affine (0,7,8,9)

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .fan (0,4,9) 7

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .fan (2,4,5) 8

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .plucker ⟨0,2,4,5,9⟩

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .plucker ⟨2,0,1,4,9⟩

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .plucker ⟨4,0,2,5,7⟩

def clause58 : Clause := [(relation58.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   clause20_holds S hbox hs,
   clause21_holds S hbox hs,
   clause22_holds S hbox hs,
   clause23_holds S hbox hs,
   clause24_holds S hs,
   clause25_holds S hs,
   clause26_holds S hs,
   clause27_holds S hs,
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[0, 19, 15],⟨areaIndex (4,8,9),false,(470659/1000000)⟩⟩, .regular ⟨.polynomial 0,[1, 20, 18],⟨areaIndex (5,8,9),false,(656659/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[56, 29, 52, 36, 5],⟨areaIndex (0,3,4),true,(12133/62500)⟩⟩, .regular ⟨.polynomial 2,[57, 21, 53, 32, 6],⟨areaIndex (0,4,9),true,(87887/250000)⟩⟩,
   .regular ⟨.polynomial 2,[58, 22, 54, 33, 14],⟨areaIndex (2,4,5),true,(352123/1000000)⟩⟩, .regular ⟨.polynomial 3,[54, 23, 1, 24, 16],⟨areaIndex (4,8,9),true,(62659/500000)⟩⟩,
   .regular ⟨.polynomial 4,[63, 24, 56, 42, 13],⟨areaIndex (0,5,9),true,(56089/500000)⟩⟩, .regular ⟨.polynomial 5,[48, 26, 46, 29, 8],⟨areaIndex (1,5,8),true,(112459/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[57, 23, 55, 27, 7],⟨areaIndex (0,5,8),true,(55129/500000)⟩⟩, .regular ⟨.polynomial 7,[27, 23, 3, 25, 7],⟨areaIndex (4,7,9),true,(29009/250000)⟩⟩,
   .regular ⟨.polynomial 8,[5, 50, 30, 56, 41, 51, 18],⟨areaIndex (2,5,7),true,(3043/25000)⟩⟩, .regular ⟨.polynomial 9,[69, 42, 51, 65, 62, 56, 15],⟨areaIndex (0,1,7),true,(96911/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(96911/1000000)⟩, ⟨areaIndex (2,5,7),true,(3043/25000)⟩, ⟨areaIndex (4,7,9),true,(29009/250000)⟩,
   ⟨areaIndex (0,5,8),true,(55129/500000)⟩, ⟨areaIndex (1,5,8),true,(112459/1000000)⟩, ⟨areaIndex (0,5,9),true,(56089/500000)⟩,
   ⟨areaIndex (4,8,9),true,(62659/500000)⟩, ⟨areaIndex (2,4,5),true,(352123/1000000)⟩, ⟨areaIndex (0,4,9),true,(87887/250000)⟩,
   ⟨areaIndex (0,3,4),true,(12133/62500)⟩, ⟨areaIndex (5,8,9),false,(656659/1000000)⟩, ⟨areaIndex (4,8,9),false,(470659/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 10,[26, 66, 59, 43, 60, 42, 14],⟨areaIndex (0,7,8),true,(24789/250000)⟩⟩, .regular ⟨.polynomial 11,[54, 44, 36, 58, 53, 8, 17],⟨areaIndex (1,5,7),true,(119279/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[28, 9, 29, 45, 30, 44, 16],⟨areaIndex (5,7,8),true,(101643/1000000)⟩⟩, .regular ⟨.polynomial 13,[65, 36, 33, 66, 8, 41, 25],⟨areaIndex (3,5,7),true,(22933/200000)⟩⟩,
   .regular ⟨.polynomial 14,[70, 31, 45, 7, 68, 35, 26],⟨areaIndex (2,5,8),true,(75391/500000)⟩⟩, .regular ⟨.polynomial 15,[66, 8, 36],⟨areaIndex (0,4,5),true,(148129/500000)⟩⟩,
   .regular ⟨.polynomial 16,[55, 10, 37],⟨areaIndex (1,4,5),true,(298459/1000000)⟩⟩, .regular ⟨.polynomial 17,[50, 47, 9],⟨areaIndex (2,4,9),true,(75509/250000)⟩⟩,
   .regular ⟨.polynomial 18,[4, 41, 36],⟨areaIndex (3,5,9),true,(60133/200000)⟩⟩, .regular ⟨.polynomial 19,[6, 37, 35],⟨areaIndex (5,8,9),true,(287643/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[17],⟨areaIndex (2,4,9),false,(647877/1000000)⟩⟩, .regular ⟨.polynomial 20,[3],⟨areaIndex (2,4,5),false,(174491/250000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(174491/250000)⟩, ⟨areaIndex (2,4,9),false,(647877/1000000)⟩, ⟨areaIndex (5,8,9),true,(287643/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(60133/200000)⟩, ⟨areaIndex (2,4,9),true,(75509/250000)⟩, ⟨areaIndex (1,4,5),true,(298459/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(148129/500000)⟩, ⟨areaIndex (2,5,8),true,(75391/500000)⟩, ⟨areaIndex (3,5,7),true,(22933/200000)⟩,
   ⟨areaIndex (5,7,8),true,(101643/1000000)⟩, ⟨areaIndex (1,5,7),true,(119279/1000000)⟩, ⟨areaIndex (0,7,8),true,(24789/250000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 21,[42],⟨areaIndex (2,5,9),false,(153/500)⟩⟩, .regular ⟨.polynomial 22,[49],⟨areaIndex (4,5,9),false,(787137/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[53],⟨areaIndex (3,5,9),false,(601137/1000000)⟩⟩, .regular ⟨.polynomial 23,[6],⟨areaIndex (3,4,5),false,(36217/62500)⟩⟩,
   .support 24 ⟨areaIndex (1,3,5), areaIndex (3,5,9), areaIndex (1,5,9), (1023/1000)⟩ [69, 1] ⟨areaIndex (1,5,9),true,(174981/1000000)⟩, .regular ⟨.polynomial 25,[11],⟨areaIndex (0,2,5),true,(148129/500000)⟩⟩,
   .regular ⟨.polynomial 26,[25],⟨areaIndex (2,3,4),false,(647877/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,4,5, false⟩,[43, 52, 79, 82, 13, 58, 49],⟨areaIndex (4,5,7),true,(330071/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,4,8, false⟩,[44, 53, 80, 83, 81, 57, 26],⟨areaIndex (4,7,8),true,(48409/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,5,8, true⟩,[45, 54, 81, 84, 24, 55, 11],⟨areaIndex (5,7,8),true,(29509/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,0,9, true⟩,[45, 53, 25, 83, 44, 43],⟨areaIndex (0,8,9),false,(154929/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[46, 54, 26, 84, 23, 73, 21],⟨areaIndex (1,7,8),true,(48309/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(48309/500000)⟩, ⟨areaIndex (0,8,9),false,(154929/200000)⟩, ⟨areaIndex (5,7,8),true,(29509/250000)⟩,
   ⟨areaIndex (4,7,8),true,(48409/500000)⟩, ⟨areaIndex (4,5,7),true,(330071/1000000)⟩, ⟨areaIndex (2,3,4),false,(647877/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(148129/500000)⟩, ⟨areaIndex (1,5,9),true,(174981/1000000)⟩, ⟨areaIndex (3,4,5),false,(36217/62500)⟩,
   ⟨areaIndex (3,5,9),false,(601137/1000000)⟩, ⟨areaIndex (4,5,9),false,(787137/1000000)⟩, ⟨areaIndex (2,5,9),false,(153/500)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[47, 55, 27, 85, 89, 67, 25],⟨areaIndex (2,7,8),true,(48221/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[2, 51, 85, 24, 34, 62, 61],⟨areaIndex (3,4,7),true,(5257/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[46, 0, 76, 78, 81, 70, 18],⟨areaIndex (2,7,9),true,(117107/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[44, 53, 74, 3, 81, 64, 63],⟨areaIndex (3,4,7),true,(4573/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[9, 0, 71, 73, 16, 12],⟨areaIndex (4,5,7),false,(290383/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,9, true⟩,[17, 60, 24, 71, 93, 51, 50],⟨areaIndex (0,8,9),false,(93809/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,9, true⟩,[18, 61, 25, 72, 19, 17],⟨areaIndex (2,8,9),false,(257999/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[0, 57, 4, 6, 77, 68, 67],⟨areaIndex (3,4,7),true,(126523/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[16, 63, 66, 69, 99, 98, 14],⟨areaIndex (0,2,8),true,(290661/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,4,9, true⟩,[4, 11, 12, 64, 63, 35],⟨areaIndex (4,8,9),true,(33569/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,5, true⟩,[20, 24, 0, 65, 28, 39],⟨areaIndex (0,5,8),true,(24303/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,1,5, true⟩,[21, 25, 1, 66, 28, 18],⟨areaIndex (1,5,8),true,(129739/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(129739/1000000)⟩, ⟨areaIndex (0,5,8),true,(24303/200000)⟩, ⟨areaIndex (4,8,9),true,(33569/250000)⟩,
   ⟨areaIndex (0,2,8),true,(290661/1000000)⟩, ⟨areaIndex (3,4,7),true,(126523/1000000)⟩, ⟨areaIndex (2,8,9),false,(257999/500000)⟩,
   ⟨areaIndex (0,8,9),false,(93809/125000)⟩, ⟨areaIndex (4,5,7),false,(290383/500000)⟩, ⟨areaIndex (3,4,7),true,(4573/40000)⟩,
   ⟨areaIndex (2,7,9),true,(117107/1000000)⟩, ⟨areaIndex (3,4,7),true,(5257/50000)⟩, ⟨areaIndex (2,7,8),true,(48221/500000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,9), 8,5,9, true⟩,[22, 26, 2, 67, 22],⟨areaIndex (5,8,9),false,(559861/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,8), 7,0,2, false⟩,[0, 63, 65, 15, 19, 4, 101],⟨areaIndex (0,2,7),true,(159597/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,8), 7,0,4, false⟩,[1, 64, 66, 16, 32, 99, 60],⟨areaIndex (0,4,7),false,(523073/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,8), 7,4,9, true⟩,[2, 65, 67, 17, 69, 5],⟨areaIndex (4,7,9),true,(137587/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[19, 66],⟨areaIndex (4,5,9),true,(174167/250000)⟩⟩, .regular ⟨.polynomial 27,[27, 67],⟨areaIndex (4,7,8),false,(187287/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[103, 7, 73],⟨areaIndex (0,4,5),true,(61503/200000)⟩⟩, .regular ⟨.polynomial 29,[92, 7, 74],⟨areaIndex (1,4,5),true,(315739/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[87, 17, 4],⟨areaIndex (2,4,9),true,(173847/500000)⟩⟩, .regular ⟨.polynomial 31,[20, 18, 71],⟨areaIndex (2,8,9),true,(306549/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[24, 74, 72],⟨areaIndex (5,8,9),true,(76009/250000)⟩⟩, .regular ⟨.polynomial 33,[29, 2, 111, 54, 34],⟨areaIndex (0,2,4),true,(221821/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(221821/500000)⟩, ⟨areaIndex (5,8,9),true,(76009/250000)⟩, ⟨areaIndex (2,8,9),true,(306549/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(173847/500000)⟩, ⟨areaIndex (1,4,5),true,(315739/1000000)⟩, ⟨areaIndex (0,4,5),true,(61503/200000)⟩,
   ⟨areaIndex (4,7,8),false,(187287/1000000)⟩, ⟨areaIndex (4,5,9),true,(174167/250000)⟩, ⟨areaIndex (4,7,9),true,(137587/1000000)⟩,
   ⟨areaIndex (0,4,7),false,(523073/1000000)⟩, ⟨areaIndex (0,2,7),true,(159597/1000000)⟩, ⟨areaIndex (5,8,9),false,(559861/1000000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 33,[30, 3, 112, 55, 73],⟨areaIndex (2,5,9),true,(15399/100000)⟩⟩, .regular ⟨.polynomial 34,[31, 3, 113, 44, 36],⟨areaIndex (0,2,8),true,(68523/200000)⟩⟩,
   .regular ⟨.polynomial 35,[106, 5, 105, 57, 37],⟨areaIndex (1,2,4),true,(212689/1000000)⟩⟩, .regular ⟨.polynomial 2,[3, 10, 8, 6, 39],⟨areaIndex (0,4,9),true,(74501/125000)⟩⟩,
   .regular ⟨.polynomial 2,[4, 11, 9, 7, 74],⟨areaIndex (2,4,5),true,(118161/250000)⟩⟩, .regular ⟨.polynomial 2,[75, 41, 10, 8, 12],⟨areaIndex (0,2,4),false,(7283/10000)⟩⟩,
   .regular ⟨.polynomial 3,[115, 13, 2, 85, 77],⟨areaIndex (4,8,9),true,(154939/1000000)⟩⟩, .regular ⟨.polynomial 36,[4, 14, 11, 10, 43],⟨areaIndex (1,4,9),true,(18479/50000)⟩⟩,
   .regular ⟨.polynomial 36,[74, 44, 12, 11, 15],⟨areaIndex (1,2,4),false,(142603/200000)⟩⟩, .regular ⟨.polynomial 37,[39, 16, 14, 8, 45],⟨areaIndex (0,5,9),true,(181777/500000)⟩⟩,
   .regular ⟨.polynomial 38,[15, 11, 0, 89, 44],⟨areaIndex (0,5,8),true,(161733/1000000)⟩⟩, .regular ⟨.polynomial 39,[9, 4, 120, 13, 29],⟨areaIndex (2,4,8),true,(54361/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(54361/500000)⟩, ⟨areaIndex (0,5,8),true,(161733/1000000)⟩, ⟨areaIndex (0,5,9),true,(181777/500000)⟩,
   ⟨areaIndex (1,2,4),false,(142603/200000)⟩, ⟨areaIndex (1,4,9),true,(18479/50000)⟩, ⟨areaIndex (4,8,9),true,(154939/1000000)⟩,
   ⟨areaIndex (0,2,4),false,(7283/10000)⟩, ⟨areaIndex (2,4,5),true,(118161/250000)⟩, ⟨areaIndex (0,4,9),true,(74501/125000)⟩,
   ⟨areaIndex (1,2,4),true,(212689/1000000)⟩, ⟨areaIndex (0,2,8),true,(68523/200000)⟩, ⟨areaIndex (2,5,9),true,(15399/100000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 40,[128, 15, 8, 115, 78],⟨areaIndex (0,2,9),true,(100997/1000000)⟩⟩, .regular ⟨.polynomial 41,[129, 20, 3, 5, 83],⟨areaIndex (1,5,9),true,(113137/500000)⟩⟩,
   .regular ⟨.polynomial 42,[1, 21, 4, 17, 84],⟨areaIndex (2,5,9),true,(223563/1000000)⟩⟩, .regular ⟨.polynomial 42,[85, 50, 5, 18, 22],⟨areaIndex (0,2,9),false,(205143/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[86, 51, 3, 23, 19],⟨areaIndex (0,5,9),false,(572229/1000000)⟩⟩, .regular ⟨.polynomial 42,[87, 52, 4, 24, 7],⟨areaIndex (2,4,9),false,(273633/500000)⟩⟩,
   .regular ⟨.polynomial 43,[121, 25, 4, 21, 53],⟨areaIndex (1,4,9),true,(468837/1000000)⟩⟩, .regular ⟨.polynomial 7,[26, 93, 12, 95, 30],⟨areaIndex (4,7,9),true,(70731/500000)⟩⟩,
   .regular ⟨.polynomial 44,[24, 7, 27, 139, 1, 50, 14],⟨areaIndex (1,5,9),true,(323459/1000000)⟩⟩, .regular ⟨.polynomial 12,[95, 16, 22, 112, 97, 9, 3],⟨areaIndex (5,7,8),true,(150461/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[27, 43, 29, 32, 12, 113, 92],⟨areaIndex (2,5,7),true,(205659/1000000)⟩⟩, .regular ⟨.polynomial 46,[58, 32, 13, 114, 10, 51, 53],⟨areaIndex (4,7,9),false,(2509/8000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (4,7,9),false,(2509/8000)⟩, ⟨areaIndex (2,5,7),true,(205659/1000000)⟩, ⟨areaIndex (5,7,8),true,(150461/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(323459/1000000)⟩, ⟨areaIndex (4,7,9),true,(70731/500000)⟩, ⟨areaIndex (1,4,9),true,(468837/1000000)⟩,
   ⟨areaIndex (2,4,9),false,(273633/500000)⟩, ⟨areaIndex (0,5,9),false,(572229/1000000)⟩, ⟨areaIndex (0,2,9),false,(205143/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(223563/1000000)⟩, ⟨areaIndex (1,5,9),true,(113137/500000)⟩, ⟨areaIndex (0,2,9),true,(100997/1000000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 46,[54, 4, 14, 115, 11, 52, 59],⟨areaIndex (0,4,7),true,(356391/1000000)⟩⟩, .regular ⟨.polynomial 47,[129, 5, 4, 116, 128, 53, 60],⟨areaIndex (1,4,7),true,(48323/200000)⟩⟩,
   .regular ⟨.polynomial 14,[26, 27, 29, 15, 13, 105, 96],⟨areaIndex (2,5,8),true,(28477/125000)⟩⟩, .regular ⟨.polynomial 48,[27, 103, 32, 48, 57, 7, 63],⟨areaIndex (0,7,9),true,(170753/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[33, 102, 107, 0, 137, 104, 4],⟨areaIndex (0,5,8),true,(169399/1000000)⟩⟩, .regular ⟨.polynomial 50,[13, 12, 14],⟨areaIndex (0,2,5),false,(553809/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[139, 1, 109],⟨areaIndex (0,4,5),true,(355399/1000000)⟩⟩, .regular ⟨.polynomial 51,[6, 140, 37],⟨areaIndex (0,7,8),true,(32763/125000)⟩⟩,
   .regular ⟨.polynomial 52,[7, 4, 12],⟨areaIndex (0,4,9),true,(334303/500000)⟩⟩, .regular ⟨.polynomial 53,[1, 5, 107],⟨areaIndex (0,8,9),true,(525857/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[125, 55, 14],⟨areaIndex (2,4,9),true,(351569/1000000)⟩⟩, .regular ⟨.polynomial 19,[13, 111, 109],⟨areaIndex (5,8,9),true,(336461/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(336461/1000000)⟩, ⟨areaIndex (2,4,9),true,(351569/1000000)⟩, ⟨areaIndex (0,8,9),true,(525857/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(334303/500000)⟩, ⟨areaIndex (0,7,8),true,(32763/125000)⟩, ⟨areaIndex (0,4,5),true,(355399/1000000)⟩,
   ⟨areaIndex (0,2,5),false,(553809/1000000)⟩, ⟨areaIndex (0,5,8),true,(169399/1000000)⟩, ⟨areaIndex (0,7,9),true,(170753/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(28477/125000)⟩, ⟨areaIndex (1,4,7),true,(48323/200000)⟩, ⟨areaIndex (0,4,7),true,(356391/1000000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 20,[31],⟨areaIndex (2,4,9),false,(131839/250000)⟩⟩, .regular ⟨.polynomial 20,[2],⟨areaIndex (2,4,5),false,(648431/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[45],⟨areaIndex (2,5,9),false,(75833/250000)⟩⟩, .regular ⟨.polynomial 21,[24],⟨areaIndex (4,5,9),false,(776437/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[9],⟨areaIndex (0,2,5),true,(355399/1000000)⟩⟩, .regular ⟨.polynomial 25,[11],⟨areaIndex (0,4,5),false,(553809/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,4, false⟩,[0, 121, 13, 151, 42, 37],⟨areaIndex (2,4,8),true,(15387/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[1, 122, 14, 152, 53, 134, 20],⟨areaIndex (2,7,8),true,(61551/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,4,9, true⟩,[2, 123, 15, 153, 11, 51],⟨areaIndex (4,8,9),true,(229267/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[113, 61, 19, 145, 148, 137, 10],⟨areaIndex (2,7,9),true,(122819/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,9, true⟩,[8, 125, 19, 3, 9, 7],⟨areaIndex (2,8,9),false,(398561/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,5,9, true⟩,[9, 126, 20, 4, 32, 7],⟨areaIndex (5,8,9),false,(448769/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (5,8,9),false,(448769/1000000)⟩, ⟨areaIndex (2,8,9),false,(398561/1000000)⟩, ⟨areaIndex (2,7,9),true,(122819/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(229267/1000000)⟩, ⟨areaIndex (2,7,8),true,(61551/500000)⟩, ⟨areaIndex (2,4,8),true,(15387/100000)⟩,
   ⟨areaIndex (0,4,5),false,(553809/1000000)⟩, ⟨areaIndex (0,2,5),true,(355399/1000000)⟩, ⟨areaIndex (4,5,9),false,(776437/1000000)⟩,
   ⟨areaIndex (2,5,9),false,(75833/250000)⟩, ⟨areaIndex (2,4,5),false,(648431/1000000)⟩, ⟨areaIndex (2,4,9),false,(131839/250000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,8), 7,4,5, false⟩,[1, 122, 2, 4, 43, 127, 55],⟨areaIndex (4,5,7),true,(184019/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,5,8, true⟩,[2, 123, 3, 5, 22, 13],⟨areaIndex (5,7,8),true,(157079/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,5, true⟩,[10, 14, 5, 129, 19, 40],⟨areaIndex (0,5,8),true,(98777/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,2,5, true⟩,[11, 15, 6, 130, 46, 36],⟨areaIndex (2,5,8),true,(231593/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,8), 7,0,4, false⟩,[4, 126, 128, 2, 21, 161, 122],⟨areaIndex (0,4,7),false,(211213/500000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,8), 7,0,9, false⟩,[5, 127, 129, 3, 43, 19],⟨areaIndex (0,7,9),true,(36863/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,8), 7,4,9, true⟩,[6, 128, 130, 4, 61, 9],⟨areaIndex (4,7,9),true,(47971/250000)⟩⟩, .regular ⟨.polynomial 28,[164, 4, 134],⟨areaIndex (0,4,5),true,(191777/500000)⟩⟩,
   .regular ⟨.polynomial 54,[31, 2, 1],⟨areaIndex (0,4,9),true,(73259/100000)⟩⟩, .regular ⟨.polynomial 55,[14, 5, 136],⟨areaIndex (2,4,5),true,(478463/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[149, 12, 3],⟨areaIndex (2,4,9),true,(407703/1000000)⟩⟩, .regular ⟨.polynomial 56,[18, 2, 46, 3, 42],⟨areaIndex (0,2,4),true,(130673/250000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(130673/250000)⟩, ⟨areaIndex (2,4,9),true,(407703/1000000)⟩, ⟨areaIndex (2,4,5),true,(478463/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(73259/100000)⟩, ⟨areaIndex (0,4,5),true,(191777/500000)⟩, ⟨areaIndex (4,7,9),true,(47971/250000)⟩,
   ⟨areaIndex (0,7,9),true,(36863/200000)⟩, ⟨areaIndex (0,4,7),false,(211213/500000)⟩, ⟨areaIndex (2,5,8),true,(231593/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(98777/500000)⟩, ⟨areaIndex (5,7,8),true,(157079/1000000)⟩, ⟨areaIndex (4,5,7),true,(184019/500000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 57,[179, 1, 0, 163, 51],⟨areaIndex (0,2,9),true,(121353/1000000)⟩⟩, .regular ⟨.polynomial 33,[20, 2, 0, 3, 22],⟨areaIndex (0,2,4),true,(334551/500000)⟩⟩,
   .regular ⟨.polynomial 33,[56, 23, 21, 3, 1],⟨areaIndex (2,4,5),false,(626433/1000000)⟩⟩, .regular ⟨.polynomial 58,[1, 14, 7, 154, 0],⟨areaIndex (0,4,7),true,(7032/15625)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(7032/15625)⟩, ⟨areaIndex (2,4,5),false,(626433/1000000)⟩, ⟨areaIndex (0,2,4),true,(334551/500000)⟩,
   ⟨areaIndex (0,2,9),true,(121353/1000000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

theorem excluded (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : False := by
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
  exact false_of_endpoints (l := 0) (u := 11)
    (index := areaIndex (0,4,7)) (low := (7032/15625))
    (high := (211213/500000)) hb11
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpppmmmmStage0
