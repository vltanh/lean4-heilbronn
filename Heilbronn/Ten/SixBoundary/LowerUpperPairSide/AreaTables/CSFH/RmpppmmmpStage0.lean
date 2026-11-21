module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage CS_FH/rmpppmmmp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpppmmmpStage0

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
   Bracket.fact (0,7,9) false, Bracket.fact (5,7,9) true, Bracket.fact (0,4,7) false,
   Bracket.fact (1,7,9) false, Bracket.fact (0,8,9) false, Bracket.fact (1,8,9) false,
   Bracket.fact (1,3,8) true, Bracket.fact (1,4,8) true, Bracket.fact (2,4,8) true,
   Bracket.fact (3,5,7) true, Bracket.fact (1,4,7) false, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(72702751619/125000000000)⟩, ⟨areaIndex (2,4,9),false,(41408907/62500000)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(169472157/250000000)⟩, ⟨areaIndex (1,5,9),false,(48034073/50000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (1,3,4),false,(161282235907/200000000000)⟩, ⟨areaIndex (0,5,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩,
   ⟨areaIndex (0,4,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩,
   ⟨areaIndex (0,2,9),false,(82858477/125000000)⟩, ⟨areaIndex (0,2,3),false,(440267532403/500000000000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(279/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,9),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(79249/250000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(52297248381/125000000000)⟩,
   ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(53040259221/125000000000)⟩,
   ⟨areaIndex (1,3,4),true,(279/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,5),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,5,9),true,(279/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(41800444489/125000000000)⟩,
   ⟨areaIndex (0,2,3),true,(279/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(131022171763/1000000000000)⟩,
   ⟨areaIndex (0,1,3),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,4,5) true false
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
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (48034073/50000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (82858477/125000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (79249/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (52297248381/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (131022171763/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .plucker ⟨4,0,2,3,5⟩

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨9,0,3,4,5⟩

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .six 1 3 2 4 5 7

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .six 2 4 0 1 3 7

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .six 2 4 0 5 7 9

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .six 2 4 1 3 5 7

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .affine (0,1,3,7)

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .affine (0,5,7,9)

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .affine (2,5,7,9)

def clause8 : Clause := [(relation8.index facts true).getD []]

def terms9 : SignedPoly := [((1),[]), ((-1),[(0,1,3)]), ((-1),[(0,3,4)])]

def clause9 : Clause := [(terms9.index facts).getD []]

theorem clause9_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause9).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms9 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms9,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms10 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause10 : Clause := [(terms10.index facts).getD []]

theorem clause10_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause10).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms10 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms10,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms11 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause11 : Clause := [(terms11.index facts).getD []]

theorem clause11_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause11).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms11 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms11,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms12 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause12 : Clause := [(terms12.index facts).getD []]

theorem clause12_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause12).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms12 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms12,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms13 : SignedPoly := [((1),[(0,1,3),(1,3,4)]), ((-1156/625),[(0,1,3)]), ((1156/625),[(0,1,4)])]

def clause13 : Clause := [(terms13.index facts).getD []]

theorem clause13_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause13).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms13 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 3) (b := 4)
        (c := 5) (d := 0) (e := 1) (by decide +kernel)
      have he0 := UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((66/125) : ℝ)^2 ≤ sarea (W 3) (W 4) (W 5) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (0,4,5) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((66/125) : ℝ)^2 ≤ sarea (W 4) (W 5) (W 0) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (0,1,5) true hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((38/125) : ℝ)^2 ≤ sarea (W 5) (W 0) (W 1) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (66/125)) (v := (66/125))
        (w := (38/125)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms13,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms14 : SignedPoly := [((1),[(0,3,9),(0,5,9)]), ((1156/625),[(0,3,9)]), ((1156/625),[(3,5,9)])]

def clause14 : Clause := [(terms14.index facts).getD []]

theorem clause14_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause14).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms14 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 9) (b := 3)
        (c := 4) (d := 5) (e := 0) (by decide +kernel)
      have he0 := UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (3,4,9) true hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((38/125) : ℝ)^2 ≤ sarea (W 9) (W 3) (W 4) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((66/125) : ℝ)^2 ≤ sarea (W 3) (W 4) (W 5) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (0,4,5) true hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((66/125) : ℝ)^2 ≤ sarea (W 4) (W 5) (W 0) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (38/125)) (v := (66/125))
        (w := (66/125)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms14,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation15 : Relation := .fan (0,1,3) 7

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .fan (0,5,9) 7

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .fan (2,3,4) 7

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .fan (2,3,8) 7

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .plucker ⟨5,0,4,8,9⟩

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 0 7 2 3 4 5

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .six 0 9 2 3 4 5

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .six 1 3 0 2 4 7

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .six 4 7 1 2 3 5

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .six 4 8 0 2 3 5

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .six 4 8 0 3 5 9

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .six 5 8 0 2 3 4

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .six 5 8 0 3 4 9

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .six 7 9 2 3 4 5

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .affine (0,2,3,7)

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .affine (0,4,5,8)

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .affine (0,4,7,9)

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .affine (2,4,5,8)

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .affine (2,4,7,9)

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .affine (4,5,8,9)

def clause34 : Clause := [(relation34.index facts false).getD []]

def terms35 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms36 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause36 : Clause := [(terms36.index facts).getD []]

theorem clause36_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause36).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms36 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms36,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms37 : SignedPoly := [((1),[(0,5,9),(0,3,9)]), ((1156/625),[(0,5,9)]), ((1156/625),[(0,3,5)])]

def clause37 : Clause := [(terms37.index facts).getD []]

theorem clause37_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause37).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms37 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 9) (b := 3)
        (c := 4) (d := 5) (e := 0) (by decide +kernel)
      have he0 := UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (3,4,9) true hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((38/125) : ℝ)^2 ≤ sarea (W 9) (W 3) (W 4) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((66/125) : ℝ)^2 ≤ sarea (W 3) (W 4) (W 5) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (0,4,5) true hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((66/125) : ℝ)^2 ≤ sarea (W 4) (W 5) (W 0) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (38/125)) (v := (66/125))
        (w := (66/125)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms37,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation38 : Relation := .fan (0,4,5) 8

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .fan (1,3,4) 7

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .plucker ⟨3,0,4,5,9⟩

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .plucker ⟨5,0,2,3,4⟩

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .six 2 7 0 4 5 9

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .six 5 8 0 1 3 4

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .affine (1,4,5,8)

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .fan (1,5,9) 7

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .fan (3,4,5) 8

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .plucker ⟨4,2,3,5,8⟩

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .affine (3,4,5,8)

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .fan (4,5,7) 8

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .fan (4,5,9) 8

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .six 3 7 0 4 5 9

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .fan (1,3,5) 7

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .fan (2,5,9) 7

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .plucker ⟨2,0,1,5,9⟩

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .six 1 3 0 2 5 7

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .fan (2,4,9) 7

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .plucker ⟨2,1,4,5,9⟩

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .six 3 5 1 2 4 7

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .plucker ⟨4,2,5,8,9⟩

def clause59 : Clause := [(relation59.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   clause9_holds S hbox hs,
   clause10_holds S hbox hs,
   clause11_holds S hs,
   clause12_holds S hs,
   clause13_holds S hs,
   clause14_holds S hs,
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   clause35_holds S hbox hs,
   clause36_holds S hs,
   clause37_holds S hs,
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[53, 25, 48, 33, 2],⟨areaIndex (0,3,4),true,(12133/62500)⟩⟩, .regular ⟨.polynomial 1,[50, 18, 46, 24, 9],⟨areaIndex (3,5,9),true,(58961/500000)⟩⟩,
   .regular ⟨.polynomial 2,[31, 39, 21, 45, 30, 40, 8],⟨areaIndex (2,5,7),true,(29417/250000)⟩⟩, .regular ⟨.polynomial 3,[60, 31, 40, 56, 53, 45, 6],⟨areaIndex (0,1,7),true,(96911/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[19, 57, 48, 33, 49, 32, 5],⟨areaIndex (0,5,7),true,(65299/500000)⟩⟩, .regular ⟨.polynomial 5,[43, 33, 27, 47, 42, 34, 8],⟨areaIndex (1,5,7),true,(5723/50000)⟩⟩,
   .regular ⟨.polynomial 6,[2, 56, 43],⟨areaIndex (0,1,3),true,(282911/1000000)⟩⟩, .regular ⟨.polynomial 7,[2, 51, 22],⟨areaIndex (0,5,9),true,(158299/500000)⟩⟩,
   .regular ⟨.polynomial 8,[5, 34, 23],⟨areaIndex (2,5,9),true,(75917/250000)⟩⟩, .regular ⟨.polynomial 9,[2],⟨areaIndex (0,3,4),false,(717089/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[27],⟨areaIndex (2,5,9),false,(721/1000)⟩⟩, .regular ⟨.polynomial 10,[2],⟨areaIndex (4,5,9),false,(174083/250000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(174083/250000)⟩, ⟨areaIndex (2,5,9),false,(721/1000)⟩, ⟨areaIndex (0,3,4),false,(717089/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(75917/250000)⟩, ⟨areaIndex (0,5,9),true,(158299/500000)⟩, ⟨areaIndex (0,1,3),true,(282911/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(5723/50000)⟩, ⟨areaIndex (0,5,7),true,(65299/500000)⟩, ⟨areaIndex (0,1,7),true,(96911/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(29417/250000)⟩, ⟨areaIndex (3,5,9),true,(58961/500000)⟩, ⟨areaIndex (0,3,4),true,(12133/62500)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[60],⟨areaIndex (0,2,5),true,(279/1000)⟩⟩, .regular ⟨.polynomial 12,[38],⟨areaIndex (2,3,5),false,(721/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[27, 45, 64, 66, 62, 43, 39],⟨areaIndex (4,5,7),true,(283013/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[24, 33, 61, 62, 69, 48, 47],⟨areaIndex (2,3,8),true,(59141/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[25, 34, 62, 63, 68, 44, 13],⟨areaIndex (2,7,8),true,(23989/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[26, 35, 63, 64, 66, 40, 15],⟨areaIndex (3,8,9),true,(118281/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,3,4, false⟩,[25, 33, 62, 13, 17, 43, 41],⟨areaIndex (3,4,7),true,(123339/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[25, 0, 55, 56, 59, 49, 46],⟨areaIndex (2,7,9),true,(2289/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,3,4, false⟩,[24, 35, 54, 14, 59, 45, 43],⟨areaIndex (3,4,7),true,(129011/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[24, 0, 49, 52, 79, 14, 77],⟨areaIndex (0,1,7),true,(12427/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[23, 38, 2, 50, 9, 70, 14],⟨areaIndex (0,5,7),true,(284277/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,3,4, false⟩,[12, 38, 3, 20, 56, 48, 46],⟨areaIndex (3,4,7),true,(36629/250000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(36629/250000)⟩, ⟨areaIndex (0,5,7),true,(284277/1000000)⟩, ⟨areaIndex (0,1,7),true,(12427/100000)⟩,
   ⟨areaIndex (3,4,7),true,(129011/1000000)⟩, ⟨areaIndex (2,7,9),true,(2289/20000)⟩, ⟨areaIndex (3,4,7),true,(123339/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(118281/1000000)⟩, ⟨areaIndex (2,7,8),true,(23989/250000)⟩, ⟨areaIndex (2,3,8),true,(59141/200000)⟩,
   ⟨areaIndex (4,5,7),true,(283013/1000000)⟩, ⟨areaIndex (2,3,5),false,(721/1000)⟩, ⟨areaIndex (0,2,5),true,(279/1000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,5), 7,3,8, false⟩,[13, 39, 4, 21, 8, 45, 6],⟨areaIndex (3,7,8),true,(15409/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,1, false⟩,[25, 43, 46, 49, 18, 81, 80],⟨areaIndex (0,1,8),true,(25889/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[26, 44, 47, 50, 29, 12],⟨areaIndex (2,3,8),false,(598821/1000000)⟩⟩, .support 13 ⟨areaIndex (0,1,3), areaIndex (1,3,4), areaIndex (0,1,4), (1156/625)⟩ [20, 33] ⟨areaIndex (0,1,4),true,(39891/250000)⟩,
   .support 14 ⟨areaIndex (0,3,9), areaIndex (0,5,9), areaIndex (3,5,9), (1156/625)⟩ [77, 35] ⟨areaIndex (3,5,9),true,(146237/1000000)⟩, .regular ⟨.polynomial 15,[7, 79, 66],⟨areaIndex (0,1,3),true,(31027/100000)⟩⟩,
   .regular ⟨.polynomial 16,[7, 74, 45],⟨areaIndex (0,5,9),true,(470277/1000000)⟩⟩, .regular ⟨.polynomial 17,[62, 59, 7],⟨areaIndex (2,3,4),true,(83129/250000)⟩⟩,
   .regular ⟨.polynomial 18,[63, 15, 7],⟨areaIndex (2,3,8),true,(78057/250000)⟩⟩, .regular ⟨.polynomial 19,[81, 47, 2, 51, 21],⟨areaIndex (0,5,8),true,(100071/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[2, 11, 59, 86, 63, 84, 20],⟨areaIndex (0,4,7),true,(10399/50000)⟩⟩, .regular ⟨.polynomial 21,[3, 4, 60, 86, 64, 84, 21],⟨areaIndex (0,4,9),true,(187769/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(187769/500000)⟩, ⟨areaIndex (0,4,7),true,(10399/50000)⟩, ⟨areaIndex (0,5,8),true,(100071/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(78057/250000)⟩, ⟨areaIndex (2,3,4),true,(83129/250000)⟩, ⟨areaIndex (0,5,9),true,(470277/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(31027/100000)⟩, ⟨areaIndex (3,5,9),true,(146237/1000000)⟩, ⟨areaIndex (0,1,4),true,(39891/250000)⟩,
   ⟨areaIndex (2,3,8),false,(598821/1000000)⟩, ⟨areaIndex (0,1,8),true,(25889/200000)⟩, ⟨areaIndex (3,7,8),true,(15409/125000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 22,[89, 73, 64, 6, 1, 79, 42],⟨areaIndex (0,2,7),true,(24583/250000)⟩⟩, .regular ⟨.polynomial 2,[66, 74, 22, 80, 65, 75, 43],⟨areaIndex (2,5,7),true,(118131/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[81, 23, 76, 66, 79, 14, 24],⟨areaIndex (1,4,7),true,(13767/125000)⟩⟩, .regular ⟨.polynomial 24,[93, 57, 71, 86, 26, 63, 50],⟨areaIndex (2,4,8),true,(103169/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[11, 87, 9, 64, 89, 58, 51],⟨areaIndex (4,8,9),true,(2957/31250)⟩⟩, .regular ⟨.polynomial 26,[95, 59, 9, 7, 94, 62, 31],⟨areaIndex (2,5,8),true,(31489/250000)⟩⟩,
   .regular ⟨.polynomial 27,[65, 8, 6, 63, 91, 60, 32],⟨areaIndex (5,8,9),true,(48933/500000)⟩⟩, .regular ⟨.polynomial 28,[11, 58, 68, 23, 72, 63, 29],⟨areaIndex (4,7,9),true,(64033/500000)⟩⟩,
   .regular ⟨.polynomial 29,[7, 94, 75],⟨areaIndex (0,2,3),true,(71083/250000)⟩⟩, .regular ⟨.polynomial 30,[92, 11, 63],⟨areaIndex (0,4,5),true,(286071/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[11, 90, 2],⟨areaIndex (0,4,9),true,(214523/500000)⟩⟩, .regular ⟨.polynomial 32,[7, 5, 65],⟨areaIndex (2,4,5),true,(2577/8000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(2577/8000)⟩, ⟨areaIndex (0,4,9),true,(214523/500000)⟩, ⟨areaIndex (0,4,5),true,(286071/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(71083/250000)⟩, ⟨areaIndex (4,7,9),true,(64033/500000)⟩, ⟨areaIndex (5,8,9),true,(48933/500000)⟩,
   ⟨areaIndex (2,5,8),true,(31489/250000)⟩, ⟨areaIndex (4,8,9),true,(2957/31250)⟩, ⟨areaIndex (2,4,8),true,(103169/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(13767/125000)⟩, ⟨areaIndex (2,5,7),true,(118131/1000000)⟩, ⟨areaIndex (0,2,7),true,(24583/250000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 33,[76, 28, 4],⟨areaIndex (2,4,9),true,(83879/250000)⟩⟩, .regular ⟨.polynomial 8,[11, 29, 64],⟨areaIndex (2,5,9),true,(325581/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[68, 9, 7],⟨areaIndex (4,5,9),true,(28549/100000)⟩⟩, .regular ⟨.polynomial 9,[21],⟨areaIndex (0,3,4),false,(68973/100000)⟩⟩,
   .regular ⟨.polynomial 35,[3],⟨areaIndex (2,4,5),false,(166121/250000)⟩⟩, .regular ⟨.polynomial 10,[2],⟨areaIndex (2,5,9),false,(71451/100000)⟩⟩,
   .regular ⟨.polynomial 10,[4],⟨areaIndex (4,5,9),false,(674419/1000000)⟩⟩, .regular ⟨.polynomial 11,[9],⟨areaIndex (0,2,5),true,(286071/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[8],⟨areaIndex (2,3,4),false,(5423/8000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[70, 88, 107, 20, 11, 9, 82],⟨areaIndex (4,5,7),true,(284301/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[67, 76, 24, 105, 21, 86, 20],⟨areaIndex (2,7,8),true,(96651/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[68, 77, 25, 106, 108, 82, 30],⟨areaIndex (3,8,9),true,(60837/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(60837/500000)⟩, ⟨areaIndex (2,7,8),true,(96651/1000000)⟩, ⟨areaIndex (4,5,7),true,(284301/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(5423/8000)⟩, ⟨areaIndex (0,2,5),true,(286071/1000000)⟩, ⟨areaIndex (4,5,9),false,(674419/1000000)⟩,
   ⟨areaIndex (2,5,9),false,(71451/100000)⟩, ⟨areaIndex (2,4,5),false,(166121/250000)⟩, ⟨areaIndex (0,3,4),false,(68973/100000)⟩,
   ⟨areaIndex (4,5,9),true,(28549/100000)⟩, ⟨areaIndex (2,5,9),true,(325581/1000000)⟩, ⟨areaIndex (2,4,9),true,(83879/250000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[66, 36, 21, 97, 100, 90, 11],⟨areaIndex (2,7,9),true,(15121/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[34, 36, 2, 92, 119, 31, 35],⟨areaIndex (0,1,7),true,(133727/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[63, 18, 1, 90, 6, 16, 31],⟨areaIndex (0,5,7),true,(311927/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,3,4, false⟩,[9, 78, 2, 25, 31, 88, 86],⟨areaIndex (3,4,7),true,(31133/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,3,8, false⟩,[10, 79, 3, 26, 31, 85, 4],⟨areaIndex (3,7,8),true,(5051/40000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,1, false⟩,[65, 83, 86, 89, 35, 37, 120],⟨areaIndex (0,1,8),true,(8649/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[66, 84, 87, 90, 9, 52],⟨areaIndex (2,3,8),false,(598819/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,5, true⟩,[12, 24, 26, 85, 21, 36],⟨areaIndex (0,5,8),true,(106361/1000000)⟩⟩,
   .support 13 ⟨areaIndex (0,1,3), areaIndex (1,3,4), areaIndex (0,1,4), (1156/625)⟩ [38, 74] ⟨areaIndex (0,1,4),true,(87497/500000)⟩, .support 37 ⟨areaIndex (0,5,9), areaIndex (0,3,9), areaIndex (0,3,5), (1156/625)⟩ [38, 79] ⟨areaIndex (0,3,5),true,(13507/50000)⟩,
   .regular ⟨.polynomial 15,[8, 120, 107],⟨areaIndex (0,1,3),true,(319727/1000000)⟩⟩, .regular ⟨.polynomial 38,[118, 3, 89],⟨areaIndex (0,4,5),true,(292361/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(292361/1000000)⟩, ⟨areaIndex (0,1,3),true,(319727/1000000)⟩, ⟨areaIndex (0,3,5),true,(13507/50000)⟩,
   ⟨areaIndex (0,1,4),true,(87497/500000)⟩, ⟨areaIndex (0,5,8),true,(106361/1000000)⟩, ⟨areaIndex (2,3,8),false,(598819/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(8649/62500)⟩, ⟨areaIndex (3,7,8),true,(5051/40000)⟩, ⟨areaIndex (3,4,7),true,(31133/200000)⟩,
   ⟨areaIndex (0,5,7),true,(311927/1000000)⟩, ⟨areaIndex (0,1,7),true,(133727/1000000)⟩, ⟨areaIndex (2,7,9),true,(15121/125000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 16,[9, 116, 87],⟨areaIndex (0,5,9),true,(497927/1000000)⟩⟩, .regular ⟨.polynomial 39,[110, 34, 9],⟨areaIndex (1,3,4),true,(358801/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[105, 102, 10],⟨areaIndex (2,3,4),true,(68333/200000)⟩⟩, .regular ⟨.polynomial 18,[106, 16, 10],⟨areaIndex (2,3,8),true,(157963/500000)⟩⟩,
   .regular ⟨.polynomial 40,[6, 99, 125, 101, 24],⟨areaIndex (3,5,9),true,(149281/1000000)⟩⟩, .regular ⟨.polynomial 41,[21, 102, 5, 109, 24],⟨areaIndex (0,3,5),true,(4753/15625)⟩⟩,
   .regular ⟨.polynomial 19,[6, 35, 5, 96, 23],⟨areaIndex (0,5,8),true,(111087/1000000)⟩⟩, .regular ⟨.polynomial 20,[4, 16, 104, 42, 31, 129, 65],⟨areaIndex (0,4,7),true,(45483/200000)⟩⟩,
   .regular ⟨.polynomial 22,[133, 117, 108, 9, 0, 123, 86],⟨areaIndex (0,2,7),true,(3177/31250)⟩⟩, .regular ⟨.polynomial 42,[9, 20, 30, 0, 8, 109, 89],⟨areaIndex (2,5,7),true,(125773/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[125, 24, 120, 110, 123, 18, 68],⟨areaIndex (1,4,7),true,(55741/500000)⟩⟩, .regular ⟨.polynomial 24,[38, 101, 115, 130, 27, 107, 94],⟨areaIndex (2,4,8),true,(104479/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(104479/1000000)⟩, ⟨areaIndex (1,4,7),true,(55741/500000)⟩, ⟨areaIndex (2,5,7),true,(125773/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(3177/31250)⟩, ⟨areaIndex (0,4,7),true,(45483/200000)⟩, ⟨areaIndex (0,5,8),true,(111087/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(4753/15625)⟩, ⟨areaIndex (3,5,9),true,(149281/1000000)⟩, ⟨areaIndex (2,3,8),true,(157963/500000)⟩,
   ⟨areaIndex (2,3,4),true,(68333/200000)⟩, ⟨areaIndex (1,3,4),true,(358801/1000000)⟩, ⟨areaIndex (0,5,9),true,(497927/1000000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 25,[7, 131, 11, 108, 133, 102, 95],⟨areaIndex (4,8,9),true,(24467/250000)⟩⟩, .regular ⟨.polynomial 43,[14, 103, 11, 6, 16, 106, 33],⟨areaIndex (1,5,8),true,(124493/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[41, 104, 11, 7, 139, 107, 34],⟨areaIndex (2,5,8),true,(27691/200000)⟩⟩, .regular ⟨.polynomial 27,[110, 8, 40, 108, 136, 105, 35],⟨areaIndex (5,8,9),true,(6903/62500)⟩⟩,
   .regular ⟨.polynomial 28,[13, 103, 113, 27, 40, 108, 74],⟨areaIndex (4,7,9),true,(13243/100000)⟩⟩, .regular ⟨.polynomial 29,[8, 139, 120],⟨areaIndex (0,2,3),true,(17979/62500)⟩⟩,
   .regular ⟨.polynomial 30,[137, 11, 108],⟨areaIndex (0,4,5),true,(297087/1000000)⟩⟩, .regular ⟨.polynomial 31,[11, 135, 2],⟨areaIndex (0,4,9),true,(90569/200000)⟩⟩,
   .regular ⟨.polynomial 44,[127, 6, 110],⟨areaIndex (1,4,5),true,(310493/1000000)⟩⟩, .regular ⟨.polynomial 32,[9, 6, 111],⟨areaIndex (2,4,5),true,(167967/500000)⟩⟩,
   .regular ⟨.polynomial 33,[122, 33, 5],⟨areaIndex (2,4,9),true,(173199/500000)⟩⟩, .regular ⟨.polynomial 8,[13, 34, 110],⟨areaIndex (2,5,9),true,(339741/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(339741/1000000)⟩, ⟨areaIndex (2,4,9),true,(173199/500000)⟩, ⟨areaIndex (2,4,5),true,(167967/500000)⟩,
   ⟨areaIndex (1,4,5),true,(310493/1000000)⟩, ⟨areaIndex (0,4,9),true,(90569/200000)⟩, ⟨areaIndex (0,4,5),true,(297087/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(17979/62500)⟩, ⟨areaIndex (4,7,9),true,(13243/100000)⟩, ⟨areaIndex (5,8,9),true,(6903/62500)⟩,
   ⟨areaIndex (2,5,8),true,(27691/200000)⟩, ⟨areaIndex (1,5,8),true,(124493/1000000)⟩, ⟨areaIndex (4,8,9),true,(24467/250000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 34,[114, 11, 8],⟨areaIndex (4,5,9),true,(75329/250000)⟩⟩, .regular ⟨.polynomial 9,[26],⟨areaIndex (0,3,4),false,(680273/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[3],⟨areaIndex (2,4,5),false,(326801/500000)⟩⟩, .regular ⟨.polynomial 10,[2],⟨areaIndex (2,5,9),false,(174671/250000)⟩⟩,
   .regular ⟨.polynomial 10,[4],⟨areaIndex (4,5,9),false,(660259/1000000)⟩⟩, .regular ⟨.polynomial 11,[10],⟨areaIndex (0,2,5),true,(297087/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[8],⟨areaIndex (2,3,4),false,(332033/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[116, 134, 153, 22, 12, 9, 128],⟨areaIndex (4,5,7),true,(286923/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[113, 122, 25, 151, 23, 132, 22],⟨areaIndex (2,7,8),true,(48983/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[114, 123, 26, 152, 154, 128, 28],⟨areaIndex (3,8,9),true,(122039/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[112, 42, 23, 143, 146, 136, 11],⟨areaIndex (2,7,9),true,(122223/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[4, 43, 135, 138, 148, 145, 14],⟨areaIndex (1,5,7),true,(169859/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(169859/1000000)⟩, ⟨areaIndex (2,7,9),true,(122223/1000000)⟩, ⟨areaIndex (3,8,9),true,(122039/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(48983/500000)⟩, ⟨areaIndex (4,5,7),true,(286923/1000000)⟩, ⟨areaIndex (2,3,4),false,(332033/500000)⟩,
   ⟨areaIndex (0,2,5),true,(297087/1000000)⟩, ⟨areaIndex (4,5,9),false,(660259/1000000)⟩, ⟨areaIndex (2,5,9),false,(174671/250000)⟩,
   ⟨areaIndex (2,4,5),false,(326801/500000)⟩, ⟨areaIndex (0,3,4),false,(680273/1000000)⟩, ⟨areaIndex (4,5,9),true,(75329/250000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[41, 43, 3, 139, 166, 37, 42],⟨areaIndex (0,1,7),true,(6857/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, false⟩,[10, 127, 22, 25, 34, 134],⟨areaIndex (3,4,8),true,(93213/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[111, 21, 3, 138, 8, 19, 37],⟨areaIndex (0,5,7),true,(162639/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,3,4, false⟩,[11, 126, 4, 29, 36, 136, 134],⟨areaIndex (3,4,7),true,(39659/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,3,8, false⟩,[12, 127, 5, 30, 36, 133, 6],⟨areaIndex (3,7,8),true,(1279/10000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,1, false⟩,[113, 131, 134, 3, 42, 44, 168],⟨areaIndex (0,1,8),true,(142363/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[114, 132, 135, 4, 11, 100],⟨areaIndex (2,3,8),false,(596611/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,5, true⟩,[14, 27, 30, 133, 24, 42],⟨areaIndex (0,5,8),true,(119831/1000000)⟩⟩,
   .support 13 ⟨areaIndex (0,1,3), areaIndex (1,3,4), areaIndex (0,1,4), (1156/625)⟩ [45, 122] ⟨areaIndex (0,1,4),true,(22541/125000)⟩, .regular ⟨.polynomial 15,[8, 167, 154],⟨areaIndex (0,1,3),true,(16157/50000)⟩⟩,
   .regular ⟨.polynomial 38,[165, 2, 136],⟨areaIndex (0,4,5),true,(305831/1000000)⟩⟩, .regular ⟨.polynomial 16,[8, 163, 134],⟨areaIndex (0,5,9),true,(255639/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(255639/500000)⟩, ⟨areaIndex (0,4,5),true,(305831/1000000)⟩, ⟨areaIndex (0,1,3),true,(16157/50000)⟩,
   ⟨areaIndex (0,1,4),true,(22541/125000)⟩, ⟨areaIndex (0,5,8),true,(119831/1000000)⟩, ⟨areaIndex (2,3,8),false,(596611/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(142363/1000000)⟩, ⟨areaIndex (3,7,8),true,(1279/10000)⟩, ⟨areaIndex (3,4,7),true,(39659/250000)⟩,
   ⟨areaIndex (0,5,7),true,(162639/500000)⟩, ⟨areaIndex (3,4,8),true,(93213/1000000)⟩, ⟨areaIndex (0,1,7),true,(6857/50000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 39,[157, 37, 8],⟨areaIndex (1,3,4),true,(181559/500000)⟩⟩, .regular ⟨.polynomial 45,[13, 155, 136],⟨areaIndex (1,5,9),true,(355859/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[153, 150, 10],⟨areaIndex (2,3,4),true,(86159/250000)⟩⟩, .regular ⟨.polynomial 18,[154, 18, 10],⟨areaIndex (2,3,8),true,(159433/500000)⟩⟩,
   .regular ⟨.polynomial 46,[14, 145, 142],⟨areaIndex (3,4,5),true,(279213/1000000)⟩⟩, .regular ⟨.polynomial 40,[47, 148, 174, 0, 27],⟨areaIndex (3,5,9),true,(156099/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[179, 1, 7, 3, 27],⟨areaIndex (0,3,4),true,(60823/200000)⟩⟩, .regular ⟨.polynomial 47,[4, 145, 43, 2, 28],⟨areaIndex (3,4,8),true,(9367/100000)⟩⟩,
   .regular ⟨.polynomial 41,[26, 3, 9, 160, 29],⟨areaIndex (0,3,5),true,(161339/500000)⟩⟩, .regular ⟨.polynomial 19,[10, 41, 9, 147, 28],⟨areaIndex (0,5,8),true,(61587/500000)⟩⟩,
   .regular ⟨.polynomial 20,[7, 19, 5, 49, 36, 180, 116],⟨areaIndex (0,4,7),true,(238183/1000000)⟩⟩, .regular ⟨.polynomial 22,[184, 168, 159, 13, 0, 174, 137],⟨areaIndex (0,2,7),true,(1033/10000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(1033/10000)⟩, ⟨areaIndex (0,4,7),true,(238183/1000000)⟩, ⟨areaIndex (0,5,8),true,(61587/500000)⟩,
   ⟨areaIndex (0,3,5),true,(161339/500000)⟩, ⟨areaIndex (3,4,8),true,(9367/100000)⟩, ⟨areaIndex (0,3,4),true,(60823/200000)⟩,
   ⟨areaIndex (3,5,9),true,(156099/1000000)⟩, ⟨areaIndex (3,4,5),true,(279213/1000000)⟩, ⟨areaIndex (2,3,8),true,(159433/500000)⟩,
   ⟨areaIndex (2,3,4),true,(86159/250000)⟩, ⟨areaIndex (1,5,9),true,(355859/1000000)⟩, ⟨areaIndex (1,3,4),true,(181559/500000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 42,[13, 25, 35, 0, 12, 160, 140],⟨areaIndex (2,5,7),true,(131859/1000000)⟩⟩, .regular ⟨.polynomial 23,[176, 29, 171, 161, 174, 21, 119],⟨areaIndex (1,4,7),true,(112203/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[44, 152, 166, 181, 32, 6, 145],⟨areaIndex (2,4,8),true,(53111/500000)⟩⟩, .regular ⟨.polynomial 25,[9, 182, 15, 7, 184, 153, 146],⟨areaIndex (4,8,9),true,(25097/250000)⟩⟩,
   .regular ⟨.polynomial 43,[18, 154, 15, 6, 19, 157, 38],⟨areaIndex (1,5,8),true,(134577/1000000)⟩⟩, .regular ⟨.polynomial 26,[47, 155, 14, 7, 190, 158, 39],⟨areaIndex (2,5,8),true,(36861/250000)⟩⟩,
   .regular ⟨.polynomial 27,[161, 8, 46, 159, 187, 156, 40],⟨areaIndex (5,8,9),true,(116889/1000000)⟩⟩, .regular ⟨.polynomial 28,[16, 154, 14, 32, 45, 159, 125],⟨areaIndex (4,7,9),true,(33779/250000)⟩⟩,
   .regular ⟨.polynomial 29,[8, 190, 171],⟨areaIndex (0,2,3),true,(2893/10000)⟩⟩, .regular ⟨.polynomial 30,[188, 11, 159],⟨areaIndex (0,4,5),true,(154587/500000)⟩⟩,
   .regular ⟨.polynomial 31,[11, 186, 2],⟨areaIndex (0,4,9),true,(466299/1000000)⟩⟩, .regular ⟨.polynomial 44,[178, 6, 161],⟨areaIndex (1,4,5),true,(320577/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(320577/1000000)⟩, ⟨areaIndex (0,4,9),true,(466299/1000000)⟩, ⟨areaIndex (0,4,5),true,(154587/500000)⟩,
   ⟨areaIndex (0,2,3),true,(2893/10000)⟩, ⟨areaIndex (4,7,9),true,(33779/250000)⟩, ⟨areaIndex (5,8,9),true,(116889/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(36861/250000)⟩, ⟨areaIndex (1,5,8),true,(134577/1000000)⟩, ⟨areaIndex (4,8,9),true,(25097/250000)⟩,
   ⟨areaIndex (2,4,8),true,(53111/500000)⟩, ⟨areaIndex (1,4,7),true,(112203/1000000)⟩, ⟨areaIndex (2,5,7),true,(131859/1000000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 32,[9, 6, 162],⟨areaIndex (2,4,5),true,(173333/500000)⟩⟩, .regular ⟨.polynomial 33,[173, 38, 5],⟨areaIndex (2,4,9),true,(350339/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[13, 39, 161],⟨areaIndex (2,5,9),true,(173541/500000)⟩⟩, .regular ⟨.polynomial 48,[19, 168, 165],⟨areaIndex (3,4,5),true,(27967/100000)⟩⟩,
   .regular ⟨.polynomial 34,[166, 12, 9],⟨areaIndex (4,5,9),true,(310277/1000000)⟩⟩, .regular ⟨.polynomial 9,[22],⟨areaIndex (0,1,3),false,(139177/200000)⟩⟩,
   .regular ⟨.polynomial 9,[32],⟨areaIndex (0,3,4),false,(33843/50000)⟩⟩, .regular ⟨.polynomial 35,[6],⟨areaIndex (2,4,9),false,(326667/500000)⟩⟩,
   .regular ⟨.polynomial 35,[6],⟨areaIndex (2,4,5),false,(649661/1000000)⟩⟩, .regular ⟨.polynomial 10,[4],⟨areaIndex (2,5,9),false,(689723/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[7],⟨areaIndex (4,5,9),false,(326459/500000)⟩⟩, .regular ⟨.polynomial 11,[13],⟨areaIndex (0,2,5),true,(154587/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(154587/500000)⟩, ⟨areaIndex (4,5,9),false,(326459/500000)⟩, ⟨areaIndex (2,5,9),false,(689723/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(649661/1000000)⟩, ⟨areaIndex (2,4,9),false,(326667/500000)⟩, ⟨areaIndex (0,3,4),false,(33843/50000)⟩,
   ⟨areaIndex (0,1,3),false,(139177/200000)⟩, ⟨areaIndex (4,5,9),true,(310277/1000000)⟩, ⟨areaIndex (3,4,5),true,(27967/100000)⟩,
   ⟨areaIndex (2,5,9),true,(173541/500000)⟩, ⟨areaIndex (2,4,9),true,(350339/1000000)⟩, ⟨areaIndex (2,4,5),true,(173333/500000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 12,[8],⟨areaIndex (2,3,5),false,(72033/100000)⟩⟩, .regular ⟨.polynomial 36,[12],⟨areaIndex (2,3,4),false,(326667/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,5,8, true⟩,[8, 195, 208, 49, 28, 21, 179],⟨areaIndex (5,7,8),true,(102589/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[172, 190, 209, 27, 206, 24, 31],⟨areaIndex (4,7,8),true,(3779/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[169, 178, 30, 207, 28, 188, 27],⟨areaIndex (2,7,8),true,(24723/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[170, 179, 31, 208, 210, 184, 35],⟨areaIndex (3,8,9),true,(15357/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[168, 50, 28, 199, 202, 192, 16],⟨areaIndex (2,7,9),true,(122677/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[48, 50, 2, 194, 221, 45, 49],⟨areaIndex (0,1,7),true,(138841/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, false⟩,[11, 182, 26, 29, 41, 16],⟨areaIndex (3,4,8),true,(47531/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,4,9, true⟩,[12, 183, 27, 30, 19, 16],⟨areaIndex (4,8,9),true,(100883/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[14, 26, 3, 194, 10, 24, 46],⟨areaIndex (0,5,7),true,(168971/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,1,5, true⟩,[15, 27, 4, 195, 208, 23, 45],⟨areaIndex (1,5,7),true,(173149/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(173149/1000000)⟩, ⟨areaIndex (0,5,7),true,(168971/500000)⟩, ⟨areaIndex (4,8,9),true,(100883/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(47531/500000)⟩, ⟨areaIndex (0,1,7),true,(138841/1000000)⟩, ⟨areaIndex (2,7,9),true,(122677/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(15357/125000)⟩, ⟨areaIndex (2,7,8),true,(24723/250000)⟩, ⟨areaIndex (4,7,8),true,(3779/40000)⟩,
   ⟨areaIndex (5,7,8),true,(102589/1000000)⟩, ⟨areaIndex (2,3,4),false,(326667/500000)⟩, ⟨areaIndex (2,3,5),false,(72033/100000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,5), 7,3,4, false⟩,[14, 183, 5, 35, 45, 20, 191],⟨areaIndex (3,4,7),true,(160131/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,3,8, false⟩,[15, 184, 6, 36, 45, 190, 7],⟨areaIndex (3,7,8),true,(64581/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,1, false⟩,[170, 188, 191, 5, 52, 53, 225],⟨areaIndex (0,1,8),true,(71881/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,5, true⟩,[16, 32, 5, 189, 29, 51],⟨areaIndex (0,5,8),true,(5127/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,2,3, true⟩,[17, 33, 6, 190, 14, 15, 202],⟨areaIndex (2,3,8),false,(74061/125000)⟩⟩, .support 13 ⟨areaIndex (0,1,3), areaIndex (1,3,4), areaIndex (0,1,4), (1156/625)⟩ [55, 179] ⟨areaIndex (0,1,4),true,(182253/1000000)⟩,
   .regular ⟨.polynomial 15,[10, 224, 211],⟨areaIndex (0,1,3),true,(324841/1000000)⟩⟩, .regular ⟨.polynomial 38,[222, 3, 193],⟨areaIndex (0,4,5),true,(12567/40000)⟩⟩,
   .regular ⟨.polynomial 16,[9, 220, 191],⟨areaIndex (0,5,9),true,(261971/500000)⟩⟩, .regular ⟨.polynomial 39,[214, 43, 8],⟨areaIndex (1,3,4),true,(182667/500000)⟩⟩,
   .regular ⟨.polynomial 45,[10, 212, 193],⟨areaIndex (1,5,9),true,(359149/1000000)⟩⟩, .regular ⟨.polynomial 17,[210, 207, 10],⟨areaIndex (2,3,4),true,(346131/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(346131/1000000)⟩, ⟨areaIndex (1,5,9),true,(359149/1000000)⟩, ⟨areaIndex (1,3,4),true,(182667/500000)⟩,
   ⟨areaIndex (0,5,9),true,(261971/500000)⟩, ⟨areaIndex (0,4,5),true,(12567/40000)⟩, ⟨areaIndex (0,1,3),true,(324841/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(182253/1000000)⟩, ⟨areaIndex (2,3,8),false,(74061/125000)⟩, ⟨areaIndex (0,5,8),true,(5127/40000)⟩,
   ⟨areaIndex (0,1,8),true,(71881/500000)⟩, ⟨areaIndex (3,7,8),true,(64581/500000)⟩, ⟨areaIndex (3,4,7),true,(160131/1000000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 18,[211, 19, 10],⟨areaIndex (2,3,8),true,(160527/500000)⟩⟩, .regular ⟨.polynomial 46,[16, 202, 199],⟨areaIndex (3,4,5),true,(140531/500000)⟩⟩,
   .regular ⟨.polynomial 49,[200, 22, 23],⟨areaIndex (4,5,7),true,(18129/62500)⟩⟩, .regular ⟨.polynomial 50,[201, 17, 44],⟨areaIndex (4,5,9),true,(77693/250000)⟩⟩,
   .regular ⟨.polynomial 40,[55, 207, 233, 2, 33],⟨areaIndex (3,5,9),true,(40047/250000)⟩⟩, .regular ⟨.polynomial 47,[5, 203, 50, 3, 32],⟨areaIndex (3,4,8),true,(95503/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[30, 4, 10, 218, 33],⟨areaIndex (0,3,5),true,(84021/250000)⟩⟩, .regular ⟨.polynomial 19,[11, 48, 10, 205, 32],⟨areaIndex (0,5,8),true,(65437/500000)⟩⟩,
   .regular ⟨.polynomial 20,[8, 21, 6, 56, 43, 238, 31],⟨areaIndex (0,4,7),true,(4949/20000)⟩⟩, .regular ⟨.polynomial 22,[242, 226, 217, 14, 0, 232, 195],⟨areaIndex (0,2,7),true,(20913/200000)⟩⟩,
   .regular ⟨.polynomial 42,[14, 27, 6, 0, 13, 218, 198],⟨areaIndex (2,5,7),true,(68037/500000)⟩⟩, .regular ⟨.polynomial 51,[15, 211, 7, 241, 14, 22, 199],⟨areaIndex (3,5,7),true,(2017/12500)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(2017/12500)⟩, ⟨areaIndex (2,5,7),true,(68037/500000)⟩, ⟨areaIndex (0,2,7),true,(20913/200000)⟩,
   ⟨areaIndex (0,4,7),true,(4949/20000)⟩, ⟨areaIndex (0,5,8),true,(65437/500000)⟩, ⟨areaIndex (0,3,5),true,(84021/250000)⟩,
   ⟨areaIndex (3,4,8),true,(95503/1000000)⟩, ⟨areaIndex (3,5,9),true,(40047/250000)⟩, ⟨areaIndex (4,5,9),true,(77693/250000)⟩,
   ⟨areaIndex (4,5,7),true,(18129/62500)⟩, ⟨areaIndex (3,4,5),true,(140531/500000)⟩, ⟨areaIndex (2,3,8),true,(160527/500000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 23,[235, 9, 230, 220, 233, 23, 35],⟨areaIndex (1,4,7),true,(56453/500000)⟩⟩, .regular ⟨.polynomial 24,[52, 211, 225, 240, 37, 7, 204],⟨areaIndex (2,4,8),true,(4333/40000)⟩⟩,
   .regular ⟨.polynomial 25,[9, 241, 17, 8, 243, 212, 205],⟨areaIndex (4,8,9),true,(103259/1000000)⟩⟩, .regular ⟨.polynomial 43,[20, 213, 17, 7, 21, 216, 44],⟨areaIndex (1,5,8),true,(140313/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[55, 214, 16, 8, 249, 217, 45],⟨areaIndex (2,5,8),true,(76311/500000)⟩⟩, .regular ⟨.polynomial 27,[220, 9, 54, 218, 246, 215, 46],⟨areaIndex (5,8,9),true,(24077/200000)⟩⟩,
   .regular ⟨.polynomial 28,[18, 213, 16, 35, 53, 218, 41],⟨areaIndex (4,7,9),true,(4291/31250)⟩⟩, .regular ⟨.polynomial 29,[9, 249, 230],⟨areaIndex (0,2,3),true,(58113/200000)⟩⟩,
   .regular ⟨.polynomial 30,[247, 12, 218],⟨areaIndex (0,4,5),true,(158437/500000)⟩⟩, .regular ⟨.polynomial 31,[12, 245, 2],⟨areaIndex (0,4,9),true,(238881/500000)⟩⟩,
   .regular ⟨.polynomial 44,[237, 6, 220],⟨areaIndex (1,4,5),true,(326313/1000000)⟩⟩, .regular ⟨.polynomial 32,[9, 6, 221],⟨areaIndex (2,4,5),true,(353947/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(353947/1000000)⟩, ⟨areaIndex (1,4,5),true,(326313/1000000)⟩, ⟨areaIndex (0,4,9),true,(238881/500000)⟩,
   ⟨areaIndex (0,4,5),true,(158437/500000)⟩, ⟨areaIndex (0,2,3),true,(58113/200000)⟩, ⟨areaIndex (4,7,9),true,(4291/31250)⟩,
   ⟨areaIndex (5,8,9),true,(24077/200000)⟩, ⟨areaIndex (2,5,8),true,(76311/500000)⟩, ⟨areaIndex (1,5,8),true,(140313/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(103259/1000000)⟩, ⟨areaIndex (2,4,8),true,(4333/40000)⟩, ⟨areaIndex (1,4,7),true,(56453/500000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 33,[232, 41, 5],⟨areaIndex (2,4,9),true,(352989/1000000)⟩⟩, .regular ⟨.polynomial 8,[14, 42, 220],⟨areaIndex (2,5,9),true,(351751/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[20, 227, 224],⟨areaIndex (3,4,5),true,(281503/1000000)⟩⟩, .regular ⟨.polynomial 34,[225, 12, 9],⟨areaIndex (4,5,9),true,(79161/250000)⟩⟩,
   .regular ⟨.polynomial 9,[33],⟨areaIndex (0,3,4),false,(675159/1000000)⟩⟩, .regular ⟨.polynomial 35,[5],⟨areaIndex (2,4,9),false,(646053/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[5],⟨areaIndex (2,4,5),false,(647011/1000000)⟩⟩, .regular ⟨.polynomial 10,[3],⟨areaIndex (2,5,9),false,(170839/250000)⟩⟩,
   .regular ⟨.polynomial 10,[6],⟨areaIndex (4,5,9),false,(648249/1000000)⟩⟩, .regular ⟨.polynomial 11,[12],⟨areaIndex (0,2,5),true,(158437/500000)⟩⟩,
   .regular ⟨.polynomial 12,[7],⟨areaIndex (2,3,5),false,(718497/1000000)⟩⟩, .regular ⟨.polynomial 36,[11],⟨areaIndex (2,3,4),false,(646053/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(646053/1000000)⟩, ⟨areaIndex (2,3,5),false,(718497/1000000)⟩, ⟨areaIndex (0,2,5),true,(158437/500000)⟩,
   ⟨areaIndex (4,5,9),false,(648249/1000000)⟩, ⟨areaIndex (2,5,9),false,(170839/250000)⟩, ⟨areaIndex (2,4,5),false,(647011/1000000)⟩,
   ⟨areaIndex (2,4,9),false,(646053/1000000)⟩, ⟨areaIndex (0,3,4),false,(675159/1000000)⟩, ⟨areaIndex (4,5,9),true,(79161/250000)⟩,
   ⟨areaIndex (3,4,5),true,(281503/1000000)⟩, ⟨areaIndex (2,5,9),true,(351751/1000000)⟩, ⟨areaIndex (2,4,9),true,(352989/1000000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[229, 247, 266, 26, 15, 12, 9],⟨areaIndex (4,5,7),true,(29289/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[226, 235, 29, 264, 27, 245, 26],⟨areaIndex (2,7,8),true,(99549/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[227, 236, 30, 265, 267, 241, 33],⟨areaIndex (3,8,9),true,(61673/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[225, 50, 26, 256, 259, 249, 14],⟨areaIndex (2,7,9),true,(122983/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[47, 50, 2, 251, 278, 45, 49],⟨areaIndex (0,1,7),true,(139921/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, false⟩,[10, 239, 24, 27, 41, 14],⟨areaIndex (3,4,8),true,(48441/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,4,9, true⟩,[11, 240, 25, 28, 17, 14],⟨areaIndex (4,8,9),true,(103751/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[13, 24, 3, 251, 9, 22, 46],⟨areaIndex (0,5,7),true,(346681/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,1,5, true⟩,[14, 25, 4, 252, 265, 21, 45],⟨areaIndex (1,5,7),true,(87863/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,3,4, false⟩,[13, 240, 5, 34, 45, 18, 248],⟨areaIndex (3,4,7),true,(80687/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,3,8, false⟩,[14, 241, 6, 35, 45, 247, 7],⟨areaIndex (3,7,8),true,(130079/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,1, false⟩,[227, 245, 248, 5, 52, 53, 282],⟨areaIndex (0,1,8),true,(72171/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(72171/500000)⟩, ⟨areaIndex (3,7,8),true,(130079/1000000)⟩, ⟨areaIndex (3,4,7),true,(80687/500000)⟩,
   ⟨areaIndex (1,5,7),true,(87863/500000)⟩, ⟨areaIndex (0,5,7),true,(346681/1000000)⟩, ⟨areaIndex (4,8,9),true,(103751/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(48441/500000)⟩, ⟨areaIndex (0,1,7),true,(139921/1000000)⟩, ⟨areaIndex (2,7,9),true,(122983/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(61673/500000)⟩, ⟨areaIndex (2,7,8),true,(99549/1000000)⟩, ⟨areaIndex (4,5,7),true,(29289/100000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,9), 8,0,5, true⟩,[15, 30, 5, 246, 27, 51],⟨areaIndex (0,5,8),true,(33503/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,2,3, true⟩,[16, 31, 6, 247, 13, 14, 259],⟨areaIndex (2,3,8),false,(36789/62500)⟩⟩,
   .support 13 ⟨areaIndex (0,1,3), areaIndex (1,3,4), areaIndex (0,1,4), (1156/625)⟩ [55, 236] ⟨areaIndex (0,1,4),true,(45803/250000)⟩, .regular ⟨.polynomial 15,[10, 281, 268],⟨areaIndex (0,1,3),true,(325921/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[279, 3, 250],⟨areaIndex (0,4,5),true,(80003/250000)⟩⟩, .regular ⟨.polynomial 16,[9, 277, 248],⟨areaIndex (0,5,9),true,(532681/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[271, 41, 8],⟨areaIndex (1,3,4),true,(4591/12500)⟩⟩, .regular ⟨.polynomial 52,[272, 10, 43],⟨areaIndex (1,3,5),true,(215043/500000)⟩⟩,
   .regular ⟨.polynomial 45,[11, 270, 251],⟨areaIndex (1,5,9),true,(180863/500000)⟩⟩, .regular ⟨.polynomial 17,[268, 265, 11],⟨areaIndex (2,3,4),true,(173687/500000)⟩⟩,
   .regular ⟨.polynomial 18,[269, 20, 11],⟨areaIndex (2,3,8),true,(80657/250000)⟩⟩, .regular ⟨.polynomial 53,[48, 19, 254],⟨areaIndex (2,5,9),true,(352057/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(352057/1000000)⟩, ⟨areaIndex (2,3,8),true,(80657/250000)⟩, ⟨areaIndex (2,3,4),true,(173687/500000)⟩,
   ⟨areaIndex (1,5,9),true,(180863/500000)⟩, ⟨areaIndex (1,3,5),true,(215043/500000)⟩, ⟨areaIndex (1,3,4),true,(4591/12500)⟩,
   ⟨areaIndex (0,5,9),true,(532681/1000000)⟩, ⟨areaIndex (0,4,5),true,(80003/250000)⟩, ⟨areaIndex (0,1,3),true,(325921/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(45803/250000)⟩, ⟨areaIndex (2,3,8),false,(36789/62500)⟩, ⟨areaIndex (0,5,8),true,(33503/250000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 46,[18, 261, 258],⟨areaIndex (3,4,5),true,(141441/500000)⟩⟩, .regular ⟨.polynomial 50,[259, 18, 43],⟨areaIndex (4,5,9),true,(19821/62500)⟩⟩,
   .regular ⟨.polynomial 54,[300, 2, 28, 282, 254],⟨areaIndex (1,2,5),true,(1877/20000)⟩⟩, .regular ⟨.polynomial 40,[56, 266, 292, 2, 34],⟨areaIndex (3,5,9),true,(163191/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[6, 262, 50, 3, 33],⟨areaIndex (3,4,8),true,(97291/1000000)⟩⟩, .regular ⟨.polynomial 41,[31, 4, 12, 277, 34],⟨areaIndex (0,3,5),true,(345471/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[13, 48, 12, 264, 33],⟨areaIndex (0,5,8),true,(16981/125000)⟩⟩, .regular ⟨.polynomial 20,[9, 23, 6, 57, 43, 297, 32],⟨areaIndex (0,4,7),true,(254593/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[34, 285, 57, 16, 24, 291, 253],⟨areaIndex (0,2,7),true,(13389/125000)⟩⟩, .regular ⟨.polynomial 42,[16, 29, 7, 0, 15, 277, 257],⟨areaIndex (2,5,7),true,(34899/250000)⟩⟩,
   .regular ⟨.polynomial 51,[17, 270, 8, 300, 16, 24, 258],⟨areaIndex (3,5,7),true,(2578/15625)⟩⟩, .regular ⟨.polynomial 23,[294, 34, 15, 279, 8, 25, 36],⟨areaIndex (1,4,7),true,(57329/500000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(57329/500000)⟩, ⟨areaIndex (3,5,7),true,(2578/15625)⟩, ⟨areaIndex (2,5,7),true,(34899/250000)⟩,
   ⟨areaIndex (0,2,7),true,(13389/125000)⟩, ⟨areaIndex (0,4,7),true,(254593/1000000)⟩, ⟨areaIndex (0,5,8),true,(16981/125000)⟩,
   ⟨areaIndex (0,3,5),true,(345471/1000000)⟩, ⟨areaIndex (3,4,8),true,(97291/1000000)⟩, ⟨areaIndex (3,5,9),true,(163191/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(1877/20000)⟩, ⟨areaIndex (4,5,9),true,(19821/62500)⟩, ⟨areaIndex (3,4,5),true,(141441/500000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 24,[52, 270, 284, 299, 38, 7, 263],⟨areaIndex (2,4,8),true,(54969/500000)⟩⟩, .regular ⟨.polynomial 25,[9, 300, 19, 8, 302, 271, 264],⟨areaIndex (4,8,9),true,(105607/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[22, 272, 19, 7, 23, 275, 45],⟨areaIndex (1,5,8),true,(14403/100000)⟩⟩, .regular ⟨.polynomial 26,[55, 273, 17, 8, 308, 276, 46],⟨areaIndex (2,5,8),true,(155981/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[279, 9, 54, 277, 305, 274, 47],⟨areaIndex (5,8,9),true,(15369/125000)⟩⟩, .regular ⟨.polynomial 28,[19, 272, 16, 37, 53, 277, 42],⟨areaIndex (4,7,9),true,(34799/250000)⟩⟩,
   .regular ⟨.polynomial 29,[9, 308, 289],⟨areaIndex (0,2,3),true,(36639/125000)⟩⟩, .regular ⟨.polynomial 30,[306, 12, 277],⟨areaIndex (0,4,5),true,(40231/125000)⟩⟩,
   .regular ⟨.polynomial 31,[12, 304, 2],⟨areaIndex (0,4,9),true,(486789/1000000)⟩⟩, .regular ⟨.polynomial 44,[296, 6, 279],⟨areaIndex (1,4,5),true,(33003/100000)⟩⟩,
   .regular ⟨.polynomial 32,[9, 6, 280],⟨areaIndex (2,4,5),true,(358919/1000000)⟩⟩, .regular ⟨.polynomial 33,[291, 43, 5],⟨areaIndex (2,4,9),true,(355179/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(355179/1000000)⟩, ⟨areaIndex (2,4,5),true,(358919/1000000)⟩, ⟨areaIndex (1,4,5),true,(33003/100000)⟩,
   ⟨areaIndex (0,4,9),true,(486789/1000000)⟩, ⟨areaIndex (0,4,5),true,(40231/125000)⟩, ⟨areaIndex (0,2,3),true,(36639/125000)⟩,
   ⟨areaIndex (4,7,9),true,(34799/250000)⟩, ⟨areaIndex (5,8,9),true,(15369/125000)⟩, ⟨areaIndex (2,5,8),true,(155981/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(14403/100000)⟩, ⟨areaIndex (4,8,9),true,(105607/1000000)⟩, ⟨areaIndex (2,4,8),true,(54969/500000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 8,[14, 44, 279],⟨areaIndex (2,5,9),true,(355579/1000000)⟩⟩, .regular ⟨.polynomial 48,[20, 286, 283],⟨areaIndex (3,4,5),true,(283291/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[284, 12, 9],⟨areaIndex (4,5,9),true,(321559/1000000)⟩⟩, .regular ⟨.polynomial 9,[35],⟨areaIndex (0,3,4),false,(674079/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[5],⟨areaIndex (2,4,9),false,(641081/1000000)⟩⟩, .regular ⟨.polynomial 35,[5],⟨areaIndex (2,4,5),false,(644821/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[3],⟨areaIndex (2,5,9),false,(678441/1000000)⟩⟩, .regular ⟨.polynomial 10,[6],⟨areaIndex (4,5,9),false,(644421/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[12],⟨areaIndex (0,2,5),true,(40231/125000)⟩⟩, .regular ⟨.polynomial 12,[7],⟨areaIndex (2,3,5),false,(716709/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[11],⟨areaIndex (2,3,4),false,(641081/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[288, 306, 325, 26, 15, 12, 9],⟨areaIndex (4,5,7),true,(5907/20000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(5907/20000)⟩, ⟨areaIndex (2,3,4),false,(641081/1000000)⟩, ⟨areaIndex (2,3,5),false,(716709/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(40231/125000)⟩, ⟨areaIndex (4,5,9),false,(644421/1000000)⟩, ⟨areaIndex (2,5,9),false,(678441/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(644821/1000000)⟩, ⟨areaIndex (2,4,9),false,(641081/1000000)⟩, ⟨areaIndex (0,3,4),false,(674079/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(321559/1000000)⟩, ⟨areaIndex (3,4,5),true,(283291/1000000)⟩, ⟨areaIndex (2,5,9),true,(355579/1000000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[285, 294, 29, 323, 27, 304, 26],⟨areaIndex (2,7,8),true,(25069/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[286, 295, 30, 324, 326, 300, 33],⟨areaIndex (3,8,9),true,(61853/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[284, 52, 26, 315, 318, 308, 14],⟨areaIndex (2,7,9),true,(24647/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[49, 52, 2, 310, 337, 47, 51],⟨areaIndex (0,1,7),true,(140791/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, false⟩,[10, 298, 24, 27, 42, 14],⟨areaIndex (3,4,8),true,(98399/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,4,9, true⟩,[11, 299, 25, 28, 17, 14],⟨areaIndex (4,8,9),true,(106049/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[13, 24, 3, 310, 9, 22, 48],⟨areaIndex (0,5,7),true,(352433/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,1,5, true⟩,[14, 25, 4, 311, 40, 21, 46],⟨areaIndex (1,5,7),true,(17811/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,3,4, false⟩,[13, 299, 5, 34, 46, 18, 307],⟨areaIndex (3,4,7),true,(81217/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,3,8, false⟩,[14, 300, 6, 35, 46, 306, 7],⟨areaIndex (3,7,8),true,(26159/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,1, false⟩,[286, 304, 307, 5, 54, 55, 341],⟨areaIndex (0,1,8),true,(36167/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,5, true⟩,[15, 30, 5, 305, 27, 53],⟨areaIndex (0,5,8),true,(138281/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(138281/1000000)⟩, ⟨areaIndex (0,1,8),true,(36167/250000)⟩, ⟨areaIndex (3,7,8),true,(26159/200000)⟩,
   ⟨areaIndex (3,4,7),true,(81217/500000)⟩, ⟨areaIndex (1,5,7),true,(17811/100000)⟩, ⟨areaIndex (0,5,7),true,(352433/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(106049/1000000)⟩, ⟨areaIndex (3,4,8),true,(98399/1000000)⟩, ⟨areaIndex (0,1,7),true,(140791/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(24647/200000)⟩, ⟨areaIndex (3,8,9),true,(61853/500000)⟩, ⟨areaIndex (2,7,8),true,(25069/250000)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,9), 8,2,3, true⟩,[16, 31, 6, 306, 13, 14, 318],⟨areaIndex (2,3,8),false,(292713/500000)⟩⟩, .support 13 ⟨areaIndex (0,1,3), areaIndex (1,3,4), areaIndex (0,1,4), (1156/625)⟩ [57, 295] ⟨areaIndex (0,1,4),true,(183821/1000000)⟩,
   .regular ⟨.polynomial 15,[10, 340, 327],⟨areaIndex (0,1,3),true,(326791/1000000)⟩⟩, .regular ⟨.polynomial 38,[338, 3, 309],⟨areaIndex (0,4,5),true,(324281/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[9, 336, 307],⟨areaIndex (0,5,9),true,(538433/1000000)⟩⟩, .regular ⟨.polynomial 39,[330, 41, 8],⟨areaIndex (1,3,4),true,(92523/250000)⟩⟩,
   .regular ⟨.polynomial 52,[331, 10, 43],⟨areaIndex (1,3,5),true,(218051/500000)⟩⟩, .regular ⟨.polynomial 45,[11, 329, 310],⟨areaIndex (1,5,9),true,(36411/100000)⟩⟩,
   .regular ⟨.polynomial 17,[327, 324, 11],⟨areaIndex (2,3,4),true,(174217/500000)⟩⟩, .regular ⟨.polynomial 18,[328, 20, 11],⟨areaIndex (2,3,8),true,(324071/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[326, 19, 40],⟨areaIndex (2,4,9),true,(355431/1000000)⟩⟩, .regular ⟨.polynomial 53,[49, 20, 314],⟨areaIndex (2,5,9),true,(355831/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(355831/1000000)⟩, ⟨areaIndex (2,4,9),true,(355431/1000000)⟩, ⟨areaIndex (2,3,8),true,(324071/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(174217/500000)⟩, ⟨areaIndex (1,5,9),true,(36411/100000)⟩, ⟨areaIndex (1,3,5),true,(218051/500000)⟩,
   ⟨areaIndex (1,3,4),true,(92523/250000)⟩, ⟨areaIndex (0,5,9),true,(538433/1000000)⟩, ⟨areaIndex (0,4,5),true,(324281/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(326791/1000000)⟩, ⟨areaIndex (0,1,4),true,(183821/1000000)⟩, ⟨areaIndex (2,3,8),false,(292713/500000)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 46,[19, 321, 318],⟨areaIndex (3,4,5),true,(284399/1000000)⟩⟩, .regular ⟨.polynomial 50,[319, 19, 44],⟨areaIndex (4,5,9),true,(322001/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[360, 2, 29, 342, 314],⟨areaIndex (1,2,5),true,(47539/500000)⟩⟩, .regular ⟨.polynomial 57,[0, 4, 343, 40, 32],⟨areaIndex (1,2,4),true,(99011/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[58, 327, 353, 3, 36],⟨areaIndex (3,5,9),true,(1323/8000)⟩⟩, .regular ⟨.polynomial 47,[8, 323, 52, 4, 35],⟨areaIndex (3,4,8),true,(98741/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[33, 5, 14, 338, 36],⟨areaIndex (0,3,5),true,(176177/500000)⟩⟩, .regular ⟨.polynomial 19,[15, 50, 14, 325, 35],⟨areaIndex (0,5,8),true,(5583/40000)⟩⟩,
   .regular ⟨.polynomial 20,[11, 25, 7, 59, 45, 358, 34],⟨areaIndex (0,4,7),true,(130207/500000)⟩⟩, .regular ⟨.polynomial 55,[36, 346, 59, 18, 26, 352, 314],⟨areaIndex (0,2,7),true,(54701/500000)⟩⟩,
   .regular ⟨.polynomial 42,[18, 31, 8, 0, 17, 338, 318],⟨areaIndex (2,5,7),true,(142323/1000000)⟩⟩, .regular ⟨.polynomial 51,[19, 331, 9, 361, 18, 26, 319],⟨areaIndex (3,5,7),true,(8383/50000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(8383/50000)⟩, ⟨areaIndex (2,5,7),true,(142323/1000000)⟩, ⟨areaIndex (0,2,7),true,(54701/500000)⟩,
   ⟨areaIndex (0,4,7),true,(130207/500000)⟩, ⟨areaIndex (0,5,8),true,(5583/40000)⟩, ⟨areaIndex (0,3,5),true,(176177/500000)⟩,
   ⟨areaIndex (3,4,8),true,(98741/1000000)⟩, ⟨areaIndex (3,5,9),true,(1323/8000)⟩, ⟨areaIndex (1,2,4),true,(99011/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(47539/500000)⟩, ⟨areaIndex (4,5,9),true,(322001/1000000)⟩, ⟨areaIndex (3,4,5),true,(284399/1000000)⟩] ++ state24

theorem steps25_checked : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 23,[355, 36, 17, 340, 9, 27, 38],⟨areaIndex (1,4,7),true,(116461/1000000)⟩⟩, .regular ⟨.polynomial 24,[54, 331, 345, 360, 40, 7, 324],⟨areaIndex (2,4,8),true,(111287/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[9, 361, 21, 8, 363, 332, 325],⟨areaIndex (4,8,9),true,(671/6250)⟩⟩, .regular ⟨.polynomial 43,[24, 333, 21, 7, 25, 336, 47],⟨areaIndex (1,5,8),true,(73539/500000)⟩⟩,
   .regular ⟨.polynomial 26,[57, 334, 19, 8, 369, 337, 48],⟨areaIndex (2,5,8),true,(79361/500000)⟩⟩, .regular ⟨.polynomial 27,[340, 9, 56, 338, 366, 335, 49],⟨areaIndex (5,8,9),true,(124909/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[21, 333, 17, 39, 55, 338, 44],⟨areaIndex (4,7,9),true,(140687/1000000)⟩⟩, .regular ⟨.polynomial 29,[9, 369, 350],⟨areaIndex (0,2,3),true,(147701/500000)⟩⟩,
   .regular ⟨.polynomial 30,[367, 12, 338],⟨areaIndex (0,4,5),true,(13023/40000)⟩⟩, .regular ⟨.polynomial 31,[12, 365, 2],⟨areaIndex (0,4,9),true,(494101/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[357, 6, 340],⟨areaIndex (1,4,5),true,(166539/500000)⟩⟩, .regular ⟨.polynomial 32,[9, 6, 341],⟨areaIndex (2,4,5),true,(363009/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(363009/1000000)⟩, ⟨areaIndex (1,4,5),true,(166539/500000)⟩, ⟨areaIndex (0,4,9),true,(494101/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(13023/40000)⟩, ⟨areaIndex (0,2,3),true,(147701/500000)⟩, ⟨areaIndex (4,7,9),true,(140687/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(124909/1000000)⟩, ⟨areaIndex (2,5,8),true,(79361/500000)⟩, ⟨areaIndex (1,5,8),true,(73539/500000)⟩,
   ⟨areaIndex (4,8,9),true,(671/6250)⟩, ⟨areaIndex (2,4,8),true,(111287/1000000)⟩, ⟨areaIndex (1,4,7),true,(116461/1000000)⟩] ++ state25

theorem steps26_checked : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 33,[352, 45, 5],⟨areaIndex (2,4,9),true,(178461/500000)⟩⟩, .regular ⟨.polynomial 8,[14, 46, 340],⟨areaIndex (2,5,9),true,(179279/500000)⟩⟩,
   .regular ⟨.polynomial 48,[20, 347, 344],⟨areaIndex (3,4,5),true,(284741/1000000)⟩⟩, .regular ⟨.polynomial 34,[345, 12, 9],⟨areaIndex (4,5,9),true,(325269/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[37],⟨areaIndex (0,3,4),false,(673209/1000000)⟩⟩, .regular ⟨.polynomial 35,[5],⟨areaIndex (2,4,9),false,(636991/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[5],⟨areaIndex (2,4,5),false,(321539/500000)⟩⟩, .regular ⟨.polynomial 10,[3],⟨areaIndex (2,5,9),false,(674731/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[6],⟨areaIndex (4,5,9),false,(320721/500000)⟩⟩, .regular ⟨.polynomial 11,[12],⟨areaIndex (0,2,5),true,(13023/40000)⟩⟩,
   .regular ⟨.polynomial 12,[7],⟨areaIndex (2,3,5),false,(715259/1000000)⟩⟩, .regular ⟨.polynomial 36,[11],⟨areaIndex (2,3,4),false,(636991/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(636991/1000000)⟩, ⟨areaIndex (2,3,5),false,(715259/1000000)⟩, ⟨areaIndex (0,2,5),true,(13023/40000)⟩,
   ⟨areaIndex (4,5,9),false,(320721/500000)⟩, ⟨areaIndex (2,5,9),false,(674731/1000000)⟩, ⟨areaIndex (2,4,5),false,(321539/500000)⟩,
   ⟨areaIndex (2,4,9),false,(636991/1000000)⟩, ⟨areaIndex (0,3,4),false,(673209/1000000)⟩, ⟨areaIndex (4,5,9),true,(325269/1000000)⟩,
   ⟨areaIndex (3,4,5),true,(284741/1000000)⟩, ⟨areaIndex (2,5,9),true,(179279/500000)⟩, ⟨areaIndex (2,4,9),true,(178461/500000)⟩] ++ state26

theorem steps27_checked : replayFast facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[345, 354, 28, 383, 26, 364, 25],⟨areaIndex (2,7,8),true,(100877/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[346, 355, 29, 384, 386, 360, 32],⟨areaIndex (3,8,9),true,(1937/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[346, 19, 382, 29, 396, 34, 378],⟨areaIndex (1,2,7),true,(18727/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[345, 54, 26, 376, 379, 369, 14],⟨areaIndex (2,7,9),true,(123437/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[51, 54, 3, 371, 398, 49, 53],⟨areaIndex (0,1,7),true,(141493/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, false⟩,[10, 359, 24, 27, 44, 14],⟨areaIndex (3,4,8),true,(6229/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,4,9, true⟩,[11, 360, 25, 28, 17, 14],⟨areaIndex (4,8,9),true,(21581/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[13, 24, 3, 371, 9, 22, 50],⟨areaIndex (0,5,7),true,(89163/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,1,5, true⟩,[14, 25, 4, 372, 41, 21, 48],⟨areaIndex (1,5,7),true,(45119/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,3,4, false⟩,[13, 360, 5, 34, 48, 18, 368],⟨areaIndex (3,4,7),true,(40821/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,3,8, false⟩,[14, 361, 6, 35, 48, 367, 8],⟨areaIndex (3,7,8),true,(131381/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,1, false⟩,[347, 365, 368, 5, 56, 57, 402],⟨areaIndex (0,1,8),true,(18113/125000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(18113/125000)⟩, ⟨areaIndex (3,7,8),true,(131381/1000000)⟩, ⟨areaIndex (3,4,7),true,(40821/250000)⟩,
   ⟨areaIndex (1,5,7),true,(45119/250000)⟩, ⟨areaIndex (0,5,7),true,(89163/250000)⟩, ⟨areaIndex (4,8,9),true,(21581/200000)⟩,
   ⟨areaIndex (3,4,8),true,(6229/62500)⟩, ⟨areaIndex (0,1,7),true,(141493/1000000)⟩, ⟨areaIndex (2,7,9),true,(123437/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(18727/200000)⟩, ⟨areaIndex (3,8,9),true,(1937/15625)⟩, ⟨areaIndex (2,7,8),true,(100877/1000000)⟩] ++ state27

theorem steps28_checked : replayFast facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,9), 8,0,5, true⟩,[15, 30, 5, 366, 27, 55],⟨areaIndex (0,5,8),true,(17683/125000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,2,3, true⟩,[16, 31, 6, 367, 13, 14, 379],⟨areaIndex (2,3,8),false,(36427/62500)⟩⟩,
   .support 13 ⟨areaIndex (0,1,3), areaIndex (1,3,4), areaIndex (0,1,4), (1156/625)⟩ [59, 356] ⟨areaIndex (0,1,4),true,(23039/125000)⟩, .regular ⟨.polynomial 15,[10, 401, 388],⟨areaIndex (0,1,3),true,(327493/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[399, 3, 370],⟨areaIndex (0,4,5),true,(40933/125000)⟩⟩, .regular ⟨.polynomial 16,[9, 397, 368],⟨areaIndex (0,5,9),true,(135663/250000)⟩⟩,
   .regular ⟨.polynomial 39,[391, 41, 8],⟨areaIndex (1,3,4),true,(74549/200000)⟩⟩, .regular ⟨.polynomial 52,[392, 10, 43],⟨areaIndex (1,3,5),true,(27571/62500)⟩⟩,
   .regular ⟨.polynomial 45,[11, 390, 371],⟨areaIndex (1,5,9),true,(91619/250000)⟩⟩, .regular ⟨.polynomial 17,[388, 385, 11],⟨areaIndex (2,3,4),true,(87321/250000)⟩⟩,
   .regular ⟨.polynomial 18,[389, 21, 11],⟨areaIndex (2,3,8),true,(162629/500000)⟩⟩, .regular ⟨.polynomial 56,[387, 19, 40],⟨areaIndex (2,4,9),true,(89281/250000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(89281/250000)⟩, ⟨areaIndex (2,3,8),true,(162629/500000)⟩, ⟨areaIndex (2,3,4),true,(87321/250000)⟩,
   ⟨areaIndex (1,5,9),true,(91619/250000)⟩, ⟨areaIndex (1,3,5),true,(27571/62500)⟩, ⟨areaIndex (1,3,4),true,(74549/200000)⟩,
   ⟨areaIndex (0,5,9),true,(135663/250000)⟩, ⟨areaIndex (0,4,5),true,(40933/125000)⟩, ⟨areaIndex (0,1,3),true,(327493/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(23039/125000)⟩, ⟨areaIndex (2,3,8),false,(36427/62500)⟩, ⟨areaIndex (0,5,8),true,(17683/125000)⟩] ++ state28

theorem steps29_checked : replayFast facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 53,[49, 20, 375],⟨areaIndex (2,5,9),true,(8969/25000)⟩⟩, .regular ⟨.polynomial 46,[19, 382, 379],⟨areaIndex (3,4,5),true,(8927/31250)⟩⟩,
   .regular ⟨.polynomial 50,[380, 19, 44],⟨areaIndex (4,5,9),true,(162907/500000)⟩⟩, .regular ⟨.polynomial 54,[421, 2, 29, 403, 375],⟨areaIndex (1,2,5),true,(96011/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[0, 4, 404, 40, 32],⟨areaIndex (1,2,4),true,(100851/1000000)⟩⟩, .regular ⟨.polynomial 40,[58, 388, 414, 3, 36],⟨areaIndex (3,5,9),true,(20883/125000)⟩⟩,
   .regular ⟨.polynomial 47,[8, 384, 52, 4, 35],⟨areaIndex (3,4,8),true,(99947/1000000)⟩⟩, .regular ⟨.polynomial 41,[33, 5, 14, 399, 36],⟨areaIndex (0,3,5),true,(89417/250000)⟩⟩,
   .regular ⟨.polynomial 19,[15, 50, 14, 386, 35],⟨areaIndex (0,5,8),true,(35611/250000)⟩⟩, .regular ⟨.polynomial 20,[11, 25, 7, 59, 45, 419, 34],⟨areaIndex (0,4,7),true,(265057/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[36, 407, 59, 18, 26, 413, 375],⟨areaIndex (0,2,7),true,(111149/1000000)⟩⟩, .regular ⟨.polynomial 42,[18, 31, 8, 0, 17, 399, 379],⟨areaIndex (2,5,7),true,(144411/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(144411/1000000)⟩, ⟨areaIndex (0,2,7),true,(111149/1000000)⟩, ⟨areaIndex (0,4,7),true,(265057/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(35611/250000)⟩, ⟨areaIndex (0,3,5),true,(89417/250000)⟩, ⟨areaIndex (3,4,8),true,(99947/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(20883/125000)⟩, ⟨areaIndex (1,2,4),true,(100851/1000000)⟩, ⟨areaIndex (1,2,5),true,(96011/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(162907/500000)⟩, ⟨areaIndex (3,4,5),true,(8927/31250)⟩, ⟨areaIndex (2,5,9),true,(8969/25000)⟩] ++ state29

theorem steps30_checked : replayFast facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 58,[7, 60, 400, 16, 33, 10, 37],⟨areaIndex (1,4,7),true,(59197/500000)⟩⟩, .regular ⟨.polynomial 51,[20, 393, 10, 423, 19, 27, 381],⟨areaIndex (3,5,7),true,(84851/500000)⟩⟩,
   .regular ⟨.polynomial 24,[54, 392, 406, 421, 40, 7, 385],⟨areaIndex (2,4,8),true,(112393/1000000)⟩⟩, .regular ⟨.polynomial 25,[9, 422, 21, 8, 424, 393, 386],⟨areaIndex (4,8,9),true,(27189/250000)⟩⟩,
   .regular ⟨.polynomial 43,[24, 394, 21, 7, 25, 397, 47],⟨areaIndex (1,5,8),true,(149571/1000000)⟩⟩, .regular ⟨.polynomial 26,[57, 395, 19, 8, 430, 398, 48],⟨areaIndex (2,5,8),true,(40227/250000)⟩⟩,
   .regular ⟨.polynomial 27,[401, 9, 56, 399, 427, 396, 49],⟨areaIndex (5,8,9),true,(126477/1000000)⟩⟩, .regular ⟨.polynomial 28,[21, 394, 17, 39, 55, 399, 44],⟨areaIndex (4,7,9),true,(141913/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[9, 430, 411],⟨areaIndex (0,2,3),true,(297149/1000000)⟩⟩, .regular ⟨.polynomial 30,[428, 12, 399],⟨areaIndex (0,4,5),true,(82111/250000)⟩⟩,
   .regular ⟨.polynomial 31,[12, 426, 2],⟨areaIndex (0,4,9),true,(49997/100000)⟩⟩, .regular ⟨.polynomial 44,[418, 6, 401],⟨areaIndex (1,4,5),true,(335571/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(335571/1000000)⟩, ⟨areaIndex (0,4,9),true,(49997/100000)⟩, ⟨areaIndex (0,4,5),true,(82111/250000)⟩,
   ⟨areaIndex (0,2,3),true,(297149/1000000)⟩, ⟨areaIndex (4,7,9),true,(141913/1000000)⟩, ⟨areaIndex (5,8,9),true,(126477/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(40227/250000)⟩, ⟨areaIndex (1,5,8),true,(149571/1000000)⟩, ⟨areaIndex (4,8,9),true,(27189/250000)⟩,
   ⟨areaIndex (2,4,8),true,(112393/1000000)⟩, ⟨areaIndex (3,5,7),true,(84851/500000)⟩, ⟨areaIndex (1,4,7),true,(59197/500000)⟩] ++ state30

theorem steps31_checked : replayFast facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 32,[9, 6, 402],⟨areaIndex (2,4,5),true,(366301/1000000)⟩⟩, .regular ⟨.polynomial 33,[413, 45, 5],⟨areaIndex (2,4,9),true,(7167/20000)⟩⟩,
   .regular ⟨.polynomial 8,[14, 46, 401],⟨areaIndex (2,5,9),true,(22553/62500)⟩⟩, .regular ⟨.polynomial 48,[20, 408, 405],⟨areaIndex (3,4,5),true,(285947/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[406, 12, 9],⟨areaIndex (4,5,9),true,(328233/1000000)⟩⟩, .regular ⟨.polynomial 9,[37],⟨areaIndex (0,3,4),false,(672507/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[5],⟨areaIndex (2,4,9),false,(633699/1000000)⟩⟩, .regular ⟨.polynomial 35,[5],⟨areaIndex (2,4,5),false,(12833/20000)⟩⟩,
   .regular ⟨.polynomial 10,[3],⟨areaIndex (2,5,9),false,(671767/1000000)⟩⟩, .regular ⟨.polynomial 10,[6],⟨areaIndex (4,5,9),false,(39947/62500)⟩⟩,
   .regular ⟨.polynomial 11,[12],⟨areaIndex (0,2,5),true,(82111/250000)⟩⟩, .regular ⟨.polynomial 12,[7],⟨areaIndex (2,3,5),false,(714053/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(714053/1000000)⟩, ⟨areaIndex (0,2,5),true,(82111/250000)⟩, ⟨areaIndex (4,5,9),false,(39947/62500)⟩,
   ⟨areaIndex (2,5,9),false,(671767/1000000)⟩, ⟨areaIndex (2,4,5),false,(12833/20000)⟩, ⟨areaIndex (2,4,9),false,(633699/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(672507/1000000)⟩, ⟨areaIndex (4,5,9),true,(328233/1000000)⟩, ⟨areaIndex (3,4,5),true,(285947/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(22553/62500)⟩, ⟨areaIndex (2,4,9),true,(7167/20000)⟩, ⟨areaIndex (2,4,5),true,(366301/1000000)⟩] ++ state31

theorem steps32_checked : replayFast facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 36,[11],⟨areaIndex (2,3,4),false,(633699/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[406, 415, 28, 444, 26, 425, 25],⟨areaIndex (2,7,8),true,(101337/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[407, 416, 29, 445, 447, 421, 32],⟨areaIndex (3,8,9),true,(124171/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[407, 19, 443, 29, 457, 34, 439],⟨areaIndex (1,2,7),true,(93829/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[406, 54, 27, 437, 440, 430, 14],⟨areaIndex (2,7,9),true,(123601/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[51, 54, 3, 432, 459, 49, 53],⟨areaIndex (0,1,7),true,(142053/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, false⟩,[10, 420, 24, 27, 44, 14],⟨areaIndex (3,4,8),true,(100711/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,4,9, true⟩,[11, 421, 25, 28, 17, 14],⟨areaIndex (4,8,9),true,(13679/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[13, 24, 3, 432, 9, 22, 50],⟨areaIndex (0,5,7),true,(8997/25000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,1,5, true⟩,[14, 25, 4, 433, 41, 21, 48],⟨areaIndex (1,5,7),true,(182429/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,3,4, false⟩,[13, 421, 5, 34, 48, 18, 429],⟨areaIndex (3,4,7),true,(163981/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,3,8, false⟩,[14, 422, 6, 35, 48, 428, 8],⟨areaIndex (3,7,8),true,(65927/500000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(65927/500000)⟩, ⟨areaIndex (3,4,7),true,(163981/1000000)⟩, ⟨areaIndex (1,5,7),true,(182429/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(8997/25000)⟩, ⟨areaIndex (4,8,9),true,(13679/125000)⟩, ⟨areaIndex (3,4,8),true,(100711/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(142053/1000000)⟩, ⟨areaIndex (2,7,9),true,(123601/1000000)⟩, ⟨areaIndex (1,2,7),true,(93829/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(124171/1000000)⟩, ⟨areaIndex (2,7,8),true,(101337/1000000)⟩, ⟨areaIndex (2,3,4),false,(633699/1000000)⟩] ++ state32

theorem steps33_checked : replayFast facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,0,1, false⟩,[408, 426, 429, 5, 56, 57, 463],⟨areaIndex (0,1,8),true,(29019/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,5, true⟩,[15, 30, 5, 427, 27, 55],⟨areaIndex (0,5,8),true,(8997/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,2,3, true⟩,[16, 31, 6, 428, 13, 14, 440],⟨areaIndex (2,3,8),false,(290361/500000)⟩⟩, .regular ⟨.polynomial 15,[9, 461, 448],⟨areaIndex (0,1,3),true,(328053/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[459, 2, 430],⟨areaIndex (0,4,5),true,(10311/31250)⟩⟩, .regular ⟨.polynomial 16,[8, 457, 428],⟨areaIndex (0,5,9),true,(13647/25000)⟩⟩,
   .regular ⟨.polynomial 52,[451, 8, 40],⟨areaIndex (1,3,5),true,(445131/1000000)⟩⟩, .regular ⟨.polynomial 17,[446, 443, 8],⟨areaIndex (2,3,4),true,(349981/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[444, 15, 36],⟨areaIndex (2,4,9),true,(179257/500000)⟩⟩, .regular ⟨.polynomial 53,[45, 16, 432],⟨areaIndex (2,5,9),true,(90253/250000)⟩⟩,
   .regular ⟨.polynomial 46,[15, 439, 436],⟨areaIndex (3,4,5),true,(286711/1000000)⟩⟩, .regular ⟨.polynomial 50,[437, 15, 40],⟨areaIndex (4,5,9),true,(328909/1000000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(328909/1000000)⟩, ⟨areaIndex (3,4,5),true,(286711/1000000)⟩, ⟨areaIndex (2,5,9),true,(90253/250000)⟩,
   ⟨areaIndex (2,4,9),true,(179257/500000)⟩, ⟨areaIndex (2,3,4),true,(349981/1000000)⟩, ⟨areaIndex (1,3,5),true,(445131/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(13647/25000)⟩, ⟨areaIndex (0,4,5),true,(10311/31250)⟩, ⟨areaIndex (0,1,3),true,(328053/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(290361/500000)⟩, ⟨areaIndex (0,5,8),true,(8997/62500)⟩, ⟨areaIndex (0,1,8),true,(29019/200000)⟩] ++ state33

theorem steps34_checked : replayFast facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 54,[478, 2, 25, 460, 432],⟨areaIndex (1,2,5),true,(9673/100000)⟩⟩, .regular ⟨.polynomial 57,[0, 4, 461, 36, 28],⟨areaIndex (1,2,4),true,(51167/500000)⟩⟩,
   .regular ⟨.polynomial 40,[54, 445, 471, 3, 32],⟨areaIndex (3,5,9),true,(168407/1000000)⟩⟩, .regular ⟨.polynomial 47,[7, 441, 48, 4, 31],⟨areaIndex (3,4,8),true,(50473/500000)⟩⟩,
   .regular ⟨.polynomial 19,[11, 45, 10, 442, 30],⟨areaIndex (0,5,8),true,(1809/12500)⟩⟩, .regular ⟨.polynomial 20,[9, 20, 6, 54, 40, 475, 29],⟨areaIndex (0,4,7),true,(134363/500000)⟩⟩,
   .regular ⟨.polynomial 55,[31, 463, 54, 14, 21, 469, 431],⟨areaIndex (0,2,7),true,(56247/500000)⟩⟩, .regular ⟨.polynomial 42,[14, 26, 7, 0, 13, 455, 435],⟨areaIndex (2,5,7),true,(18257/125000)⟩⟩,
   .regular ⟨.polynomial 58,[6, 54, 456, 13, 28, 9, 32],⟨areaIndex (1,4,7),true,(11997/100000)⟩⟩, .regular ⟨.polynomial 24,[48, 447, 461, 476, 34, 5, 440],⟨areaIndex (2,4,8),true,(28319/250000)⟩⟩,
   .regular ⟨.polynomial 25,[7, 477, 16, 6, 479, 448, 441],⟨areaIndex (4,8,9),true,(27471/250000)⟩⟩, .regular ⟨.polynomial 26,[50, 449, 15, 6, 484, 452, 41],⟨areaIndex (2,5,8),true,(3253/20000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(3253/20000)⟩, ⟨areaIndex (4,8,9),true,(27471/250000)⟩, ⟨areaIndex (2,4,8),true,(28319/250000)⟩,
   ⟨areaIndex (1,4,7),true,(11997/100000)⟩, ⟨areaIndex (2,5,7),true,(18257/125000)⟩, ⟨areaIndex (0,2,7),true,(56247/500000)⟩,
   ⟨areaIndex (0,4,7),true,(134363/500000)⟩, ⟨areaIndex (0,5,8),true,(1809/12500)⟩, ⟨areaIndex (3,4,8),true,(50473/500000)⟩,
   ⟨areaIndex (3,5,9),true,(168407/1000000)⟩, ⟨areaIndex (1,2,4),true,(51167/500000)⟩, ⟨areaIndex (1,2,5),true,(9673/100000)⟩] ++ state34

theorem steps35_checked : replayFast facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 27,[455, 7, 49, 453, 481, 450, 42],⟨areaIndex (5,8,9),true,(25547/200000)⟩⟩, .regular ⟨.polynomial 28,[17, 448, 14, 32, 48, 453, 37],⟨areaIndex (4,7,9),true,(142919/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[7, 484, 465],⟨areaIndex (0,2,3),true,(149247/500000)⟩⟩, .regular ⟨.polynomial 30,[482, 10, 453],⟨areaIndex (0,4,5),true,(2067/6250)⟩⟩,
   .regular ⟨.polynomial 31,[10, 480, 2],⟨areaIndex (0,4,9),true,(100929/200000)⟩⟩, .regular ⟨.polynomial 32,[7, 5, 455],⟨areaIndex (2,4,5),true,(184463/500000)⟩⟩,
   .regular ⟨.polynomial 33,[466, 37, 4],⟨areaIndex (2,4,9),true,(2247/6250)⟩⟩, .regular ⟨.polynomial 8,[11, 38, 454],⟨areaIndex (2,5,9),true,(362657/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[16, 461, 458],⟨areaIndex (3,4,5),true,(143473/500000)⟩⟩, .regular ⟨.polynomial 34,[459, 10, 8],⟨areaIndex (4,5,9),true,(330619/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[30],⟨areaIndex (0,3,4),false,(671947/1000000)⟩⟩, .regular ⟨.polynomial 35,[5],⟨areaIndex (2,4,9),false,(315537/500000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (2,4,9),false,(315537/500000)⟩, ⟨areaIndex (0,3,4),false,(671947/1000000)⟩, ⟨areaIndex (4,5,9),true,(330619/1000000)⟩,
   ⟨areaIndex (3,4,5),true,(143473/500000)⟩, ⟨areaIndex (2,5,9),true,(362657/1000000)⟩, ⟨areaIndex (2,4,9),true,(2247/6250)⟩,
   ⟨areaIndex (2,4,5),true,(184463/500000)⟩, ⟨areaIndex (0,4,9),true,(100929/200000)⟩, ⟨areaIndex (0,4,5),true,(2067/6250)⟩,
   ⟨areaIndex (0,2,3),true,(149247/500000)⟩, ⟨areaIndex (4,7,9),true,(142919/1000000)⟩, ⟨areaIndex (5,8,9),true,(25547/200000)⟩] ++ state35

theorem steps36_checked : replayFast facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 35,[5],⟨areaIndex (2,4,5),false,(4003/6250)⟩⟩, .regular ⟨.polynomial 10,[3],⟨areaIndex (2,5,9),false,(669381/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[6],⟨areaIndex (4,5,9),false,(637343/1000000)⟩⟩, .regular ⟨.polynomial 11,[11],⟨areaIndex (0,2,5),true,(2067/6250)⟩⟩,
   .regular ⟨.polynomial 12,[7],⟨areaIndex (2,3,5),false,(356527/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[458, 467, 24, 496, 22, 477, 21],⟨areaIndex (2,7,8),true,(20339/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[456, 43, 21, 487, 490, 480, 11],⟨areaIndex (2,7,9),true,(15467/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[40, 43, 1, 482, 509, 39, 42],⟨areaIndex (0,1,7),true,(17813/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, false⟩,[7, 470, 20, 22, 36, 11],⟨areaIndex (3,4,8),true,(1587/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,4,9, true⟩,[8, 471, 21, 23, 14, 11],⟨areaIndex (4,8,9),true,(110677/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[10, 20, 3, 482, 6, 18, 40],⟨areaIndex (0,5,7),true,(362427/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,3,4, false⟩,[9, 470, 4, 27, 39, 14, 478],⟨areaIndex (3,4,7),true,(82277/500000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(82277/500000)⟩, ⟨areaIndex (0,5,7),true,(362427/1000000)⟩, ⟨areaIndex (4,8,9),true,(110677/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(1587/15625)⟩, ⟨areaIndex (0,1,7),true,(17813/125000)⟩, ⟨areaIndex (2,7,9),true,(15467/125000)⟩,
   ⟨areaIndex (2,7,8),true,(20339/200000)⟩, ⟨areaIndex (2,3,5),false,(356527/500000)⟩, ⟨areaIndex (0,2,5),true,(2067/6250)⟩,
   ⟨areaIndex (4,5,9),false,(637343/1000000)⟩, ⟨areaIndex (2,5,9),false,(669381/1000000)⟩, ⟨areaIndex (2,4,5),false,(4003/6250)⟩] ++ state36

theorem steps37_checked : replayFast facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,9), 8,0,5, true⟩,[9, 23, 2, 474, 20, 42],⟨areaIndex (0,5,8),true,(9121/62500)⟩⟩, .regular ⟨.polynomial 15,[5, 507, 494],⟨areaIndex (0,1,3),true,(41063/125000)⟩⟩,
   .regular ⟨.polynomial 38,[505, 1, 476],⟨areaIndex (0,4,5),true,(10373/31250)⟩⟩, .regular ⟨.polynomial 16,[4, 503, 474],⟨areaIndex (0,5,9),true,(548427/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[491, 488, 4],⟨areaIndex (2,3,4),true,(175277/500000)⟩⟩, .regular ⟨.polynomial 56,[489, 10, 27],⟨areaIndex (2,4,9),true,(71931/200000)⟩⟩,
   .regular ⟨.polynomial 53,[34, 11, 477],⟨areaIndex (2,5,9),true,(45349/125000)⟩⟩, .regular ⟨.polynomial 46,[10, 484, 481],⟨areaIndex (3,4,5),true,(17973/62500)⟩⟩,
   .regular ⟨.polynomial 50,[482, 10, 31],⟨areaIndex (4,5,9),true,(82853/250000)⟩⟩, .regular ⟨.polynomial 54,[523, 2, 17, 505, 477],⟨areaIndex (1,2,5),true,(97299/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[0, 4, 506, 28, 20],⟨areaIndex (1,2,4),true,(51767/500000)⟩⟩, .regular ⟨.polynomial 47,[6, 485, 37, 3, 22],⟨areaIndex (3,4,8),true,(101761/1000000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(101761/1000000)⟩, ⟨areaIndex (1,2,4),true,(51767/500000)⟩, ⟨areaIndex (1,2,5),true,(97299/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(82853/250000)⟩, ⟨areaIndex (3,4,5),true,(17973/62500)⟩, ⟨areaIndex (2,5,9),true,(45349/125000)⟩,
   ⟨areaIndex (2,4,9),true,(71931/200000)⟩, ⟨areaIndex (2,3,4),true,(175277/500000)⟩, ⟨areaIndex (0,5,9),true,(548427/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(10373/31250)⟩, ⟨areaIndex (0,1,3),true,(41063/125000)⟩, ⟨areaIndex (0,5,8),true,(9121/62500)⟩] ++ state37

theorem steps38_checked : replayFast facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 59,[38, 3, 6, 486, 23],⟨areaIndex (4,8,9),true,(110837/1000000)⟩⟩, .regular ⟨.polynomial 19,[10, 36, 9, 487, 22],⟨areaIndex (0,5,8),true,(146551/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[9, 15, 6, 43, 32, 520, 21],⟨areaIndex (0,4,7),true,(135831/500000)⟩⟩, .regular ⟨.polynomial 55,[23, 508, 43, 13, 16, 514, 476],⟨areaIndex (0,2,7),true,(56779/500000)⟩⟩,
   .regular ⟨.polynomial 42,[13, 21, 7, 0, 12, 500, 480],⟨areaIndex (2,5,7),true,(1179/8000)⟩⟩, .regular ⟨.polynomial 24,[38, 491, 505, 520, 25, 5, 484],⟨areaIndex (2,4,8),true,(56993/500000)⟩⟩,
   .regular ⟨.polynomial 26,[39, 492, 13, 4, 527, 495, 31],⟨areaIndex (2,5,8),true,(3281/20000)⟩⟩, .regular ⟨.polynomial 27,[498, 5, 38, 496, 524, 493, 32],⟨areaIndex (5,8,9),true,(64371/500000)⟩⟩,
   .regular ⟨.polynomial 28,[15, 491, 12, 25, 38, 496, 27],⟨areaIndex (4,7,9),true,(143739/1000000)⟩⟩, .regular ⟨.polynomial 30,[524, 7, 495],⟨areaIndex (0,4,5),true,(332551/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[4, 3, 496],⟨areaIndex (2,4,5),true,(92759/250000)⟩⟩, .regular ⟨.polynomial 33,[507, 28, 2],⟨areaIndex (2,4,9),true,(14419/40000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(14419/40000)⟩, ⟨areaIndex (2,4,5),true,(92759/250000)⟩, ⟨areaIndex (0,4,5),true,(332551/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(143739/1000000)⟩, ⟨areaIndex (5,8,9),true,(64371/500000)⟩, ⟨areaIndex (2,5,8),true,(3281/20000)⟩,
   ⟨areaIndex (2,4,8),true,(56993/500000)⟩, ⟨areaIndex (2,5,7),true,(1179/8000)⟩, ⟨areaIndex (0,2,7),true,(56779/500000)⟩,
   ⟨areaIndex (0,4,7),true,(135831/500000)⟩, ⟨areaIndex (0,5,8),true,(146551/1000000)⟩, ⟨areaIndex (4,8,9),true,(110837/1000000)⟩] ++ state38

theorem steps39_checked : replayFast facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 8,[7, 29, 495],⟨areaIndex (2,5,9),true,(364111/1000000)⟩⟩, .regular ⟨.polynomial 48,[13, 502, 499],⟨areaIndex (3,4,5),true,(287761/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[500, 13, 6],⟨areaIndex (4,5,9),true,(332579/1000000)⟩⟩, .regular ⟨.polynomial 35,[3],⟨areaIndex (2,4,5),false,(25581/40000)⟩⟩,
   .regular ⟨.polynomial 10,[3],⟨areaIndex (4,5,9),false,(635889/1000000)⟩⟩, .regular ⟨.polynomial 11,[7],⟨areaIndex (0,2,5),true,(332551/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[4],⟨areaIndex (2,3,5),false,(712239/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[500, 518, 537, 15, 9, 8, 5],⟨areaIndex (4,5,7),true,(150643/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[496, 11, 532, 17, 546, 21, 528],⟨areaIndex (1,2,7),true,(94113/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,4,9, true⟩,[5, 507, 14, 15, 9, 6],⟨areaIndex (4,8,9),true,(111697/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,5, true⟩,[5, 14, 0, 508, 12, 30],⟨areaIndex (0,5,8),true,(9221/62500)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(9221/62500)⟩, ⟨areaIndex (4,8,9),true,(111697/1000000)⟩, ⟨areaIndex (1,2,7),true,(94113/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(150643/500000)⟩, ⟨areaIndex (2,3,5),false,(712239/1000000)⟩, ⟨areaIndex (0,2,5),true,(332551/1000000)⟩,
   ⟨areaIndex (4,5,9),false,(635889/1000000)⟩, ⟨areaIndex (2,4,5),false,(25581/40000)⟩, ⟨areaIndex (4,5,9),true,(332579/1000000)⟩,
   ⟨areaIndex (3,4,5),true,(287761/1000000)⟩, ⟨areaIndex (2,5,9),true,(364111/1000000)⟩] ++ state39

theorem steps40_checked : replayFast facts clauses state39 steps40 = some state40 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(332551/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,4,5),true,(332551/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(9221/62500)⟩, ⟨areaIndex (0,5,9),true,(548427/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(94113/1000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),false,(712239/1000000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,5),false,(25581/40000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(14419/40000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(150643/500000)⟩]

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
  have hb23 := replayFast_sound hs hx hr hb22 steps22_checked
  have hb24 := replayFast_sound hs hx hr hb23 steps23_checked
  have hb25 := replayFast_sound hs hx hr hb24 steps24_checked
  have hb26 := replayFast_sound hs hx hr hb25 steps25_checked
  have hb27 := replayFast_sound hs hx hr hb26 steps26_checked
  have hb28 := replayFast_sound hs hx hr hb27 steps27_checked
  have hb29 := replayFast_sound hs hx hr hb28 steps28_checked
  have hb30 := replayFast_sound hs hx hr hb29 steps29_checked
  have hb31 := replayFast_sound hs hx hr hb30 steps30_checked
  have hb32 := replayFast_sound hs hx hr hb31 steps31_checked
  have hb33 := replayFast_sound hs hx hr hb32 steps32_checked
  have hb34 := replayFast_sound hs hx hr hb33 steps33_checked
  have hb35 := replayFast_sound hs hx hr hb34 steps34_checked
  have hb36 := replayFast_sound hs hx hr hb35 steps35_checked
  have hb37 := replayFast_sound hs hx hr hb36 steps36_checked
  have hb38 := replayFast_sound hs hx hr hb37 steps37_checked
  have hb39 := replayFast_sound hs hx hr hb38 steps38_checked
  have hb40 := replayFast_sound hs hx hr hb39 steps39_checked
  have hb41 := replayFast_sound hs hx hr hb40 steps40_checked
  have hsub : exported.all (state40.contains) = true := by decide +kernel
  intro e he
  exact hb41 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpppmmmpStage0
