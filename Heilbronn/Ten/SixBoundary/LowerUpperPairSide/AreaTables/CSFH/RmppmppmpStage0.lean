module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage CS_FH/rmppmppmp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmppmpStage0

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(341761/500000)), ((21139/200000),(201211/500000)), ((22883/40000),(881577/1000000)), ((606061/1000000),(907/1000)), ((22883/40000),(881577/1000000)), ((606061/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((102047/250000),(788577/1000000)), ((50699/250000),(117717/200000)), ((21133/200000),(143449/250000)), ((441321/1000000),(223627/250000)), ((365581/500000),(1)), ((119863/1000000),(566703/1000000))]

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
   Bracket.fact (1,3,7) false, Bracket.fact (2,4,7) true, Bracket.fact (3,5,8) true,
   Bracket.fact (0,7,9) false, Bracket.fact (5,7,9) true, Bracket.fact (0,4,7) false,
   Bracket.fact (1,4,7) false, Bracket.fact (3,5,7) true, Bracket.fact (0,8,9) false,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (1,4,8) true,
   Bracket.fact (2,4,8) true, Bracket.fact (1,7,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(30084864749/40000000000)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (2,3,5),false,(37871881/40000000)⟩,
   ⟨areaIndex (1,8,9),false,(79997997803/100000000000)⟩, ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,5),false,(775908536049/1000000000000)⟩,
   ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (0,2,3),false,(440267532403/500000000000)⟩,
   ⟨areaIndex (0,1,4),false,(72993498391/100000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(279/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(279/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,8),true,(279/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,4),true,(118423/1000000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (1,3,9),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(606061/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(32596883/200000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(279/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(59732467597/500000000000)⟩,
   ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(22883/40000)⟩, ⟨areaIndex (0,1,9),true,(93/1000)⟩,
   ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(8079835297/50000000000)⟩,
   ⟨areaIndex (0,1,3),true,(17125169761/100000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (30084864749/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (37871881/40000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,8,9) false false
      [((-1),[10, 13]), ((1),[1, 13]), ((1),[11, 12]), ((-1),[1, 11])] (79997997803/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (440267532403/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (72993498391/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (118423/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (606061/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (32596883/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (59732467597/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (22883/40000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (8079835297/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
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

def relation0 : Relation := .fan (2,4,5) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (2,4,5) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨2,0,1,3,5⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨2,4,5,7,8⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨5,2,4,7,8⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .six 0 9 1 3 5 7

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .six 1 3 0 2 4 7

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .six 1 3 0 5 7 9

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 2 4 0 1 3 7

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 2 5 1 3 4 7

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .affine (0,3,7,9)

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .affine (0,5,7,9)

def clause12 : Clause := [(relation12.index facts true).getD []]

def terms13 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause13 : Clause := [(terms13.index facts).getD []]

theorem clause13_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause13).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms13 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms13,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms14 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause14 : Clause := [(terms14.index facts).getD []]

theorem clause14_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause14).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms14 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms14,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms15 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause15 : Clause := [(terms15.index facts).getD []]

theorem clause15_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause15).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms15 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms15,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms16 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause16 : Clause := [(terms16.index facts).getD []]

theorem clause16_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause16).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms16 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms16,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation17 : Relation := .fan (0,5,9) 7

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .fan (1,2,3) 7

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .fan (1,3,9) 7

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .fan (2,3,8) 7

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .fan (2,4,8) 7

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .fan (3,5,7) 8

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .six 7 9 2 3 4 5

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .affine (1,2,4,7)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (2,3,5,8)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (2,4,5,7)

def clause26 : Clause := [(relation26.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   clause13_holds S hbox hs,
   clause14_holds S hs,
   clause15_holds S hs,
   clause16_holds S hs,
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[1, 30, 28],⟨areaIndex (4,5,7),false,(695577/1000000)⟩⟩, .regular ⟨.polynomial 1,[2, 28, 17],⟨areaIndex (2,4,8),false,(695577/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[60, 51, 57, 54, 14],⟨areaIndex (0,2,5),true,(54217/500000)⟩⟩, .regular ⟨.polynomial 3,[61, 38, 0, 47, 14],⟨areaIndex (1,2,5),true,(13457/125000)⟩⟩,
   .regular ⟨.polynomial 4,[35, 30, 34, 31, 2],⟨areaIndex (2,5,7),true,(105223/1000000)⟩⟩, .regular ⟨.polynomial 5,[36, 20, 0, 21, 4],⟨areaIndex (2,5,8),true,(106857/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[47, 51, 26, 59, 46, 52, 15],⟨areaIndex (1,5,7),true,(137533/1000000)⟩⟩, .regular ⟨.polynomial 7,[59, 47, 37, 64, 58, 49, 13],⟨areaIndex (0,4,7),true,(2429/20000)⟩⟩,
   .regular ⟨.polynomial 8,[22, 65, 53, 49, 54, 48, 12],⟨areaIndex (0,5,7),true,(139553/1000000)⟩⟩, .regular ⟨.polynomial 9,[66, 39, 49, 61, 63, 45, 14],⟨areaIndex (0,3,7),true,(25823/250000)⟩⟩,
   .regular ⟨.polynomial 10,[52, 5, 33, 6, 50, 41, 12],⟨areaIndex (1,4,7),true,(12107/125000)⟩⟩, .regular ⟨.polynomial 11,[1, 56, 29],⟨areaIndex (0,3,9),true,(72323/250000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(72323/250000)⟩, ⟨areaIndex (1,4,7),true,(12107/125000)⟩, ⟨areaIndex (0,3,7),true,(25823/250000)⟩,
   ⟨areaIndex (0,5,7),true,(139553/1000000)⟩, ⟨areaIndex (0,4,7),true,(2429/20000)⟩, ⟨areaIndex (1,5,7),true,(137533/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(106857/1000000)⟩, ⟨areaIndex (2,5,7),true,(105223/1000000)⟩, ⟨areaIndex (1,2,5),true,(13457/125000)⟩,
   ⟨areaIndex (0,2,5),true,(54217/500000)⟩, ⟨areaIndex (2,4,8),false,(695577/1000000)⟩, ⟨areaIndex (4,5,7),false,(695577/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[3, 57, 26],⟨areaIndex (0,5,9),true,(325553/1000000)⟩⟩, .regular ⟨.polynomial 13,[44],⟨areaIndex (2,4,9),false,(153/500)⟩⟩,
   .regular ⟨.polynomial 14,[58],⟨areaIndex (1,2,5),true,(279/1000)⟩⟩, .regular ⟨.polynomial 15,[64],⟨areaIndex (0,2,5),true,(279/1000)⟩⟩,
   .regular ⟨.polynomial 16,[40],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[27, 47, 9, 68, 5, 49, 38],⟨areaIndex (3,7,9),true,(113707/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[27, 0, 63, 8, 76, 62, 61],⟨areaIndex (1,2,7),true,(4599/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[27, 35, 66, 67, 73, 8, 12],⟨areaIndex (1,7,8),true,(98799/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[28, 36, 67, 68, 10, 43, 40],⟨areaIndex (3,7,8),true,(116527/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[27, 55, 61, 2, 77, 73, 71],⟨areaIndex (0,4,7),true,(185763/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[28, 56, 62, 3, 60, 51, 44],⟨areaIndex (4,7,8),true,(4717/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,3,9, true⟩,[28, 53, 12, 4, 62, 55, 44],⟨areaIndex (3,7,9),true,(57647/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(57647/500000)⟩, ⟨areaIndex (4,7,8),true,(4717/40000)⟩, ⟨areaIndex (0,4,7),true,(185763/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(116527/1000000)⟩, ⟨areaIndex (1,7,8),true,(98799/1000000)⟩, ⟨areaIndex (1,2,7),true,(4599/40000)⟩,
   ⟨areaIndex (3,7,9),true,(113707/1000000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (0,2,5),true,(279/1000)⟩,
   ⟨areaIndex (1,2,5),true,(279/1000)⟩, ⟨areaIndex (2,4,9),false,(153/500)⟩, ⟨areaIndex (0,5,9),true,(325553/1000000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[27, 37, 61, 4, 66, 46, 45],⟨areaIndex (3,4,7),true,(20227/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[8, 44, 19, 58, 83, 82, 80],⟨areaIndex (0,1,8),true,(102219/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[9, 45, 20, 59, 9],⟨areaIndex (2,3,8),false,(707143/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[10, 46, 21, 60, 63, 28],⟨areaIndex (2,4,8),false,(673371/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[1, 7, 54, 62, 86, 85, 2],⟨areaIndex (0,1,7),true,(104503/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,2,5, true⟩,[2, 8, 55, 63, 64, 23],⟨areaIndex (2,5,7),true,(26331/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[31, 47, 0, 60, 13, 54],⟨areaIndex (3,5,7),false,(345923/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[32, 48, 1, 61, 32],⟨areaIndex (4,5,7),false,(683253/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,9, true⟩,[33, 48, 26, 61, 18, 32],⟨areaIndex (2,8,9),false,(38669/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[5, 10, 59, 63, 64, 27],⟨areaIndex (2,5,7),true,(110607/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[1, 47, 59, 60, 18, 81, 21],⟨areaIndex (0,5,7),true,(77957/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[4, 50, 14, 54, 92, 90, 6],⟨areaIndex (0,1,8),true,(21013/200000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(21013/200000)⟩, ⟨areaIndex (0,5,7),true,(77957/500000)⟩, ⟨areaIndex (2,5,7),true,(110607/1000000)⟩,
   ⟨areaIndex (2,8,9),false,(38669/62500)⟩, ⟨areaIndex (4,5,7),false,(683253/1000000)⟩, ⟨areaIndex (3,5,7),false,(345923/500000)⟩,
   ⟨areaIndex (2,5,7),true,(26331/250000)⟩, ⟨areaIndex (0,1,7),true,(104503/1000000)⟩, ⟨areaIndex (2,4,8),false,(673371/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(707143/1000000)⟩, ⟨areaIndex (0,1,8),true,(102219/1000000)⟩, ⟨areaIndex (3,4,7),true,(20227/200000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,2,5, true⟩,[4, 51, 13, 52, 67, 2],⟨areaIndex (2,5,8),true,(109517/1000000)⟩⟩, .regular ⟨.polynomial 17,[2, 82, 51],⟨areaIndex (0,5,9),true,(170957/500000)⟩⟩,
   .regular ⟨.polynomial 18,[19, 78, 72],⟨areaIndex (1,2,3),true,(12039/40000)⟩⟩, .regular ⟨.polynomial 19,[79, 76, 15],⟨areaIndex (1,3,9),true,(150647/500000)⟩⟩,
   .regular ⟨.polynomial 20,[74, 66, 19],⟨areaIndex (2,3,8),true,(302527/1000000)⟩⟩, .regular ⟨.polynomial 0,[42, 71, 7],⟨areaIndex (4,5,7),false,(67797/100000)⟩⟩,
   .regular ⟨.polynomial 21,[72, 68, 19],⟨areaIndex (2,4,8),true,(12157/40000)⟩⟩, .regular ⟨.polynomial 22,[62, 22, 58],⟨areaIndex (3,5,7),true,(302527/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[75, 70, 74, 7, 16],⟨areaIndex (2,5,7),true,(55487/500000)⟩⟩, .regular ⟨.polynomial 5,[76, 60, 0, 61, 3],⟨areaIndex (2,5,8),true,(110421/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[103, 76, 86, 98, 17, 82, 51],⟨areaIndex (0,3,7),true,(13131/125000)⟩⟩, .regular ⟨.polynomial 10,[89, 2, 22, 32, 87, 78, 30],⟨areaIndex (1,4,7),true,(122211/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(122211/1000000)⟩, ⟨areaIndex (0,3,7),true,(13131/125000)⟩, ⟨areaIndex (2,5,8),true,(110421/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(55487/500000)⟩, ⟨areaIndex (3,5,7),true,(302527/1000000)⟩, ⟨areaIndex (2,4,8),true,(12157/40000)⟩,
   ⟨areaIndex (4,5,7),false,(67797/100000)⟩, ⟨areaIndex (2,3,8),true,(302527/1000000)⟩, ⟨areaIndex (1,3,9),true,(150647/500000)⟩,
   ⟨areaIndex (1,2,3),true,(12039/40000)⟩, ⟨areaIndex (0,5,9),true,(170957/500000)⟩, ⟨areaIndex (2,5,8),true,(109517/1000000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 23,[84, 62, 72, 73, 79, 24, 31],⟨areaIndex (4,7,9),true,(13737/125000)⟩⟩, .regular ⟨.polynomial 24,[30, 1, 79],⟨areaIndex (1,2,4),true,(165093/500000)⟩⟩,
   .regular ⟨.polynomial 25,[33, 4, 69],⟨areaIndex (2,3,8),false,(703579/1000000)⟩⟩, .regular ⟨.polynomial 26,[52, 81, 6],⟨areaIndex (4,5,7),false,(677603/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[13],⟨areaIndex (1,2,5),true,(12039/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[61, 69, 100, 101, 6, 28, 9],⟨areaIndex (3,7,8),true,(62871/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[61, 5, 99, 32, 112, 4, 97],⟨areaIndex (1,2,7),true,(59031/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[61, 89, 95, 0, 93, 12, 77],⟨areaIndex (4,7,8),true,(24253/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,3,9, true⟩,[61, 86, 8, 1, 16, 88, 77],⟨areaIndex (3,7,9),true,(58983/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[40, 76, 11, 16, 93, 58],⟨areaIndex (2,4,8),false,(669441/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[7, 4, 84, 92, 116, 115, 22],⟨areaIndex (0,1,7),true,(52469/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,9, true⟩,[60, 75, 13, 16, 45, 59],⟨areaIndex (2,8,9),false,(6169/10000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,8,9),false,(6169/10000)⟩, ⟨areaIndex (0,1,7),true,(52469/500000)⟩, ⟨areaIndex (2,4,8),false,(669441/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(58983/500000)⟩, ⟨areaIndex (4,7,8),true,(24253/200000)⟩, ⟨areaIndex (1,2,7),true,(59031/500000)⟩,
   ⟨areaIndex (3,7,8),true,(62871/500000)⟩, ⟨areaIndex (1,2,5),true,(12039/40000)⟩, ⟨areaIndex (4,5,7),false,(677603/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(703579/1000000)⟩, ⟨areaIndex (1,2,4),true,(165093/500000)⟩, ⟨areaIndex (4,7,9),true,(13737/125000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[2, 4, 86, 90, 91, 14],⟨areaIndex (2,5,7),true,(111751/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[1, 74, 86, 87, 45, 108, 23],⟨areaIndex (0,5,7),true,(39641/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,5, true⟩,[10, 77, 6, 78, 93, 1],⟨areaIndex (2,5,8),true,(27647/250000)⟩⟩, .regular ⟨.polynomial 17,[1, 108, 77],⟨areaIndex (0,5,9),true,(86141/250000)⟩⟩,
   .regular ⟨.polynomial 18,[9, 104, 98],⟨areaIndex (1,2,3),true,(152031/500000)⟩⟩, .regular ⟨.polynomial 19,[105, 102, 8],⟨areaIndex (1,3,9),true,(151983/500000)⟩⟩,
   .regular ⟨.polynomial 20,[100, 92, 12],⟨areaIndex (2,3,8),true,(155871/500000)⟩⟩, .regular ⟨.polynomial 0,[68, 97, 6],⟨areaIndex (4,5,7),false,(338413/500000)⟩⟩,
   .regular ⟨.polynomial 21,[98, 94, 12],⟨areaIndex (2,4,8),true,(61453/200000)⟩⟩, .regular ⟨.polynomial 22,[88, 15, 84],⟨areaIndex (3,5,7),true,(155871/500000)⟩⟩,
   .regular ⟨.polynomial 4,[101, 96, 100, 7, 12],⟨areaIndex (2,5,7),true,(55887/500000)⟩⟩, .regular ⟨.polynomial 5,[102, 86, 0, 87, 3],⟨areaIndex (2,5,8),true,(55359/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(55359/500000)⟩, ⟨areaIndex (2,5,7),true,(55887/500000)⟩, ⟨areaIndex (3,5,7),true,(155871/500000)⟩,
   ⟨areaIndex (2,4,8),true,(61453/200000)⟩, ⟨areaIndex (4,5,7),false,(338413/500000)⟩, ⟨areaIndex (2,3,8),true,(155871/500000)⟩,
   ⟨areaIndex (1,3,9),true,(151983/500000)⟩, ⟨areaIndex (1,2,3),true,(152031/500000)⟩, ⟨areaIndex (0,5,9),true,(86141/250000)⟩,
   ⟨areaIndex (2,5,8),true,(27647/250000)⟩, ⟨areaIndex (0,5,7),true,(39641/250000)⟩, ⟨areaIndex (2,5,7),true,(111751/1000000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 9,[129, 102, 112, 124, 13, 108, 77],⟨areaIndex (0,3,7),true,(52557/500000)⟩⟩, .regular ⟨.polynomial 10,[115, 2, 48, 20, 113, 104, 56],⟨areaIndex (1,4,7),true,(24961/200000)⟩⟩,
   .regular ⟨.polynomial 23,[110, 88, 98, 99, 105, 17, 57],⟨areaIndex (4,7,9),true,(111941/1000000)⟩⟩, .regular ⟨.polynomial 24,[20, 1, 105],⟨areaIndex (1,2,4),true,(335867/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[77, 106, 5],⟨areaIndex (4,5,7),false,(676803/1000000)⟩⟩, .regular ⟨.polynomial 14,[12],⟨areaIndex (1,2,5),true,(152031/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[86, 94, 125, 126, 5, 53, 8],⟨areaIndex (3,7,8),true,(25371/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[86, 4, 124, 57, 137, 3, 122],⟨areaIndex (1,2,7),true,(59331/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[86, 114, 120, 0, 118, 11, 102],⟨areaIndex (4,7,8),true,(7607/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,3,9, true⟩,[86, 111, 7, 1, 15, 113, 102],⟨areaIndex (3,7,9),true,(118287/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[65, 101, 10, 15, 118, 83],⟨areaIndex (2,4,8),false,(334557/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,9, true⟩,[84, 99, 11, 14, 69, 83],⟨areaIndex (2,8,9),false,(2467/4000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,8,9),false,(2467/4000)⟩, ⟨areaIndex (2,4,8),false,(334557/500000)⟩, ⟨areaIndex (3,7,9),true,(118287/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(7607/62500)⟩, ⟨areaIndex (1,2,7),true,(59331/500000)⟩, ⟨areaIndex (3,7,8),true,(25371/200000)⟩,
   ⟨areaIndex (1,2,5),true,(152031/500000)⟩, ⟨areaIndex (4,5,7),false,(676803/1000000)⟩, ⟨areaIndex (1,2,4),true,(335867/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(111941/1000000)⟩, ⟨areaIndex (1,4,7),true,(24961/200000)⟩, ⟨areaIndex (0,3,7),true,(52557/500000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[1, 3, 110, 114, 115, 12],⟨areaIndex (2,5,7),true,(111847/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[1, 98, 110, 111, 69, 132, 21],⟨areaIndex (0,5,7),true,(7949/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,5, true⟩,[9, 101, 5, 102, 117, 1],⟨areaIndex (2,5,8),true,(27683/250000)⟩⟩, .regular ⟨.polynomial 17,[1, 132, 101],⟨areaIndex (0,5,9),true,(17249/50000)⟩⟩,
   .regular ⟨.polynomial 20,[122, 114, 9],⟨areaIndex (2,3,8),true,(62571/200000)⟩⟩, .regular ⟨.polynomial 0,[90, 119, 4],⟨areaIndex (4,5,7),false,(67673/100000)⟩⟩,
   .regular ⟨.polynomial 21,[120, 116, 9],⟨areaIndex (2,4,8),true,(4808/15625)⟩⟩, .regular ⟨.polynomial 4,[122, 117, 121, 4, 8],⟨areaIndex (2,5,7),true,(111849/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[123, 107, 0, 108, 2],⟨areaIndex (2,5,8),true,(13843/125000)⟩⟩, .regular ⟨.polynomial 10,[135, 1, 68, 15, 133, 124, 76],⟨areaIndex (1,4,7),true,(125163/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[130, 108, 118, 119, 125, 12, 77],⟨areaIndex (4,7,9),true,(56093/500000)⟩⟩, .regular ⟨.polynomial 24,[15, 1, 125],⟨areaIndex (1,2,4),true,(13473/40000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(13473/40000)⟩, ⟨areaIndex (4,7,9),true,(56093/500000)⟩, ⟨areaIndex (1,4,7),true,(125163/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(13843/125000)⟩, ⟨areaIndex (2,5,7),true,(111849/1000000)⟩, ⟨areaIndex (2,4,8),true,(4808/15625)⟩,
   ⟨areaIndex (4,5,7),false,(67673/100000)⟩, ⟨areaIndex (2,3,8),true,(62571/200000)⟩, ⟨areaIndex (0,5,9),true,(17249/50000)⟩,
   ⟨areaIndex (2,5,8),true,(27683/250000)⟩, ⟨areaIndex (0,5,7),true,(7949/50000)⟩, ⟨areaIndex (2,5,7),true,(111847/1000000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[103, 1, 141, 74, 154, 0, 139],⟨areaIndex (1,2,7),true,(118763/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[103, 131, 137, 0, 135, 6, 119],⟨areaIndex (4,7,8),true,(30443/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[81, 117, 5, 9, 134, 99],⟨areaIndex (2,4,8),false,(133817/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,9, true⟩,[100, 115, 6, 8, 85, 99],⟨areaIndex (2,8,9),false,(616737/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[1, 2, 126, 130, 131, 7],⟨areaIndex (2,5,7),true,(6991/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[1, 114, 126, 127, 85, 148, 13],⟨areaIndex (0,5,7),true,(39761/250000)⟩⟩,
   .regular ⟨.polynomial 17,[0, 147, 116],⟨areaIndex (0,5,9),true,(86261/250000)⟩⟩, .regular ⟨.polynomial 0,[104, 133, 2],⟨areaIndex (4,5,7),false,(676721/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[134, 130, 6],⟨areaIndex (2,4,8),true,(76943/250000)⟩⟩, .regular ⟨.polynomial 5,[136, 120, 4, 121, 1],⟨areaIndex (2,5,8),true,(55373/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,9, true⟩,[107, 122, 0, 1, 92, 106],⟨areaIndex (2,8,9),false,(19273/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[0, 120, 132, 133, 91, 154, 4],⟨areaIndex (0,5,7),true,(79527/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(79527/500000)⟩, ⟨areaIndex (2,8,9),false,(19273/31250)⟩, ⟨areaIndex (2,5,8),true,(55373/500000)⟩,
   ⟨areaIndex (2,4,8),true,(76943/250000)⟩, ⟨areaIndex (4,5,7),false,(676721/1000000)⟩, ⟨areaIndex (0,5,9),true,(86261/250000)⟩,
   ⟨areaIndex (0,5,7),true,(39761/250000)⟩, ⟨areaIndex (2,5,7),true,(6991/62500)⟩, ⟨areaIndex (2,8,9),false,(616737/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(133817/200000)⟩, ⟨areaIndex (4,7,8),true,(30443/250000)⟩, ⟨areaIndex (1,2,7),true,(118763/1000000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 17,[0, 153, 122],⟨areaIndex (0,5,9),true,(172527/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[2, 122, 134, 135, 93, 156, 0],⟨areaIndex (0,5,7),true,(31811/200000)⟩⟩,
   .regular ⟨.polynomial 17,[0, 155, 124],⟨areaIndex (0,5,9),true,(69011/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[4, 124, 136, 137, 95, 158, 0],⟨areaIndex (0,5,7),true,(9941/62500)⟩⟩,
   .regular ⟨.polynomial 17,[0, 157, 126],⟨areaIndex (0,5,9),true,(10783/31250)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(10783/31250)⟩, ⟨areaIndex (0,5,7),true,(9941/62500)⟩, ⟨areaIndex (0,5,9),true,(69011/200000)⟩,
   ⟨areaIndex (0,5,7),true,(31811/200000)⟩, ⟨areaIndex (0,5,9),true,(172527/500000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(10783/31250)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩]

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
  have hsub : exported.all (state9.contains) = true := by decide +kernel
  intro e he
  exact hb10 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmppmpStage0
