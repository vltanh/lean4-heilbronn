module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay


/-! The scalar stage CS_FH/rmppmppm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmppmStage0

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(341761/500000)), ((21139/200000),(201211/500000)), ((22883/40000),(881577/1000000)), ((606061/1000000),(907/1000)), ((22883/40000),(881577/1000000)), ((606061/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((20401/62500),(788577/1000000)), ((119863/1000000),(117717/200000)), ((21133/200000),(143449/250000)), ((10339/31250),(223627/250000)), ((365581/500000),(1)), ((119863/1000000),(689673/1000000))]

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
   Bracket.fact (0,7,9) false, Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false,
   Bracket.fact (3,5,7) true, Bracket.fact (0,8,9) false, Bracket.fact (1,8,9) false,
   Bracket.fact (1,3,8) true, Bracket.fact (1,4,8) true, Bracket.fact (2,4,8) true,
   Bracket.fact (1,7,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (2,3,5),false,(37871881/40000000)⟩, ⟨areaIndex (1,8,9),false,(79998366713/100000000000)⟩,
   ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩,
   ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩,
   ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (0,2,3),false,(440267532403/500000000000)⟩, ⟨areaIndex (0,1,4),false,(72993498391/100000000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(279/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(279/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(118423/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(279/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(606061/1000000)⟩, ⟨areaIndex (1,3,4),true,(32596883/200000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(279/1000)⟩,
   ⟨areaIndex (0,3,4),true,(59732467597/500000000000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(22883/40000)⟩,
   ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(8079835297/50000000000)⟩,
   ⟨areaIndex (0,1,3),true,(17125169761/100000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,4,5) true false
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
      [((-1),[10, 13]), ((1),[1, 13]), ((1),[11, 12]), ((-1),[1, 11])] (79998366713/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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

def relation6 : Relation := .six 1 3 0 2 4 7

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .six 2 4 0 1 3 7

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .six 2 5 1 3 4 7

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 7 8 1 2 3 5

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .affine (0,3,7,9)

def clause10 : Clause := [(relation10.index facts true).getD []]

def terms11 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause11 : Clause := [(terms11.index facts).getD []]

theorem clause11_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause11).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms11 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms11,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms12 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause12 : Clause := [(terms12.index facts).getD []]

theorem clause12_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause12).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms12 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms12,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms13 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause13 : Clause := [(terms13.index facts).getD []]

theorem clause13_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause13).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms13 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms13,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation14 : Relation := .fan (1,2,3) 7

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .fan (1,3,9) 7

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .fan (2,3,8) 7

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .fan (2,4,8) 7

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .fan (3,5,7) 8

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .fan (4,5,7) 8

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 2 5 0 3 4 8

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 7 8 0 2 4 5

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .affine (0,7,8,9)

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .affine (1,2,4,7)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (2,3,5,8)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (2,4,5,7)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .fan (0,8,9) 7

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .fan (0,3,9) 7

def clause27 : Clause := [(relation27.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   clause11_holds S hs,
   clause12_holds S hs,
   clause13_holds S hs,
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[0, 29, 27],⟨areaIndex (4,5,7),false,(695577/1000000)⟩⟩, .regular ⟨.polynomial 1,[1, 27, 16],⟨areaIndex (2,4,8),false,(695577/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[57, 49, 54, 52, 13],⟨areaIndex (0,2,5),true,(54217/500000)⟩⟩, .regular ⟨.polynomial 3,[58, 37, 0, 46, 13],⟨areaIndex (1,2,5),true,(13457/125000)⟩⟩,
   .regular ⟨.polynomial 4,[34, 29, 33, 30, 2],⟨areaIndex (2,5,7),true,(105223/1000000)⟩⟩, .regular ⟨.polynomial 5,[35, 18, 0, 20, 4],⟨areaIndex (2,5,8),true,(106857/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[56, 45, 35, 60, 55, 47, 11],⟨areaIndex (0,4,7),true,(2429/20000)⟩⟩, .regular ⟨.polynomial 7,[61, 36, 46, 57, 58, 42, 11],⟨areaIndex (0,3,7),true,(25823/250000)⟩⟩,
   .regular ⟨.polynomial 8,[49, 3, 31, 4, 47, 38, 9],⟨areaIndex (1,4,7),true,(12107/125000)⟩⟩, .regular ⟨.polynomial 9,[52, 22, 49, 34, 5, 27, 10],⟨areaIndex (1,7,8),true,(9751/100000)⟩⟩,
   .regular ⟨.polynomial 10,[2, 54, 27],⟨areaIndex (0,3,9),true,(72323/250000)⟩⟩, .regular ⟨.polynomial 11,[54],⟨areaIndex (1,2,5),true,(279/1000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(279/1000)⟩, ⟨areaIndex (0,3,9),true,(72323/250000)⟩, ⟨areaIndex (1,7,8),true,(9751/100000)⟩,
   ⟨areaIndex (1,4,7),true,(12107/125000)⟩, ⟨areaIndex (0,3,7),true,(25823/250000)⟩, ⟨areaIndex (0,4,7),true,(2429/20000)⟩,
   ⟨areaIndex (2,5,8),true,(106857/1000000)⟩, ⟨areaIndex (2,5,7),true,(105223/1000000)⟩, ⟨areaIndex (1,2,5),true,(13457/125000)⟩,
   ⟨areaIndex (0,2,5),true,(54217/500000)⟩, ⟨areaIndex (2,4,8),false,(695577/1000000)⟩, ⟨areaIndex (4,5,7),false,(695577/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[59],⟨areaIndex (0,2,5),true,(279/1000)⟩⟩, .regular ⟨.polynomial 13,[37],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[23, 43, 7, 63, 3, 45, 35],⟨areaIndex (3,7,9),true,(113707/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[23, 0, 59, 7, 70, 58, 57],⟨areaIndex (1,2,7),true,(4599/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[23, 31, 61, 62, 8, 39, 36],⟨areaIndex (3,7,8),true,(116527/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[22, 50, 56, 1, 70, 67, 65],⟨areaIndex (0,4,7),true,(185763/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[23, 51, 57, 2, 55, 46, 40],⟨areaIndex (4,7,8),true,(4717/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,3,9, true⟩,[23, 48, 10, 3, 57, 50, 40],⟨areaIndex (3,7,9),true,(57647/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[22, 32, 56, 10, 61, 42, 41],⟨areaIndex (3,4,7),true,(20227/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[7, 40, 15, 53, 76, 75, 73],⟨areaIndex (0,1,8),true,(102219/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[8, 41, 16, 54, 8],⟨areaIndex (2,3,8),false,(707143/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[9, 42, 17, 55, 58, 23],⟨areaIndex (2,4,8),false,(673371/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(673371/1000000)⟩, ⟨areaIndex (2,3,8),false,(707143/1000000)⟩, ⟨areaIndex (0,1,8),true,(102219/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(20227/200000)⟩, ⟨areaIndex (3,7,9),true,(57647/500000)⟩, ⟨areaIndex (4,7,8),true,(4717/40000)⟩,
   ⟨areaIndex (0,4,7),true,(185763/1000000)⟩, ⟨areaIndex (3,7,8),true,(116527/1000000)⟩, ⟨areaIndex (1,2,7),true,(4599/40000)⟩,
   ⟨areaIndex (3,7,9),true,(113707/1000000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (0,2,5),true,(279/1000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[1, 7, 49, 57, 79, 78, 2],⟨areaIndex (0,1,7),true,(104503/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,2,5, true⟩,[2, 8, 50, 58, 59, 19],⟨areaIndex (2,5,7),true,(26331/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[26, 42, 0, 55, 12, 50],⟨areaIndex (3,5,7),false,(345923/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[27, 43, 1, 56, 27],⟨areaIndex (4,5,7),false,(683253/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[4, 9, 53, 57, 58, 22],⟨areaIndex (2,5,7),true,(110607/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[2, 42, 12, 48, 83, 81, 4],⟨areaIndex (0,1,8),true,(21013/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,5, true⟩,[2, 43, 11, 45, 60, 1],⟨areaIndex (2,5,8),true,(109517/1000000)⟩⟩, .regular ⟨.polynomial 14,[15, 70, 64],⟨areaIndex (1,2,3),true,(12039/40000)⟩⟩,
   .regular ⟨.polynomial 15,[71, 68, 12],⟨areaIndex (1,3,9),true,(150647/500000)⟩⟩, .regular ⟨.polynomial 16,[66, 58, 16],⟨areaIndex (2,3,8),true,(302527/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[34, 63, 5],⟨areaIndex (4,5,7),false,(67797/100000)⟩⟩, .regular ⟨.polynomial 17,[64, 60, 16],⟨areaIndex (2,4,8),true,(12157/40000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(12157/40000)⟩, ⟨areaIndex (4,5,7),false,(67797/100000)⟩, ⟨areaIndex (2,3,8),true,(302527/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(150647/500000)⟩, ⟨areaIndex (1,2,3),true,(12039/40000)⟩, ⟨areaIndex (2,5,8),true,(109517/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(21013/200000)⟩, ⟨areaIndex (2,5,7),true,(110607/1000000)⟩, ⟨areaIndex (4,5,7),false,(683253/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(345923/500000)⟩, ⟨areaIndex (2,5,7),true,(26331/250000)⟩, ⟨areaIndex (0,1,7),true,(104503/1000000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 18,[55, 19, 49],⟨areaIndex (3,5,7),true,(302527/1000000)⟩⟩, .regular ⟨.polynomial 19,[52, 18, 50],⟨areaIndex (4,5,7),true,(12157/40000)⟩⟩,
   .regular ⟨.polynomial 4,[68, 63, 67, 7, 14],⟨areaIndex (2,5,7),true,(55487/500000)⟩⟩, .regular ⟨.polynomial 5,[69, 52, 0, 54, 4],⟨areaIndex (2,5,8),true,(110421/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[94, 69, 79, 90, 15, 75, 44],⟨areaIndex (0,3,7),true,(13131/125000)⟩⟩, .regular ⟨.polynomial 20,[89, 1, 63, 28, 87, 75, 41],⟨areaIndex (0,3,8),true,(117607/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[83, 3, 21, 30, 81, 72, 28],⟨areaIndex (1,4,7),true,(122211/1000000)⟩⟩, .regular ⟨.polynomial 21,[93, 56, 90, 68, 30, 24, 43],⟨areaIndex (0,7,8),true,(63551/500000)⟩⟩,
   .regular ⟨.polynomial 22,[0, 88, 56],⟨areaIndex (0,8,9),true,(156551/500000)⟩⟩, .regular ⟨.polynomial 23,[29, 2, 74],⟨areaIndex (1,2,4),true,(165093/500000)⟩⟩,
   .regular ⟨.polynomial 24,[32, 6, 65],⟨areaIndex (2,3,8),false,(703579/1000000)⟩⟩, .regular ⟨.polynomial 25,[47, 76, 8],⟨areaIndex (4,5,7),false,(677603/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(677603/1000000)⟩, ⟨areaIndex (2,3,8),false,(703579/1000000)⟩, ⟨areaIndex (1,2,4),true,(165093/500000)⟩,
   ⟨areaIndex (0,8,9),true,(156551/500000)⟩, ⟨areaIndex (0,7,8),true,(63551/500000)⟩, ⟨areaIndex (1,4,7),true,(122211/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(117607/1000000)⟩, ⟨areaIndex (0,3,7),true,(13131/125000)⟩, ⟨areaIndex (2,5,8),true,(110421/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(55487/500000)⟩, ⟨areaIndex (4,5,7),true,(12157/40000)⟩, ⟨areaIndex (3,5,7),true,(302527/1000000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 11,[16],⟨areaIndex (1,2,5),true,(12039/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[56, 64, 94, 95, 8, 28, 12],⟨areaIndex (3,7,8),true,(62871/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[56, 64, 94, 32, 105, 4, 92],⟨areaIndex (1,2,7),true,(59031/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[56, 84, 90, 0, 88, 15, 73],⟨areaIndex (4,7,8),true,(24253/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,3,9, true⟩,[56, 81, 9, 1, 19, 83, 73],⟨areaIndex (3,7,9),true,(58983/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[56, 0, 89, 92, 23, 11, 8],⟨areaIndex (0,7,8),true,(67103/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[40, 73, 14, 20, 89, 54],⟨areaIndex (2,4,8),false,(669441/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[8, 5, 80, 88, 110, 109, 25],⟨areaIndex (0,1,7),true,(52469/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[56, 18, 17, 85, 42, 80],⟨areaIndex (3,5,7),false,(685437/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[2, 5, 82, 86, 87, 17],⟨areaIndex (2,5,7),true,(111751/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[1, 71, 8, 77, 112, 110, 2],⟨areaIndex (0,1,8),true,(26309/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,5, true⟩,[11, 72, 7, 74, 89, 1],⟨areaIndex (2,5,8),true,(27647/250000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(27647/250000)⟩, ⟨areaIndex (0,1,8),true,(26309/250000)⟩, ⟨areaIndex (2,5,7),true,(111751/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(685437/1000000)⟩, ⟨areaIndex (0,1,7),true,(52469/500000)⟩, ⟨areaIndex (2,4,8),false,(669441/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(67103/500000)⟩, ⟨areaIndex (3,7,9),true,(58983/500000)⟩, ⟨areaIndex (4,7,8),true,(24253/200000)⟩,
   ⟨areaIndex (1,2,7),true,(59031/500000)⟩, ⟨areaIndex (3,7,8),true,(62871/500000)⟩, ⟨areaIndex (1,2,5),true,(12039/40000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 26,[6, 104, 72],⟨areaIndex (0,8,9),true,(160103/500000)⟩⟩, .regular ⟨.polynomial 14,[10, 100, 94],⟨areaIndex (1,2,3),true,(152031/500000)⟩⟩,
   .regular ⟨.polynomial 15,[101, 98, 9],⟨areaIndex (1,3,9),true,(151983/500000)⟩⟩, .regular ⟨.polynomial 16,[96, 88, 13],⟨areaIndex (2,3,8),true,(155871/500000)⟩⟩,
   .regular ⟨.polynomial 0,[64, 93, 6],⟨areaIndex (4,5,7),false,(338413/500000)⟩⟩, .regular ⟨.polynomial 17,[94, 90, 13],⟨areaIndex (2,4,8),true,(61453/200000)⟩⟩,
   .regular ⟨.polynomial 18,[85, 16, 79],⟨areaIndex (3,5,7),true,(155871/500000)⟩⟩, .regular ⟨.polynomial 19,[82, 15, 80],⟨areaIndex (4,5,7),true,(61453/200000)⟩⟩,
   .regular ⟨.polynomial 4,[98, 93, 97, 8, 13],⟨areaIndex (2,5,7),true,(55887/500000)⟩⟩, .regular ⟨.polynomial 5,[99, 82, 0, 84, 4],⟨areaIndex (2,5,8),true,(55359/500000)⟩⟩,
   .regular ⟨.polynomial 7,[124, 99, 109, 120, 14, 105, 74],⟨areaIndex (0,3,7),true,(52557/500000)⟩⟩, .regular ⟨.polynomial 20,[119, 1, 93, 58, 117, 105, 71],⟨areaIndex (0,3,8),true,(7353/62500)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(7353/62500)⟩, ⟨areaIndex (0,3,7),true,(52557/500000)⟩, ⟨areaIndex (2,5,8),true,(55359/500000)⟩,
   ⟨areaIndex (2,5,7),true,(55887/500000)⟩, ⟨areaIndex (4,5,7),true,(61453/200000)⟩, ⟨areaIndex (3,5,7),true,(155871/500000)⟩,
   ⟨areaIndex (2,4,8),true,(61453/200000)⟩, ⟨areaIndex (4,5,7),false,(338413/500000)⟩, ⟨areaIndex (2,3,8),true,(155871/500000)⟩,
   ⟨areaIndex (1,3,9),true,(151983/500000)⟩, ⟨areaIndex (1,2,3),true,(152031/500000)⟩, ⟨areaIndex (0,8,9),true,(160103/500000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 8,[113, 3, 51, 23, 111, 102, 58],⟨areaIndex (1,4,7),true,(24961/200000)⟩⟩, .regular ⟨.polynomial 23,[22, 0, 102],⟨areaIndex (1,2,4),true,(335867/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[60, 4, 93],⟨areaIndex (2,3,8),false,(351641/500000)⟩⟩, .regular ⟨.polynomial 25,[75, 104, 6],⟨areaIndex (4,5,7),false,(676803/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[14],⟨areaIndex (1,2,5),true,(152031/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[84, 92, 122, 123, 6, 56, 10],⟨areaIndex (3,7,8),true,(25371/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[84, 92, 122, 60, 133, 4, 120],⟨areaIndex (1,2,7),true,(59331/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[84, 112, 118, 0, 116, 13, 101],⟨areaIndex (4,7,8),true,(7607/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,3,9, true⟩,[84, 109, 7, 1, 17, 111, 101],⟨areaIndex (3,7,9),true,(118287/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[84, 0, 117, 120, 22, 9, 20],⟨areaIndex (0,7,8),true,(33819/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[68, 101, 12, 18, 117, 82],⟨areaIndex (2,4,8),false,(334557/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[8, 5, 108, 116, 138, 137, 24],⟨areaIndex (0,1,7),true,(20993/200000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(20993/200000)⟩, ⟨areaIndex (2,4,8),false,(334557/500000)⟩, ⟨areaIndex (0,7,8),true,(33819/250000)⟩,
   ⟨areaIndex (3,7,9),true,(118287/1000000)⟩, ⟨areaIndex (4,7,8),true,(7607/62500)⟩, ⟨areaIndex (1,2,7),true,(59331/500000)⟩,
   ⟨areaIndex (3,7,8),true,(25371/200000)⟩, ⟨areaIndex (1,2,5),true,(152031/500000)⟩, ⟨areaIndex (4,5,7),false,(676803/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(351641/500000)⟩, ⟨areaIndex (1,2,4),true,(335867/1000000)⟩, ⟨areaIndex (1,4,7),true,(24961/200000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[84, 16, 15, 113, 70, 108],⟨areaIndex (3,5,7),false,(68453/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[2, 5, 110, 114, 115, 15],⟨areaIndex (2,5,7),true,(111847/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[1, 99, 8, 105, 140, 138, 2],⟨areaIndex (0,1,8),true,(13157/125000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,5, true⟩,[11, 100, 7, 102, 117, 1],⟨areaIndex (2,5,8),true,(27683/250000)⟩⟩,
   .regular ⟨.polynomial 26,[6, 132, 100],⟨areaIndex (0,8,9),true,(80319/250000)⟩⟩, .regular ⟨.polynomial 14,[10, 128, 122],⟨areaIndex (1,2,3),true,(152331/500000)⟩⟩,
   .regular ⟨.polynomial 15,[129, 126, 9],⟨areaIndex (1,3,9),true,(304287/1000000)⟩⟩, .regular ⟨.polynomial 16,[124, 116, 13],⟨areaIndex (2,3,8),true,(62571/200000)⟩⟩,
   .regular ⟨.polynomial 0,[92, 121, 6],⟨areaIndex (4,5,7),false,(67673/100000)⟩⟩, .regular ⟨.polynomial 17,[122, 118, 13],⟨areaIndex (2,4,8),true,(4808/15625)⟩⟩,
   .regular ⟨.polynomial 18,[113, 16, 107],⟨areaIndex (3,5,7),true,(62571/200000)⟩⟩, .regular ⟨.polynomial 19,[110, 15, 108],⟨areaIndex (4,5,7),true,(4808/15625)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(4808/15625)⟩, ⟨areaIndex (3,5,7),true,(62571/200000)⟩, ⟨areaIndex (2,4,8),true,(4808/15625)⟩,
   ⟨areaIndex (4,5,7),false,(67673/100000)⟩, ⟨areaIndex (2,3,8),true,(62571/200000)⟩, ⟨areaIndex (1,3,9),true,(304287/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(152331/500000)⟩, ⟨areaIndex (0,8,9),true,(80319/250000)⟩, ⟨areaIndex (2,5,8),true,(27683/250000)⟩,
   ⟨areaIndex (0,1,8),true,(13157/125000)⟩, ⟨areaIndex (2,5,7),true,(111847/1000000)⟩, ⟨areaIndex (3,5,7),false,(68453/100000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 4,[126, 121, 125, 8, 13],⟨areaIndex (2,5,7),true,(111849/1000000)⟩⟩, .regular ⟨.polynomial 5,[127, 110, 0, 112, 4],⟨areaIndex (2,5,8),true,(13843/125000)⟩⟩,
   .regular ⟨.polynomial 7,[152, 127, 137, 148, 14, 133, 102],⟨areaIndex (0,3,7),true,(52559/500000)⟩⟩, .regular ⟨.polynomial 20,[147, 1, 121, 86, 145, 133, 99],⟨areaIndex (0,3,8),true,(117651/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[141, 3, 79, 23, 139, 130, 86],⟨areaIndex (1,4,7),true,(125163/1000000)⟩⟩, .regular ⟨.polynomial 23,[22, 0, 130],⟨areaIndex (1,2,4),true,(13473/40000)⟩⟩,
   .regular ⟨.polynomial 24,[88, 4, 121],⟨areaIndex (2,3,8),false,(87907/125000)⟩⟩, .regular ⟨.polynomial 11,[13],⟨areaIndex (1,2,5),true,(152331/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[111, 119, 149, 150, 5, 83, 9],⟨areaIndex (3,7,8),true,(126989/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[111, 119, 149, 87, 160, 3, 147],⟨areaIndex (1,2,7),true,(118763/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[111, 139, 145, 0, 143, 12, 128],⟨areaIndex (4,7,8),true,(30443/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,3,9, true⟩,[111, 136, 6, 1, 16, 138, 128],⟨areaIndex (3,7,9),true,(4733/40000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(4733/40000)⟩, ⟨areaIndex (4,7,8),true,(30443/250000)⟩, ⟨areaIndex (1,2,7),true,(118763/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(126989/1000000)⟩, ⟨areaIndex (1,2,5),true,(152331/500000)⟩, ⟨areaIndex (2,3,8),false,(87907/125000)⟩,
   ⟨areaIndex (1,2,4),true,(13473/40000)⟩, ⟨areaIndex (1,4,7),true,(125163/1000000)⟩, ⟨areaIndex (0,3,8),true,(117651/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(52559/500000)⟩, ⟨areaIndex (2,5,8),true,(13843/125000)⟩, ⟨areaIndex (2,5,7),true,(111849/1000000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[111, 0, 144, 147, 21, 8, 19],⟨areaIndex (0,7,8),true,(16929/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[95, 128, 11, 17, 144, 109],⟨areaIndex (2,4,8),false,(133817/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[7, 5, 135, 143, 165, 164, 23],⟨areaIndex (0,1,7),true,(13121/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[111, 15, 14, 140, 97, 135],⟨areaIndex (3,5,7),false,(136889/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[2, 5, 137, 141, 142, 14],⟨areaIndex (2,5,7),true,(6991/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[1, 126, 8, 132, 167, 165, 2],⟨areaIndex (0,1,8),true,(52629/500000)⟩⟩,
   .regular ⟨.polynomial 26,[5, 158, 126],⟨areaIndex (0,8,9),true,(40179/125000)⟩⟩, .regular ⟨.polynomial 14,[9, 154, 148],⟨areaIndex (1,2,3),true,(304763/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[155, 152, 8],⟨areaIndex (1,3,9),true,(12173/40000)⟩⟩, .regular ⟨.polynomial 0,[117, 146, 4],⟨areaIndex (4,5,7),false,(676721/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[137, 13, 131],⟨areaIndex (3,5,7),true,(312989/1000000)⟩⟩, .regular ⟨.polynomial 19,[134, 12, 132],⟨areaIndex (4,5,7),true,(76943/250000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(76943/250000)⟩, ⟨areaIndex (3,5,7),true,(312989/1000000)⟩, ⟨areaIndex (4,5,7),false,(676721/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(12173/40000)⟩, ⟨areaIndex (1,2,3),true,(304763/1000000)⟩, ⟨areaIndex (0,8,9),true,(40179/125000)⟩,
   ⟨areaIndex (0,1,8),true,(52629/500000)⟩, ⟨areaIndex (2,5,7),true,(6991/62500)⟩, ⟨areaIndex (3,5,7),false,(136889/200000)⟩,
   ⟨areaIndex (0,1,7),true,(13121/125000)⟩, ⟨areaIndex (2,4,8),false,(133817/200000)⟩, ⟨areaIndex (0,7,8),true,(16929/125000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 5,[150, 133, 7, 135, 2],⟨areaIndex (2,5,8),true,(55373/500000)⟩⟩, .regular ⟨.polynomial 7,[175, 150, 160, 171, 10, 156, 125],⟨areaIndex (0,3,7),true,(105119/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[163, 9, 101, 18, 161, 152, 108],⟨areaIndex (1,4,7),true,(125231/1000000)⟩⟩, .regular ⟨.polynomial 23,[17, 0, 152],⟨areaIndex (1,2,4),true,(168497/500000)⟩⟩,
   .regular ⟨.polynomial 24,[110, 3, 143],⟨areaIndex (2,3,8),false,(351627/500000)⟩⟩, .regular ⟨.polynomial 11,[9],⟨areaIndex (1,2,5),true,(304763/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[133, 141, 171, 172, 4, 105, 7],⟨areaIndex (3,7,8),true,(25401/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[133, 141, 171, 109, 182, 3, 169],⟨areaIndex (1,2,7),true,(118781/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,3,9, true⟩,[132, 157, 5, 0, 11, 159, 149],⟨areaIndex (3,7,9),true,(11833/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[132, 0, 165, 168, 15, 29, 14],⟨areaIndex (0,7,8),true,(67727/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[5, 3, 155, 163, 185, 184, 16],⟨areaIndex (0,1,7),true,(104969/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[131, 11, 18, 160, 117, 155],⟨areaIndex (3,5,7),false,(684437/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(684437/1000000)⟩, ⟨areaIndex (0,1,7),true,(104969/1000000)⟩, ⟨areaIndex (0,7,8),true,(67727/500000)⟩,
   ⟨areaIndex (3,7,9),true,(11833/100000)⟩, ⟨areaIndex (1,2,7),true,(118781/1000000)⟩, ⟨areaIndex (3,7,8),true,(25401/200000)⟩,
   ⟨areaIndex (1,2,5),true,(304763/1000000)⟩, ⟨areaIndex (2,3,8),false,(351627/500000)⟩, ⟨areaIndex (1,2,4),true,(168497/500000)⟩,
   ⟨areaIndex (1,4,7),true,(125231/1000000)⟩, ⟨areaIndex (0,3,7),true,(105119/1000000)⟩, ⟨areaIndex (2,5,8),true,(55373/500000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[0, 145, 5, 151, 186, 184, 1],⟨areaIndex (0,1,8),true,(105259/1000000)⟩⟩, .regular ⟨.polynomial 27,[11, 177, 4],⟨areaIndex (0,3,9),true,(316449/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[4, 178, 146],⟨areaIndex (0,8,9),true,(160727/500000)⟩⟩, .regular ⟨.polynomial 14,[7, 174, 168],⟨areaIndex (1,2,3),true,(304781/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[175, 172, 7],⟨areaIndex (1,3,9),true,(30433/100000)⟩⟩, .regular ⟨.polynomial 8,[178, 24, 116, 11, 176, 167, 123],⟨areaIndex (1,4,7),true,(62621/500000)⟩⟩,
   .regular ⟨.polynomial 23,[10, 0, 167],⟨areaIndex (1,2,4),true,(337023/1000000)⟩⟩, .regular ⟨.polynomial 11,[3],⟨areaIndex (1,2,5),true,(304781/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[146, 154, 184, 122, 195, 1, 182],⟨areaIndex (1,2,7),true,(1856/15625)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[144, 12, 177, 180, 8, 41, 6],⟨areaIndex (0,7,8),true,(67729/500000)⟩⟩,
   .regular ⟨.polynomial 26,[0, 186, 154],⟨areaIndex (0,8,9),true,(160729/500000)⟩⟩, .regular ⟨.polynomial 8,[184, 30, 122, 3, 182, 173, 129],⟨areaIndex (1,4,7),true,(31311/250000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(31311/250000)⟩, ⟨areaIndex (0,8,9),true,(160729/500000)⟩, ⟨areaIndex (0,7,8),true,(67729/500000)⟩,
   ⟨areaIndex (1,2,7),true,(1856/15625)⟩, ⟨areaIndex (1,2,5),true,(304781/1000000)⟩, ⟨areaIndex (1,2,4),true,(337023/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(62621/500000)⟩, ⟨areaIndex (1,3,9),true,(30433/100000)⟩, ⟨areaIndex (1,2,3),true,(304781/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(160727/500000)⟩, ⟨areaIndex (0,3,9),true,(316449/1000000)⟩, ⟨areaIndex (0,1,8),true,(105259/1000000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 23,[3, 0, 173],⟨areaIndex (1,2,4),true,(84257/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[151, 159, 189, 127, 200, 0, 187],⟨areaIndex (1,2,7),true,(23757/200000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(23757/200000)⟩, ⟨areaIndex (1,2,4),true,(84257/250000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(316449/1000000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,8,9),true,(160729/500000)⟩,
   ⟨areaIndex (1,2,7),true,(23757/200000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(30433/100000)⟩]

theorem exported_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : ∀ e ∈ exported, e.Holds (areaVars W) := by
  have hx := S.domain.area_vars
  have hr := clauses_hold S hs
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
  have hsub : exported.all (state12.contains) = true := by decide +kernel
  intro e he
  exact hb13 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmppmStage0
