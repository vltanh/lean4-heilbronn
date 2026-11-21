module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay


/-! The scalar stage CS_FH/rmppmppmp-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmppmpStage1

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(20467/31250)), ((21139/200000),(201211/500000)), ((22883/40000),(881577/1000000)), ((606061/1000000),(907/1000)), ((22883/40000),(881577/1000000)), ((606061/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((513/1250),(788577/1000000)), ((2563/12500),(117717/200000)), ((21133/200000),(143449/250000)), ((441321/1000000),(223627/250000)), ((365581/500000),(1)), ((119863/1000000),(566703/1000000))]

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
  [⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (2,3,5),false,(37871881/40000000)⟩, ⟨areaIndex (1,8,9),false,(79997997803/100000000000)⟩,
   ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩,
   ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩,
   ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (0,1,3),false,(47273554977/62500000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,7),true,(279/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(279/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(118423/1000000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(606061/1000000)⟩, ⟨areaIndex (1,3,4),true,(32596883/200000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(279/1000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(279/1000)⟩,
   ⟨areaIndex (0,3,4),true,(15356153461/125000000000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(22883/40000)⟩,
   ⟨areaIndex (0,1,9),true,(93/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(8079835297/50000000000)⟩, ⟨areaIndex (0,1,3),true,(17125169761/100000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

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
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (47273554977/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (15356153461/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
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

def relation2 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨2,4,5,7,8⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨5,2,4,7,8⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .six 0 9 1 3 5 7

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .six 1 3 0 2 4 7

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .six 2 4 0 1 3 7

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .six 2 5 1 3 4 7

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .affine (0,3,7,9)

def clause9 : Clause := [(relation9.index facts true).getD []]

def terms10 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause10 : Clause := [(terms10.index facts).getD []]

theorem clause10_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause10).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms10 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms10,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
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

def relation13 : Relation := .fan (1,2,3) 7

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .fan (1,3,9) 7

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .fan (2,3,8) 7

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .fan (2,4,8) 7

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .fan (3,5,7) 8

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .fan (4,5,7) 8

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 2 5 0 3 4 8

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 7 8 0 2 4 5

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .six 7 9 2 3 4 5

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

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   clause10_holds S hs,
   clause11_holds S hs,
   clause12_holds S hs,
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[0, 28, 26],⟨areaIndex (4,5,7),false,(695577/1000000)⟩⟩, .regular ⟨.polynomial 1,[1, 26, 15],⟨areaIndex (2,4,8),false,(695577/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[58, 41, 55, 44, 12],⟨areaIndex (1,2,5),true,(54411/500000)⟩⟩, .regular ⟨.polynomial 3,[32, 27, 31, 28, 1],⟨areaIndex (2,5,7),true,(105223/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[33, 17, 0, 18, 3],⟨areaIndex (2,5,8),true,(106857/1000000)⟩⟩, .regular ⟨.polynomial 5,[44, 48, 23, 56, 43, 49, 13],⟨areaIndex (1,5,7),true,(137533/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[56, 44, 34, 61, 55, 46, 11],⟨areaIndex (0,4,7),true,(2429/20000)⟩⟩, .regular ⟨.polynomial 7,[62, 35, 45, 57, 59, 41, 11],⟨areaIndex (0,3,7),true,(25823/250000)⟩⟩,
   .regular ⟨.polynomial 8,[48, 4, 29, 5, 46, 37, 9],⟨areaIndex (1,4,7),true,(96971/1000000)⟩⟩, .regular ⟨.polynomial 9,[1, 52, 25],⟨areaIndex (0,3,9),true,(72323/250000)⟩⟩,
   .regular ⟨.polynomial 10,[52],⟨areaIndex (1,2,5),true,(279/1000)⟩⟩, .regular ⟨.polynomial 11,[58],⟨areaIndex (0,2,5),true,(279/1000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(279/1000)⟩, ⟨areaIndex (1,2,5),true,(279/1000)⟩, ⟨areaIndex (0,3,9),true,(72323/250000)⟩,
   ⟨areaIndex (1,4,7),true,(96971/1000000)⟩, ⟨areaIndex (0,3,7),true,(25823/250000)⟩, ⟨areaIndex (0,4,7),true,(2429/20000)⟩,
   ⟨areaIndex (1,5,7),true,(137533/1000000)⟩, ⟨areaIndex (2,5,8),true,(106857/1000000)⟩, ⟨areaIndex (2,5,7),true,(105223/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(54411/500000)⟩, ⟨areaIndex (2,4,8),false,(695577/1000000)⟩, ⟨areaIndex (4,5,7),false,(695577/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[34],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[22, 41, 6, 62, 3, 43, 32],⟨areaIndex (3,7,9),true,(113707/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[22, 0, 57, 6, 70, 56, 55],⟨areaIndex (1,2,7),true,(4599/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[22, 29, 60, 61, 67, 6, 9],⟨areaIndex (1,7,8),true,(98813/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[23, 30, 61, 62, 8, 37, 34],⟨areaIndex (3,7,8),true,(116527/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[22, 49, 55, 2, 71, 67, 65],⟨areaIndex (0,4,7),true,(2353/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[23, 50, 56, 3, 54, 45, 38],⟨areaIndex (4,7,8),true,(4717/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,3,9, true⟩,[23, 47, 10, 4, 56, 49, 38],⟨areaIndex (3,7,9),true,(57647/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[22, 31, 55, 4, 60, 40, 39],⟨areaIndex (3,4,7),true,(20227/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[8, 38, 16, 52, 77, 76, 74],⟨areaIndex (0,1,8),true,(102219/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[9, 39, 17, 53, 9],⟨areaIndex (2,3,8),false,(707143/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[10, 40, 18, 54, 57, 23],⟨areaIndex (2,4,8),false,(673371/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(673371/1000000)⟩, ⟨areaIndex (2,3,8),false,(707143/1000000)⟩, ⟨areaIndex (0,1,8),true,(102219/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(20227/200000)⟩, ⟨areaIndex (3,7,9),true,(57647/500000)⟩, ⟨areaIndex (4,7,8),true,(4717/40000)⟩,
   ⟨areaIndex (0,4,7),true,(2353/12500)⟩, ⟨areaIndex (3,7,8),true,(116527/1000000)⟩, ⟨areaIndex (1,7,8),true,(98813/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(4599/40000)⟩, ⟨areaIndex (3,7,9),true,(113707/1000000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[1, 7, 48, 56, 80, 79, 2],⟨areaIndex (0,1,7),true,(104503/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,2,5, true⟩,[2, 8, 49, 57, 58, 20],⟨areaIndex (2,5,7),true,(26331/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[26, 41, 0, 54, 13, 48],⟨areaIndex (3,5,7),false,(345923/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[27, 42, 1, 55, 27],⟨areaIndex (4,5,7),false,(683253/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[4, 9, 52, 56, 57, 23],⟨areaIndex (2,5,7),true,(110607/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[2, 42, 12, 46, 84, 82, 4],⟨areaIndex (0,1,8),true,(21013/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,5, true⟩,[2, 43, 11, 44, 59, 1],⟨areaIndex (2,5,8),true,(109517/1000000)⟩⟩, .regular ⟨.polynomial 13,[16, 69, 63],⟨areaIndex (1,2,3),true,(12039/40000)⟩⟩,
   .regular ⟨.polynomial 14,[70, 67, 12],⟨areaIndex (1,3,9),true,(150647/500000)⟩⟩, .regular ⟨.polynomial 15,[65, 57, 16],⟨areaIndex (2,3,8),true,(302527/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[34, 62, 5],⟨areaIndex (4,5,7),false,(67797/100000)⟩⟩, .regular ⟨.polynomial 16,[63, 59, 16],⟨areaIndex (2,4,8),true,(12157/40000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(12157/40000)⟩, ⟨areaIndex (4,5,7),false,(67797/100000)⟩, ⟨areaIndex (2,3,8),true,(302527/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(150647/500000)⟩, ⟨areaIndex (1,2,3),true,(12039/40000)⟩, ⟨areaIndex (2,5,8),true,(109517/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(21013/200000)⟩, ⟨areaIndex (2,5,7),true,(110607/1000000)⟩, ⟨areaIndex (4,5,7),false,(683253/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(345923/500000)⟩, ⟨areaIndex (2,5,7),true,(26331/250000)⟩, ⟨areaIndex (0,1,7),true,(104503/1000000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 17,[53, 19, 49],⟨areaIndex (3,5,7),true,(302527/1000000)⟩⟩, .regular ⟨.polynomial 18,[51, 18, 50],⟨areaIndex (4,5,7),true,(12157/40000)⟩⟩,
   .regular ⟨.polynomial 3,[67, 62, 66, 7, 14],⟨areaIndex (2,5,7),true,(55487/500000)⟩⟩, .regular ⟨.polynomial 4,[68, 52, 0, 53, 4],⟨areaIndex (2,5,8),true,(110421/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[95, 68, 78, 90, 15, 74, 44],⟨areaIndex (0,3,7),true,(13131/125000)⟩⟩, .regular ⟨.polynomial 19,[89, 1, 61, 29, 87, 74, 41],⟨areaIndex (0,3,8),true,(118031/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[82, 3, 21, 31, 80, 71, 29],⟨areaIndex (1,4,7),true,(122211/1000000)⟩⟩, .regular ⟨.polynomial 20,[93, 56, 90, 67, 31, 24, 43],⟨areaIndex (0,7,8),true,(63551/500000)⟩⟩,
   .regular ⟨.polynomial 21,[78, 56, 66, 67, 73, 24, 31],⟨areaIndex (4,7,9),true,(13737/125000)⟩⟩, .regular ⟨.polynomial 22,[1, 88, 56],⟨areaIndex (0,8,9),true,(156551/500000)⟩⟩,
   .regular ⟨.polynomial 23,[31, 3, 74],⟨areaIndex (1,2,4),true,(165093/500000)⟩⟩, .regular ⟨.polynomial 24,[34, 7, 64],⟨areaIndex (2,3,8),false,(703579/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(703579/1000000)⟩, ⟨areaIndex (1,2,4),true,(165093/500000)⟩, ⟨areaIndex (0,8,9),true,(156551/500000)⟩,
   ⟨areaIndex (4,7,9),true,(13737/125000)⟩, ⟨areaIndex (0,7,8),true,(63551/500000)⟩, ⟨areaIndex (1,4,7),true,(122211/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(118031/1000000)⟩, ⟨areaIndex (0,3,7),true,(13131/125000)⟩, ⟨areaIndex (2,5,8),true,(110421/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(55487/500000)⟩, ⟨areaIndex (4,5,7),true,(12157/40000)⟩, ⟨areaIndex (3,5,7),true,(302527/1000000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 25,[48, 76, 9],⟨areaIndex (4,5,7),false,(677603/1000000)⟩⟩, .regular ⟨.polynomial 10,[17],⟨areaIndex (1,2,5),true,(12039/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[57, 64, 95, 96, 9, 29, 13],⟨areaIndex (3,7,8),true,(62871/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[57, 6, 94, 33, 107, 4, 92],⟨areaIndex (1,2,7),true,(59031/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[57, 84, 90, 0, 88, 16, 72],⟨areaIndex (4,7,8),true,(24253/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,3,9, true⟩,[57, 81, 10, 1, 20, 83, 72],⟨areaIndex (3,7,9),true,(58983/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[57, 0, 89, 92, 24, 12, 8],⟨areaIndex (0,7,8),true,(67131/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[42, 72, 15, 21, 89, 55],⟨areaIndex (2,4,8),false,(669441/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[8, 5, 80, 88, 112, 111, 26],⟨areaIndex (0,1,7),true,(52469/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[57, 19, 18, 85, 44, 79],⟨areaIndex (3,5,7),false,(685437/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[2, 5, 82, 86, 87, 18],⟨areaIndex (2,5,7),true,(111751/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[1, 72, 8, 76, 114, 112, 2],⟨areaIndex (0,1,8),true,(26309/250000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(26309/250000)⟩, ⟨areaIndex (2,5,7),true,(111751/1000000)⟩, ⟨areaIndex (3,5,7),false,(685437/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(52469/500000)⟩, ⟨areaIndex (2,4,8),false,(669441/1000000)⟩, ⟨areaIndex (0,7,8),true,(67131/500000)⟩,
   ⟨areaIndex (3,7,9),true,(58983/500000)⟩, ⟨areaIndex (4,7,8),true,(24253/200000)⟩, ⟨areaIndex (1,2,7),true,(59031/500000)⟩,
   ⟨areaIndex (3,7,8),true,(62871/500000)⟩, ⟨areaIndex (1,2,5),true,(12039/40000)⟩, ⟨areaIndex (4,5,7),false,(677603/1000000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,2,5, true⟩,[11, 73, 7, 74, 89, 1],⟨areaIndex (2,5,8),true,(27647/250000)⟩⟩, .regular ⟨.polynomial 26,[6, 104, 72],⟨areaIndex (0,8,9),true,(160131/500000)⟩⟩,
   .regular ⟨.polynomial 13,[10, 100, 94],⟨areaIndex (1,2,3),true,(152031/500000)⟩⟩, .regular ⟨.polynomial 14,[101, 98, 9],⟨areaIndex (1,3,9),true,(151983/500000)⟩⟩,
   .regular ⟨.polynomial 15,[96, 88, 13],⟨areaIndex (2,3,8),true,(155871/500000)⟩⟩, .regular ⟨.polynomial 0,[65, 93, 6],⟨areaIndex (4,5,7),false,(338413/500000)⟩⟩,
   .regular ⟨.polynomial 16,[94, 90, 13],⟨areaIndex (2,4,8),true,(61453/200000)⟩⟩, .regular ⟨.polynomial 17,[84, 16, 80],⟨areaIndex (3,5,7),true,(155871/500000)⟩⟩,
   .regular ⟨.polynomial 18,[82, 15, 81],⟨areaIndex (4,5,7),true,(61453/200000)⟩⟩, .regular ⟨.polynomial 3,[98, 93, 97, 8, 13],⟨areaIndex (2,5,7),true,(55887/500000)⟩⟩,
   .regular ⟨.polynomial 4,[99, 83, 0, 84, 4],⟨areaIndex (2,5,8),true,(55359/500000)⟩⟩, .regular ⟨.polynomial 7,[126, 99, 109, 121, 14, 105, 75],⟨areaIndex (0,3,7),true,(52557/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(52557/500000)⟩, ⟨areaIndex (2,5,8),true,(55359/500000)⟩, ⟨areaIndex (2,5,7),true,(55887/500000)⟩,
   ⟨areaIndex (4,5,7),true,(61453/200000)⟩, ⟨areaIndex (3,5,7),true,(155871/500000)⟩, ⟨areaIndex (2,4,8),true,(61453/200000)⟩,
   ⟨areaIndex (4,5,7),false,(338413/500000)⟩, ⟨areaIndex (2,3,8),true,(155871/500000)⟩, ⟨areaIndex (1,3,9),true,(151983/500000)⟩,
   ⟨areaIndex (1,2,3),true,(152031/500000)⟩, ⟨areaIndex (0,8,9),true,(160131/500000)⟩, ⟨areaIndex (2,5,8),true,(27647/250000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 19,[120, 1, 92, 60, 118, 105, 72],⟨areaIndex (0,3,8),true,(118073/1000000)⟩⟩, .regular ⟨.polynomial 8,[113, 3, 52, 23, 111, 102, 60],⟨areaIndex (1,4,7),true,(24961/200000)⟩⟩,
   .regular ⟨.polynomial 21,[108, 86, 96, 97, 103, 20, 61],⟨areaIndex (4,7,9),true,(111941/1000000)⟩⟩, .regular ⟨.polynomial 23,[23, 1, 103],⟨areaIndex (1,2,4),true,(335867/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[63, 5, 93],⟨areaIndex (2,3,8),false,(351641/500000)⟩⟩, .regular ⟨.polynomial 25,[77, 105, 7],⟨areaIndex (4,5,7),false,(676803/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[15],⟨areaIndex (1,2,5),true,(152031/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[86, 93, 124, 125, 7, 58, 11],⟨areaIndex (3,7,8),true,(25371/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[86, 5, 123, 62, 136, 4, 121],⟨areaIndex (1,2,7),true,(59331/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[86, 113, 119, 0, 117, 14, 101],⟨areaIndex (4,7,8),true,(7607/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,3,9, true⟩,[86, 110, 8, 1, 18, 112, 101],⟨areaIndex (3,7,9),true,(118287/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[86, 0, 118, 121, 23, 10, 21],⟨areaIndex (0,7,8),true,(135339/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(135339/1000000)⟩, ⟨areaIndex (3,7,9),true,(118287/1000000)⟩, ⟨areaIndex (4,7,8),true,(7607/62500)⟩,
   ⟨areaIndex (1,2,7),true,(59331/500000)⟩, ⟨areaIndex (3,7,8),true,(25371/200000)⟩, ⟨areaIndex (1,2,5),true,(152031/500000)⟩,
   ⟨areaIndex (4,5,7),false,(676803/1000000)⟩, ⟨areaIndex (2,3,8),false,(351641/500000)⟩, ⟨areaIndex (1,2,4),true,(335867/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(111941/1000000)⟩, ⟨areaIndex (1,4,7),true,(24961/200000)⟩, ⟨areaIndex (0,3,8),true,(118073/1000000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[71, 101, 13, 19, 118, 84],⟨areaIndex (2,4,8),false,(334557/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[8, 5, 109, 117, 141, 140, 25],⟨areaIndex (0,1,7),true,(20993/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[86, 17, 16, 114, 73, 108],⟨areaIndex (3,5,7),false,(68453/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[2, 5, 111, 115, 116, 16],⟨areaIndex (2,5,7),true,(111847/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[1, 101, 8, 105, 143, 141, 2],⟨areaIndex (0,1,8),true,(13157/125000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,5, true⟩,[11, 102, 7, 103, 118, 1],⟨areaIndex (2,5,8),true,(27683/250000)⟩⟩,
   .regular ⟨.polynomial 26,[6, 133, 101],⟨areaIndex (0,8,9),true,(321339/1000000)⟩⟩, .regular ⟨.polynomial 13,[10, 129, 123],⟨areaIndex (1,2,3),true,(152331/500000)⟩⟩,
   .regular ⟨.polynomial 14,[130, 127, 9],⟨areaIndex (1,3,9),true,(304287/1000000)⟩⟩, .regular ⟨.polynomial 15,[125, 117, 13],⟨areaIndex (2,3,8),true,(62571/200000)⟩⟩,
   .regular ⟨.polynomial 0,[94, 122, 6],⟨areaIndex (4,5,7),false,(67673/100000)⟩⟩, .regular ⟨.polynomial 16,[123, 119, 13],⟨areaIndex (2,4,8),true,(4808/15625)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(4808/15625)⟩, ⟨areaIndex (4,5,7),false,(67673/100000)⟩, ⟨areaIndex (2,3,8),true,(62571/200000)⟩,
   ⟨areaIndex (1,3,9),true,(304287/1000000)⟩, ⟨areaIndex (1,2,3),true,(152331/500000)⟩, ⟨areaIndex (0,8,9),true,(321339/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(27683/250000)⟩, ⟨areaIndex (0,1,8),true,(13157/125000)⟩, ⟨areaIndex (2,5,7),true,(111847/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(68453/100000)⟩, ⟨areaIndex (0,1,7),true,(20993/200000)⟩, ⟨areaIndex (2,4,8),false,(334557/500000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 17,[113, 16, 109],⟨areaIndex (3,5,7),true,(62571/200000)⟩⟩, .regular ⟨.polynomial 18,[111, 15, 110],⟨areaIndex (4,5,7),true,(4808/15625)⟩⟩,
   .regular ⟨.polynomial 3,[127, 122, 126, 8, 13],⟨areaIndex (2,5,7),true,(111849/1000000)⟩⟩, .regular ⟨.polynomial 4,[128, 112, 0, 113, 4],⟨areaIndex (2,5,8),true,(13843/125000)⟩⟩,
   .regular ⟨.polynomial 7,[155, 128, 138, 150, 14, 134, 104],⟨areaIndex (0,3,7),true,(52559/500000)⟩⟩, .regular ⟨.polynomial 19,[149, 1, 121, 89, 147, 134, 101],⟨areaIndex (0,3,8),true,(29519/250000)⟩⟩,
   .regular ⟨.polynomial 8,[142, 3, 81, 23, 140, 131, 89],⟨areaIndex (1,4,7),true,(125163/1000000)⟩⟩, .regular ⟨.polynomial 21,[137, 115, 125, 126, 132, 20, 90],⟨areaIndex (4,7,9),true,(56093/500000)⟩⟩,
   .regular ⟨.polynomial 23,[23, 1, 132],⟨areaIndex (1,2,4),true,(13473/40000)⟩⟩, .regular ⟨.polynomial 24,[92, 5, 122],⟨areaIndex (2,3,8),false,(87907/125000)⟩⟩,
   .regular ⟨.polynomial 10,[14],⟨areaIndex (1,2,5),true,(152331/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[114, 121, 152, 153, 6, 86, 10],⟨areaIndex (3,7,8),true,(126989/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(126989/1000000)⟩, ⟨areaIndex (1,2,5),true,(152331/500000)⟩, ⟨areaIndex (2,3,8),false,(87907/125000)⟩,
   ⟨areaIndex (1,2,4),true,(13473/40000)⟩, ⟨areaIndex (4,7,9),true,(56093/500000)⟩, ⟨areaIndex (1,4,7),true,(125163/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(29519/250000)⟩, ⟨areaIndex (0,3,7),true,(52559/500000)⟩, ⟨areaIndex (2,5,8),true,(13843/125000)⟩,
   ⟨areaIndex (2,5,7),true,(111849/1000000)⟩, ⟨areaIndex (4,5,7),true,(4808/15625)⟩, ⟨areaIndex (3,5,7),true,(62571/200000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[114, 4, 151, 90, 164, 3, 149],⟨areaIndex (1,2,7),true,(118763/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[114, 141, 147, 0, 145, 13, 129],⟨areaIndex (4,7,8),true,(30443/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,3,9, true⟩,[114, 138, 7, 1, 17, 140, 129],⟨areaIndex (3,7,9),true,(4733/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[114, 0, 146, 149, 22, 9, 20],⟨areaIndex (0,7,8),true,(135497/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[99, 129, 12, 18, 146, 112],⟨areaIndex (2,4,8),false,(133817/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[7, 5, 137, 145, 169, 168, 24],⟨areaIndex (0,1,7),true,(13121/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[114, 16, 15, 142, 101, 136],⟨areaIndex (3,5,7),false,(136889/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[2, 5, 139, 143, 144, 15],⟨areaIndex (2,5,7),true,(6991/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[1, 129, 8, 133, 171, 169, 2],⟨areaIndex (0,1,8),true,(52629/500000)⟩⟩, .regular ⟨.polynomial 26,[5, 160, 128],⟨areaIndex (0,8,9),true,(321497/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[156, 153, 7],⟨areaIndex (1,3,9),true,(12173/40000)⟩⟩, .regular ⟨.polynomial 0,[119, 147, 3],⟨areaIndex (4,5,7),false,(676721/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(676721/1000000)⟩, ⟨areaIndex (1,3,9),true,(12173/40000)⟩, ⟨areaIndex (0,8,9),true,(321497/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(52629/500000)⟩, ⟨areaIndex (2,5,7),true,(6991/62500)⟩, ⟨areaIndex (3,5,7),false,(136889/200000)⟩,
   ⟨areaIndex (0,1,7),true,(13121/125000)⟩, ⟨areaIndex (2,4,8),false,(133817/200000)⟩, ⟨areaIndex (0,7,8),true,(135497/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(4733/40000)⟩, ⟨areaIndex (4,7,8),true,(30443/250000)⟩, ⟨areaIndex (1,2,7),true,(118763/1000000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 17,[137, 12, 133],⟨areaIndex (3,5,7),true,(312989/1000000)⟩⟩, .regular ⟨.polynomial 18,[135, 11, 134],⟨areaIndex (4,5,7),true,(76943/250000)⟩⟩,
   .regular ⟨.polynomial 4,[151, 135, 6, 136, 2],⟨areaIndex (2,5,8),true,(55373/500000)⟩⟩, .regular ⟨.polynomial 7,[178, 151, 161, 173, 9, 157, 127],⟨areaIndex (0,3,7),true,(105119/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[172, 1, 144, 112, 170, 157, 124],⟨areaIndex (0,3,8),true,(118077/1000000)⟩⟩, .regular ⟨.polynomial 8,[165, 9, 104, 18, 163, 154, 112],⟨areaIndex (1,4,7),true,(125231/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[160, 138, 148, 149, 155, 15, 113],⟨areaIndex (4,7,9),true,(22443/200000)⟩⟩, .regular ⟨.polynomial 23,[18, 1, 155],⟨areaIndex (1,2,4),true,(168497/500000)⟩⟩,
   .regular ⟨.polynomial 24,[115, 5, 145],⟨areaIndex (2,3,8),false,(351627/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[136, 143, 174, 175, 5, 108, 8],⟨areaIndex (3,7,8),true,(25401/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[136, 3, 173, 112, 186, 2, 171],⟨areaIndex (1,2,7),true,(118781/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,3,9, true⟩,[135, 159, 5, 0, 12, 161, 150],⟨areaIndex (3,7,9),true,(11833/100000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(11833/100000)⟩, ⟨areaIndex (1,2,7),true,(118781/1000000)⟩, ⟨areaIndex (3,7,8),true,(25401/200000)⟩,
   ⟨areaIndex (2,3,8),false,(351627/500000)⟩, ⟨areaIndex (1,2,4),true,(168497/500000)⟩, ⟨areaIndex (4,7,9),true,(22443/200000)⟩,
   ⟨areaIndex (1,4,7),true,(125231/1000000)⟩, ⟨areaIndex (0,3,8),true,(118077/1000000)⟩, ⟨areaIndex (0,3,7),true,(105119/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(55373/500000)⟩, ⟨areaIndex (4,5,7),true,(76943/250000)⟩, ⟨areaIndex (3,5,7),true,(312989/1000000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[135, 0, 167, 170, 15, 7, 14],⟨areaIndex (0,7,8),true,(135519/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[4, 3, 157, 165, 189, 188, 16],⟨areaIndex (0,1,7),true,(104969/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[134, 12, 18, 162, 121, 156],⟨areaIndex (3,5,7),false,(684437/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[0, 148, 5, 152, 190, 188, 1],⟨areaIndex (0,1,8),true,(105259/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[3, 179, 147],⟨areaIndex (0,8,9),true,(321519/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[140, 5, 172, 175, 1, 12, 0],⟨areaIndex (0,7,8),true,(135523/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[0, 181, 149],⟨areaIndex (0,8,9),true,(321523/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(321523/1000000)⟩, ⟨areaIndex (0,7,8),true,(135523/1000000)⟩, ⟨areaIndex (0,8,9),true,(321519/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(105259/1000000)⟩, ⟨areaIndex (3,5,7),false,(684437/1000000)⟩, ⟨areaIndex (0,1,7),true,(104969/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(135519/1000000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(321523/1000000)⟩]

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
  have hsub : exported.all (state11.contains) = true := by decide +kernel
  intro e he
  exact hb12 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmppmpStage1
