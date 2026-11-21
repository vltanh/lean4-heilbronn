module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage SE_HA/rmpmmp-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmmpStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(568087/1000000)), ((21139/200000),(201211/500000)), ((286369/500000),(881577/1000000)), ((606061/1000000),(907/1000)), ((286369/500000),(881577/1000000)), ((606061/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((254681/500000),(788577/1000000)), ((152703/500000),(117717/200000)), ((9673/62500),(110979/200000)), ((327761/1000000),(375439/500000)), ((367407/500000),(1)), ((119863/1000000),(412523/1000000))]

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
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) false,
   Bracket.fact (3,5,7) true, Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) false,
   Bracket.fact (0,8,9) false, Bracket.fact (0,2,7) true, Bracket.fact (1,7,9) false,
   Bracket.fact (0,2,8) true, Bracket.fact (1,8,9) false, Bracket.fact (1,5,7) false,
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true,
   Bracket.fact (0,4,8) false, Bracket.fact (1,3,7) false, Bracket.fact (2,4,7) true,
   Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false, Bracket.fact (1,3,8) true,
   Bracket.fact (2,4,8) true, Bracket.fact (4,8,9) true, Bracket.fact (4,7,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (3,4,9),false,(180488013447/500000000000)⟩, ⟨areaIndex (2,5,7),false,(55294399573/100000000000)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩,
   ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩,
   ⟨areaIndex (0,5,7),false,(694055795049/1000000000000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩,
   ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,3,4),false,(150418232469/250000000000)⟩, ⟨areaIndex (0,2,7),false,(101547147909/200000000000)⟩,
   ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (0,2,3),false,(866864905801/1000000000000)⟩, ⟨areaIndex (0,1,4),false,(134924745297/200000000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(279/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(279/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(279/1000)⟩,
   ⟨areaIndex (2,4,9),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(118423/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(279/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(606061/1000000)⟩, ⟨areaIndex (1,3,4),true,(32596883/200000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(279/1000)⟩,
   ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(279/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(347/500)⟩,
   ⟨areaIndex (0,1,8),true,(93/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,3),true,(17125169761/100000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,4,9) true false
      [((1),[4, 13]), ((-1),[3, 4]), ((-1),[13]), ((-1),[12]), ((1),[]), ((1),[3, 12])] (180488013447/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,7) false false
      [((1),[2, 9]), ((1),[5, 8]), ((-1),[2, 5])] (55294399573/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (198034073/200000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,5,7) false false
      [((1),[5, 8]), ((-1),[0, 8])] (694055795049/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (150418232469/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,7) true false
      [((1),[2, 9]), ((-1),[0, 2]), ((1),[0, 8])] (101547147909/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (866864905801/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (134924745297/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (118423/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (17125169761/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def terms0 : SignedPoly := [((-10137/20000),[]), ((1),[(2,4,5)]), ((1),[(4,7,8)]), ((1),[(5,7,8)])]

def clause0 : Clause := [(terms0.index facts).getD []]

theorem clause0_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause0).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms0 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 4 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms0,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation1 : Relation := .fan (0,4,9) 8

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .fan (2,4,5) 7

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨2,0,1,4,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨2,0,4,5,7⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨4,0,2,7,9⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨7,0,4,8,9⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨7,1,2,4,5⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨8,0,3,4,9⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .plucker ⟨9,0,2,3,4⟩

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 0 2 1 3 4 7

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 0 8 2 4 5 7

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 1 3 2 4 5 7

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 2 4 0 1 3 7

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 2 4 1 3 5 7

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 5 8 0 2 4 7

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 7 8 0 2 4 9

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .affine (0,3,4,8)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (0,3,7,9)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (1,2,4,7)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (2,3,7,8)

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .affine (2,4,5,7)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (2,4,7,8)

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .affine (2,5,7,8)

def clause27 : Clause := [(relation27.index facts false).getD []]

def terms28 : SignedPoly := [((1),[(0,5,7),(2,5,7)]), ((1023/1000),[(0,5,7)]), ((1023/1000),[(0,2,5)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 0) (c := 1) (d := 2) (e := 7) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms29 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms30 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms31 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause31 : Clause := [(terms31.index facts).getD []]

theorem clause31_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause31).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms31 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms31,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms32 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,4)]), ((-1),[(0,7,8)]), ((-1),[(2,7,8)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 0 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms33 : SignedPoly := [((-10137/20000),[]), ((-1),[(0,4,9)]), ((-1),[(0,7,8)]), ((-1),[(7,8,9)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 0 9 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation34 : Relation := .fan (0,3,4) 8

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .fan (0,3,5) 8

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .fan (0,4,7) 8

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .fan (1,2,4) 7

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .fan (1,5,7) 8

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .plucker ⟨2,1,4,5,7⟩

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .plucker ⟨5,1,2,3,8⟩

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .plucker ⟨8,0,3,4,5⟩

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .six 2 5 1 3 4 7

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .six 7 8 2 3 4 5

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .six 7 9 0 3 4 8

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .affine (0,4,7,8)

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .affine (1,2,3,7)

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .affine (1,5,7,8)

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .fan (1,2,3) 7

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .fan (3,8,9) 7

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .fan (4,8,9) 7

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .plucker ⟨5,1,2,7,8⟩

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .six 0 3 4 7 8 9

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .six 0 8 1 2 3 4

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .affine (0,2,4,8)

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .fan (0,5,7) 8

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .plucker ⟨4,0,2,5,7⟩

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .affine (0,4,5,7)

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .affine (0,5,7,8)

def clause59 : Clause := [(relation59.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   clause28_holds S hs,
   clause29_holds S hs,
   clause30_holds S hs,
   clause31_holds S hs,
   clause32_holds S hs,
   clause33_holds S hs,
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[2, 16],⟨areaIndex (4,7,8),false,(281727/1000000)⟩⟩, .regular ⟨.polynomial 1,[8, 44, 18],⟨areaIndex (0,8,9),false,(508137/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[4, 30, 28],⟨areaIndex (4,5,7),false,(509577/1000000)⟩⟩, .regular ⟨.polynomial 3,[55, 48, 53, 50, 17],⟨areaIndex (0,2,5),true,(108491/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[56, 31, 51, 42, 8],⟨areaIndex (0,2,9),true,(23583/250000)⟩⟩, .regular ⟨.polynomial 5,[52, 31, 1, 33, 7],⟨areaIndex (0,2,7),true,(5777/25000)⟩⟩,
   .regular ⟨.polynomial 6,[38, 32, 37, 34, 8],⟨areaIndex (2,3,7),true,(11069/100000)⟩⟩, .regular ⟨.polynomial 7,[43, 0, 42, 38, 12],⟨areaIndex (3,5,7),true,(5927/31250)⟩⟩,
   .regular ⟨.polynomial 8,[52, 35, 50, 36, 20],⟨areaIndex (4,7,9),true,(25661/250000)⟩⟩, .regular ⟨.polynomial 9,[40, 25, 34, 1, 10],⟨areaIndex (3,5,8),true,(9289/62500)⟩⟩,
   .regular ⟨.polynomial 10,[54, 25, 49, 1, 9],⟨areaIndex (0,7,9),true,(125983/1000000)⟩⟩, .regular ⟨.polynomial 11,[45, 37, 44, 39, 8],⟨areaIndex (1,2,7),true,(101837/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(101837/1000000)⟩, ⟨areaIndex (0,7,9),true,(125983/1000000)⟩, ⟨areaIndex (3,5,8),true,(9289/62500)⟩,
   ⟨areaIndex (4,7,9),true,(25661/250000)⟩, ⟨areaIndex (3,5,7),true,(5927/31250)⟩, ⟨areaIndex (2,3,7),true,(11069/100000)⟩,
   ⟨areaIndex (0,2,7),true,(5777/25000)⟩, ⟨areaIndex (0,2,9),true,(23583/250000)⟩, ⟨areaIndex (0,2,5),true,(108491/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(509577/1000000)⟩, ⟨areaIndex (0,8,9),false,(508137/1000000)⟩, ⟨areaIndex (4,7,8),false,(281727/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[58, 29, 55, 31, 10],⟨areaIndex (3,4,8),true,(51063/500000)⟩⟩, .regular ⟨.polynomial 13,[8, 35, 55, 43, 21],⟨areaIndex (2,4,9),true,(93141/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[51, 8, 37, 66, 49, 61, 27],⟨areaIndex (1,4,7),true,(63939/500000)⟩⟩, .regular ⟨.polynomial 15,[44, 54, 41, 58, 43, 55, 12],⟨areaIndex (0,2,8),true,(194549/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[45, 51, 42, 53, 44, 52, 21],⟨areaIndex (4,5,7),true,(119869/500000)⟩⟩, .regular ⟨.polynomial 16,[46, 52, 43, 54, 45, 53, 14],⟨areaIndex (1,2,3),true,(163251/500000)⟩⟩,
   .regular ⟨.polynomial 17,[69, 46, 53, 65, 67, 50, 22],⟨areaIndex (0,3,7),true,(58953/500000)⟩⟩, .regular ⟨.polynomial 18,[55, 47, 52, 51, 54, 48, 23],⟨areaIndex (3,5,7),true,(198413/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[67, 36, 48, 60, 64, 45, 31],⟨areaIndex (4,5,8),true,(39051/200000)⟩⟩, .regular ⟨.polynomial 20,[68, 36, 7, 60, 16, 39, 28],⟨areaIndex (2,7,8),true,(93141/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[68, 65, 9],⟨areaIndex (0,3,4),true,(144063/500000)⟩⟩, .regular ⟨.polynomial 22,[4, 12, 43],⟨areaIndex (0,3,9),true,(336889/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(336889/1000000)⟩, ⟨areaIndex (0,3,4),true,(144063/500000)⟩, ⟨areaIndex (2,7,8),true,(93141/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(39051/200000)⟩, ⟨areaIndex (3,5,7),true,(198413/1000000)⟩, ⟨areaIndex (0,3,7),true,(58953/500000)⟩,
   ⟨areaIndex (1,2,3),true,(163251/500000)⟩, ⟨areaIndex (4,5,7),true,(119869/500000)⟩, ⟨areaIndex (0,2,8),true,(194549/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(63939/500000)⟩, ⟨areaIndex (2,4,9),true,(93141/1000000)⟩, ⟨areaIndex (3,4,8),true,(51063/500000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[12, 9, 52],⟨areaIndex (1,2,4),true,(64543/200000)⟩⟩, .regular ⟨.polynomial 24,[18, 3, 46],⟨areaIndex (2,3,8),true,(296831/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[28, 54, 9],⟨areaIndex (2,5,7),false,(548839/1000000)⟩⟩, .regular ⟨.polynomial 26,[55, 5, 45],⟨areaIndex (2,4,8),true,(279141/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[53, 6, 44],⟨areaIndex (2,5,7),true,(279141/1000000)⟩⟩, .support 28 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [70, 2] ⟨areaIndex (0,2,5),true,(32329/250000)⟩,
   .regular ⟨.polynomial 29,[12],⟨areaIndex (1,2,5),true,(163251/500000)⟩⟩, .regular ⟨.polynomial 30,[55],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 30,[63],⟨areaIndex (3,4,5),false,(153/500)⟩⟩, .regular ⟨.polynomial 31,[62],⟨areaIndex (2,3,4),false,(153/500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,2,5, false⟩,[46, 62, 78, 28, 4, 36],⟨areaIndex (2,5,7),false,(7749/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[47, 63, 79, 29, 11, 65, 57],⟨areaIndex (3,7,9),true,(14841/125000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(14841/125000)⟩, ⟨areaIndex (2,5,7),false,(7749/15625)⟩, ⟨areaIndex (2,3,4),false,(153/500)⟩,
   ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(163251/500000)⟩,
   ⟨areaIndex (0,2,5),true,(32329/250000)⟩, ⟨areaIndex (2,5,7),true,(279141/1000000)⟩, ⟨areaIndex (2,4,8),true,(279141/1000000)⟩,
   ⟨areaIndex (2,5,7),false,(548839/1000000)⟩, ⟨areaIndex (2,3,8),true,(296831/1000000)⟩, ⟨areaIndex (1,2,4),true,(64543/200000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,4), 8,3,4, false⟩,[48, 8, 79, 20, 13, 68],⟨areaIndex (3,4,8),true,(25931/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[47, 0, 80, 83, 89, 19, 12],⟨areaIndex (1,2,8),true,(164599/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,2,4, true⟩,[48, 1, 81, 84, 50, 70],⟨areaIndex (2,4,8),false,(73843/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,3,9, false⟩,[49, 2, 82, 85, 47, 39],⟨areaIndex (3,8,9),false,(599599/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[49, 30, 80, 86, 89, 75, 73],⟨areaIndex (1,7,8),true,(112653/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[49, 5, 30, 22, 93, 23, 79],⟨areaIndex (1,2,7),true,(32593/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[48, 58, 81, 82, 19, 66, 65],⟨areaIndex (3,4,8),true,(23829/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[48, 36, 78, 1, 91, 27, 89],⟨areaIndex (0,7,8),true,(6663/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[12, 24, 15, 37, 96, 95, 94],⟨areaIndex (0,1,7),true,(58541/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[13, 35, 70, 19, 97, 96, 95],⟨areaIndex (0,1,8),true,(101023/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[14, 36, 71, 20, 15, 82],⟨areaIndex (1,5,8),true,(28911/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[49, 30, 18, 75, 79, 78],⟨areaIndex (2,3,7),true,(110709/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(110709/1000000)⟩, ⟨areaIndex (1,5,8),true,(28911/250000)⟩, ⟨areaIndex (0,1,8),true,(101023/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(58541/500000)⟩, ⟨areaIndex (0,7,8),true,(6663/62500)⟩, ⟨areaIndex (3,4,8),true,(23829/200000)⟩,
   ⟨areaIndex (1,2,7),true,(32593/250000)⟩, ⟨areaIndex (1,7,8),true,(112653/1000000)⟩, ⟨areaIndex (3,8,9),false,(599599/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(73843/125000)⟩, ⟨areaIndex (1,2,8),true,(164599/1000000)⟩, ⟨areaIndex (3,4,8),true,(25931/250000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[50, 31, 19, 76, 50],⟨areaIndex (4,5,7),false,(127359/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[51, 28, 74, 21, 15, 16],⟨areaIndex (3,4,8),false,(6843/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[11, 68, 28, 78, 80, 72, 69],⟨areaIndex (3,7,9),true,(122281/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[16, 67, 29, 76, 82, 31],⟨areaIndex (3,5,8),true,(167349/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,1,2, false⟩,[12, 67, 1, 73, 34, 14, 90],⟨areaIndex (1,2,7),true,(71909/500000)⟩⟩, .regular ⟨.polynomial 32,[9, 31],⟨areaIndex (0,2,4),true,(706599/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[10, 69],⟨areaIndex (0,4,9),true,(353229/500000)⟩⟩, .regular ⟨.polynomial 34,[101, 98, 12],⟨areaIndex (0,3,4),true,(61029/200000)⟩⟩,
   .regular ⟨.polynomial 35,[102, 96, 4],⟨areaIndex (0,3,5),true,(353349/1000000)⟩⟩, .regular ⟨.polynomial 36,[100, 13, 75],⟨areaIndex (0,4,7),true,(4572/15625)⟩⟩,
   .regular ⟨.polynomial 37,[5, 43, 86],⟨areaIndex (1,2,4),true,(45587/125000)⟩⟩, .regular ⟨.polynomial 38,[12, 18, 75],⟨areaIndex (1,5,7),true,(321297/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(321297/1000000)⟩, ⟨areaIndex (1,2,4),true,(45587/125000)⟩, ⟨areaIndex (0,4,7),true,(4572/15625)⟩,
   ⟨areaIndex (0,3,5),true,(353349/1000000)⟩, ⟨areaIndex (0,3,4),true,(61029/200000)⟩, ⟨areaIndex (0,4,9),true,(353229/500000)⟩,
   ⟨areaIndex (0,2,4),true,(706599/1000000)⟩, ⟨areaIndex (1,2,7),true,(71909/500000)⟩, ⟨areaIndex (3,5,8),true,(167349/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(122281/1000000)⟩, ⟨areaIndex (3,4,8),false,(6843/25000)⟩, ⟨areaIndex (4,5,7),false,(127359/250000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 4,[112, 46, 6, 98, 64],⟨areaIndex (0,2,9),true,(95859/1000000)⟩⟩, .regular ⟨.polynomial 5,[7, 32, 31, 89, 63],⟨areaIndex (0,2,7),true,(118689/500000)⟩⟩,
   .regular ⟨.polynomial 39,[3, 33, 31, 90, 64],⟨areaIndex (1,2,7),true,(937/6250)⟩⟩, .regular ⟨.polynomial 8,[5, 49, 8, 91, 75],⟨areaIndex (4,7,9),true,(105441/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[114, 95, 7, 33, 67],⟨areaIndex (0,2,5),true,(181697/1000000)⟩⟩, .regular ⟨.polynomial 41,[34, 13, 101, 90, 33],⟨areaIndex (1,5,8),true,(24477/200000)⟩⟩,
   .regular ⟨.polynomial 42,[112, 45, 109, 14, 16],⟨areaIndex (0,5,8),true,(123199/1000000)⟩⟩, .regular ⟨.polynomial 13,[6, 89, 12, 97, 75],⟨areaIndex (2,4,9),true,(94793/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[97, 24, 39, 111, 96, 1, 19],⟨areaIndex (0,2,8),true,(5467/25000)⟩⟩, .regular ⟨.polynomial 17,[120, 97, 104, 15, 24, 101, 73],⟨areaIndex (0,3,7),true,(30773/250000)⟩⟩,
   .regular ⟨.polynomial 18,[106, 98, 10, 102, 105, 99, 74],⟨areaIndex (3,5,7),true,(204869/1000000)⟩⟩, .regular ⟨.polynomial 43,[108, 42, 94, 40, 106, 100, 39],⟨areaIndex (1,4,7),true,(77399/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(77399/500000)⟩, ⟨areaIndex (3,5,7),true,(204869/1000000)⟩, ⟨areaIndex (0,3,7),true,(30773/250000)⟩,
   ⟨areaIndex (0,2,8),true,(5467/25000)⟩, ⟨areaIndex (2,4,9),true,(94793/1000000)⟩, ⟨areaIndex (0,5,8),true,(123199/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(24477/200000)⟩, ⟨areaIndex (0,2,5),true,(181697/1000000)⟩, ⟨areaIndex (4,7,9),true,(105441/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(937/6250)⟩, ⟨areaIndex (0,2,7),true,(118689/500000)⟩, ⟨areaIndex (0,2,9),true,(95859/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 19,[18, 88, 100, 5, 14, 97, 83],⟨areaIndex (4,5,8),true,(102793/500000)⟩⟩, .regular ⟨.polynomial 20,[19, 88, 5, 29, 12, 91, 80],⟨areaIndex (2,7,8),true,(96273/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[106, 90, 98, 0, 103, 95, 42],⟨areaIndex (4,7,8),true,(93173/1000000)⟩⟩, .regular ⟨.polynomial 45,[19, 90, 118, 24, 121, 11, 25],⟨areaIndex (0,7,9),true,(22631/125000)⟩⟩,
   .regular ⟨.polynomial 22,[6, 0, 25],⟨areaIndex (0,3,9),true,(426421/1000000)⟩⟩, .regular ⟨.polynomial 46,[120, 33, 2],⟨areaIndex (0,4,7),true,(292781/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[15, 113, 30],⟨areaIndex (1,2,3),true,(353629/1000000)⟩⟩, .regular ⟨.polynomial 23,[16, 7, 107],⟨areaIndex (1,2,4),true,(198859/500000)⟩⟩,
   .regular ⟨.polynomial 48,[14, 39, 96],⟨areaIndex (1,5,7),true,(164019/500000)⟩⟩, .regular ⟨.polynomial 26,[109, 7, 6],⟨areaIndex (2,4,8),true,(141223/500000)⟩⟩,
   .regular ⟨.polynomial 27,[107, 8, 98],⟨areaIndex (2,5,7),true,(282273/1000000)⟩⟩, .regular ⟨.polynomial 29,[4],⟨areaIndex (1,2,5),true,(353629/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(353629/1000000)⟩, ⟨areaIndex (2,5,7),true,(282273/1000000)⟩, ⟨areaIndex (2,4,8),true,(141223/500000)⟩,
   ⟨areaIndex (1,5,7),true,(164019/500000)⟩, ⟨areaIndex (1,2,4),true,(198859/500000)⟩, ⟨areaIndex (1,2,3),true,(353629/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(292781/1000000)⟩, ⟨areaIndex (0,3,9),true,(426421/1000000)⟩, ⟨areaIndex (0,7,9),true,(22631/125000)⟩,
   ⟨areaIndex (4,7,8),true,(93173/1000000)⟩, ⟨areaIndex (2,7,8),true,(96273/1000000)⟩, ⟨areaIndex (4,5,8),true,(102793/500000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,4), 7,0,2, true⟩,[96, 112, 6, 22, 96],⟨areaIndex (0,2,7),false,(123949/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,2,5, false⟩,[97, 113, 7, 23, 20, 87],⟨areaIndex (2,5,7),false,(476629/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[98, 114, 8, 24, 9, 116, 108],⟨areaIndex (3,7,9),true,(128173/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,4,5, false⟩,[99, 115, 9, 25, 132, 116],⟨areaIndex (4,5,7),true,(48059/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,4,9, true⟩,[100, 116, 10, 26, 33, 20],⟨areaIndex (4,7,9),true,(106007/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,0,2, true⟩,[101, 7, 132, 20, 101],⟨areaIndex (0,2,8),false,(506131/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[99, 38, 23, 136, 45, 125, 9],⟨areaIndex (1,7,8),true,(61207/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[98, 2, 15, 13, 143, 11, 129],⟨areaIndex (1,2,7),true,(155681/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[98, 108, 48, 25, 36, 116, 115],⟨areaIndex (3,4,8),true,(60713/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[98, 45, 128, 1, 47, 24, 139],⟨areaIndex (0,7,8),true,(111121/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[62, 23, 11, 46, 146, 145, 144],⟨areaIndex (0,1,7),true,(117353/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[97, 7, 12, 123, 15, 11],⟨areaIndex (1,2,7),true,(164651/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(164651/1000000)⟩, ⟨areaIndex (0,1,7),true,(117353/1000000)⟩, ⟨areaIndex (0,7,8),true,(111121/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(60713/500000)⟩, ⟨areaIndex (1,2,7),true,(155681/1000000)⟩, ⟨areaIndex (1,7,8),true,(61207/500000)⟩,
   ⟨areaIndex (0,2,8),false,(506131/1000000)⟩, ⟨areaIndex (4,7,9),true,(106007/1000000)⟩, ⟨areaIndex (4,5,7),true,(48059/200000)⟩,
   ⟨areaIndex (3,7,9),true,(128173/1000000)⟩, ⟨areaIndex (2,5,7),false,(476629/1000000)⟩, ⟨areaIndex (0,2,7),false,(123949/250000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[98, 8, 13, 124, 128, 127],⟨areaIndex (2,3,7),true,(111129/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[99, 9, 14, 125, 99],⟨areaIndex (4,5,7),false,(7911/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,1,5, true⟩,[12, 114, 24, 123, 14, 17],⟨areaIndex (1,5,8),true,(133007/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[13, 115, 25, 124, 130, 28],⟨areaIndex (3,5,8),true,(175387/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[6, 26],⟨areaIndex (0,2,4),true,(178561/250000)⟩⟩, .regular ⟨.polynomial 33,[7, 116],⟨areaIndex (0,4,9),true,(710971/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[148, 145, 9],⟨areaIndex (0,3,4),true,(153713/500000)⟩⟩, .regular ⟨.polynomial 35,[149, 36, 3],⟨areaIndex (0,3,5),true,(195793/500000)⟩⟩,
   .regular ⟨.polynomial 36,[147, 10, 29],⟨areaIndex (0,4,7),true,(148647/500000)⟩⟩, .regular ⟨.polynomial 49,[9, 140, 8],⟨areaIndex (1,2,3),true,(18439/50000)⟩⟩,
   .regular ⟨.polynomial 37,[10, 34, 134],⟨areaIndex (1,2,4),true,(412449/1000000)⟩⟩, .regular ⟨.polynomial 38,[8, 16, 123],⟨areaIndex (1,5,7),true,(348421/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(348421/1000000)⟩, ⟨areaIndex (1,2,4),true,(412449/1000000)⟩, ⟨areaIndex (1,2,3),true,(18439/50000)⟩,
   ⟨areaIndex (0,4,7),true,(148647/500000)⟩, ⟨areaIndex (0,3,5),true,(195793/500000)⟩, ⟨areaIndex (0,3,4),true,(153713/500000)⟩,
   ⟨areaIndex (0,4,9),true,(710971/1000000)⟩, ⟨areaIndex (0,2,4),true,(178561/250000)⟩, ⟨areaIndex (3,5,8),true,(175387/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(133007/1000000)⟩, ⟨areaIndex (4,5,7),false,(7911/15625)⟩, ⟨areaIndex (2,3,7),true,(111129/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 50,[129, 21, 123],⟨areaIndex (3,8,9),true,(314173/1000000)⟩⟩, .regular ⟨.polynomial 51,[34, 20, 124],⟨areaIndex (4,8,9),true,(14609/50000)⟩⟩,
   .regular ⟨.polynomial 4,[162, 42, 9, 148, 114],⟨areaIndex (0,2,9),true,(48487/500000)⟩⟩, .regular ⟨.polynomial 5,[10, 28, 46, 139, 113],⟨areaIndex (0,2,7),true,(123931/500000)⟩⟩,
   .regular ⟨.polynomial 39,[5, 29, 28, 140, 114],⟨areaIndex (1,2,7),true,(169367/1000000)⟩⟩, .regular ⟨.polynomial 8,[8, 45, 11, 141, 125],⟨areaIndex (4,7,9),true,(106969/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[164, 145, 10, 30, 117],⟨areaIndex (0,2,5),true,(205033/1000000)⟩⟩, .regular ⟨.polynomial 52,[31, 131, 7, 140, 29],⟨areaIndex (1,5,8),true,(17123/125000)⟩⟩,
   .regular ⟨.polynomial 42,[162, 43, 159, 16, 66],⟨areaIndex (0,5,8),true,(809/6250)⟩⟩, .regular ⟨.polynomial 13,[6, 139, 15, 147, 125],⟨areaIndex (2,4,9),true,(47729/500000)⟩⟩,
   .regular ⟨.polynomial 53,[133, 15, 8, 48, 4, 164, 126],⟨areaIndex (4,7,8),true,(94651/1000000)⟩⟩, .regular ⟨.polynomial 54,[13, 162, 151, 73, 12, 165, 29],⟨areaIndex (1,3,4),true,(33437/200000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(33437/200000)⟩, ⟨areaIndex (4,7,8),true,(94651/1000000)⟩, ⟨areaIndex (2,4,9),true,(47729/500000)⟩,
   ⟨areaIndex (0,5,8),true,(809/6250)⟩, ⟨areaIndex (1,5,8),true,(17123/125000)⟩, ⟨areaIndex (0,2,5),true,(205033/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(106969/1000000)⟩, ⟨areaIndex (1,2,7),true,(169367/1000000)⟩, ⟨areaIndex (0,2,7),true,(123931/500000)⟩,
   ⟨areaIndex (0,2,9),true,(48487/500000)⟩, ⟨areaIndex (4,8,9),true,(14609/50000)⟩, ⟨areaIndex (3,8,9),true,(314173/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 15,[149, 26, 37, 163, 148, 3, 22],⟨areaIndex (0,2,8),true,(11397/50000)⟩⟩, .regular ⟨.polynomial 17,[172, 149, 156, 20, 26, 153, 125],⟨areaIndex (0,3,7),true,(2481/20000)⟩⟩,
   .regular ⟨.polynomial 18,[158, 150, 14, 154, 157, 151, 126],⟨areaIndex (3,5,7),true,(209009/1000000)⟩⟩, .regular ⟨.polynomial 43,[3, 40, 146, 39, 158, 152, 91],⟨areaIndex (1,4,7),true,(3189/20000)⟩⟩,
   .regular ⟨.polynomial 19,[23, 140, 152, 7, 19, 149, 39],⟨areaIndex (4,5,8),true,(214021/1000000)⟩⟩, .regular ⟨.polynomial 20,[24, 140, 7, 31, 14, 6, 132],⟨areaIndex (2,7,8),true,(97951/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[138, 5, 169],⟨areaIndex (2,4,8),false,(560637/1000000)⟩⟩, .regular ⟨.polynomial 46,[170, 33, 8],⟨areaIndex (0,4,7),true,(74693/250000)⟩⟩,
   .regular ⟨.polynomial 47,[15, 163, 31],⟨areaIndex (1,2,3),true,(46687/125000)⟩⟩, .regular ⟨.polynomial 23,[16, 5, 157],⟨areaIndex (1,2,4),true,(421817/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[14, 39, 146],⟨areaIndex (1,5,7),true,(176199/500000)⟩⟩, .regular ⟨.polynomial 26,[159, 5, 12],⟨areaIndex (2,4,8),true,(142801/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(142801/500000)⟩, ⟨areaIndex (1,5,7),true,(176199/500000)⟩, ⟨areaIndex (1,2,4),true,(421817/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(46687/125000)⟩, ⟨areaIndex (0,4,7),true,(74693/250000)⟩, ⟨areaIndex (2,4,8),false,(560637/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(97951/1000000)⟩, ⟨areaIndex (4,5,8),true,(214021/1000000)⟩, ⟨areaIndex (1,4,7),true,(3189/20000)⟩,
   ⟨areaIndex (3,5,7),true,(209009/1000000)⟩, ⟨areaIndex (0,3,7),true,(2481/20000)⟩, ⟨areaIndex (0,2,8),true,(11397/50000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 27,[157, 6, 148],⟨areaIndex (2,5,7),true,(283951/1000000)⟩⟩, .regular ⟨.polynomial 29,[4],⟨areaIndex (1,2,5),true,(46687/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,0,2, true⟩,[146, 162, 6, 22, 146],⟨areaIndex (0,2,7),false,(97961/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,2,5, false⟩,[147, 163, 7, 23, 20, 137],⟨areaIndex (2,5,7),false,(29261/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,4,5, false⟩,[148, 164, 8, 24, 181, 165],⟨areaIndex (4,5,7),true,(245011/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,4,9, true⟩,[149, 165, 9, 25, 35, 19],⟨areaIndex (4,7,9),true,(107353/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,0,2, true⟩,[150, 6, 181, 17, 150],⟨areaIndex (0,2,8),false,(20119/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[148, 39, 22, 185, 44, 174, 8],⟨areaIndex (1,7,8),true,(62631/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[146, 156, 46, 23, 37, 164, 163],⟨areaIndex (3,4,8),true,(30433/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[146, 44, 176, 28, 95, 20, 187],⟨areaIndex (0,7,8),true,(112367/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[110, 19, 9, 45, 194, 193, 192],⟨areaIndex (0,1,7),true,(117497/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[145, 6, 10, 171, 13, 9],⟨areaIndex (1,2,7),true,(87633/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(87633/500000)⟩, ⟨areaIndex (0,1,7),true,(117497/1000000)⟩, ⟨areaIndex (0,7,8),true,(112367/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(30433/250000)⟩, ⟨areaIndex (1,7,8),true,(62631/500000)⟩, ⟨areaIndex (0,2,8),false,(20119/40000)⟩,
   ⟨areaIndex (4,7,9),true,(107353/1000000)⟩, ⟨areaIndex (4,5,7),true,(245011/1000000)⟩, ⟨areaIndex (2,5,7),false,(29261/62500)⟩,
   ⟨areaIndex (0,2,7),false,(97961/200000)⟩, ⟨areaIndex (1,2,5),true,(46687/125000)⟩, ⟨areaIndex (2,5,7),true,(283951/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[146, 7, 11, 172, 176, 175],⟨areaIndex (2,3,7),true,(22271/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[147, 8, 12, 173, 147],⟨areaIndex (4,5,7),false,(252313/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[19, 27, 20, 174, 176, 168, 37],⟨areaIndex (3,7,9),true,(16211/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,1,5, true⟩,[11, 163, 21, 172, 13, 16],⟨areaIndex (1,5,8),true,(144193/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[12, 164, 22, 173, 179, 25],⟨areaIndex (3,5,8),true,(11211/62500)⟩⟩, .regular ⟨.polynomial 32,[7, 23],⟨areaIndex (0,2,4),true,(44823/62500)⟩⟩,
   .regular ⟨.polynomial 33,[8, 165],⟨areaIndex (0,4,9),true,(712217/1000000)⟩⟩, .regular ⟨.polynomial 0,[32, 167],⟨areaIndex (2,4,5),true,(694501/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[198, 195, 11],⟨areaIndex (0,3,4),true,(76933/250000)⟩⟩, .regular ⟨.polynomial 35,[199, 36, 4],⟨areaIndex (0,3,5),true,(50227/125000)⟩⟩,
   .regular ⟨.polynomial 36,[197, 12, 35],⟨areaIndex (0,4,7),true,(150009/500000)⟩⟩, .regular ⟨.polynomial 49,[11, 190, 10],⟨areaIndex (1,2,3),true,(379621/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(379621/1000000)⟩, ⟨areaIndex (0,4,7),true,(150009/500000)⟩, ⟨areaIndex (0,3,5),true,(50227/125000)⟩,
   ⟨areaIndex (0,3,4),true,(76933/250000)⟩, ⟨areaIndex (2,4,5),true,(694501/1000000)⟩, ⟨areaIndex (0,4,9),true,(712217/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(44823/62500)⟩, ⟨areaIndex (3,5,8),true,(11211/62500)⟩, ⟨areaIndex (1,5,8),true,(144193/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(16211/125000)⟩, ⟨areaIndex (4,5,7),false,(252313/500000)⟩, ⟨areaIndex (2,3,7),true,(22271/200000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 37,[12, 32, 184],⟨areaIndex (1,2,4),true,(106929/250000)⟩⟩, .regular ⟨.polynomial 38,[9, 17, 173],⟨areaIndex (1,5,7),true,(72491/200000)⟩⟩,
   .regular ⟨.polynomial 50,[179, 11, 173],⟨areaIndex (3,8,9),true,(39461/125000)⟩⟩, .regular ⟨.polynomial 51,[40, 21, 174],⟨areaIndex (4,8,9),true,(73751/250000)⟩⟩,
   .regular ⟨.polynomial 4,[212, 42, 10, 198, 164],⟨areaIndex (0,2,9),true,(24351/250000)⟩⟩, .regular ⟨.polynomial 5,[11, 28, 46, 189, 163],⟨areaIndex (0,2,7),true,(2021/8000)⟩⟩,
   .regular ⟨.polynomial 39,[5, 29, 28, 190, 164],⟨areaIndex (1,2,7),true,(88583/500000)⟩⟩, .regular ⟨.polynomial 8,[8, 45, 12, 191, 175],⟨areaIndex (4,7,9),true,(107619/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[214, 195, 10, 30, 167],⟨areaIndex (0,2,5),true,(216749/1000000)⟩⟩, .regular ⟨.polynomial 52,[31, 181, 7, 190, 29],⟨areaIndex (1,5,8),true,(146191/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[212, 41, 209, 17, 116],⟨areaIndex (0,5,8),true,(133661/1000000)⟩⟩, .regular ⟨.polynomial 13,[6, 189, 16, 197, 175],⟨areaIndex (2,4,9),true,(11957/125000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(11957/125000)⟩, ⟨areaIndex (0,5,8),true,(133661/1000000)⟩, ⟨areaIndex (1,5,8),true,(146191/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(216749/1000000)⟩, ⟨areaIndex (4,7,9),true,(107619/1000000)⟩, ⟨areaIndex (1,2,7),true,(88583/500000)⟩,
   ⟨areaIndex (0,2,7),true,(2021/8000)⟩, ⟨areaIndex (0,2,9),true,(24351/250000)⟩, ⟨areaIndex (4,8,9),true,(73751/250000)⟩,
   ⟨areaIndex (3,8,9),true,(39461/125000)⟩, ⟨areaIndex (1,5,7),true,(72491/200000)⟩, ⟨areaIndex (1,2,4),true,(106929/250000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 53,[183, 15, 8, 46, 4, 214, 176],⟨areaIndex (4,7,8),true,(19113/200000)⟩⟩, .regular ⟨.polynomial 54,[13, 212, 201, 123, 12, 215, 30],⟨areaIndex (1,3,4),true,(173061/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[18, 28, 37, 213, 198, 3, 24],⟨areaIndex (0,2,8),true,(23161/100000)⟩⟩, .regular ⟨.polynomial 17,[222, 199, 206, 21, 28, 203, 175],⟨areaIndex (0,3,7),true,(62211/500000)⟩⟩,
   .regular ⟨.polynomial 18,[208, 200, 14, 204, 207, 20, 176],⟨areaIndex (3,5,7),true,(211211/1000000)⟩⟩, .regular ⟨.polynomial 43,[3, 40, 196, 39, 208, 21, 141],⟨areaIndex (1,4,7),true,(163687/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[24, 190, 202, 7, 19, 199, 39],⟨areaIndex (4,5,8),true,(218513/1000000)⟩⟩, .regular ⟨.polynomial 20,[25, 190, 7, 33, 14, 6, 182],⟨areaIndex (2,7,8),true,(12321/125000)⟩⟩,
   .regular ⟨.polynomial 55,[188, 5, 219],⟨areaIndex (2,4,8),false,(556967/1000000)⟩⟩, .regular ⟨.polynomial 46,[220, 35, 8],⟨areaIndex (0,4,7),true,(75233/250000)⟩⟩,
   .regular ⟨.polynomial 47,[15, 213, 33],⟨areaIndex (1,2,3),true,(381521/1000000)⟩⟩, .regular ⟨.polynomial 23,[16, 5, 207],⟨areaIndex (1,2,4),true,(433853/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(433853/1000000)⟩, ⟨areaIndex (1,2,3),true,(381521/1000000)⟩, ⟨areaIndex (0,4,7),true,(75233/250000)⟩,
   ⟨areaIndex (2,4,8),false,(556967/1000000)⟩, ⟨areaIndex (2,7,8),true,(12321/125000)⟩, ⟨areaIndex (4,5,8),true,(218513/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(163687/1000000)⟩, ⟨areaIndex (3,5,7),true,(211211/1000000)⟩, ⟨areaIndex (0,3,7),true,(62211/500000)⟩,
   ⟨areaIndex (0,2,8),true,(23161/100000)⟩, ⟨areaIndex (1,3,4),true,(173061/1000000)⟩, ⟨areaIndex (4,7,8),true,(19113/200000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 48,[14, 40, 196],⟨areaIndex (1,5,7),true,(364453/1000000)⟩⟩, .regular ⟨.polynomial 26,[209, 5, 12],⟨areaIndex (2,4,8),true,(287133/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[207, 6, 198],⟨areaIndex (2,5,7),true,(35571/125000)⟩⟩, .regular ⟨.polynomial 29,[4],⟨areaIndex (1,2,5),true,(381521/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[32],⟨areaIndex (2,3,4),false,(305499/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,0,2, true⟩,[197, 213, 7, 23, 197],⟨areaIndex (0,2,7),false,(97529/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,2,5, false⟩,[198, 214, 8, 24, 21, 188],⟨areaIndex (2,5,7),false,(23239/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,4,5, false⟩,[199, 215, 9, 25, 232, 35],⟨areaIndex (4,5,7),true,(246883/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,4,9, true⟩,[200, 216, 10, 26, 37, 20],⟨areaIndex (4,7,9),true,(53893/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,0,2, true⟩,[201, 7, 232, 18, 201],⟨areaIndex (0,2,8),false,(125361/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[199, 41, 23, 236, 47, 225, 9],⟨areaIndex (1,7,8),true,(5067/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[197, 207, 49, 24, 38, 215, 214],⟨areaIndex (3,4,8),true,(121773/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(121773/1000000)⟩, ⟨areaIndex (1,7,8),true,(5067/40000)⟩, ⟨areaIndex (0,2,8),false,(125361/250000)⟩,
   ⟨areaIndex (4,7,9),true,(53893/500000)⟩, ⟨areaIndex (4,5,7),true,(246883/1000000)⟩, ⟨areaIndex (2,5,7),false,(23239/50000)⟩,
   ⟨areaIndex (0,2,7),false,(97529/200000)⟩, ⟨areaIndex (2,3,4),false,(305499/1000000)⟩, ⟨areaIndex (1,2,5),true,(381521/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(35571/125000)⟩, ⟨areaIndex (2,4,8),true,(287133/1000000)⟩, ⟨areaIndex (1,5,7),true,(364453/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[197, 47, 227, 29, 146, 21, 238],⟨areaIndex (0,7,8),true,(112861/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[161, 20, 10, 48, 245, 244, 243],⟨areaIndex (0,1,7),true,(117551/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[196, 6, 11, 222, 14, 10],⟨areaIndex (1,2,7),true,(45073/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[197, 7, 12, 223, 227, 226],⟨areaIndex (2,3,7),true,(55719/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[198, 8, 13, 224, 198],⟨areaIndex (4,5,7),false,(504009/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[199, 22, 222, 15, 12, 164],⟨areaIndex (3,4,8),false,(68399/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[21, 29, 22, 226, 228, 220, 39],⟨areaIndex (3,7,9),true,(130183/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,1,5, true⟩,[12, 215, 23, 224, 15, 18],⟨areaIndex (1,5,8),true,(29853/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[13, 216, 24, 225, 231, 27],⟨areaIndex (3,5,8),true,(181127/1000000)⟩⟩, .regular ⟨.polynomial 32,[8, 25],⟨areaIndex (0,2,4),true,(718279/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[9, 217],⟨areaIndex (0,4,9),true,(712711/1000000)⟩⟩, .regular ⟨.polynomial 0,[34, 219],⟨areaIndex (2,4,5),true,(139083/200000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(139083/200000)⟩, ⟨areaIndex (0,4,9),true,(712711/1000000)⟩, ⟨areaIndex (0,2,4),true,(718279/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(181127/1000000)⟩, ⟨areaIndex (1,5,8),true,(29853/200000)⟩, ⟨areaIndex (3,7,9),true,(130183/1000000)⟩,
   ⟨areaIndex (3,4,8),false,(68399/250000)⟩, ⟨areaIndex (4,5,7),false,(504009/1000000)⟩, ⟨areaIndex (2,3,7),true,(55719/500000)⟩,
   ⟨areaIndex (1,2,7),true,(45073/250000)⟩, ⟨areaIndex (0,1,7),true,(117551/1000000)⟩, ⟨areaIndex (0,7,8),true,(112861/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 34,[250, 247, 12],⟨areaIndex (0,3,4),true,(307773/1000000)⟩⟩, .regular ⟨.polynomial 35,[251, 38, 4],⟨areaIndex (0,3,5),true,(101947/250000)⟩⟩,
   .regular ⟨.polynomial 36,[249, 13, 37],⟨areaIndex (0,4,7),true,(150713/500000)⟩⟩, .regular ⟨.polynomial 49,[12, 242, 11],⟨areaIndex (1,2,3),true,(38473/100000)⟩⟩,
   .regular ⟨.polynomial 37,[13, 34, 236],⟨areaIndex (1,2,4),true,(436979/1000000)⟩⟩, .regular ⟨.polynomial 38,[9, 18, 225],⟨areaIndex (1,5,7),true,(18447/50000)⟩⟩,
   .regular ⟨.polynomial 50,[231, 11, 225],⟨areaIndex (3,8,9),true,(316183/1000000)⟩⟩, .regular ⟨.polynomial 51,[42, 22, 226],⟨areaIndex (4,8,9),true,(296351/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[264, 44, 10, 250, 216],⟨areaIndex (0,2,9),true,(97561/1000000)⟩⟩, .regular ⟨.polynomial 5,[11, 30, 48, 241, 215],⟨areaIndex (0,2,7),true,(254721/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[5, 31, 30, 242, 216],⟨areaIndex (1,2,7),true,(90651/500000)⟩⟩, .regular ⟨.polynomial 8,[8, 47, 12, 243, 227],⟨areaIndex (4,7,9),true,(26973/250000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(26973/250000)⟩, ⟨areaIndex (1,2,7),true,(90651/500000)⟩, ⟨areaIndex (0,2,7),true,(254721/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(97561/1000000)⟩, ⟨areaIndex (4,8,9),true,(296351/1000000)⟩, ⟨areaIndex (3,8,9),true,(316183/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(18447/50000)⟩, ⟨areaIndex (1,2,4),true,(436979/1000000)⟩, ⟨areaIndex (1,2,3),true,(38473/100000)⟩,
   ⟨areaIndex (0,4,7),true,(150713/500000)⟩, ⟨areaIndex (0,3,5),true,(101947/250000)⟩, ⟨areaIndex (0,3,4),true,(307773/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 40,[266, 247, 10, 32, 219],⟨areaIndex (0,2,5),true,(111153/500000)⟩⟩, .regular ⟨.polynomial 52,[33, 233, 7, 242, 30],⟨areaIndex (1,5,8),true,(150163/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[264, 43, 261, 17, 20],⟨areaIndex (0,5,8),true,(33961/250000)⟩⟩, .regular ⟨.polynomial 13,[6, 241, 16, 249, 227],⟨areaIndex (2,4,9),true,(95733/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[235, 15, 8, 48, 4, 266, 228],⟨areaIndex (4,7,8),true,(47977/500000)⟩⟩, .regular ⟨.polynomial 54,[13, 264, 253, 175, 12, 267, 31],⟨areaIndex (1,3,4),true,(35251/200000)⟩⟩,
   .regular ⟨.polynomial 15,[18, 29, 39, 265, 250, 3, 25],⟨areaIndex (0,2,8),true,(14581/62500)⟩⟩, .regular ⟨.polynomial 17,[274, 251, 258, 21, 29, 255, 227],⟨areaIndex (0,3,7),true,(31141/250000)⟩⟩,
   .regular ⟨.polynomial 18,[260, 252, 14, 256, 259, 20, 228],⟨areaIndex (3,5,7),true,(21231/100000)⟩⟩, .regular ⟨.polynomial 43,[3, 42, 248, 41, 260, 21, 193],⟨areaIndex (1,4,7),true,(165723/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[24, 242, 254, 7, 19, 251, 40],⟨areaIndex (4,5,8),true,(220377/1000000)⟩⟩, .regular ⟨.polynomial 20,[25, 242, 7, 34, 14, 6, 234],⟨areaIndex (2,7,8),true,(98809/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(98809/1000000)⟩, ⟨areaIndex (4,5,8),true,(220377/1000000)⟩, ⟨areaIndex (1,4,7),true,(165723/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(21231/100000)⟩, ⟨areaIndex (0,3,7),true,(31141/250000)⟩, ⟨areaIndex (0,2,8),true,(14581/62500)⟩,
   ⟨areaIndex (1,3,4),true,(35251/200000)⟩, ⟨areaIndex (4,7,8),true,(47977/500000)⟩, ⟨areaIndex (2,4,9),true,(95733/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(33961/250000)⟩, ⟨areaIndex (1,5,8),true,(150163/1000000)⟩, ⟨areaIndex (0,2,5),true,(111153/500000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 55,[240, 5, 271],⟨areaIndex (2,4,8),false,(555281/1000000)⟩⟩, .regular ⟨.polynomial 46,[272, 36, 8],⟨areaIndex (0,4,7),true,(60363/200000)⟩⟩,
   .regular ⟨.polynomial 47,[15, 265, 34],⟨areaIndex (1,2,3),true,(19287/50000)⟩⟩, .regular ⟨.polynomial 23,[16, 5, 259],⟨areaIndex (1,2,4),true,(17601/40000)⟩⟩,
   .regular ⟨.polynomial 48,[14, 41, 248],⟨areaIndex (1,5,7),true,(184919/500000)⟩⟩, .regular ⟨.polynomial 26,[261, 5, 12],⟨areaIndex (2,4,8),true,(287763/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[259, 6, 250],⟨areaIndex (2,5,7),true,(284809/1000000)⟩⟩, .regular ⟨.polynomial 29,[4],⟨areaIndex (1,2,5),true,(19287/50000)⟩⟩,
   .regular ⟨.polynomial 31,[32],⟨areaIndex (2,3,4),false,(60917/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,0,2, true⟩,[249, 265, 7, 23, 249],⟨areaIndex (0,2,7),false,(243381/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,2,5, false⟩,[250, 266, 8, 24, 21, 240],⟨areaIndex (2,5,7),false,(463311/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,4,5, false⟩,[251, 267, 9, 25, 284, 35],⟨areaIndex (4,5,7),true,(247891/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(247891/1000000)⟩, ⟨areaIndex (2,5,7),false,(463311/1000000)⟩, ⟨areaIndex (0,2,7),false,(243381/500000)⟩,
   ⟨areaIndex (2,3,4),false,(60917/200000)⟩, ⟨areaIndex (1,2,5),true,(19287/50000)⟩, ⟨areaIndex (2,5,7),true,(284809/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(287763/1000000)⟩, ⟨areaIndex (1,5,7),true,(184919/500000)⟩, ⟨areaIndex (1,2,4),true,(17601/40000)⟩,
   ⟨areaIndex (1,2,3),true,(19287/50000)⟩, ⟨areaIndex (0,4,7),true,(60363/200000)⟩, ⟨areaIndex (2,4,8),false,(555281/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,4), 7,4,9, true⟩,[252, 268, 10, 26, 37, 20],⟨areaIndex (4,7,9),true,(2699/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,0,2, true⟩,[253, 7, 284, 18, 253],⟨areaIndex (0,2,8),false,(250407/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[251, 41, 23, 288, 48, 277, 9],⟨areaIndex (1,7,8),true,(15913/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[249, 259, 50, 24, 38, 267, 266],⟨areaIndex (3,4,8),true,(60889/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[249, 48, 279, 29, 198, 21, 290],⟨areaIndex (0,7,8),true,(1767/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[213, 20, 10, 49, 297, 296, 295],⟨areaIndex (0,1,7),true,(117571/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,4, false⟩,[248, 6, 11, 274, 258, 291],⟨areaIndex (0,4,7),false,(246979/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[249, 7, 12, 275, 15, 11],⟨areaIndex (1,2,7),true,(3657/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[250, 8, 13, 276, 280, 279],⟨areaIndex (2,3,7),true,(11147/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[251, 9, 14, 277, 251],⟨areaIndex (4,5,7),false,(62971/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[252, 23, 275, 16, 13, 217],⟨areaIndex (3,4,8),false,(136683/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[22, 30, 23, 279, 281, 273, 40],⟨areaIndex (3,7,9),true,(130379/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(130379/1000000)⟩, ⟨areaIndex (3,4,8),false,(136683/500000)⟩, ⟨areaIndex (4,5,7),false,(62971/125000)⟩,
   ⟨areaIndex (2,3,7),true,(11147/100000)⟩, ⟨areaIndex (1,2,7),true,(3657/20000)⟩, ⟨areaIndex (0,4,7),false,(246979/500000)⟩,
   ⟨areaIndex (0,1,7),true,(117571/1000000)⟩, ⟨areaIndex (0,7,8),true,(1767/15625)⟩, ⟨areaIndex (3,4,8),true,(60889/500000)⟩,
   ⟨areaIndex (1,7,8),true,(15913/125000)⟩, ⟨areaIndex (0,2,8),false,(250407/500000)⟩, ⟨areaIndex (4,7,9),true,(2699/25000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,5), 8,1,5, true⟩,[13, 268, 24, 277, 16, 19],⟨areaIndex (1,5,8),true,(75833/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[14, 269, 25, 278, 284, 28],⟨areaIndex (3,5,8),true,(90961/500000)⟩⟩,
   .regular ⟨.polynomial 32,[9, 26],⟨areaIndex (0,2,4),true,(718747/1000000)⟩⟩, .regular ⟨.polynomial 33,[10, 270],⟨areaIndex (0,4,9),true,(356469/500000)⟩⟩,
   .regular ⟨.polynomial 0,[35, 272],⟨areaIndex (2,4,5),true,(173951/250000)⟩⟩, .regular ⟨.polynomial 34,[303, 300, 13],⟨areaIndex (0,3,4),true,(153889/500000)⟩⟩,
   .regular ⟨.polynomial 35,[304, 39, 4],⟨areaIndex (0,3,5),true,(205383/500000)⟩⟩, .regular ⟨.polynomial 36,[302, 14, 38],⟨areaIndex (0,4,7),true,(151021/500000)⟩⟩,
   .regular ⟨.polynomial 56,[41, 15, 276],⟨areaIndex (0,5,7),true,(85483/250000)⟩⟩, .regular ⟨.polynomial 49,[13, 296, 12],⟨areaIndex (1,2,3),true,(9683/25000)⟩⟩,
   .regular ⟨.polynomial 37,[14, 36, 290],⟨areaIndex (1,2,4),true,(441573/1000000)⟩⟩, .regular ⟨.polynomial 38,[10, 20, 279],⟨areaIndex (1,5,7),true,(37197/100000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(37197/100000)⟩, ⟨areaIndex (1,2,4),true,(441573/1000000)⟩, ⟨areaIndex (1,2,3),true,(9683/25000)⟩,
   ⟨areaIndex (0,5,7),true,(85483/250000)⟩, ⟨areaIndex (0,4,7),true,(151021/500000)⟩, ⟨areaIndex (0,3,5),true,(205383/500000)⟩,
   ⟨areaIndex (0,3,4),true,(153889/500000)⟩, ⟨areaIndex (2,4,5),true,(173951/250000)⟩, ⟨areaIndex (0,4,9),true,(356469/500000)⟩,
   ⟨areaIndex (0,2,4),true,(718747/1000000)⟩, ⟨areaIndex (3,5,8),true,(90961/500000)⟩, ⟨areaIndex (1,5,8),true,(75833/500000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 50,[285, 12, 279],⟨areaIndex (3,8,9),true,(316379/1000000)⟩⟩, .regular ⟨.polynomial 51,[44, 24, 280],⟨areaIndex (4,8,9),true,(148457/500000)⟩⟩,
   .regular ⟨.polynomial 4,[318, 46, 11, 304, 270],⟨areaIndex (0,2,9),true,(48813/500000)⟩⟩, .regular ⟨.polynomial 5,[12, 32, 50, 295, 269],⟨areaIndex (0,2,7),true,(51131/200000)⟩⟩,
   .regular ⟨.polynomial 39,[5, 33, 32, 296, 270],⟨areaIndex (1,2,7),true,(3667/20000)⟩⟩, .regular ⟨.polynomial 57,[314, 297, 9, 12, 281],⟨areaIndex (4,5,7),true,(62051/250000)⟩⟩,
   .regular ⟨.polynomial 8,[10, 50, 14, 298, 282],⟨areaIndex (4,7,9),true,(108009/1000000)⟩⟩, .regular ⟨.polynomial 40,[321, 302, 12, 35, 274],⟨areaIndex (0,2,5),true,(56301/250000)⟩⟩,
   .regular ⟨.polynomial 52,[36, 288, 8, 297, 33],⟨areaIndex (1,5,8),true,(76047/500000)⟩⟩, .regular ⟨.polynomial 42,[319, 46, 316, 19, 22],⟨areaIndex (0,5,8),true,(136863/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[7, 296, 18, 304, 282],⟨areaIndex (2,4,9),true,(95767/1000000)⟩⟩, .regular ⟨.polynomial 53,[290, 17, 9, 51, 4, 321, 283],⟨areaIndex (4,7,8),true,(96111/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(96111/1000000)⟩, ⟨areaIndex (2,4,9),true,(95767/1000000)⟩, ⟨areaIndex (0,5,8),true,(136863/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(76047/500000)⟩, ⟨areaIndex (0,2,5),true,(56301/250000)⟩, ⟨areaIndex (4,7,9),true,(108009/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(62051/250000)⟩, ⟨areaIndex (1,2,7),true,(3667/20000)⟩, ⟨areaIndex (0,2,7),true,(51131/200000)⟩,
   ⟨areaIndex (0,2,9),true,(48813/500000)⟩, ⟨areaIndex (4,8,9),true,(148457/500000)⟩, ⟨areaIndex (3,8,9),true,(316379/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 54,[14, 319, 308, 230, 13, 322, 34],⟨areaIndex (1,3,4),true,(177811/1000000)⟩⟩, .regular ⟨.polynomial 15,[20, 32, 42, 320, 305, 3, 27],⟨areaIndex (0,2,8),true,(234041/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[329, 306, 313, 23, 32, 310, 282],⟨areaIndex (0,3,7),true,(124623/1000000)⟩⟩, .regular ⟨.polynomial 18,[315, 307, 15, 311, 314, 22, 283],⟨areaIndex (3,5,7),true,(10641/50000)⟩⟩,
   .regular ⟨.polynomial 43,[3, 45, 303, 44, 315, 23, 248],⟨areaIndex (1,4,7),true,(166731/1000000)⟩⟩, .regular ⟨.polynomial 19,[26, 297, 309, 7, 21, 306, 43],⟨areaIndex (4,5,8),true,(221179/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[27, 297, 7, 37, 15, 6, 289],⟨areaIndex (2,7,8),true,(3091/31250)⟩⟩, .regular ⟨.polynomial 55,[295, 5, 326],⟨areaIndex (2,4,8),false,(69317/125000)⟩⟩,
   .regular ⟨.polynomial 58,[37, 23, 14],⟨areaIndex (0,4,5),true,(48089/500000)⟩⟩, .regular ⟨.polynomial 46,[328, 40, 9],⟨areaIndex (0,4,7),true,(302199/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[17, 321, 37],⟨areaIndex (1,2,3),true,(19391/50000)⟩⟩, .regular ⟨.polynomial 23,[18, 6, 315],⟨areaIndex (1,2,4),true,(443081/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(443081/1000000)⟩, ⟨areaIndex (1,2,3),true,(19391/50000)⟩, ⟨areaIndex (0,4,7),true,(302199/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(48089/500000)⟩, ⟨areaIndex (2,4,8),false,(69317/125000)⟩, ⟨areaIndex (2,7,8),true,(3091/31250)⟩,
   ⟨areaIndex (4,5,8),true,(221179/1000000)⟩, ⟨areaIndex (1,4,7),true,(166731/1000000)⟩, ⟨areaIndex (3,5,7),true,(10641/50000)⟩,
   ⟨areaIndex (0,3,7),true,(124623/1000000)⟩, ⟨areaIndex (0,2,8),true,(234041/1000000)⟩, ⟨areaIndex (1,3,4),true,(177811/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 48,[15, 45, 304],⟨areaIndex (1,5,7),true,(186199/500000)⟩⟩, .regular ⟨.polynomial 26,[317, 6, 13],⟨areaIndex (2,4,8),true,(288023/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[315, 7, 306],⟨areaIndex (2,5,7),true,(17807/62500)⟩⟩, .regular ⟨.polynomial 29,[4],⟨areaIndex (1,2,5),true,(19391/50000)⟩⟩,
   .regular ⟨.polynomial 31,[35],⟨areaIndex (2,3,4),false,(76049/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,0,2, true⟩,[305, 321, 7, 25, 305],⟨areaIndex (0,2,7),false,(243189/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,2,5, false⟩,[306, 322, 8, 26, 22, 296],⟨areaIndex (2,5,7),false,(462621/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,4,5, false⟩,[307, 323, 9, 27, 10, 38],⟨areaIndex (4,5,7),true,(248663/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,4,9, true⟩,[308, 324, 10, 28, 40, 21],⟨areaIndex (4,7,9),true,(54019/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,0,2, true⟩,[309, 7, 340, 19, 309],⟨areaIndex (0,2,8),false,(250277/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[307, 44, 24, 344, 52, 333, 9],⟨areaIndex (1,7,8),true,(127601/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[305, 315, 54, 25, 41, 323, 322],⟨areaIndex (3,4,8),true,(121779/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(121779/1000000)⟩, ⟨areaIndex (1,7,8),true,(127601/1000000)⟩, ⟨areaIndex (0,2,8),false,(250277/500000)⟩,
   ⟨areaIndex (4,7,9),true,(54019/500000)⟩, ⟨areaIndex (4,5,7),true,(248663/1000000)⟩, ⟨areaIndex (2,5,7),false,(462621/1000000)⟩,
   ⟨areaIndex (0,2,7),false,(243189/500000)⟩, ⟨areaIndex (2,3,4),false,(76049/250000)⟩, ⟨areaIndex (1,2,5),true,(19391/50000)⟩,
   ⟨areaIndex (2,5,7),true,(17807/62500)⟩, ⟨areaIndex (2,4,8),true,(288023/1000000)⟩, ⟨areaIndex (1,5,7),true,(186199/500000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[305, 51, 335, 31, 254, 22, 346],⟨areaIndex (0,7,8),true,(28297/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[269, 21, 10, 52, 353, 352, 351],⟨areaIndex (0,1,7),true,(5879/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,4, false⟩,[304, 6, 11, 330, 314, 17],⟨areaIndex (0,4,7),false,(493519/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[305, 7, 12, 331, 15, 11],⟨areaIndex (1,2,7),true,(184109/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[306, 8, 13, 332, 336, 335],⟨areaIndex (2,3,7),true,(27871/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[307, 9, 14, 333, 307],⟨areaIndex (4,5,7),false,(100733/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[308, 24, 331, 16, 13, 273],⟨areaIndex (3,4,8),false,(273267/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[23, 31, 24, 335, 337, 329, 42],⟨areaIndex (3,7,9),true,(65231/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,1,5, true⟩,[13, 324, 25, 333, 16, 19],⟨areaIndex (1,5,8),true,(6113/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[14, 325, 26, 334, 340, 29],⟨areaIndex (3,5,8),true,(22787/125000)⟩⟩,
   .regular ⟨.polynomial 32,[9, 27],⟨areaIndex (0,2,4),true,(14379/20000)⟩⟩, .regular ⟨.polynomial 33,[10, 326],⟨areaIndex (0,4,9),true,(356519/500000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(356519/500000)⟩, ⟨areaIndex (0,2,4),true,(14379/20000)⟩, ⟨areaIndex (3,5,8),true,(22787/125000)⟩,
   ⟨areaIndex (1,5,8),true,(6113/40000)⟩, ⟨areaIndex (3,7,9),true,(65231/500000)⟩, ⟨areaIndex (3,4,8),false,(273267/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(100733/200000)⟩, ⟨areaIndex (2,3,7),true,(27871/250000)⟩, ⟨areaIndex (1,2,7),true,(184109/1000000)⟩,
   ⟨areaIndex (0,4,7),false,(493519/1000000)⟩, ⟨areaIndex (0,1,7),true,(5879/50000)⟩, ⟨areaIndex (0,7,8),true,(28297/250000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 0,[36, 328],⟨areaIndex (2,4,5),true,(695961/1000000)⟩⟩, .regular ⟨.polynomial 34,[359, 356, 13],⟨areaIndex (0,3,4),true,(307779/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[360, 40, 4],⟨areaIndex (0,3,5),true,(412159/1000000)⟩⟩, .regular ⟨.polynomial 36,[358, 14, 39],⟨areaIndex (0,4,7),true,(302299/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[42, 15, 332],⟨areaIndex (0,5,7),true,(343051/1000000)⟩⟩, .regular ⟨.polynomial 49,[13, 352, 12],⟨areaIndex (1,2,3),true,(388593/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[14, 37, 346],⟨areaIndex (1,2,4),true,(1387/3125)⟩⟩, .regular ⟨.polynomial 38,[10, 20, 335],⟨areaIndex (1,5,7),true,(186713/500000)⟩⟩,
   .regular ⟨.polynomial 50,[341, 12, 335],⟨areaIndex (3,8,9),true,(158231/500000)⟩⟩, .regular ⟨.polynomial 51,[45, 24, 336],⟨areaIndex (4,8,9),true,(297149/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[374, 47, 11, 360, 326],⟨areaIndex (0,2,9),true,(48827/500000)⟩⟩, .regular ⟨.polynomial 5,[12, 32, 51, 351, 325],⟨areaIndex (0,2,7),true,(25611/100000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(25611/100000)⟩, ⟨areaIndex (0,2,9),true,(48827/500000)⟩, ⟨areaIndex (4,8,9),true,(297149/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(158231/500000)⟩, ⟨areaIndex (1,5,7),true,(186713/500000)⟩, ⟨areaIndex (1,2,4),true,(1387/3125)⟩,
   ⟨areaIndex (1,2,3),true,(388593/1000000)⟩, ⟨areaIndex (0,5,7),true,(343051/1000000)⟩, ⟨areaIndex (0,4,7),true,(302299/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(412159/1000000)⟩, ⟨areaIndex (0,3,4),true,(307779/1000000)⟩, ⟨areaIndex (2,4,5),true,(695961/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 39,[5, 33, 32, 352, 326],⟨areaIndex (1,2,7),true,(92177/500000)⟩⟩, .regular ⟨.polynomial 57,[40, 353, 9, 12, 337],⟨areaIndex (4,5,7),true,(62199/250000)⟩⟩,
   .regular ⟨.polynomial 8,[10, 51, 14, 354, 338],⟨areaIndex (4,7,9),true,(108059/1000000)⟩⟩, .regular ⟨.polynomial 40,[377, 358, 12, 35, 330],⟨areaIndex (0,2,5),true,(226613/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[36, 344, 8, 353, 33],⟨areaIndex (1,5,8),true,(19129/125000)⟩⟩, .regular ⟨.polynomial 42,[375, 47, 372, 19, 22],⟨areaIndex (0,5,8),true,(137313/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[7, 352, 18, 360, 338],⟨areaIndex (2,4,9),true,(95783/1000000)⟩⟩, .regular ⟨.polynomial 53,[346, 17, 9, 52, 4, 377, 339],⟨areaIndex (4,7,8),true,(96177/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[14, 375, 364, 286, 13, 378, 34],⟨areaIndex (1,3,4),true,(178561/1000000)⟩⟩, .regular ⟨.polynomial 15,[20, 32, 42, 376, 361, 3, 27],⟨areaIndex (0,2,8),true,(58591/250000)⟩⟩,
   .regular ⟨.polynomial 17,[385, 362, 369, 23, 32, 366, 338],⟨areaIndex (0,3,7),true,(124649/1000000)⟩⟩, .regular ⟨.polynomial 18,[371, 363, 15, 367, 370, 22, 339],⟨areaIndex (3,5,7),true,(213061/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(213061/1000000)⟩, ⟨areaIndex (0,3,7),true,(124649/1000000)⟩, ⟨areaIndex (0,2,8),true,(58591/250000)⟩,
   ⟨areaIndex (1,3,4),true,(178561/1000000)⟩, ⟨areaIndex (4,7,8),true,(96177/1000000)⟩, ⟨areaIndex (2,4,9),true,(95783/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(137313/1000000)⟩, ⟨areaIndex (1,5,8),true,(19129/125000)⟩, ⟨areaIndex (0,2,5),true,(226613/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(108059/1000000)⟩, ⟨areaIndex (4,5,7),true,(62199/250000)⟩, ⟨areaIndex (1,2,7),true,(92177/500000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 43,[3, 45, 359, 44, 371, 23, 304],⟨areaIndex (1,4,7),true,(10451/62500)⟩⟩, .regular ⟨.polynomial 19,[26, 353, 365, 7, 21, 362, 43],⟨areaIndex (4,5,8),true,(221527/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[27, 353, 7, 37, 15, 6, 345],⟨areaIndex (2,7,8),true,(98957/1000000)⟩⟩, .regular ⟨.polynomial 55,[351, 5, 382],⟨areaIndex (2,4,8),false,(554213/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[37, 23, 14],⟨areaIndex (0,4,5),true,(12291/125000)⟩⟩, .regular ⟨.polynomial 46,[384, 40, 9],⟨areaIndex (0,4,7),true,(60473/200000)⟩⟩,
   .regular ⟨.polynomial 47,[17, 377, 37],⟨areaIndex (1,2,3),true,(194419/500000)⟩⟩, .regular ⟨.polynomial 23,[18, 6, 371],⟨areaIndex (1,2,4),true,(44457/100000)⟩⟩,
   .regular ⟨.polynomial 48,[15, 45, 360],⟨areaIndex (1,5,7),true,(373633/1000000)⟩⟩, .regular ⟨.polynomial 26,[373, 6, 13],⟨areaIndex (2,4,8),true,(144067/500000)⟩⟩,
   .regular ⟨.polynomial 27,[371, 7, 362],⟨areaIndex (2,5,7),true,(284957/1000000)⟩⟩, .regular ⟨.polynomial 29,[4],⟨areaIndex (1,2,5),true,(194419/500000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(194419/500000)⟩, ⟨areaIndex (2,5,7),true,(284957/1000000)⟩, ⟨areaIndex (2,4,8),true,(144067/500000)⟩,
   ⟨areaIndex (1,5,7),true,(373633/1000000)⟩, ⟨areaIndex (1,2,4),true,(44457/100000)⟩, ⟨areaIndex (1,2,3),true,(194419/500000)⟩,
   ⟨areaIndex (0,4,7),true,(60473/200000)⟩, ⟨areaIndex (0,4,5),true,(12291/125000)⟩, ⟨areaIndex (2,4,8),false,(554213/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(98957/1000000)⟩, ⟨areaIndex (4,5,8),true,(221527/1000000)⟩, ⟨areaIndex (1,4,7),true,(10451/62500)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 31,[35],⟨areaIndex (2,3,4),false,(304039/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,0,2, true⟩,[361, 377, 7, 25, 361],⟨areaIndex (0,2,7),false,(121553/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,2,5, false⟩,[362, 378, 8, 26, 22, 352],⟨areaIndex (2,5,7),false,(231153/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,4,5, false⟩,[363, 379, 9, 27, 10, 38],⟨areaIndex (4,5,7),true,(124537/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,4,9, true⟩,[364, 380, 10, 28, 40, 21],⟨areaIndex (4,7,9),true,(13509/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,0,2, true⟩,[365, 7, 396, 19, 365],⟨areaIndex (0,2,8),false,(500443/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[363, 44, 24, 400, 52, 389, 9],⟨areaIndex (1,7,8),true,(1996/15625)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[360, 50, 390, 30, 309, 21, 401],⟨areaIndex (0,7,8),true,(7077/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[324, 20, 9, 51, 408, 407, 406],⟨areaIndex (0,1,7),true,(7349/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,4, false⟩,[359, 5, 10, 385, 369, 16],⟨areaIndex (0,4,7),false,(7707/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[360, 6, 11, 386, 14, 10],⟨areaIndex (1,2,7),true,(2309/12500)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[361, 7, 12, 387, 391, 390],⟨areaIndex (2,3,7),true,(11149/100000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(11149/100000)⟩, ⟨areaIndex (1,2,7),true,(2309/12500)⟩, ⟨areaIndex (0,4,7),false,(7707/15625)⟩,
   ⟨areaIndex (0,1,7),true,(7349/62500)⟩, ⟨areaIndex (0,7,8),true,(7077/62500)⟩, ⟨areaIndex (1,7,8),true,(1996/15625)⟩,
   ⟨areaIndex (0,2,8),false,(500443/1000000)⟩, ⟨areaIndex (4,7,9),true,(13509/125000)⟩, ⟨areaIndex (4,5,7),true,(124537/500000)⟩,
   ⟨areaIndex (2,5,7),false,(231153/500000)⟩, ⟨areaIndex (0,2,7),false,(121553/250000)⟩, ⟨areaIndex (2,3,4),false,(304039/1000000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[362, 8, 13, 388, 362],⟨areaIndex (4,5,7),false,(25181/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[363, 23, 386, 15, 12, 328],⟨areaIndex (3,4,8),false,(273227/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[22, 30, 23, 390, 392, 384, 41],⟨areaIndex (3,7,9),true,(65249/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,1,5, true⟩,[12, 379, 24, 388, 15, 18],⟨areaIndex (1,5,8),true,(76691/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[13, 380, 25, 389, 395, 28],⟨areaIndex (3,5,8),true,(182469/1000000)⟩⟩, .regular ⟨.polynomial 32,[9, 26],⟨areaIndex (0,2,4),true,(719039/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[10, 381],⟨areaIndex (0,4,9),true,(356541/500000)⟩⟩, .regular ⟨.polynomial 0,[35, 383],⟨areaIndex (2,4,5),true,(696027/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[414, 38, 3],⟨areaIndex (0,3,5),true,(206391/500000)⟩⟩, .regular ⟨.polynomial 36,[412, 13, 37],⟨areaIndex (0,4,7),true,(302409/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[40, 14, 386],⟨areaIndex (0,5,7),true,(68709/200000)⟩⟩, .regular ⟨.polynomial 49,[12, 406, 11],⟨areaIndex (1,2,3),true,(38921/100000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(38921/100000)⟩, ⟨areaIndex (0,5,7),true,(68709/200000)⟩, ⟨areaIndex (0,4,7),true,(302409/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(206391/500000)⟩, ⟨areaIndex (2,4,5),true,(696027/1000000)⟩, ⟨areaIndex (0,4,9),true,(356541/500000)⟩,
   ⟨areaIndex (0,2,4),true,(719039/1000000)⟩, ⟨areaIndex (3,5,8),true,(182469/1000000)⟩, ⟨areaIndex (1,5,8),true,(76691/500000)⟩,
   ⟨areaIndex (3,7,9),true,(65249/500000)⟩, ⟨areaIndex (3,4,8),false,(273227/1000000)⟩, ⟨areaIndex (4,5,7),false,(25181/50000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 37,[13, 35, 400],⟨areaIndex (1,2,4),true,(55617/125000)⟩⟩, .regular ⟨.polynomial 38,[9, 18, 389],⟨areaIndex (1,5,7),true,(187063/500000)⟩⟩,
   .regular ⟨.polynomial 50,[395, 11, 389],⟨areaIndex (3,8,9),true,(158249/500000)⟩⟩, .regular ⟨.polynomial 51,[43, 22, 390],⟨areaIndex (4,8,9),true,(297249/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[428, 45, 10, 414, 380],⟨areaIndex (0,2,9),true,(97667/1000000)⟩⟩, .regular ⟨.polynomial 5,[11, 30, 49, 405, 379],⟨areaIndex (0,2,7),true,(64081/250000)⟩⟩,
   .regular ⟨.polynomial 39,[5, 31, 30, 406, 380],⟨areaIndex (1,2,7),true,(92419/500000)⟩⟩, .regular ⟨.polynomial 57,[38, 407, 9, 11, 391],⟨areaIndex (4,5,7),true,(62283/250000)⟩⟩,
   .regular ⟨.polynomial 8,[10, 49, 13, 408, 392],⟨areaIndex (4,7,9),true,(108081/1000000)⟩⟩, .regular ⟨.polynomial 40,[431, 412, 12, 33, 384],⟨areaIndex (0,2,5),true,(227281/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[34, 398, 8, 407, 31],⟨areaIndex (1,5,8),true,(76741/500000)⟩⟩, .regular ⟨.polynomial 42,[429, 45, 426, 18, 21],⟨areaIndex (0,5,8),true,(13751/100000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(13751/100000)⟩, ⟨areaIndex (1,5,8),true,(76741/500000)⟩, ⟨areaIndex (0,2,5),true,(227281/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(108081/1000000)⟩, ⟨areaIndex (4,5,7),true,(62283/250000)⟩, ⟨areaIndex (1,2,7),true,(92419/500000)⟩,
   ⟨areaIndex (0,2,7),true,(64081/250000)⟩, ⟨areaIndex (0,2,9),true,(97667/1000000)⟩, ⟨areaIndex (4,8,9),true,(297249/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(158249/500000)⟩, ⟨areaIndex (1,5,7),true,(187063/500000)⟩, ⟨areaIndex (1,2,4),true,(55617/125000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 13,[7, 406, 17, 414, 392],⟨areaIndex (2,4,9),true,(95789/1000000)⟩⟩, .regular ⟨.polynomial 53,[400, 71, 9, 50, 4, 431, 393],⟨areaIndex (4,7,8),true,(19241/200000)⟩⟩,
   .regular ⟨.polynomial 54,[14, 429, 418, 340, 13, 432, 32],⟨areaIndex (1,3,4),true,(178919/1000000)⟩⟩, .regular ⟨.polynomial 15,[19, 31, 40, 430, 415, 3, 26],⟨areaIndex (0,2,8),true,(117253/500000)⟩⟩,
   .regular ⟨.polynomial 17,[439, 416, 423, 22, 31, 420, 392],⟨areaIndex (0,3,7),true,(6233/50000)⟩⟩, .regular ⟨.polynomial 18,[425, 417, 15, 421, 424, 21, 393],⟨areaIndex (3,5,7),true,(8527/40000)⟩⟩,
   .regular ⟨.polynomial 43,[3, 43, 413, 42, 425, 22, 358],⟨areaIndex (1,4,7),true,(167449/1000000)⟩⟩, .regular ⟨.polynomial 19,[25, 407, 419, 7, 21, 416, 41],⟨areaIndex (4,5,8),true,(221679/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[26, 407, 7, 36, 15, 6, 399],⟨areaIndex (2,7,8),true,(3093/31250)⟩⟩, .regular ⟨.polynomial 55,[405, 5, 436],⟨areaIndex (2,4,8),false,(554071/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[36, 23, 14],⟨areaIndex (0,4,5),true,(99429/1000000)⟩⟩, .regular ⟨.polynomial 46,[438, 39, 9],⟨areaIndex (0,4,7),true,(302437/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(302437/1000000)⟩, ⟨areaIndex (0,4,5),true,(99429/1000000)⟩, ⟨areaIndex (2,4,8),false,(554071/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(3093/31250)⟩, ⟨areaIndex (4,5,8),true,(221679/1000000)⟩, ⟨areaIndex (1,4,7),true,(167449/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(8527/40000)⟩, ⟨areaIndex (0,3,7),true,(6233/50000)⟩, ⟨areaIndex (0,2,8),true,(117253/500000)⟩,
   ⟨areaIndex (1,3,4),true,(178919/1000000)⟩, ⟨areaIndex (4,7,8),true,(19241/200000)⟩, ⟨areaIndex (2,4,9),true,(95789/1000000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 47,[17, 431, 36],⟨areaIndex (1,2,3),true,(24333/62500)⟩⟩, .regular ⟨.polynomial 23,[18, 6, 425],⟨areaIndex (1,2,4),true,(445287/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[15, 43, 414],⟨areaIndex (1,5,7),true,(187113/500000)⟩⟩, .regular ⟨.polynomial 26,[427, 6, 13],⟨areaIndex (2,4,8),true,(288181/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[425, 7, 416],⟨areaIndex (2,5,7),true,(17811/62500)⟩⟩, .regular ⟨.polynomial 29,[4],⟨areaIndex (1,2,5),true,(24333/62500)⟩⟩,
   .regular ⟨.polynomial 31,[34],⟨areaIndex (2,3,4),false,(303973/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,0,2, true⟩,[415, 431, 7, 25, 415],⟨areaIndex (0,2,7),false,(24307/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,2,5, false⟩,[416, 432, 8, 26, 22, 406],⟨areaIndex (2,5,7),false,(115541/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,4,5, false⟩,[417, 433, 9, 27, 10, 37],⟨areaIndex (4,5,7),true,(24927/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,4,9, true⟩,[418, 434, 10, 28, 39, 21],⟨areaIndex (4,7,9),true,(54043/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,0,2, true⟩,[419, 7, 450, 19, 419],⟨areaIndex (0,2,8),false,(125099/250000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (0,2,8),false,(125099/250000)⟩, ⟨areaIndex (4,7,9),true,(54043/500000)⟩, ⟨areaIndex (4,5,7),true,(24927/100000)⟩,
   ⟨areaIndex (2,5,7),false,(115541/250000)⟩, ⟨areaIndex (0,2,7),false,(24307/50000)⟩, ⟨areaIndex (2,3,4),false,(303973/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(24333/62500)⟩, ⟨areaIndex (2,5,7),true,(17811/62500)⟩, ⟨areaIndex (2,4,8),true,(288181/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(187113/500000)⟩, ⟨areaIndex (1,2,4),true,(445287/1000000)⟩, ⟨areaIndex (1,2,3),true,(24333/62500)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[417, 43, 24, 454, 51, 443, 9],⟨areaIndex (1,7,8),true,(31953/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[414, 49, 444, 30, 363, 21, 455],⟨areaIndex (0,7,8),true,(113251/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[378, 20, 9, 50, 462, 461, 460],⟨areaIndex (0,1,7),true,(58793/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,4, false⟩,[413, 5, 10, 439, 423, 16],⟨areaIndex (0,4,7),false,(61639/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[414, 6, 11, 440, 14, 10],⟨areaIndex (1,2,7),true,(185013/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[415, 7, 12, 441, 445, 444],⟨areaIndex (2,3,7),true,(111493/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[416, 8, 13, 442, 416],⟨areaIndex (4,5,7),false,(503601/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[417, 23, 440, 15, 12, 382],⟨areaIndex (3,4,8),false,(27321/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[22, 30, 23, 444, 446, 438, 41],⟨areaIndex (3,7,9),true,(130513/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,1,5, true⟩,[12, 433, 24, 442, 15, 18],⟨areaIndex (1,5,8),true,(153647/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[13, 434, 25, 443, 449, 28],⟨areaIndex (3,5,8),true,(45637/250000)⟩⟩, .regular ⟨.polynomial 32,[9, 26],⟨areaIndex (0,2,4),true,(719077/1000000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(719077/1000000)⟩, ⟨areaIndex (3,5,8),true,(45637/250000)⟩, ⟨areaIndex (1,5,8),true,(153647/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(130513/1000000)⟩, ⟨areaIndex (3,4,8),false,(27321/100000)⟩, ⟨areaIndex (4,5,7),false,(503601/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(111493/1000000)⟩, ⟨areaIndex (1,2,7),true,(185013/1000000)⟩, ⟨areaIndex (0,4,7),false,(61639/125000)⟩,
   ⟨areaIndex (0,1,7),true,(58793/500000)⟩, ⟨areaIndex (0,7,8),true,(113251/1000000)⟩, ⟨areaIndex (1,7,8),true,(31953/250000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 33,[10, 435],⟨areaIndex (0,4,9),true,(713101/1000000)⟩⟩, .regular ⟨.polynomial 0,[35, 437],⟨areaIndex (2,4,5),true,(139211/200000)⟩⟩,
   .regular ⟨.polynomial 35,[468, 38, 3],⟨areaIndex (0,3,5),true,(206529/500000)⟩⟩, .regular ⟨.polynomial 36,[466, 13, 37],⟨areaIndex (0,4,7),true,(37807/125000)⟩⟩,
   .regular ⟨.polynomial 56,[40, 14, 440],⟨areaIndex (0,5,7),true,(343761/1000000)⟩⟩, .regular ⟨.polynomial 49,[12, 460, 11],⟨areaIndex (1,2,3),true,(194753/500000)⟩⟩,
   .regular ⟨.polynomial 37,[13, 35, 454],⟨areaIndex (1,2,4),true,(222731/500000)⟩⟩, .regular ⟨.polynomial 38,[9, 18, 443],⟨areaIndex (1,5,7),true,(374459/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[449, 11, 443],⟨areaIndex (3,8,9),true,(316513/1000000)⟩⟩, .regular ⟨.polynomial 51,[43, 22, 444],⟨areaIndex (4,8,9),true,(297291/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[482, 45, 10, 468, 434],⟨areaIndex (0,2,9),true,(12209/125000)⟩⟩, .regular ⟨.polynomial 5,[11, 30, 49, 459, 433],⟨areaIndex (0,2,7),true,(256423/1000000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(256423/1000000)⟩, ⟨areaIndex (0,2,9),true,(12209/125000)⟩, ⟨areaIndex (4,8,9),true,(297291/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(316513/1000000)⟩, ⟨areaIndex (1,5,7),true,(374459/1000000)⟩, ⟨areaIndex (1,2,4),true,(222731/500000)⟩,
   ⟨areaIndex (1,2,3),true,(194753/500000)⟩, ⟨areaIndex (0,5,7),true,(343761/1000000)⟩, ⟨areaIndex (0,4,7),true,(37807/125000)⟩,
   ⟨areaIndex (0,3,5),true,(206529/500000)⟩, ⟨areaIndex (2,4,5),true,(139211/200000)⟩, ⟨areaIndex (0,4,9),true,(713101/1000000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 39,[5, 31, 30, 460, 434],⟨areaIndex (1,2,7),true,(18507/100000)⟩⟩, .regular ⟨.polynomial 57,[38, 461, 9, 11, 445],⟨areaIndex (4,5,7),true,(49859/200000)⟩⟩,
   .regular ⟨.polynomial 8,[10, 49, 13, 462, 446],⟨areaIndex (4,7,9),true,(10809/100000)⟩⟩, .regular ⟨.polynomial 40,[485, 466, 12, 33, 438],⟨areaIndex (0,2,5),true,(113797/500000)⟩⟩,
   .regular ⟨.polynomial 52,[34, 452, 8, 461, 31],⟨areaIndex (1,5,8),true,(76847/500000)⟩⟩, .regular ⟨.polynomial 42,[483, 45, 480, 18, 21],⟨areaIndex (0,5,8),true,(137597/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[7, 460, 17, 468, 446],⟨areaIndex (2,4,9),true,(5987/62500)⟩⟩, .regular ⟨.polynomial 53,[454, 125, 9, 50, 4, 485, 447],⟨areaIndex (4,7,8),true,(96217/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[14, 483, 472, 394, 13, 486, 32],⟨areaIndex (1,3,4),true,(179089/1000000)⟩⟩, .regular ⟨.polynomial 15,[19, 31, 40, 484, 469, 3, 26],⟨areaIndex (0,2,8),true,(234567/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[493, 470, 477, 22, 31, 474, 446],⟨areaIndex (0,3,7),true,(24933/200000)⟩⟩, .regular ⟨.polynomial 18,[479, 471, 15, 475, 478, 21, 447],⟨areaIndex (3,5,7),true,(21323/100000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(21323/100000)⟩, ⟨areaIndex (0,3,7),true,(24933/200000)⟩, ⟨areaIndex (0,2,8),true,(234567/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(179089/1000000)⟩, ⟨areaIndex (4,7,8),true,(96217/1000000)⟩, ⟨areaIndex (2,4,9),true,(5987/62500)⟩,
   ⟨areaIndex (0,5,8),true,(137597/1000000)⟩, ⟨areaIndex (1,5,8),true,(76847/500000)⟩, ⟨areaIndex (0,2,5),true,(113797/500000)⟩,
   ⟨areaIndex (4,7,9),true,(10809/100000)⟩, ⟨areaIndex (4,5,7),true,(49859/200000)⟩, ⟨areaIndex (1,2,7),true,(18507/100000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 43,[3, 43, 467, 42, 479, 22, 412],⟨areaIndex (1,4,7),true,(167559/1000000)⟩⟩, .regular ⟨.polynomial 19,[25, 461, 473, 7, 21, 470, 41],⟨areaIndex (4,5,8),true,(13859/62500)⟩⟩,
   .regular ⟨.polynomial 20,[26, 461, 7, 36, 15, 6, 453],⟨areaIndex (2,7,8),true,(19797/200000)⟩⟩, .regular ⟨.polynomial 55,[459, 5, 490],⟨areaIndex (2,4,8),false,(55401/100000)⟩⟩,
   .regular ⟨.polynomial 58,[36, 23, 14],⟨areaIndex (0,4,5),true,(12493/125000)⟩⟩, .regular ⟨.polynomial 46,[492, 39, 9],⟨areaIndex (0,4,7),true,(75617/250000)⟩⟩,
   .regular ⟨.polynomial 47,[17, 485, 36],⟨areaIndex (1,2,3),true,(389563/1000000)⟩⟩, .regular ⟨.polynomial 23,[18, 6, 479],⟨areaIndex (1,2,4),true,(445629/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[15, 43, 468],⟨areaIndex (1,5,7),true,(187253/500000)⟩⟩, .regular ⟨.polynomial 26,[481, 6, 13],⟨areaIndex (2,4,8),true,(144101/500000)⟩⟩,
   .regular ⟨.polynomial 27,[479, 7, 470],⟨areaIndex (2,5,7),true,(56997/200000)⟩⟩, .regular ⟨.polynomial 29,[4],⟨areaIndex (1,2,5),true,(389563/1000000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(389563/1000000)⟩, ⟨areaIndex (2,5,7),true,(56997/200000)⟩, ⟨areaIndex (2,4,8),true,(144101/500000)⟩,
   ⟨areaIndex (1,5,7),true,(187253/500000)⟩, ⟨areaIndex (1,2,4),true,(445629/1000000)⟩, ⟨areaIndex (1,2,3),true,(389563/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(75617/250000)⟩, ⟨areaIndex (0,4,5),true,(12493/125000)⟩, ⟨areaIndex (2,4,8),false,(55401/100000)⟩,
   ⟨areaIndex (2,7,8),true,(19797/200000)⟩, ⟨areaIndex (4,5,8),true,(13859/62500)⟩, ⟨areaIndex (1,4,7),true,(167559/1000000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 31,[34],⟨areaIndex (2,3,4),false,(60789/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,0,2, true⟩,[469, 485, 7, 25, 469],⟨areaIndex (0,2,7),false,(486109/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,2,5, false⟩,[470, 486, 8, 26, 22, 460],⟨areaIndex (2,5,7),false,(4621/10000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,4,5, false⟩,[471, 487, 9, 27, 10, 37],⟨areaIndex (4,5,7),true,(124679/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,4,9, true⟩,[472, 488, 10, 28, 39, 21],⟨areaIndex (4,7,9),true,(108093/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[470, 42, 23, 507, 50, 496, 8],⟨areaIndex (1,7,8),true,(31961/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[467, 48, 497, 29, 416, 20, 508],⟨areaIndex (0,7,8),true,(113259/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[465, 3, 8, 491, 11, 7],⟨areaIndex (1,2,7),true,(185153/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[466, 4, 9, 492, 496, 495],⟨areaIndex (2,3,7),true,(55747/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[467, 5, 10, 493, 467],⟨areaIndex (4,5,7),false,(62949/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[468, 20, 491, 12, 9, 433],⟨areaIndex (3,4,8),false,(273203/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[19, 27, 20, 495, 497, 489, 38],⟨areaIndex (3,7,9),true,(3263/25000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(3263/25000)⟩, ⟨areaIndex (3,4,8),false,(273203/1000000)⟩, ⟨areaIndex (4,5,7),false,(62949/125000)⟩,
   ⟨areaIndex (2,3,7),true,(55747/500000)⟩, ⟨areaIndex (1,2,7),true,(185153/1000000)⟩, ⟨areaIndex (0,7,8),true,(113259/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(31961/250000)⟩, ⟨areaIndex (4,7,9),true,(108093/1000000)⟩, ⟨areaIndex (4,5,7),true,(124679/500000)⟩,
   ⟨areaIndex (2,5,7),false,(4621/10000)⟩, ⟨areaIndex (0,2,7),false,(486109/1000000)⟩, ⟨areaIndex (2,3,4),false,(60789/200000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,5), 8,1,5, true⟩,[9, 484, 21, 493, 12, 15],⟨areaIndex (1,5,8),true,(38443/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[10, 485, 22, 494, 500, 25],⟨areaIndex (3,5,8),true,(22823/125000)⟩⟩,
   .regular ⟨.polynomial 32,[7, 23],⟨areaIndex (0,2,4),true,(359547/500000)⟩⟩, .regular ⟨.polynomial 33,[8, 486],⟨areaIndex (0,4,9),true,(713109/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[32, 488],⟨areaIndex (2,4,5),true,(696067/1000000)⟩⟩, .regular ⟨.polynomial 35,[519, 35, 3],⟨areaIndex (0,3,5),true,(413181/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[517, 11, 34],⟨areaIndex (0,4,7),true,(75619/250000)⟩⟩, .regular ⟨.polynomial 37,[11, 30, 503],⟨areaIndex (1,2,4),true,(27857/62500)⟩⟩,
   .regular ⟨.polynomial 38,[7, 14, 492],⟨areaIndex (1,5,7),true,(46827/125000)⟩⟩, .regular ⟨.polynomial 50,[498, 9, 492],⟨areaIndex (3,8,9),true,(7913/25000)⟩⟩,
   .regular ⟨.polynomial 51,[38, 17, 493],⟨areaIndex (4,8,9),true,(29731/100000)⟩⟩, .regular ⟨.polynomial 4,[531, 40, 8, 517, 483],⟨areaIndex (0,2,9),true,(3907/40000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(3907/40000)⟩, ⟨areaIndex (4,8,9),true,(29731/100000)⟩, ⟨areaIndex (3,8,9),true,(7913/25000)⟩,
   ⟨areaIndex (1,5,7),true,(46827/125000)⟩, ⟨areaIndex (1,2,4),true,(27857/62500)⟩, ⟨areaIndex (0,4,7),true,(75619/250000)⟩,
   ⟨areaIndex (0,3,5),true,(413181/1000000)⟩, ⟨areaIndex (2,4,5),true,(696067/1000000)⟩, ⟨areaIndex (0,4,9),true,(713109/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(359547/500000)⟩, ⟨areaIndex (3,5,8),true,(22823/125000)⟩, ⟨areaIndex (1,5,8),true,(38443/250000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 5,[9, 25, 44, 508, 482],⟨areaIndex (0,2,7),true,(256469/1000000)⟩⟩, .regular ⟨.polynomial 39,[5, 26, 25, 509, 483],⟨areaIndex (1,2,7),true,(9259/50000)⟩⟩,
   .regular ⟨.polynomial 8,[7, 43, 10, 510, 494],⟨areaIndex (4,7,9),true,(54047/500000)⟩⟩, .regular ⟨.polynomial 40,[533, 514, 9, 27, 486],⟨areaIndex (0,2,5),true,(11387/50000)⟩⟩,
   .regular ⟨.polynomial 52,[28, 500, 7, 509, 25],⟨areaIndex (1,5,8),true,(76897/500000)⟩⟩, .regular ⟨.polynomial 42,[531, 39, 528, 15, 18],⟨areaIndex (0,5,8),true,(27527/200000)⟩⟩,
   .regular ⟨.polynomial 12,[532, 7, 529, 8, 19],⟨areaIndex (0,8,9),true,(208951/1000000)⟩⟩, .regular ⟨.polynomial 13,[7, 509, 15, 517, 495],⟨areaIndex (2,4,9),true,(95793/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[503, 174, 9, 45, 5, 534, 496],⟨areaIndex (4,7,8),true,(48111/500000)⟩⟩, .regular ⟨.polynomial 15,[16, 26, 34, 532, 517, 3, 23],⟨areaIndex (0,2,8),true,(234593/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[19, 506, 518, 4, 15, 515, 32],⟨areaIndex (4,5,8),true,(221773/1000000)⟩⟩, .regular ⟨.polynomial 20,[20, 506, 3, 28, 11, 2, 498],⟨areaIndex (2,7,8),true,(24747/250000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(24747/250000)⟩, ⟨areaIndex (4,5,8),true,(221773/1000000)⟩, ⟨areaIndex (0,2,8),true,(234593/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(48111/500000)⟩, ⟨areaIndex (2,4,9),true,(95793/1000000)⟩, ⟨areaIndex (0,8,9),true,(208951/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(27527/200000)⟩, ⟨areaIndex (1,5,8),true,(76897/500000)⟩, ⟨areaIndex (0,2,5),true,(11387/50000)⟩,
   ⟨areaIndex (4,7,9),true,(54047/500000)⟩, ⟨areaIndex (1,2,7),true,(9259/50000)⟩, ⟨areaIndex (0,2,7),true,(256469/1000000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 45,[178, 507, 535, 24, 538, 9, 25],⟨areaIndex (0,7,9),true,(37199/200000)⟩⟩, .regular ⟨.polynomial 46,[536, 30, 4],⟨areaIndex (0,4,7),true,(302481/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[8, 31, 510],⟨areaIndex (0,5,7),true,(171947/500000)⟩⟩, .regular ⟨.polynomial 47,[13, 530, 30],⟨areaIndex (1,2,3),true,(194837/500000)⟩⟩,
   .regular ⟨.polynomial 48,[11, 34, 512],⟨areaIndex (1,5,7),true,(187319/500000)⟩⟩, .regular ⟨.polynomial 29,[1],⟨areaIndex (1,2,5),true,(194837/500000)⟩⟩,
   .regular ⟨.polynomial 31,[25],⟨areaIndex (2,3,4),false,(303933/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,2,5, false⟩,[511, 527, 5, 18, 15, 501],⟨areaIndex (2,5,7),false,(57759/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[505, 35, 535, 18, 454, 10, 546],⟨areaIndex (0,7,8),true,(113263/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,1,5, true⟩,[1, 517, 9, 526, 3, 4],⟨areaIndex (1,5,8),true,(153831/1000000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(153831/1000000)⟩, ⟨areaIndex (0,7,8),true,(113263/1000000)⟩, ⟨areaIndex (2,5,7),false,(57759/125000)⟩,
   ⟨areaIndex (2,3,4),false,(303933/1000000)⟩, ⟨areaIndex (1,2,5),true,(194837/500000)⟩, ⟨areaIndex (1,5,7),true,(187319/500000)⟩,
   ⟨areaIndex (1,2,3),true,(194837/500000)⟩, ⟨areaIndex (0,5,7),true,(171947/500000)⟩, ⟨areaIndex (0,4,7),true,(302481/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(37199/200000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,4,9),true,(713109/1000000)⟩, ⟨areaIndex (0,5,7),true,(171947/500000)⟩,
   ⟨areaIndex (0,5,8),true,(27527/200000)⟩, ⟨areaIndex (0,7,8),true,(113263/1000000)⟩, ⟨areaIndex (0,7,9),true,(37199/200000)⟩,
   ⟨areaIndex (0,8,9),true,(208951/1000000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,5,8),true,(153831/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(303933/1000000)⟩, ⟨areaIndex (4,5,8),true,(221773/1000000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩]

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
  have hsub : exported.all (state41.contains) = true := by decide +kernel
  intro e he
  exact hb42 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmmpStage1
