module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage AB_EF/rmppmmmpp-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmppmmmppStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(168467/200000)), ((21139/200000),(589857/1000000)), ((93/250),(881577/1000000)), ((83193/200000),(907/1000)), ((21139/200000),(881577/1000000)), ((83193/200000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((105659/1000000),(72921/100000)), ((212863/1000000),(796491/1000000)), ((223461/1000000),(907/1000)), ((508943/1000000),(907/1000)), ((71/100),(1)), ((119863/1000000),(37121/62500))]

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
   Bracket.fact (1,7,8) false, Bracket.fact (2,7,8) false, Bracket.fact (7,8,9) false,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) true, Bracket.fact (5,7,8) true,
   Bracket.fact (1,3,7) true, Bracket.fact (1,3,8) true, Bracket.fact (0,4,7) false,
   Bracket.fact (0,4,8) false, Bracket.fact (1,7,9) false, Bracket.fact (1,8,9) false,
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (2,4,7) true,
   Bracket.fact (2,4,8) false, Bracket.fact (3,5,8) false, Bracket.fact (0,7,9) false,
   Bracket.fact (1,4,7) true, Bracket.fact (4,8,9) true, Bracket.fact (1,5,8) false,
   Bracket.fact (0,2,8) true, Bracket.fact (0,2,7) true, Bracket.fact (3,5,7) true,
   Bracket.fact (1,5,7) false, Bracket.fact (1,4,8) false, Bracket.fact (4,7,9) true,
   Bracket.fact (0,8,9) false, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(422535856427/500000000000)⟩, ⟨areaIndex (3,4,5),false,(116807/200000)⟩, ⟨areaIndex (2,4,9),false,(9827101581/12500000000)⟩,
   ⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (1,4,9),false,(178861/200000)⟩, ⟨areaIndex (1,4,5),false,(881577/1000000)⟩,
   ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,3,4),false,(84884049911/100000000000)⟩,
   ⟨areaIndex (0,2,9),false,(347/500)⟩, ⟨areaIndex (0,2,8),false,(164201004341/200000000000)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩,
   ⟨areaIndex (0,2,3),false,(179868435341/200000000000)⟩, ⟨areaIndex (0,1,4),false,(4177914831/5000000000)⟩, ⟨areaIndex (0,1,3),false,(176095620581/200000000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(279/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(279/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(279/1000)⟩,
   ⟨areaIndex (3,4,5),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(279/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(83193/200000)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩,
   ⟨areaIndex (1,5,8),true,(279/1000)⟩, ⟨areaIndex (1,5,7),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,9),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩,
   ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(279/1000)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩,
   ⟨areaIndex (0,2,8),true,(279/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(279/1000)⟩,
   ⟨areaIndex (0,1,8),true,(279/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (422535856427/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (116807/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (9827101581/12500000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (84884049911/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (0,2,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.acs_ceiling
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,2,8) true false
      [((1),[2, 11]), ((-1),[0, 2]), ((1),[0, 10])] (164201004341/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (179868435341/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (4177914831/5000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (176095620581/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (83193/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,4,9) 7

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .plucker ⟨0,1,2,4,9⟩

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨0,3,4,7,9⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨3,2,4,5,8⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨4,0,2,8,9⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨7,0,3,4,9⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨9,0,1,2,4⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .six 0 7 3 4 5 9

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .six 1 7 0 2 4 9

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .six 1 7 2 3 4 5

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 3 5 2 4 8 9

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 3 8 0 4 5 9

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 5 8 0 3 4 9

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .affine (0,2,4,7)

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (0,3,4,8)

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (0,3,7,9)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (2,3,4,8)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (2,4,8,9)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (4,5,8,9)

def clause18 : Clause := [(relation18.index facts false).getD []]

def terms19 : SignedPoly := [((1),[(3,4,7),(3,4,5)]), ((-1023/1000),[(3,4,7)]), ((1023/1000),[(3,5,7)])]

def clause19 : Clause := [(terms19.index facts).getD []]

theorem clause19_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause19).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms19 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 7) (c := 0) (d := 5) (e := 4) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms19,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms20 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause20 : Clause := [(terms20.index facts).getD []]

theorem clause20_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause20).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms20 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms20,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms21 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause21 : Clause := [(terms21.index facts).getD []]

theorem clause21_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause21).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms21 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms21,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms22 : SignedPoly := [((-10137/20000),[]), ((-1),[(0,4,9)]), ((-1),[(0,7,8)]), ((-1),[(4,7,8)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 9 4 0 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation23 : Relation := .fan (0,1,4) 7

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .fan (0,1,8) 7

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .fan (0,2,3) 7

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .fan (0,2,4) 7

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .fan (0,2,8) 7

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .fan (0,3,9) 7

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .fan (1,4,5) 7

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .fan (2,3,4) 8

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .fan (2,4,5) 7

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .fan (2,4,9) 8

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .fan (2,5,8) 7

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .plucker ⟨0,4,7,8,9⟩

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .six 4 9 2 3 5 8

def clause35 : Clause := [(relation35.index facts true).getD []]

def terms36 : SignedPoly := [((1),[(3,4,7),(2,3,4)]), ((-1023/1000),[(3,4,7)]), ((1023/1000),[(2,4,7)])]

def clause36 : Clause := [(terms36.index facts).getD []]

theorem clause36_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause36).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms36 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 4) (b := 7) (c := 1) (d := 2) (e := 3) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms36,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   clause19_holds S hs,
   clause20_holds S hs,
   clause21_holds S hs,
   clause22_holds S hs,
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   clause36_holds S hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[6, 43, 17],⟨areaIndex (0,4,7),false,(508137/1000000)⟩⟩, .regular ⟨.polynomial 1,[62, 49, 61, 54, 12],⟨areaIndex (0,1,9),true,(25661/250000)⟩⟩,
   .regular ⟨.polynomial 2,[54, 45, 53, 50, 9],⟨areaIndex (0,4,7),true,(114959/1000000)⟩⟩, .regular ⟨.polynomial 3,[38, 26, 37, 28, 4],⟨areaIndex (2,3,8),true,(13833/125000)⟩⟩,
   .regular ⟨.polynomial 4,[60, 20, 52, 34, 6],⟨areaIndex (0,4,8),true,(115101/1000000)⟩⟩, .regular ⟨.polynomial 5,[56, 22, 48, 31, 4],⟨areaIndex (3,7,9),true,(51063/500000)⟩⟩,
   .regular ⟨.polynomial 6,[4, 35, 54, 45, 10],⟨areaIndex (0,2,9),true,(1628/15625)⟩⟩, .regular ⟨.polynomial 7,[34, 50, 26, 58, 31, 54, 6],⟨areaIndex (3,5,9),true,(119147/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[37, 66, 56, 49, 1, 46, 19],⟨areaIndex (1,7,9),true,(22727/200000)⟩⟩, .regular ⟨.polynomial 9,[44, 46, 36, 50, 43, 47, 12],⟨areaIndex (1,3,7),true,(51373/500000)⟩⟩,
   .regular ⟨.polynomial 10,[40, 2, 26, 44, 39, 33, 11],⟨areaIndex (2,8,9),true,(32409/250000)⟩⟩, .regular ⟨.polynomial 11,[60, 32, 56, 36, 59, 34, 11],⟨areaIndex (0,3,8),true,(96843/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(96843/1000000)⟩, ⟨areaIndex (2,8,9),true,(32409/250000)⟩, ⟨areaIndex (1,3,7),true,(51373/500000)⟩,
   ⟨areaIndex (1,7,9),true,(22727/200000)⟩, ⟨areaIndex (3,5,9),true,(119147/1000000)⟩, ⟨areaIndex (0,2,9),true,(1628/15625)⟩,
   ⟨areaIndex (3,7,9),true,(51063/500000)⟩, ⟨areaIndex (0,4,8),true,(115101/1000000)⟩, ⟨areaIndex (2,3,8),true,(13833/125000)⟩,
   ⟨areaIndex (0,4,7),true,(114959/1000000)⟩, ⟨areaIndex (0,1,9),true,(25661/250000)⟩, ⟨areaIndex (0,4,7),false,(508137/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[36, 58, 60, 35, 62, 32, 20],⟨areaIndex (5,8,9),true,(14599/125000)⟩⟩, .regular ⟨.polynomial 13,[68, 10, 44],⟨areaIndex (0,2,4),true,(300959/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[2, 9, 39],⟨areaIndex (0,3,4),true,(19059/62500)⟩⟩, .regular ⟨.polynomial 15,[66, 58, 9],⟨areaIndex (0,3,9),true,(144063/500000)⟩⟩,
   .regular ⟨.polynomial 16,[12, 46, 41],⟨areaIndex (2,3,4),true,(37083/125000)⟩⟩, .regular ⟨.polynomial 17,[47, 6, 33],⟨areaIndex (2,4,9),true,(78909/250000)⟩⟩,
   .regular ⟨.polynomial 18,[38, 34, 5],⟨areaIndex (4,5,9),true,(37849/125000)⟩⟩, .support 19 ⟨areaIndex (3,4,7), areaIndex (3,4,5), areaIndex (3,5,7), (1023/1000)⟩ [45, 20] ⟨areaIndex (3,5,7),true,(119717/1000000)⟩,
   .regular ⟨.polynomial 20,[47],⟨areaIndex (2,3,5),false,(721/1000)⟩⟩, .regular ⟨.polynomial 21,[4],⟨areaIndex (2,4,5),false,(87917/125000)⟩⟩,
   .regular ⟨.polynomial 21,[54],⟨areaIndex (2,3,4),false,(721/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,5,8, true⟩,[37, 13, 74, 81, 69, 59, 46],⟨areaIndex (5,7,8),true,(56323/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(56323/500000)⟩, ⟨areaIndex (2,3,4),false,(721/1000)⟩, ⟨areaIndex (2,4,5),false,(87917/125000)⟩,
   ⟨areaIndex (2,3,5),false,(721/1000)⟩, ⟨areaIndex (3,5,7),true,(119717/1000000)⟩, ⟨areaIndex (4,5,9),true,(37849/125000)⟩,
   ⟨areaIndex (2,4,9),true,(78909/250000)⟩, ⟨areaIndex (2,3,4),true,(37083/125000)⟩, ⟨areaIndex (0,3,9),true,(144063/500000)⟩,
   ⟨areaIndex (0,3,4),true,(19059/62500)⟩, ⟨areaIndex (0,2,4),true,(300959/1000000)⟩, ⟨areaIndex (5,8,9),true,(14599/125000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 7,2,8, false⟩,[37, 62, 21, 82, 78, 64, 54],⟨areaIndex (2,7,8),true,(113701/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,9, false⟩,[38, 63, 22, 83, 18, 64, 7],⟨areaIndex (2,7,9),true,(7439/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[36, 1, 70, 81, 10, 59, 47],⟨areaIndex (3,7,9),true,(120023/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,0,4, true⟩,[34, 0, 70, 78, 12, 75],⟨areaIndex (0,4,7),true,(14753/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,4,5, false⟩,[35, 1, 71, 79, 77, 55, 9],⟨areaIndex (4,5,7),true,(69881/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[34, 0, 66, 67, 71, 12, 63],⟨areaIndex (2,3,7),true,(29711/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,2,5, false⟩,[7, 55, 60, 26, 9, 8],⟨areaIndex (2,5,8),false,(625289/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[10, 11, 59, 1, 8, 32],⟨areaIndex (3,4,7),false,(29989/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,0,2, true⟩,[34, 48, 21, 62, 43, 41],⟨areaIndex (0,2,8),false,(377551/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,0,4, true⟩,[35, 49, 22, 63, 19, 81],⟨areaIndex (0,4,8),true,(58849/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,0,9, true⟩,[36, 50, 23, 64, 27, 40],⟨areaIndex (0,8,9),false,(32979/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,1,7, true⟩,[37, 51, 24, 65, 76, 73, 26],⟨areaIndex (1,7,8),true,(95441/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(95441/1000000)⟩, ⟨areaIndex (0,8,9),false,(32979/50000)⟩, ⟨areaIndex (0,4,8),true,(58849/500000)⟩,
   ⟨areaIndex (0,2,8),false,(377551/500000)⟩, ⟨areaIndex (3,4,7),false,(29989/50000)⟩, ⟨areaIndex (2,5,8),false,(625289/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(29711/200000)⟩, ⟨areaIndex (4,5,7),true,(69881/500000)⟩, ⟨areaIndex (0,4,7),true,(14753/125000)⟩,
   ⟨areaIndex (3,7,9),true,(120023/1000000)⟩, ⟨areaIndex (2,7,9),true,(7439/62500)⟩, ⟨areaIndex (2,7,8),true,(113701/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[5, 12, 11, 64, 97, 95, 93],⟨areaIndex (0,1,7),true,(15083/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[38, 57, 60, 62, 88, 9, 84],⟨areaIndex (0,7,8),true,(12123/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, false⟩,[39, 58, 61, 63, 21, 72],⟨areaIndex (2,3,8),true,(28369/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[40, 59, 62, 64, 18, 17],⟨areaIndex (2,5,8),false,(301689/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,9, false⟩,[8, 58, 62, 65, 73, 22, 14],⟨areaIndex (2,8,9),true,(32889/250000)⟩⟩, .regular ⟨.polynomial 22,[3, 59],⟨areaIndex (0,4,9),true,(348417/500000)⟩⟩,
   .regular ⟨.polynomial 23,[5, 14, 80],⟨areaIndex (0,1,4),true,(41461/125000)⟩⟩, .regular ⟨.polynomial 24,[6, 5, 7],⟨areaIndex (0,1,8),true,(313089/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[99, 95, 14],⟨areaIndex (0,2,3),true,(66911/200000)⟩⟩, .regular ⟨.polynomial 26,[100, 17, 76],⟨areaIndex (0,2,4),true,(38003/125000)⟩⟩,
   .regular ⟨.polynomial 27,[101, 8, 21],⟨areaIndex (0,2,8),true,(60737/200000)⟩⟩, .regular ⟨.polynomial 28,[98, 90, 20],⟨areaIndex (0,3,9),true,(306023/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(306023/1000000)⟩, ⟨areaIndex (0,2,8),true,(60737/200000)⟩, ⟨areaIndex (0,2,4),true,(38003/125000)⟩,
   ⟨areaIndex (0,2,3),true,(66911/200000)⟩, ⟨areaIndex (0,1,8),true,(313089/1000000)⟩, ⟨areaIndex (0,1,4),true,(41461/125000)⟩,
   ⟨areaIndex (0,4,9),true,(348417/500000)⟩, ⟨areaIndex (2,8,9),true,(32889/250000)⟩, ⟨areaIndex (2,5,8),false,(301689/500000)⟩,
   ⟨areaIndex (2,3,8),true,(28369/250000)⟩, ⟨areaIndex (0,7,8),true,(12123/125000)⟩, ⟨areaIndex (0,1,7),true,(15083/125000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 29,[86, 85, 19],⟨areaIndex (1,4,5),true,(162881/500000)⟩⟩, .regular ⟨.polynomial 30,[10, 79, 74],⟨areaIndex (2,3,4),true,(74869/250000)⟩⟩,
   .regular ⟨.polynomial 31,[81, 78, 21],⟨areaIndex (2,4,5),true,(162881/500000)⟩⟩, .regular ⟨.polynomial 32,[81, 10, 67],⟨areaIndex (2,4,9),true,(79389/250000)⟩⟩,
   .regular ⟨.polynomial 33,[80, 27, 28],⟨areaIndex (2,5,8),true,(319347/1000000)⟩⟩, .regular ⟨.polynomial 1,[114, 11, 10, 46, 64],⟨areaIndex (0,1,9),true,(14089/125000)⟩⟩,
   .regular ⟨.polynomial 34,[20, 97, 12, 16, 19],⟨areaIndex (0,4,7),true,(119057/1000000)⟩⟩, .regular ⟨.polynomial 4,[9, 71, 13, 85, 57],⟨areaIndex (0,4,8),true,(29599/250000)⟩⟩,
   .regular ⟨.polynomial 6,[2, 4, 14, 95, 60],⟨areaIndex (0,2,9),true,(112487/1000000)⟩⟩, .regular ⟨.polynomial 7,[84, 100, 38, 108, 81, 104, 56],⟨areaIndex (3,5,9),true,(123501/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[8, 95, 85, 99, 92, 96, 36],⟨areaIndex (1,3,7),true,(131491/1000000)⟩⟩, .regular ⟨.polynomial 10,[89, 1, 75, 93, 7, 82, 60],⟨areaIndex (2,8,9),true,(136469/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(136469/1000000)⟩, ⟨areaIndex (1,3,7),true,(131491/1000000)⟩, ⟨areaIndex (3,5,9),true,(123501/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(112487/1000000)⟩, ⟨areaIndex (0,4,8),true,(29599/250000)⟩, ⟨areaIndex (0,4,7),true,(119057/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(14089/125000)⟩, ⟨areaIndex (2,5,8),true,(319347/1000000)⟩, ⟨areaIndex (2,4,9),true,(79389/250000)⟩,
   ⟨areaIndex (2,4,5),true,(162881/500000)⟩, ⟨areaIndex (2,3,4),true,(74869/250000)⟩, ⟨areaIndex (1,4,5),true,(162881/500000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 35,[94, 76, 83, 8, 7, 84, 60],⟨areaIndex (2,3,8),true,(115867/1000000)⟩⟩, .regular ⟨.polynomial 12,[85, 107, 19, 84, 13, 81, 69],⟨areaIndex (5,8,9),true,(120063/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[117, 7, 93],⟨areaIndex (0,2,4),true,(305057/1000000)⟩⟩, .regular ⟨.polynomial 16,[2, 93, 88],⟨areaIndex (2,3,4),true,(301867/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[94, 4, 80],⟨areaIndex (2,4,9),true,(322469/1000000)⟩⟩, .regular ⟨.polynomial 18,[85, 81, 3],⟨areaIndex (4,5,9),true,(306063/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[2],⟨areaIndex (2,4,5),false,(698133/1000000)⟩⟩, .regular ⟨.polynomial 21,[16],⟨areaIndex (2,3,4),false,(337119/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[82, 9, 119, 31, 117, 19, 95],⟨areaIndex (4,5,7),true,(5723/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,3, false⟩,[82, 107, 14, 32, 24, 111, 5],⟨areaIndex (2,3,7),true,(75023/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,8, false⟩,[83, 108, 15, 33, 23, 110, 100],⟨areaIndex (2,7,8),true,(116449/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[83, 1, 122, 126, 117, 18, 94],⟨areaIndex (5,7,8),true,(58203/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(58203/500000)⟩, ⟨areaIndex (2,7,8),true,(116449/1000000)⟩, ⟨areaIndex (2,3,7),true,(75023/500000)⟩,
   ⟨areaIndex (4,5,7),true,(5723/40000)⟩, ⟨areaIndex (2,3,4),false,(337119/500000)⟩, ⟨areaIndex (2,4,5),false,(698133/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(306063/1000000)⟩, ⟨areaIndex (2,4,9),true,(322469/1000000)⟩, ⟨areaIndex (2,3,4),true,(301867/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(305057/1000000)⟩, ⟨areaIndex (5,8,9),true,(120063/1000000)⟩, ⟨areaIndex (2,3,8),true,(115867/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[39, 1, 34, 127, 24, 105, 93],⟨areaIndex (3,7,9),true,(125851/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,0,4, true⟩,[38, 88, 116, 35, 17, 31],⟨areaIndex (0,4,7),true,(23831/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,8, false⟩,[79, 5, 111, 112, 114, 104, 21],⟨areaIndex (2,7,8),true,(116877/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[7, 100, 105, 14, 116, 16, 113],⟨areaIndex (1,7,8),true,(98309/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,0,4, true⟩,[78, 92, 16, 106, 13, 34],⟨areaIndex (0,4,8),true,(118519/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,0,9, true⟩,[79, 93, 17, 107, 20, 83],⟨areaIndex (0,8,9),false,(658599/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[38, 6, 3, 106, 139, 137, 34],⟨areaIndex (0,1,7),true,(63461/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[80, 99, 102, 104, 130, 5, 126],⟨areaIndex (0,7,8),true,(24291/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[81, 100, 103, 105, 59, 13],⟨areaIndex (2,5,8),false,(602549/1000000)⟩⟩, .regular ⟨.polynomial 22,[1, 99],⟨areaIndex (0,4,9),true,(348507/500000)⟩⟩,
   .regular ⟨.polynomial 23,[3, 8, 120],⟨areaIndex (0,1,4),true,(339077/1000000)⟩⟩, .regular ⟨.polynomial 24,[4, 3, 7],⟨areaIndex (0,1,8),true,(64479/200000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(64479/200000)⟩, ⟨areaIndex (0,1,4),true,(339077/1000000)⟩, ⟨areaIndex (0,4,9),true,(348507/500000)⟩,
   ⟨areaIndex (2,5,8),false,(602549/1000000)⟩, ⟨areaIndex (0,7,8),true,(24291/250000)⟩, ⟨areaIndex (0,1,7),true,(63461/500000)⟩,
   ⟨areaIndex (0,8,9),false,(658599/1000000)⟩, ⟨areaIndex (0,4,8),true,(118519/1000000)⟩, ⟨areaIndex (1,7,8),true,(98309/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(116877/1000000)⟩, ⟨areaIndex (0,4,7),true,(23831/200000)⟩, ⟨areaIndex (3,7,9),true,(125851/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 25,[139, 135, 14],⟨areaIndex (0,2,3),true,(168023/500000)⟩⟩, .regular ⟨.polynomial 26,[140, 11, 116],⟨areaIndex (0,2,4),true,(61031/200000)⟩⟩,
   .regular ⟨.polynomial 28,[137, 129, 13],⟨areaIndex (0,3,9),true,(311851/1000000)⟩⟩, .regular ⟨.polynomial 29,[125, 124, 18],⟨areaIndex (1,4,5),true,(13163/40000)⟩⟩,
   .regular ⟨.polynomial 31,[119, 116, 19],⟨areaIndex (2,4,5),true,(13163/40000)⟩⟩, .regular ⟨.polynomial 33,[117, 14, 17],⟨areaIndex (2,5,8),true,(326283/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[151, 8, 7, 33, 101],⟨areaIndex (0,1,9),true,(23359/200000)⟩⟩, .regular ⟨.polynomial 34,[14, 134, 9, 11, 13],⟨areaIndex (0,4,7),true,(119567/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[6, 108, 10, 122, 94],⟨areaIndex (0,4,8),true,(118551/1000000)⟩⟩, .regular ⟨.polynomial 6,[2, 28, 11, 132, 97],⟨areaIndex (0,2,9),true,(114597/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[121, 137, 28, 145, 118, 141, 93],⟨areaIndex (3,5,9),true,(1241/10000)⟩⟩, .regular ⟨.polynomial 9,[31, 132, 122, 136, 129, 133, 28],⟨areaIndex (1,3,7),true,(13279/100000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(13279/100000)⟩, ⟨areaIndex (3,5,9),true,(1241/10000)⟩, ⟨areaIndex (0,2,9),true,(114597/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(118551/1000000)⟩, ⟨areaIndex (0,4,7),true,(119567/1000000)⟩, ⟨areaIndex (0,1,9),true,(23359/200000)⟩,
   ⟨areaIndex (2,5,8),true,(326283/1000000)⟩, ⟨areaIndex (2,4,5),true,(13163/40000)⟩, ⟨areaIndex (1,4,5),true,(13163/40000)⟩,
   ⟨areaIndex (0,3,9),true,(311851/1000000)⟩, ⟨areaIndex (0,2,4),true,(61031/200000)⟩, ⟨areaIndex (0,2,3),true,(168023/500000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 10,[126, 1, 112, 130, 31, 119, 97],⟨areaIndex (2,8,9),true,(137347/1000000)⟩⟩, .regular ⟨.polynomial 35,[131, 113, 120, 32, 7, 121, 97],⟨areaIndex (2,3,8),true,(117171/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[122, 144, 16, 121, 11, 118, 106],⟨areaIndex (5,8,9),true,(120721/1000000)⟩⟩, .regular ⟨.polynomial 13,[154, 7, 130],⟨areaIndex (0,2,4),true,(305567/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[2, 130, 125],⟨areaIndex (2,3,4),true,(303171/1000000)⟩⟩, .regular ⟨.polynomial 17,[131, 4, 117],⟨areaIndex (2,4,9),true,(323347/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[122, 118, 3],⟨areaIndex (4,5,9),true,(306721/1000000)⟩⟩, .support 36 ⟨areaIndex (3,4,7), areaIndex (2,3,4), areaIndex (2,4,7), (1023/1000)⟩ [129, 35] ⟨areaIndex (2,4,7),true,(23779/250000)⟩,
   .regular ⟨.polynomial 21,[3],⟨areaIndex (2,4,5),false,(696829/1000000)⟩⟩, .regular ⟨.polynomial 21,[16],⟨areaIndex (2,3,4),false,(26837/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[120, 10, 157, 27, 155, 18, 133],⟨areaIndex (4,5,7),true,(144747/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,3, false⟩,[120, 145, 15, 28, 22, 149, 6],⟨areaIndex (2,3,7),true,(6079/40000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(6079/40000)⟩, ⟨areaIndex (4,5,7),true,(144747/1000000)⟩, ⟨areaIndex (2,3,4),false,(26837/40000)⟩,
   ⟨areaIndex (2,4,5),false,(696829/1000000)⟩, ⟨areaIndex (2,4,7),true,(23779/250000)⟩, ⟨areaIndex (4,5,9),true,(306721/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(323347/1000000)⟩, ⟨areaIndex (2,3,4),true,(303171/1000000)⟩, ⟨areaIndex (0,2,4),true,(305567/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(120721/1000000)⟩, ⟨areaIndex (2,3,8),true,(117171/1000000)⟩, ⟨areaIndex (2,8,9),true,(137347/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[120, 0, 159, 163, 154, 18, 131],⟨areaIndex (5,7,8),true,(117123/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[76, 34, 29, 164, 22, 142, 130],⟨areaIndex (3,7,9),true,(63437/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,0,4, true⟩,[32, 125, 153, 30, 17, 28],⟨areaIndex (0,4,7),true,(119571/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,8, false⟩,[116, 4, 148, 149, 151, 141, 21],⟨areaIndex (2,7,8),true,(117609/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[6, 137, 142, 14, 153, 16, 150],⟨areaIndex (1,7,8),true,(19703/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,0,4, true⟩,[115, 129, 16, 143, 13, 31],⟨areaIndex (0,4,8),true,(593/5000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,0,9, true⟩,[116, 130, 17, 144, 20, 120],⟨areaIndex (0,8,9),false,(658349/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[34, 6, 3, 143, 176, 174, 31],⟨areaIndex (0,1,7),true,(25681/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[117, 136, 139, 141, 167, 5, 163],⟨areaIndex (0,7,8),true,(97231/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[118, 137, 140, 142, 96, 12],⟨areaIndex (2,5,8),false,(301171/500000)⟩⟩,
   .regular ⟨.polynomial 22,[1, 136],⟨areaIndex (0,4,9),true,(697081/1000000)⟩⟩, .regular ⟨.polynomial 23,[3, 8, 157],⟨areaIndex (0,1,4),true,(21311/62500)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(21311/62500)⟩, ⟨areaIndex (0,4,9),true,(697081/1000000)⟩, ⟨areaIndex (2,5,8),false,(301171/500000)⟩,
   ⟨areaIndex (0,7,8),true,(97231/1000000)⟩, ⟨areaIndex (0,1,7),true,(25681/200000)⟩, ⟨areaIndex (0,8,9),false,(658349/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(593/5000)⟩, ⟨areaIndex (1,7,8),true,(19703/200000)⟩, ⟨areaIndex (2,7,8),true,(117609/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(119571/1000000)⟩, ⟨areaIndex (3,7,9),true,(63437/500000)⟩, ⟨areaIndex (5,7,8),true,(117123/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 24,[4, 3, 7],⟨areaIndex (0,1,8),true,(324151/1000000)⟩⟩, .regular ⟨.polynomial 25,[176, 172, 13],⟨areaIndex (0,2,3),true,(13519/40000)⟩⟩,
   .regular ⟨.polynomial 26,[177, 11, 18],⟨areaIndex (0,2,4),true,(307687/1000000)⟩⟩, .regular ⟨.polynomial 28,[174, 166, 13],⟨areaIndex (0,3,9),true,(156437/500000)⟩⟩,
   .regular ⟨.polynomial 29,[162, 161, 17],⟨areaIndex (1,4,5),true,(330747/1000000)⟩⟩, .regular ⟨.polynomial 31,[21, 153, 18],⟨areaIndex (2,4,5),true,(332863/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[154, 14, 17],⟨areaIndex (2,5,8),true,(81933/250000)⟩⟩, .regular ⟨.polynomial 1,[188, 8, 7, 33, 138],⟨areaIndex (0,1,9),true,(5893/50000)⟩⟩,
   .regular ⟨.polynomial 34,[14, 171, 9, 11, 13],⟨areaIndex (0,4,7),true,(23941/200000)⟩⟩, .regular ⟨.polynomial 4,[6, 145, 10, 159, 131],⟨areaIndex (0,4,8),true,(118859/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[2, 28, 11, 169, 134],⟨areaIndex (0,2,9),true,(3597/31250)⟩⟩, .regular ⟨.polynomial 7,[158, 174, 28, 182, 155, 178, 130],⟨areaIndex (3,5,9),true,(6211/50000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(6211/50000)⟩, ⟨areaIndex (0,2,9),true,(3597/31250)⟩, ⟨areaIndex (0,4,8),true,(118859/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(23941/200000)⟩, ⟨areaIndex (0,1,9),true,(5893/50000)⟩, ⟨areaIndex (2,5,8),true,(81933/250000)⟩,
   ⟨areaIndex (2,4,5),true,(332863/1000000)⟩, ⟨areaIndex (1,4,5),true,(330747/1000000)⟩, ⟨areaIndex (0,3,9),true,(156437/500000)⟩,
   ⟨areaIndex (0,2,4),true,(307687/1000000)⟩, ⟨areaIndex (0,2,3),true,(13519/40000)⟩, ⟨areaIndex (0,1,8),true,(324151/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 9,[31, 169, 159, 173, 166, 170, 27],⟨areaIndex (1,3,7),true,(33303/250000)⟩⟩, .regular ⟨.polynomial 10,[163, 1, 149, 167, 31, 156, 134],⟨areaIndex (2,8,9),true,(68753/500000)⟩⟩,
   .regular ⟨.polynomial 35,[168, 150, 157, 32, 7, 158, 134],⟨areaIndex (2,3,8),true,(29357/250000)⟩⟩, .regular ⟨.polynomial 12,[159, 181, 16, 158, 11, 155, 143],⟨areaIndex (5,8,9),true,(120841/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[191, 7, 32],⟨areaIndex (0,2,4),true,(307821/1000000)⟩⟩, .regular ⟨.polynomial 16,[2, 167, 162],⟨areaIndex (2,3,4),true,(75857/250000)⟩⟩,
   .regular ⟨.polynomial 17,[168, 4, 154],⟨areaIndex (2,4,9),true,(161753/500000)⟩⟩, .regular ⟨.polynomial 18,[159, 155, 3],⟨areaIndex (4,5,9),true,(306841/1000000)⟩⟩,
   .support 36 ⟨areaIndex (3,4,7), areaIndex (2,3,4), areaIndex (2,4,7), (1023/1000)⟩ [166, 34] ⟨areaIndex (2,4,7),true,(4801/50000)⟩, .regular ⟨.polynomial 21,[3],⟨areaIndex (2,4,5),false,(174143/250000)⟩⟩,
   .regular ⟨.polynomial 21,[16],⟨areaIndex (2,3,4),false,(667137/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[157, 10, 194, 27, 192, 18, 170],⟨areaIndex (4,5,7),true,(145237/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(145237/1000000)⟩, ⟨areaIndex (2,3,4),false,(667137/1000000)⟩, ⟨areaIndex (2,4,5),false,(174143/250000)⟩,
   ⟨areaIndex (2,4,7),true,(4801/50000)⟩, ⟨areaIndex (4,5,9),true,(306841/1000000)⟩, ⟨areaIndex (2,4,9),true,(161753/500000)⟩,
   ⟨areaIndex (2,3,4),true,(75857/250000)⟩, ⟨areaIndex (0,2,4),true,(307821/1000000)⟩, ⟨areaIndex (5,8,9),true,(120841/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(29357/250000)⟩, ⟨areaIndex (2,8,9),true,(68753/500000)⟩, ⟨areaIndex (1,3,7),true,(33303/250000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 7,2,3, false⟩,[157, 182, 15, 28, 22, 186, 6],⟨areaIndex (2,3,7),true,(76301/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[157, 0, 196, 200, 191, 18, 168],⟨areaIndex (5,7,8),true,(117273/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[113, 34, 29, 201, 22, 179, 167],⟨areaIndex (3,7,9),true,(25449/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,0,4, true⟩,[32, 162, 190, 30, 17, 28],⟨areaIndex (0,4,7),true,(119741/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,8, false⟩,[153, 4, 185, 186, 188, 178, 21],⟨areaIndex (2,7,8),true,(58881/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[6, 174, 179, 14, 190, 16, 187],⟨areaIndex (1,7,8),true,(19721/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,0,4, true⟩,[152, 166, 16, 180, 13, 31],⟨areaIndex (0,4,8),true,(951/8000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,0,9, true⟩,[153, 167, 17, 181, 20, 157],⟨areaIndex (0,8,9),false,(658289/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[34, 6, 3, 180, 213, 211, 31],⟨areaIndex (0,1,7),true,(128689/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[154, 173, 176, 178, 204, 5, 200],⟨areaIndex (0,7,8),true,(48629/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[155, 174, 177, 179, 133, 12],⟨areaIndex (2,5,8),false,(602301/1000000)⟩⟩, .regular ⟨.polynomial 22,[1, 173],⟨areaIndex (0,4,9),true,(174277/250000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(174277/250000)⟩, ⟨areaIndex (2,5,8),false,(602301/1000000)⟩, ⟨areaIndex (0,7,8),true,(48629/500000)⟩,
   ⟨areaIndex (0,1,7),true,(128689/1000000)⟩, ⟨areaIndex (0,8,9),false,(658289/1000000)⟩, ⟨areaIndex (0,4,8),true,(951/8000)⟩,
   ⟨areaIndex (1,7,8),true,(19721/200000)⟩, ⟨areaIndex (2,7,8),true,(58881/500000)⟩, ⟨areaIndex (0,4,7),true,(119741/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(25449/200000)⟩, ⟨areaIndex (5,7,8),true,(117273/1000000)⟩, ⟨areaIndex (2,3,7),true,(76301/500000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 23,[3, 8, 194],⟨areaIndex (0,1,4),true,(34143/100000)⟩⟩, .regular ⟨.polynomial 24,[4, 3, 7],⟨areaIndex (0,1,8),true,(40569/125000)⟩⟩,
   .regular ⟨.polynomial 25,[213, 209, 13],⟨areaIndex (0,2,3),true,(169301/500000)⟩⟩, .regular ⟨.polynomial 26,[214, 11, 18],⟨areaIndex (0,2,4),true,(308761/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[211, 203, 13],⟨areaIndex (0,3,9),true,(62649/200000)⟩⟩, .regular ⟨.polynomial 29,[199, 198, 17],⟨areaIndex (1,4,5),true,(331237/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[21, 190, 18],⟨areaIndex (2,4,5),true,(334257/1000000)⟩⟩, .regular ⟨.polynomial 33,[191, 14, 17],⟨areaIndex (2,5,8),true,(65607/200000)⟩⟩,
   .regular ⟨.polynomial 1,[225, 8, 7, 33, 175],⟨areaIndex (0,1,9),true,(118119/1000000)⟩⟩, .regular ⟨.polynomial 34,[14, 208, 9, 11, 13],⟨areaIndex (0,4,7),true,(119787/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[6, 182, 10, 196, 168],⟨areaIndex (0,4,8),true,(118989/1000000)⟩⟩, .regular ⟨.polynomial 6,[2, 28, 11, 206, 171],⟨areaIndex (0,2,9),true,(115221/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(115221/1000000)⟩, ⟨areaIndex (0,4,8),true,(118989/1000000)⟩, ⟨areaIndex (0,4,7),true,(119787/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(118119/1000000)⟩, ⟨areaIndex (2,5,8),true,(65607/200000)⟩, ⟨areaIndex (2,4,5),true,(334257/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(331237/1000000)⟩, ⟨areaIndex (0,3,9),true,(62649/200000)⟩, ⟨areaIndex (0,2,4),true,(308761/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(169301/500000)⟩, ⟨areaIndex (0,1,8),true,(40569/125000)⟩, ⟨areaIndex (0,1,4),true,(34143/100000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 7,[195, 211, 28, 219, 192, 215, 167],⟨areaIndex (3,5,9),true,(62121/500000)⟩⟩, .regular ⟨.polynomial 9,[31, 206, 196, 210, 203, 207, 27],⟨areaIndex (1,3,7),true,(8331/62500)⟩⟩,
   .regular ⟨.polynomial 10,[200, 1, 186, 204, 31, 193, 171],⟨areaIndex (2,8,9),true,(27507/200000)⟩⟩, .regular ⟨.polynomial 35,[205, 187, 194, 32, 7, 195, 171],⟨areaIndex (2,3,8),true,(58739/500000)⟩⟩,
   .regular ⟨.polynomial 12,[196, 218, 16, 195, 11, 192, 180],⟨areaIndex (5,8,9),true,(30221/250000)⟩⟩, .regular ⟨.polynomial 13,[228, 7, 32],⟨areaIndex (0,2,4),true,(308807/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[2, 204, 199],⟨areaIndex (2,3,4),true,(151739/500000)⟩⟩, .regular ⟨.polynomial 17,[205, 4, 191],⟨areaIndex (2,4,9),true,(64707/200000)⟩⟩,
   .regular ⟨.polynomial 18,[196, 192, 3],⟨areaIndex (4,5,9),true,(76721/250000)⟩⟩, .support 36 ⟨areaIndex (3,4,7), areaIndex (2,3,4), areaIndex (2,4,7), (1023/1000)⟩ [203, 34] ⟨areaIndex (2,4,7),true,(97053/1000000)⟩,
   .regular ⟨.polynomial 21,[3],⟨areaIndex (2,4,5),false,(348261/500000)⟩⟩, .regular ⟨.polynomial 21,[16],⟨areaIndex (2,3,4),false,(665743/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(665743/1000000)⟩, ⟨areaIndex (2,4,5),false,(348261/500000)⟩, ⟨areaIndex (2,4,7),true,(97053/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(76721/250000)⟩, ⟨areaIndex (2,4,9),true,(64707/200000)⟩, ⟨areaIndex (2,3,4),true,(151739/500000)⟩,
   ⟨areaIndex (0,2,4),true,(308807/1000000)⟩, ⟨areaIndex (5,8,9),true,(30221/250000)⟩, ⟨areaIndex (2,3,8),true,(58739/500000)⟩,
   ⟨areaIndex (2,8,9),true,(27507/200000)⟩, ⟨areaIndex (1,3,7),true,(8331/62500)⟩, ⟨areaIndex (3,5,9),true,(62121/500000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[194, 10, 231, 27, 229, 18, 207],⟨areaIndex (4,5,7),true,(145349/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,3, false⟩,[194, 219, 15, 28, 22, 223, 6],⟨areaIndex (2,3,7),true,(152751/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[194, 0, 233, 237, 228, 18, 205],⟨areaIndex (5,7,8),true,(14663/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[150, 34, 29, 238, 22, 216, 204],⟨areaIndex (3,7,9),true,(31837/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,0,4, true⟩,[32, 199, 227, 30, 17, 28],⟨areaIndex (0,4,7),true,(119803/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,8, false⟩,[190, 4, 222, 223, 225, 215, 21],⟨areaIndex (2,7,8),true,(58897/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[6, 211, 216, 14, 227, 16, 224],⟨areaIndex (1,7,8),true,(98629/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,0,4, true⟩,[189, 203, 16, 217, 13, 31],⟨areaIndex (0,4,8),true,(23799/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,0,9, true⟩,[190, 204, 17, 218, 20, 194],⟨areaIndex (0,8,9),false,(26331/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[34, 6, 3, 217, 250, 248, 31],⟨areaIndex (0,1,7),true,(128753/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[191, 210, 213, 215, 241, 5, 237],⟨areaIndex (0,7,8),true,(24317/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[192, 211, 214, 216, 170, 12],⟨areaIndex (2,5,8),false,(602293/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(602293/1000000)⟩, ⟨areaIndex (0,7,8),true,(24317/250000)⟩, ⟨areaIndex (0,1,7),true,(128753/1000000)⟩,
   ⟨areaIndex (0,8,9),false,(26331/40000)⟩, ⟨areaIndex (0,4,8),true,(23799/200000)⟩, ⟨areaIndex (1,7,8),true,(98629/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(58897/500000)⟩, ⟨areaIndex (0,4,7),true,(119803/1000000)⟩, ⟨areaIndex (3,7,9),true,(31837/250000)⟩,
   ⟨areaIndex (5,7,8),true,(14663/125000)⟩, ⟨areaIndex (2,3,7),true,(152751/1000000)⟩, ⟨areaIndex (4,5,7),true,(145349/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 22,[1, 210],⟨areaIndex (0,4,9),true,(348559/500000)⟩⟩, .regular ⟨.polynomial 23,[3, 8, 231],⟨areaIndex (0,1,4),true,(85389/250000)⟩⟩,
   .regular ⟨.polynomial 24,[4, 3, 7],⟨areaIndex (0,1,8),true,(6493/20000)⟩⟩, .regular ⟨.polynomial 25,[250, 246, 13],⟨areaIndex (0,2,3),true,(338751/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[251, 11, 18],⟨areaIndex (0,2,4),true,(9683/31250)⟩⟩, .regular ⟨.polynomial 28,[248, 240, 13],⟨areaIndex (0,3,9),true,(78337/250000)⟩⟩,
   .regular ⟨.polynomial 29,[236, 235, 17],⟨areaIndex (1,4,5),true,(331349/1000000)⟩⟩, .regular ⟨.polynomial 31,[21, 227, 18],⟨areaIndex (2,4,5),true,(167701/500000)⟩⟩,
   .regular ⟨.polynomial 33,[228, 14, 17],⟨areaIndex (2,5,8),true,(164049/500000)⟩⟩, .regular ⟨.polynomial 1,[262, 8, 7, 33, 212],⟨areaIndex (0,1,9),true,(118181/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[14, 245, 9, 11, 13],⟨areaIndex (0,4,7),true,(59909/500000)⟩⟩, .regular ⟨.polynomial 4,[6, 219, 10, 233, 205],⟨areaIndex (0,4,8),true,(1489/12500)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(1489/12500)⟩, ⟨areaIndex (0,4,7),true,(59909/500000)⟩, ⟨areaIndex (0,1,9),true,(118181/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(164049/500000)⟩, ⟨areaIndex (2,4,5),true,(167701/500000)⟩, ⟨areaIndex (1,4,5),true,(331349/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(78337/250000)⟩, ⟨areaIndex (0,2,4),true,(9683/31250)⟩, ⟨areaIndex (0,2,3),true,(338751/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(6493/20000)⟩, ⟨areaIndex (0,1,4),true,(85389/250000)⟩, ⟨areaIndex (0,4,9),true,(348559/500000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 6,[2, 28, 11, 243, 208],⟨areaIndex (0,2,9),true,(7203/62500)⟩⟩, .regular ⟨.polynomial 7,[232, 248, 28, 256, 229, 252, 204],⟨areaIndex (3,5,9),true,(497/4000)⟩⟩,
   .regular ⟨.polynomial 9,[31, 243, 233, 247, 240, 244, 27],⟨areaIndex (1,3,7),true,(2083/15625)⟩⟩, .regular ⟨.polynomial 10,[237, 1, 223, 241, 31, 230, 208],⟨areaIndex (2,8,9),true,(6877/50000)⟩⟩,
   .regular ⟨.polynomial 35,[242, 224, 231, 32, 7, 232, 208],⟨areaIndex (2,3,8),true,(7343/62500)⟩⟩, .regular ⟨.polynomial 12,[233, 255, 16, 232, 11, 229, 217],⟨areaIndex (5,8,9),true,(120897/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[1, 240, 235],⟨areaIndex (2,3,4),true,(4742/15625)⟩⟩, .regular ⟨.polynomial 17,[241, 3, 227],⟨areaIndex (2,4,9),true,(16177/50000)⟩⟩,
   .regular ⟨.polynomial 18,[232, 228, 2],⟨areaIndex (4,5,9),true,(306897/1000000)⟩⟩, .support 36 ⟨areaIndex (3,4,7), areaIndex (2,3,4), areaIndex (2,4,7), (1023/1000)⟩ [239, 33] ⟨areaIndex (2,4,7),true,(97433/1000000)⟩,
   .regular ⟨.polynomial 21,[3],⟨areaIndex (2,4,5),false,(10883/15625)⟩⟩, .regular ⟨.polynomial 21,[15],⟨areaIndex (2,3,4),false,(332299/500000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(332299/500000)⟩, ⟨areaIndex (2,4,5),false,(10883/15625)⟩, ⟨areaIndex (2,4,7),true,(97433/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(306897/1000000)⟩, ⟨areaIndex (2,4,9),true,(16177/50000)⟩, ⟨areaIndex (2,3,4),true,(4742/15625)⟩,
   ⟨areaIndex (5,8,9),true,(120897/1000000)⟩, ⟨areaIndex (2,3,8),true,(7343/62500)⟩, ⟨areaIndex (2,8,9),true,(6877/50000)⟩,
   ⟨areaIndex (1,3,7),true,(2083/15625)⟩, ⟨areaIndex (3,5,9),true,(497/4000)⟩, ⟨areaIndex (0,2,9),true,(7203/62500)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[230, 9, 267, 26, 265, 17, 243],⟨areaIndex (4,5,7),true,(72687/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,3, false⟩,[230, 255, 14, 27, 21, 259, 6],⟨areaIndex (2,3,7),true,(30557/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[230, 0, 269, 273, 264, 17, 241],⟨areaIndex (5,7,8),true,(117311/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[186, 33, 28, 274, 21, 252, 240],⟨areaIndex (3,7,9),true,(127373/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,0,4, true⟩,[31, 235, 263, 29, 16, 27],⟨areaIndex (0,4,7),true,(29959/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,8, false⟩,[226, 4, 258, 259, 261, 251, 20],⟨areaIndex (2,7,8),true,(117801/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,0,9, true⟩,[224, 238, 14, 252, 17, 228],⟨areaIndex (0,8,9),false,(20571/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[31, 4, 1, 251, 284, 282, 28],⟨areaIndex (0,1,7),true,(128769/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[225, 244, 247, 249, 275, 3, 271],⟨areaIndex (0,7,8),true,(97273/1000000)⟩⟩, .regular ⟨.polynomial 22,[0, 243],⟨areaIndex (0,4,9),true,(697123/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[2, 5, 264],⟨areaIndex (0,1,4),true,(68321/200000)⟩⟩, .regular ⟨.polynomial 26,[282, 6, 13],⟨areaIndex (0,2,4),true,(310269/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(310269/1000000)⟩, ⟨areaIndex (0,1,4),true,(68321/200000)⟩, ⟨areaIndex (0,4,9),true,(697123/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(97273/1000000)⟩, ⟨areaIndex (0,1,7),true,(128769/1000000)⟩, ⟨areaIndex (0,8,9),false,(20571/31250)⟩,
   ⟨areaIndex (2,7,8),true,(117801/1000000)⟩, ⟨areaIndex (0,4,7),true,(29959/250000)⟩, ⟨areaIndex (3,7,9),true,(127373/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(117311/1000000)⟩, ⟨areaIndex (2,3,7),true,(30557/200000)⟩, ⟨areaIndex (4,5,7),true,(72687/500000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 28,[279, 271, 8],⟨areaIndex (0,3,9),true,(313373/1000000)⟩⟩, .regular ⟨.polynomial 29,[267, 266, 12],⟨areaIndex (1,4,5),true,(165687/500000)⟩⟩,
   .regular ⟨.polynomial 33,[258, 8, 11],⟨areaIndex (2,5,8),true,(20507/62500)⟩⟩, .regular ⟨.polynomial 1,[292, 5, 4, 26, 242],⟨areaIndex (0,1,9),true,(118199/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[4, 248, 6, 262, 234],⟨areaIndex (0,4,8),true,(119169/1000000)⟩⟩, .regular ⟨.polynomial 6,[1, 21, 7, 272, 237],⟨areaIndex (0,2,9),true,(14407/125000)⟩⟩,
   .regular ⟨.polynomial 7,[261, 277, 21, 285, 258, 281, 233],⟨areaIndex (3,5,9),true,(31063/250000)⟩⟩, .regular ⟨.polynomial 9,[24, 272, 262, 276, 269, 273, 20],⟨areaIndex (1,3,7),true,(26663/200000)⟩⟩,
   .regular ⟨.polynomial 10,[266, 1, 252, 270, 24, 259, 237],⟨areaIndex (2,8,9),true,(68771/500000)⟩⟩, .support 36 ⟨areaIndex (3,4,7), areaIndex (2,3,4), areaIndex (2,4,7), (1023/1000)⟩ [263, 21] ⟨areaIndex (2,4,7),true,(48873/500000)⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[252, 2, 289, 14, 287, 8, 265],⟨areaIndex (4,5,7),true,(7269/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[206, 17, 14, 294, 10, 272, 260],⟨areaIndex (3,7,9),true,(127379/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(127379/1000000)⟩, ⟨areaIndex (4,5,7),true,(7269/50000)⟩, ⟨areaIndex (2,4,7),true,(48873/500000)⟩,
   ⟨areaIndex (2,8,9),true,(68771/500000)⟩, ⟨areaIndex (1,3,7),true,(26663/200000)⟩, ⟨areaIndex (3,5,9),true,(31063/250000)⟩,
   ⟨areaIndex (0,2,9),true,(14407/125000)⟩, ⟨areaIndex (0,4,8),true,(119169/1000000)⟩, ⟨areaIndex (0,1,9),true,(118199/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(20507/62500)⟩, ⟨areaIndex (1,4,5),true,(165687/500000)⟩, ⟨areaIndex (0,3,9),true,(313373/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,8), 7,0,4, true⟩,[17, 255, 283, 15, 7, 14],⟨areaIndex (0,4,7),true,(2397/20000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,8, false⟩,[246, 2, 278, 279, 281, 271, 10],⟨areaIndex (2,7,8),true,(58901/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,0,9, true⟩,[244, 258, 5, 272, 8, 248],⟨areaIndex (0,8,9),false,(658271/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[244, 263, 266, 268, 294, 2, 290],⟨areaIndex (0,7,8),true,(3891/40000)⟩⟩,
   .regular ⟨.polynomial 22,[0, 262],⟨areaIndex (0,4,9),true,(5577/8000)⟩⟩, .regular ⟨.polynomial 26,[300, 4, 7],⟨areaIndex (0,2,4),true,(77649/250000)⟩⟩,
   .regular ⟨.polynomial 28,[297, 289, 6],⟨areaIndex (0,3,9),true,(313379/1000000)⟩⟩, .regular ⟨.polynomial 4,[1, 263, 2, 277, 249],⟨areaIndex (0,4,8),true,(14901/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[215, 6, 4, 303, 1, 281, 269],⟨areaIndex (3,7,9),true,(6369/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,0,4, true⟩,[6, 264, 292, 5, 1, 4],⟨areaIndex (0,4,7),true,(59929/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[251, 270, 273, 275, 301, 0, 297],⟨areaIndex (0,7,8),true,(24319/250000)⟩⟩, .regular ⟨.polynomial 28,[302, 294, 2],⟨areaIndex (0,3,9),true,(15669/50000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(15669/50000)⟩, ⟨areaIndex (0,7,8),true,(24319/250000)⟩, ⟨areaIndex (0,4,7),true,(59929/500000)⟩,
   ⟨areaIndex (3,7,9),true,(6369/50000)⟩, ⟨areaIndex (0,4,8),true,(14901/125000)⟩, ⟨areaIndex (0,3,9),true,(313379/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(77649/250000)⟩, ⟨areaIndex (0,4,9),true,(5577/8000)⟩, ⟨areaIndex (0,7,8),true,(3891/40000)⟩,
   ⟨areaIndex (0,8,9),false,(658271/1000000)⟩, ⟨areaIndex (2,7,8),true,(58901/500000)⟩, ⟨areaIndex (0,4,7),true,(2397/20000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[219, 10, 1, 307, 0, 285, 273],⟨areaIndex (3,7,9),true,(127381/1000000)⟩⟩, .regular ⟨.polynomial 28,[304, 296, 0],⟨areaIndex (0,3,9),true,(313381/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(313381/1000000)⟩, ⟨areaIndex (3,7,9),true,(127381/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(313381/1000000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩]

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
  have hsub : exported.all (state21.contains) = true := by decide +kernel
  intro e he
  exact hb22 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmppmmmppStage1
