module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage AB_EF/rmppmmmppm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmppmmmppmStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(168467/200000)), ((21139/200000),(589857/1000000)), ((93/250),(881577/1000000)), ((83193/200000),(907/1000)), ((21139/200000),(881577/1000000)), ((83193/200000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((105659/1000000),(72921/100000)), ((212863/1000000),(796491/1000000)), ((223461/1000000),(907/1000)), ((101793/200000),(907/1000)), ((71/100),(1)), ((119863/1000000),(593619/1000000))]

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
   Bracket.fact (1,4,7) true, Bracket.fact (4,8,9) true, Bracket.fact (5,7,9) false,
   Bracket.fact (1,5,8) false, Bracket.fact (0,2,8) true, Bracket.fact (0,2,7) true,
   Bracket.fact (3,5,7) true, Bracket.fact (1,5,7) false, Bracket.fact (1,4,8) false,
   Bracket.fact (4,7,9) true, Bracket.fact (0,8,9) false, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(422535856427/500000000000)⟩, ⟨areaIndex (3,5,9),false,(814107/1000000)⟩, ⟨areaIndex (3,4,5),false,(116807/200000)⟩,
   ⟨areaIndex (2,4,9),false,(157216741559/200000000000)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (1,4,9),false,(178861/200000)⟩,
   ⟨areaIndex (1,4,5),false,(881577/1000000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩,
   ⟨areaIndex (0,2,9),false,(347/500)⟩, ⟨areaIndex (0,2,8),false,(164201004341/200000000000)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩,
   ⟨areaIndex (0,1,4),false,(4177914831/5000000000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,9),true,(279/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(347/500)⟩,
   ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(279/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,7),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(279/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(83193/200000)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩,
   ⟨areaIndex (1,5,7),true,(93/1000)⟩, ⟨areaIndex (1,4,9),true,(279/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(83193/200000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,8),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,5),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(93/1000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(347/500)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,4),true,(279/1000)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,8),true,(279/1000)⟩,
   ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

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
   box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (814107/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (157216741559/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (4177914831/5000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (83193/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (3,4,5) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (4,5,9) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨0,1,2,4,9⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨3,2,4,5,8⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨4,2,5,8,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨7,3,4,5,9⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨9,0,1,2,4⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨9,0,2,4,5⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨9,0,4,5,7⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .six 0 3 4 5 7 9

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 1 7 2 4 5 9

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 3 5 1 4 8 9

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 3 5 2 4 8 9

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 3 5 4 7 8 9

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 3 7 0 4 5 9

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 4 8 3 5 7 9

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 5 9 0 3 4 7

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 7 8 0 4 5 9

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (0,1,4,7)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (0,3,7,9)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (1,4,8,9)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (2,3,4,8)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (2,4,5,7)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (2,4,8,9)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (3,4,5,8)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (3,5,7,9)

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .affine (4,7,8,9)

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .affine (5,7,8,9)

def clause27 : Clause := [(relation27.index facts false).getD []]

def terms28 : SignedPoly := [((1),[(3,4,7),(3,4,5)]), ((-1023/1000),[(3,4,7)]), ((1023/1000),[(3,5,7)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 7) (c := 0) (d := 5) (e := 4) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms29 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms30 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms31 : SignedPoly := [((1),[(2,4,9),(0,4,9)]), ((20164/15625),[(2,4,9)]), ((20164/15625),[(0,2,9)])]

def clause31 : Clause := [(terms31.index facts).getD []]

theorem clause31_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause31).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms31 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 4) (b := 0)
        (c := 1) (d := 2) (e := 9) (by decide +kernel)
      have he0 := UpperPairSidePair.cost_seed S.domain hs (0,1,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (0,1,4) true hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((66/125) : ℝ)^2 ≤ sarea (W 4) (W 0) (W 1) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (0,1,2) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((38/125) : ℝ)^2 ≤ sarea (W 0) (W 1) (W 2) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (1,2,9) true hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((38/125) : ℝ)^2 ≤ sarea (W 1) (W 2) (W 9) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (66/125)) (v := (38/125))
        (w := (38/125)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms31,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms32 : SignedPoly := [((-10137/20000),[]), ((-1),[(0,4,9)]), ((-1),[(0,7,8)]), ((-1),[(4,7,8)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 9 4 0 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms33 : SignedPoly := [((-10137/20000),[]), ((1),[(4,5,9)]), ((-1),[(4,7,8)]), ((-1),[(5,7,8)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 9 4 5 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation34 : Relation := .fan (0,1,4) 7

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .fan (0,1,8) 7

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .fan (0,2,3) 7

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .fan (0,2,4) 7

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .fan (0,2,8) 7

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .fan (2,3,4) 8

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .fan (2,4,5) 7

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .fan (2,5,8) 7

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .fan (3,5,9) 7

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .fan (4,5,9) 8

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .plucker ⟨2,0,1,4,9⟩

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .plucker ⟨4,0,2,5,9⟩

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .plucker ⟨4,0,7,8,9⟩

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .plucker ⟨4,5,7,8,9⟩

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .plucker ⟨5,0,2,4,9⟩

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .six 0 7 2 3 4 5

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .six 2 4 3 5 7 9

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .six 4 7 0 1 2 9

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .six 4 9 2 3 5 8

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .six 5 7 0 1 4 9

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .six 5 7 0 2 4 9

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .six 5 9 0 4 7 8

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .affine (4,5,8,9)

def clause56 : Clause := [(relation56.index facts false).getD []]

def terms57 : SignedPoly := [((1),[(3,4,7),(2,3,4)]), ((-1023/1000),[(3,4,7)]), ((1023/1000),[(2,4,7)])]

def clause57 : Clause := [(terms57.index facts).getD []]

theorem clause57_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause57).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms57 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 4) (b := 7) (c := 1) (d := 2) (e := 3) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms57,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation58 : Relation := .fan (0,4,9) 8

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .fan (1,4,5) 7

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .plucker ⟨5,0,2,3,4⟩

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .six 0 2 1 4 5 9

def clause61 : Clause := [(relation61.index facts false).getD []]

def relation62 : Relation := .six 0 8 1 5 7 9

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .six 4 8 1 2 3 5

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .six 4 9 0 2 3 5

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .affine (0,4,8,9)

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .affine (2,5,7,8)

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .fan (5,8,9) 7

def clause67 : Clause := [(relation67.index facts false).getD []]

def relation68 : Relation := .six 2 4 0 5 7 9

def clause68 : Clause := [(relation68.index facts false).getD []]

def relation69 : Relation := .six 2 4 5 7 8 9

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .plucker ⟨5,0,3,4,7⟩

def clause70 : Clause := [(relation70.index facts false).getD []]

def relation71 : Relation := .six 1 7 2 3 4 5

def clause71 : Clause := [(relation71.index facts false).getD []]

def relation72 : Relation := .six 3 5 1 2 8 9

def clause72 : Clause := [(relation72.index facts false).getD []]

def relation73 : Relation := .affine (0,7,8,9)

def clause73 : Clause := [(relation73.index facts false).getD []]

def relation74 : Relation := .affine (1,3,5,7)

def clause74 : Clause := [(relation74.index facts true).getD []]

def relation75 : Relation := .affine (2,3,5,7)

def clause75 : Clause := [(relation75.index facts true).getD []]

def relation76 : Relation := .fan (2,3,5) 7

def clause76 : Clause := [(relation76.index facts true).getD []]

def terms77 : SignedPoly := [((1),[(2,3,4),(3,4,7)]), ((-1023/1000),[(2,3,4)]), ((1023/1000),[(2,3,7)])]

def clause77 : Clause := [(terms77.index facts).getD []]

theorem clause77_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause77).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms77 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 2) (c := 1) (d := 7) (e := 4) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms77,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation78 : Relation := .affine (1,4,5,7)

def clause78 : Clause := [(relation78.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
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
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   clause57_holds S hs,
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 true (by decide) (by decide +kernel),
   clause77_holds S hs,
   UpperPairSidePair.equation_clause hs relation78 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[2, 23, 20],⟨areaIndex (4,5,8),false,(79607/200000)⟩⟩, .regular ⟨.polynomial 1,[1, 16, 14],⟨areaIndex (4,5,7),false,(29567/62500)⟩⟩,
   .regular ⟨.polynomial 2,[61, 49, 60, 54, 13],⟨areaIndex (0,1,9),true,(25661/250000)⟩⟩, .regular ⟨.polynomial 3,[35, 23, 34, 26, 5],⟨areaIndex (2,3,8),true,(13833/125000)⟩⟩,
   .regular ⟨.polynomial 4,[33, 18, 31, 21, 7],⟨areaIndex (4,5,8),true,(115113/1000000)⟩⟩, .regular ⟨.polynomial 5,[29, 18, 26, 20, 3],⟨areaIndex (3,7,9),true,(21939/200000)⟩⟩,
   .regular ⟨.polynomial 6,[3, 32, 53, 44, 11],⟨areaIndex (0,2,9),true,(1628/15625)⟩⟩, .regular ⟨.polynomial 7,[0, 24, 51, 33, 14],⟨areaIndex (2,5,9),true,(111637/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[55, 21, 52, 23, 8],⟨areaIndex (0,7,9),true,(53539/500000)⟩⟩, .regular ⟨.polynomial 9,[22, 60, 24, 59, 26, 58, 17],⟨areaIndex (4,5,7),true,(147923/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[27, 50, 2, 46, 36, 43, 14],⟨areaIndex (1,7,9),true,(114421/1000000)⟩⟩, .regular ⟨.polynomial 11,[46, 30, 25, 48, 45, 31, 13],⟨areaIndex (1,8,9),true,(155091/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(155091/1000000)⟩, ⟨areaIndex (1,7,9),true,(114421/1000000)⟩, ⟨areaIndex (4,5,7),true,(147923/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(53539/500000)⟩, ⟨areaIndex (2,5,9),true,(111637/1000000)⟩, ⟨areaIndex (0,2,9),true,(1628/15625)⟩,
   ⟨areaIndex (3,7,9),true,(21939/200000)⟩, ⟨areaIndex (4,5,8),true,(115113/1000000)⟩, ⟨areaIndex (2,3,8),true,(13833/125000)⟩,
   ⟨areaIndex (0,1,9),true,(25661/250000)⟩, ⟨areaIndex (4,5,7),false,(29567/62500)⟩, ⟨areaIndex (4,5,8),false,(79607/200000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[39, 31, 26, 43, 38, 32, 14],⟨areaIndex (2,8,9),true,(155091/1000000)⟩⟩, .regular ⟨.polynomial 13,[29, 32, 27, 34, 28, 33, 15],⟨areaIndex (7,8,9),true,(103663/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[62, 8, 31, 63, 58, 38, 21],⟨areaIndex (3,5,7),true,(114403/1000000)⟩⟩, .regular ⟨.polynomial 15,[0, 29, 28, 38, 34, 31, 14],⟨areaIndex (3,7,9),true,(56823/500000)⟩⟩,
   .regular ⟨.polynomial 16,[67, 29, 40, 60, 65, 33, 17],⟨areaIndex (0,4,7),true,(71511/500000)⟩⟩, .regular ⟨.polynomial 17,[65, 3, 34, 60, 61, 33, 24],⟨areaIndex (5,7,8),true,(2941/31250)⟩⟩,
   .regular ⟨.polynomial 18,[74, 1, 54],⟨areaIndex (0,1,4),true,(164511/500000)⟩⟩, .regular ⟨.polynomial 19,[68, 10, 3],⟨areaIndex (0,3,9),true,(78431/250000)⟩⟩,
   .regular ⟨.polynomial 20,[55, 8, 34],⟨areaIndex (1,4,9),true,(341091/1000000)⟩⟩, .regular ⟨.polynomial 21,[17, 48, 44],⟨areaIndex (2,3,4),true,(37083/125000)⟩⟩,
   .regular ⟨.polynomial 22,[50, 47, 12],⟨areaIndex (2,4,5),true,(333923/1000000)⟩⟩, .regular ⟨.polynomial 23,[50, 10, 37],⟨areaIndex (2,4,9),true,(341091/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(341091/1000000)⟩, ⟨areaIndex (2,4,5),true,(333923/1000000)⟩, ⟨areaIndex (2,3,4),true,(37083/125000)⟩,
   ⟨areaIndex (1,4,9),true,(341091/1000000)⟩, ⟨areaIndex (0,3,9),true,(78431/250000)⟩, ⟨areaIndex (0,1,4),true,(164511/500000)⟩,
   ⟨areaIndex (5,7,8),true,(2941/31250)⟩, ⟨areaIndex (0,4,7),true,(71511/500000)⟩, ⟨areaIndex (3,7,9),true,(56823/500000)⟩,
   ⟨areaIndex (3,5,7),true,(114403/1000000)⟩, ⟨areaIndex (7,8,9),true,(103663/1000000)⟩, ⟨areaIndex (2,8,9),true,(155091/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[47, 44, 19],⟨areaIndex (3,4,5),true,(301113/1000000)⟩⟩, .regular ⟨.polynomial 25,[10, 9, 38],⟨areaIndex (3,5,9),true,(321049/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[42, 40, 12],⟨areaIndex (4,7,9),true,(289663/1000000)⟩⟩, .regular ⟨.polynomial 27,[9, 40, 13],⟨areaIndex (5,8,9),true,(11631/40000)⟩⟩,
   .support 28 ⟨areaIndex (3,4,7), areaIndex (3,4,5), areaIndex (3,5,7), (1023/1000)⟩ [52, 30] ⟨areaIndex (3,5,7),true,(119717/1000000)⟩, .regular ⟨.polynomial 29,[4],⟨areaIndex (2,3,5),false,(698887/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[8],⟨areaIndex (2,4,5),false,(87917/125000)⟩⟩, .regular ⟨.polynomial 30,[8],⟨areaIndex (2,3,4),false,(666077/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,8, false⟩,[44, 68, 15, 88, 85, 71, 59],⟨areaIndex (2,7,8),true,(113701/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[43, 0, 76, 87, 13, 63, 51],⟨areaIndex (3,7,9),true,(7723/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,4,5, false⟩,[42, 0, 25, 83, 82, 9, 51],⟨areaIndex (4,5,7),true,(96159/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,5,8, true⟩,[43, 1, 26, 84, 80, 55, 7],⟨areaIndex (5,7,8),true,(116367/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(116367/1000000)⟩, ⟨areaIndex (4,5,7),true,(96159/500000)⟩, ⟨areaIndex (3,7,9),true,(7723/62500)⟩,
   ⟨areaIndex (2,7,8),true,(113701/1000000)⟩, ⟨areaIndex (2,3,4),false,(666077/1000000)⟩, ⟨areaIndex (2,4,5),false,(87917/125000)⟩,
   ⟨areaIndex (2,3,5),false,(698887/1000000)⟩, ⟨areaIndex (3,5,7),true,(119717/1000000)⟩, ⟨areaIndex (5,8,9),true,(11631/40000)⟩,
   ⟨areaIndex (4,7,9),true,(289663/1000000)⟩, ⟨areaIndex (3,5,9),true,(321049/1000000)⟩, ⟨areaIndex (3,4,5),true,(301113/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[42, 1, 69, 72, 78, 14, 67],⟨areaIndex (2,3,7),true,(29711/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,2,5, false⟩,[5, 60, 64, 33, 7, 6],⟨areaIndex (2,5,8),false,(604513/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[7, 3, 63, 66, 97, 19, 95],⟨areaIndex (0,1,7),true,(7763/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,1,7, true⟩,[42, 53, 26, 66, 79, 75, 28],⟨areaIndex (1,7,8),true,(47767/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,4,5, false⟩,[43, 54, 27, 67, 17, 57],⟨areaIndex (4,5,8),true,(121611/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[3, 5, 8, 66, 71, 15, 59],⟨areaIndex (3,7,9),true,(135893/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[44, 1, 62, 65, 91, 25, 88],⟨areaIndex (0,7,8),true,(20193/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, false⟩,[45, 2, 63, 66, 21, 74],⟨areaIndex (2,3,8),true,(28369/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,2,4, true⟩,[44, 57, 17, 9, 13, 20],⟨areaIndex (2,4,7),false,(48531/125000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,4,9, false⟩,[45, 58, 18, 10, 45],⟨areaIndex (4,7,9),false,(279877/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,5,9, true⟩,[46, 59, 19, 11, 46],⟨areaIndex (5,7,9),false,(363091/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,4,5, false⟩,[1, 33, 61, 63, 12, 64],⟨areaIndex (4,5,8),true,(18407/125000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(18407/125000)⟩, ⟨areaIndex (5,7,9),false,(363091/1000000)⟩, ⟨areaIndex (4,7,9),false,(279877/500000)⟩,
   ⟨areaIndex (2,4,7),false,(48531/125000)⟩, ⟨areaIndex (2,3,8),true,(28369/250000)⟩, ⟨areaIndex (0,7,8),true,(20193/200000)⟩,
   ⟨areaIndex (3,7,9),true,(135893/1000000)⟩, ⟨areaIndex (4,5,8),true,(121611/1000000)⟩, ⟨areaIndex (1,7,8),true,(47767/500000)⟩,
   ⟨areaIndex (0,1,7),true,(7763/62500)⟩, ⟨areaIndex (2,5,8),false,(604513/1000000)⟩, ⟨areaIndex (2,3,7),true,(29711/200000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(4,7,9), 8,5,9, true⟩,[2, 34, 62, 64, 48, 1],⟨areaIndex (5,8,9),false,(62459/100000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,8), 7,0,2, false⟩,[0, 35, 62, 13, 104, 102, 42],⟨areaIndex (0,2,7),true,(6139/50000)⟩⟩,
   .support 31 ⟨areaIndex (2,4,9), areaIndex (0,4,9), areaIndex (0,2,9), (20164/15625)⟩ [26, 57] ⟨areaIndex (0,2,9),true,(108461/1000000)⟩, .regular ⟨.polynomial 32,[8, 67],⟨areaIndex (0,4,9),true,(140163/200000)⟩⟩,
   .regular ⟨.polynomial 33,[68, 16],⟨areaIndex (4,5,9),true,(716217/1000000)⟩⟩, .regular ⟨.polynomial 34,[14, 36, 89],⟨areaIndex (0,1,4),true,(36023/100000)⟩⟩,
   .regular ⟨.polynomial 35,[15, 11, 14],⟨areaIndex (0,1,8),true,(320707/1000000)⟩⟩, .regular ⟨.polynomial 36,[5, 104, 18],⟨areaIndex (0,2,3),true,(72867/200000)⟩⟩,
   .regular ⟨.polynomial 37,[6, 39, 84],⟨areaIndex (0,2,4),true,(179401/500000)⟩⟩, .regular ⟨.polynomial 38,[7, 14, 24],⟨areaIndex (0,2,8),true,(168723/500000)⟩⟩,
   .regular ⟨.polynomial 39,[14, 85, 81],⟨areaIndex (2,3,4),true,(74869/250000)⟩⟩, .regular ⟨.polynomial 40,[87, 84, 24],⟨areaIndex (2,4,5),true,(189159/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(189159/500000)⟩, ⟨areaIndex (2,3,4),true,(74869/250000)⟩, ⟨areaIndex (0,2,8),true,(168723/500000)⟩,
   ⟨areaIndex (0,2,4),true,(179401/500000)⟩, ⟨areaIndex (0,2,3),true,(72867/200000)⟩, ⟨areaIndex (0,1,8),true,(320707/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(36023/100000)⟩, ⟨areaIndex (4,5,9),true,(716217/1000000)⟩, ⟨areaIndex (0,4,9),true,(140163/200000)⟩,
   ⟨areaIndex (0,2,9),true,(108461/1000000)⟩, ⟨areaIndex (0,2,7),true,(6139/50000)⟩, ⟨areaIndex (5,8,9),false,(62459/100000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 41,[85, 27, 24],⟨areaIndex (2,5,8),true,(80767/250000)⟩⟩, .regular ⟨.polynomial 0,[84, 81, 13],⟨areaIndex (3,4,5),true,(41657/125000)⟩⟩,
   .regular ⟨.polynomial 42,[33, 20, 75],⟨areaIndex (3,5,9),true,(34861/100000)⟩⟩, .regular ⟨.polynomial 43,[63, 15, 77],⟨areaIndex (5,8,9),false,(37801/62500)⟩⟩,
   .regular ⟨.polynomial 2,[123, 12, 10, 13, 75],⟨areaIndex (0,1,9),true,(473/4000)⟩⟩, .regular ⟨.polynomial 44,[124, 41, 8, 103, 74],⟨areaIndex (1,2,4),true,(93789/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[73, 35, 114, 42, 13],⟨areaIndex (0,2,4),false,(410009/500000)⟩⟩, .regular ⟨.polynomial 46,[50, 81, 15, 83, 21],⟨areaIndex (0,4,8),true,(70099/500000)⟩⟩,
   .regular ⟨.polynomial 47,[33, 82, 15, 84, 22],⟨areaIndex (4,5,8),true,(37737/250000)⟩⟩, .regular ⟨.polynomial 48,[124, 16, 117, 61, 38],⟨areaIndex (0,5,9),true,(13683/125000)⟩⟩,
   .regular ⟨.polynomial 6,[5, 46, 18, 108, 75],⟨areaIndex (0,2,9),true,(117979/1000000)⟩⟩, .regular ⟨.polynomial 7,[0, 18, 1, 47, 78],⟨areaIndex (2,5,9),true,(34607/250000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(34607/250000)⟩, ⟨areaIndex (0,2,9),true,(117979/1000000)⟩, ⟨areaIndex (0,5,9),true,(13683/125000)⟩,
   ⟨areaIndex (4,5,8),true,(37737/250000)⟩, ⟨areaIndex (0,4,8),true,(70099/500000)⟩, ⟨areaIndex (0,2,4),false,(410009/500000)⟩,
   ⟨areaIndex (1,2,4),true,(93789/1000000)⟩, ⟨areaIndex (0,1,9),true,(473/4000)⟩, ⟨areaIndex (5,8,9),false,(37801/62500)⟩,
   ⟨areaIndex (3,5,9),true,(34861/100000)⟩, ⟨areaIndex (3,4,5),true,(41657/125000)⟩, ⟨areaIndex (2,5,8),true,(80767/250000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 8,[20, 85, 2, 45, 72],⟨areaIndex (0,7,9),true,(22929/200000)⟩⟩, .regular ⟨.polynomial 49,[14, 119, 11, 23, 13, 122, 43],⟨areaIndex (0,4,7),true,(148739/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[21, 114, 2, 110, 50, 107, 43],⟨areaIndex (1,7,9),true,(39527/250000)⟩⟩, .regular ⟨.polynomial 50,[46, 51, 88, 16, 12, 103, 44],⟨areaIndex (3,7,9),true,(17969/125000)⟩⟩,
   .regular ⟨.polynomial 11,[111, 13, 90, 113, 55, 96, 78],⟨areaIndex (1,8,9),true,(88031/500000)⟩⟩, .regular ⟨.polynomial 12,[104, 14, 91, 108, 53, 97, 79],⟨areaIndex (2,8,9),true,(88031/500000)⟩⟩,
   .regular ⟨.polynomial 13,[94, 15, 92, 49, 51, 98, 80],⟨areaIndex (7,8,9),true,(1207/10000)⟩⟩, .regular ⟨.polynomial 14,[127, 3, 26, 128, 9, 103, 86],⟨areaIndex (3,5,7),true,(1962/15625)⟩⟩,
   .regular ⟨.polynomial 51,[139, 53, 118, 6, 9, 116, 35],⟨areaIndex (0,1,9),true,(66637/500000)⟩⟩, .regular ⟨.polynomial 52,[112, 95, 101, 57, 20, 103, 81],⟨areaIndex (2,3,8),true,(118867/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[28, 95, 61, 128, 1, 47, 89],⟨areaIndex (1,5,7),true,(51613/500000)⟩⟩, .regular ⟨.polynomial 54,[26, 96, 59, 129, 12, 48, 90],⟨areaIndex (2,5,7),true,(99733/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(99733/1000000)⟩, ⟨areaIndex (1,5,7),true,(51613/500000)⟩, ⟨areaIndex (2,3,8),true,(118867/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(66637/500000)⟩, ⟨areaIndex (3,5,7),true,(1962/15625)⟩, ⟨areaIndex (7,8,9),true,(1207/10000)⟩,
   ⟨areaIndex (2,8,9),true,(88031/500000)⟩, ⟨areaIndex (1,8,9),true,(88031/500000)⟩, ⟨areaIndex (3,7,9),true,(17969/125000)⟩,
   ⟨areaIndex (1,7,9),true,(39527/250000)⟩, ⟨areaIndex (0,4,7),true,(148739/1000000)⟩, ⟨areaIndex (0,7,9),true,(22929/200000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 55,[100, 14, 41, 31, 16, 97, 20],⟨areaIndex (0,4,7),true,(157951/1000000)⟩⟩, .regular ⟨.polynomial 20,[120, 8, 99],⟨areaIndex (1,4,9),true,(181031/500000)⟩⟩,
   .regular ⟨.polynomial 21,[4, 113, 109],⟨areaIndex (2,3,4),true,(304867/1000000)⟩⟩, .regular ⟨.polynomial 22,[115, 3, 52],⟨areaIndex (2,4,5),true,(385051/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[115, 10, 102],⟨areaIndex (2,4,9),true,(181031/500000)⟩⟩, .regular ⟨.polynomial 24,[112, 109, 20],⟨areaIndex (3,4,5),true,(84237/250000)⟩⟩,
   .regular ⟨.polynomial 25,[10, 14, 103],⟨areaIndex (3,5,9),true,(4529/12500)⟩⟩, .regular ⟨.polynomial 56,[22, 91, 105],⟨areaIndex (5,8,9),false,(150281/250000)⟩⟩,
   .regular ⟨.polynomial 26,[108, 106, 13],⟨areaIndex (4,7,9),true,(3067/10000)⟩⟩, .regular ⟨.polynomial 27,[57, 106, 14],⟨areaIndex (5,8,9),true,(330067/1000000)⟩⟩,
   .support 57 ⟨areaIndex (3,4,7), areaIndex (2,3,4), areaIndex (2,4,7), (1023/1000)⟩ [118, 62] ⟨areaIndex (2,4,7),true,(48671/500000)⟩, .regular ⟨.polynomial 29,[5],⟨areaIndex (2,3,5),false,(165763/250000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(165763/250000)⟩, ⟨areaIndex (2,4,7),true,(48671/500000)⟩, ⟨areaIndex (5,8,9),true,(330067/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(3067/10000)⟩, ⟨areaIndex (5,8,9),false,(150281/250000)⟩, ⟨areaIndex (3,5,9),true,(4529/12500)⟩,
   ⟨areaIndex (3,4,5),true,(84237/250000)⟩, ⟨areaIndex (2,4,9),true,(181031/500000)⟩, ⟨areaIndex (2,4,5),true,(385051/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(304867/1000000)⟩, ⟨areaIndex (1,4,9),true,(181031/500000)⟩, ⟨areaIndex (0,4,7),true,(157951/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 30,[9],⟨areaIndex (2,4,5),false,(695133/1000000)⟩⟩, .regular ⟨.polynomial 30,[9],⟨areaIndex (2,3,4),false,(614949/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,3, false⟩,[110, 134, 13, 59, 42, 140, 11],⟨areaIndex (2,3,7),true,(154693/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,8, false⟩,[111, 135, 14, 60, 41, 138, 126],⟨areaIndex (2,7,8),true,(60103/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,4,5, false⟩,[108, 24, 27, 149, 148, 10, 47],⟨areaIndex (4,5,7),true,(202163/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,5,8, true⟩,[109, 25, 28, 150, 146, 121, 7],⟨areaIndex (5,7,8),true,(121009/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[109, 9, 29, 17, 161, 36, 140],⟨areaIndex (1,2,7),true,(46551/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,2,5, false⟩,[5, 126, 130, 21, 7, 6],⟨areaIndex (2,5,8),false,(117031/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,1,7, true⟩,[107, 118, 26, 131, 1, 140, 29],⟨areaIndex (1,7,8),true,(50357/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[1, 3, 5, 21, 135, 14, 123],⟨areaIndex (3,7,9),true,(5933/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[108, 37, 126, 129, 155, 21, 152],⟨areaIndex (0,7,8),true,(51671/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,4,9, false⟩,[107, 120, 14, 6, 107],⟨areaIndex (4,7,9),false,(549909/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (4,7,9),false,(549909/1000000)⟩, ⟨areaIndex (0,7,8),true,(51671/500000)⟩, ⟨areaIndex (3,7,9),true,(5933/40000)⟩,
   ⟨areaIndex (1,7,8),true,(50357/500000)⟩, ⟨areaIndex (2,5,8),false,(117031/200000)⟩, ⟨areaIndex (1,2,7),true,(46551/500000)⟩,
   ⟨areaIndex (5,7,8),true,(121009/1000000)⟩, ⟨areaIndex (4,5,7),true,(202163/1000000)⟩, ⟨areaIndex (2,7,8),true,(60103/500000)⟩,
   ⟨areaIndex (2,3,7),true,(154693/1000000)⟩, ⟨areaIndex (2,3,4),false,(614949/1000000)⟩, ⟨areaIndex (2,4,5),false,(695133/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,9), 8,1,2, false⟩,[108, 14, 122, 39, 42, 149, 146],⟨areaIndex (1,2,8),true,(23327/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,0,4, true⟩,[1, 30, 123, 125, 24, 57],⟨areaIndex (0,4,8),true,(145233/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,7,9), 8,0,5, true⟩,[2, 31, 124, 126, 158, 156, 40],⟨areaIndex (0,5,8),true,(11973/125000)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,4,5, false⟩,[3, 32, 125, 127, 10, 58],⟨areaIndex (4,5,8),true,(31063/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,8), 7,0,1, false⟩,[20, 33, 125, 10, 169, 57, 31],⟨areaIndex (0,1,7),true,(27267/200000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,8), 7,0,2, false⟩,[21, 34, 126, 11, 168, 55, 42],⟨areaIndex (0,2,7),true,(67923/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,8), 7,2,4, true⟩,[22, 35, 127, 12, 17, 141, 25],⟨areaIndex (2,4,7),false,(360383/1000000)⟩⟩, .regular ⟨.polynomial 32,[8, 131],⟨areaIndex (0,4,9),true,(87899/125000)⟩⟩,
   .regular ⟨.polynomial 33,[132, 14],⟨areaIndex (4,5,9),true,(720859/1000000)⟩⟩, .regular ⟨.polynomial 34,[4, 32, 153],⟨areaIndex (0,1,4),true,(193643/500000)⟩⟩,
   .regular ⟨.polynomial 35,[5, 11, 13],⟨areaIndex (0,1,8),true,(340391/1000000)⟩⟩, .regular ⟨.polynomial 36,[5, 168, 20],⟨areaIndex (0,2,3),true,(383539/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(383539/1000000)⟩, ⟨areaIndex (0,1,8),true,(340391/1000000)⟩, ⟨areaIndex (0,1,4),true,(193643/500000)⟩,
   ⟨areaIndex (4,5,9),true,(720859/1000000)⟩, ⟨areaIndex (0,4,9),true,(87899/125000)⟩, ⟨areaIndex (2,4,7),false,(360383/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(67923/500000)⟩, ⟨areaIndex (0,1,7),true,(27267/200000)⟩, ⟨areaIndex (4,5,8),true,(31063/200000)⟩,
   ⟨areaIndex (0,5,8),true,(11973/125000)⟩, ⟨areaIndex (0,4,8),true,(145233/1000000)⟩, ⟨areaIndex (1,2,8),true,(23327/250000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 37,[6, 35, 25],⟨areaIndex (0,2,4),true,(391139/1000000)⟩⟩, .regular ⟨.polynomial 38,[7, 14, 21],⟨areaIndex (0,2,8),true,(179697/500000)⟩⟩,
   .regular ⟨.polynomial 58,[129, 12, 136],⟨areaIndex (0,8,9),false,(40119/62500)⟩⟩, .regular ⟨.polynomial 59,[159, 40, 22],⟨areaIndex (1,4,5),true,(398389/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[29, 40, 23],⟨areaIndex (2,4,5),true,(199619/500000)⟩⟩, .regular ⟨.polynomial 41,[41, 25, 23],⟨areaIndex (2,5,8),true,(85237/250000)⟩⟩,
   .regular ⟨.polynomial 0,[149, 146, 14],⟨areaIndex (3,4,5),true,(68263/200000)⟩⟩, .regular ⟨.polynomial 42,[47, 21, 140],⟨areaIndex (3,5,9),true,(366893/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[187, 12, 10, 57, 61],⟨areaIndex (0,1,9),true,(13547/100000)⟩⟩, .regular ⟨.polynomial 44,[188, 40, 8, 167, 138],⟨areaIndex (1,2,4),true,(100933/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[137, 33, 178, 41, 13],⟨areaIndex (0,2,4),false,(802017/1000000)⟩⟩, .regular ⟨.polynomial 46,[46, 145, 15, 147, 23],⟨areaIndex (0,4,8),true,(29127/200000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(29127/200000)⟩, ⟨areaIndex (0,2,4),false,(802017/1000000)⟩, ⟨areaIndex (1,2,4),true,(100933/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(13547/100000)⟩, ⟨areaIndex (3,5,9),true,(366893/1000000)⟩, ⟨areaIndex (3,4,5),true,(68263/200000)⟩,
   ⟨areaIndex (2,5,8),true,(85237/250000)⟩, ⟨areaIndex (2,4,5),true,(199619/500000)⟩, ⟨areaIndex (1,4,5),true,(398389/1000000)⟩,
   ⟨areaIndex (0,8,9),false,(40119/62500)⟩, ⟨areaIndex (0,2,8),true,(179697/500000)⟩, ⟨areaIndex (0,2,4),true,(391139/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 47,[31, 146, 15, 148, 24],⟨areaIndex (4,5,8),true,(1561/10000)⟩⟩, .regular ⟨.polynomial 60,[188, 6, 181, 164, 36],⟨areaIndex (0,3,5),true,(50657/500000)⟩⟩,
   .regular ⟨.polynomial 48,[189, 17, 182, 62, 37],⟨areaIndex (0,5,9),true,(114961/1000000)⟩⟩, .regular ⟨.polynomial 6,[6, 46, 19, 173, 140],⟨areaIndex (0,2,9),true,(127971/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[0, 19, 1, 47, 143],⟨areaIndex (2,5,9),true,(152103/1000000)⟩⟩, .regular ⟨.polynomial 8,[21, 150, 2, 44, 137],⟨areaIndex (0,7,9),true,(29777/250000)⟩⟩,
   .regular ⟨.polynomial 61,[14, 2, 21, 197, 52, 193, 7],⟨areaIndex (1,5,9),true,(9457/50000)⟩⟩, .regular ⟨.polynomial 49,[52, 185, 12, 25, 14, 188, 43],⟨areaIndex (0,4,7),true,(84343/500000)⟩⟩,
   .regular ⟨.polynomial 62,[153, 21, 65, 29, 1, 33, 17],⟨areaIndex (1,5,7),true,(103359/1000000)⟩⟩, .regular ⟨.polynomial 10,[24, 38, 4, 177, 52, 0, 44],⟨areaIndex (1,7,9),true,(170731/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[62, 53, 155, 55, 14, 47, 45],⟨areaIndex (3,7,9),true,(157567/1000000)⟩⟩, .regular ⟨.polynomial 11,[178, 15, 157, 180, 57, 163, 145],⟨areaIndex (1,8,9),true,(182313/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(182313/1000000)⟩, ⟨areaIndex (3,7,9),true,(157567/1000000)⟩, ⟨areaIndex (1,7,9),true,(170731/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(103359/1000000)⟩, ⟨areaIndex (0,4,7),true,(84343/500000)⟩, ⟨areaIndex (1,5,9),true,(9457/50000)⟩,
   ⟨areaIndex (0,7,9),true,(29777/250000)⟩, ⟨areaIndex (2,5,9),true,(152103/1000000)⟩, ⟨areaIndex (0,2,9),true,(127971/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(114961/1000000)⟩, ⟨areaIndex (0,3,5),true,(50657/500000)⟩, ⟨areaIndex (4,5,8),true,(1561/10000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 12,[171, 16, 158, 175, 55, 164, 146],⟨areaIndex (2,8,9),true,(182313/1000000)⟩⟩, .regular ⟨.polynomial 13,[161, 17, 159, 65, 52, 165, 147],⟨areaIndex (7,8,9),true,(15907/125000)⟩⟩,
   .regular ⟨.polynomial 14,[194, 3, 29, 195, 11, 170, 153],⟨areaIndex (3,5,7),true,(129261/1000000)⟩⟩, .regular ⟨.polynomial 51,[206, 54, 185, 7, 11, 183, 32],⟨areaIndex (0,1,9),true,(155701/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[190, 15, 185, 175, 189, 171, 52],⟨areaIndex (1,4,8),true,(46641/500000)⟩⟩, .regular ⟨.polynomial 64,[53, 156, 15, 60, 204, 171, 32],⟨areaIndex (0,2,3),false,(746673/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[181, 164, 170, 61, 24, 172, 150],⟨areaIndex (2,3,8),true,(123143/1000000)⟩⟩, .regular ⟨.polynomial 53,[33, 164, 65, 197, 3, 50, 158],⟨areaIndex (1,5,7),true,(114943/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[31, 165, 63, 198, 16, 51, 159],⟨areaIndex (2,5,7),true,(108981/1000000)⟩⟩, .regular ⟨.polynomial 65,[21, 160, 167],⟨areaIndex (0,8,9),false,(320751/500000)⟩⟩,
   .regular ⟨.polynomial 20,[5, 10, 168],⟨areaIndex (1,4,9),true,(73719/200000)⟩⟩, .regular ⟨.polynomial 21,[4, 182, 178],⟨areaIndex (2,3,4),true,(309143/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(309143/1000000)⟩, ⟨areaIndex (1,4,9),true,(73719/200000)⟩, ⟨areaIndex (0,8,9),false,(320751/500000)⟩,
   ⟨areaIndex (2,5,7),true,(108981/1000000)⟩, ⟨areaIndex (1,5,7),true,(114943/1000000)⟩, ⟨areaIndex (2,3,8),true,(123143/1000000)⟩,
   ⟨areaIndex (0,2,3),false,(746673/1000000)⟩, ⟨areaIndex (1,4,8),true,(46641/500000)⟩, ⟨areaIndex (0,1,9),true,(155701/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(129261/1000000)⟩, ⟨areaIndex (7,8,9),true,(15907/125000)⟩, ⟨areaIndex (2,8,9),true,(182313/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 22,[61, 3, 55],⟨areaIndex (2,4,5),true,(204243/500000)⟩⟩, .regular ⟨.polynomial 23,[184, 12, 171],⟨areaIndex (2,4,9),true,(368313/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[5, 58, 56],⟨areaIndex (2,5,8),true,(87549/250000)⟩⟩, .regular ⟨.polynomial 24,[182, 179, 26],⟨areaIndex (3,4,5),true,(3421/10000)⟩⟩,
   .regular ⟨.polynomial 25,[13, 17, 173],⟨areaIndex (3,5,9),true,(94957/250000)⟩⟩, .regular ⟨.polynomial 56,[28, 161, 175],⟨areaIndex (5,8,9),false,(148993/250000)⟩⟩,
   .regular ⟨.polynomial 26,[178, 176, 16],⟨areaIndex (4,7,9),true,(39157/125000)⟩⟩, .regular ⟨.polynomial 27,[61, 176, 17],⟨areaIndex (5,8,9),true,(68253/200000)⟩⟩,
   .support 57 ⟨areaIndex (3,4,7), areaIndex (2,3,4), areaIndex (2,4,7), (1023/1000)⟩ [188, 66] ⟨areaIndex (2,4,7),true,(55643/500000)⟩, .regular ⟨.polynomial 29,[5],⟨areaIndex (2,3,5),false,(6579/10000)⟩⟩,
   .regular ⟨.polynomial 30,[10],⟨areaIndex (2,4,5),false,(690857/1000000)⟩⟩, .regular ⟨.polynomial 30,[10],⟨areaIndex (2,3,4),false,(295757/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(295757/500000)⟩, ⟨areaIndex (2,4,5),false,(690857/1000000)⟩, ⟨areaIndex (2,3,5),false,(6579/10000)⟩,
   ⟨areaIndex (2,4,7),true,(55643/500000)⟩, ⟨areaIndex (5,8,9),true,(68253/200000)⟩, ⟨areaIndex (4,7,9),true,(39157/125000)⟩,
   ⟨areaIndex (5,8,9),false,(148993/250000)⟩, ⟨areaIndex (3,5,9),true,(94957/250000)⟩, ⟨areaIndex (3,4,5),true,(3421/10000)⟩,
   ⟨areaIndex (2,5,8),true,(87549/250000)⟩, ⟨areaIndex (2,4,9),true,(368313/1000000)⟩, ⟨areaIndex (2,4,5),true,(204243/500000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 7,2,3, false⟩,[180, 204, 28, 55, 48, 210, 12],⟨areaIndex (2,3,7),true,(160603/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,8, false⟩,[181, 205, 29, 56, 47, 60, 196],⟨areaIndex (2,7,8),true,(122711/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[20, 1, 219, 56, 59, 11, 190],⟨areaIndex (5,7,8),true,(125633/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[178, 8, 33, 31, 230, 41, 209],⟨areaIndex (1,2,7),true,(94073/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,4,5, false⟩,[18, 26, 34, 65, 220, 39, 55],⟨areaIndex (4,5,7),true,(10293/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,1,7, true⟩,[176, 187, 28, 200, 1, 209, 31],⟨areaIndex (1,7,8),true,(102323/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[176, 41, 194, 197, 223, 34, 220],⟨areaIndex (0,7,8),true,(26263/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,4,9, false⟩,[175, 188, 12, 2, 175],⟨areaIndex (4,7,9),false,(136553/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,1,2, false⟩,[176, 12, 190, 43, 46, 217, 214],⟨areaIndex (1,2,8),true,(96203/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,0,5, true⟩,[1, 31, 191, 193, 225, 223, 42],⟨areaIndex (0,5,8),true,(96739/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,7,9), 8,4,5, false⟩,[2, 32, 192, 194, 5, 61],⟨areaIndex (4,5,8),true,(78893/500000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,8), 7,0,1, false⟩,[17, 33, 192, 8, 236, 60, 31],⟨areaIndex (0,1,7),true,(72411/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(72411/500000)⟩, ⟨areaIndex (4,5,8),true,(78893/500000)⟩, ⟨areaIndex (0,5,8),true,(96739/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(96203/1000000)⟩, ⟨areaIndex (4,7,9),false,(136553/250000)⟩, ⟨areaIndex (0,7,8),true,(26263/250000)⟩,
   ⟨areaIndex (1,7,8),true,(102323/1000000)⟩, ⟨areaIndex (4,5,7),true,(10293/50000)⟩, ⟨areaIndex (1,2,7),true,(94073/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(125633/1000000)⟩, ⟨areaIndex (2,7,8),true,(122711/1000000)⟩, ⟨areaIndex (2,3,7),true,(160603/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(5,9,8), 7,0,2, false⟩,[18, 34, 193, 9, 235, 58, 44],⟨areaIndex (0,2,7),true,(70971/500000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,8), 7,2,4, true⟩,[19, 35, 194, 10, 14, 208, 23],⟨areaIndex (2,4,7),false,(172631/500000)⟩⟩,
   .regular ⟨.polynomial 32,[7, 198],⟨areaIndex (0,4,9),true,(352451/500000)⟩⟩, .regular ⟨.polynomial 33,[199, 12],⟨areaIndex (4,5,9),true,(725483/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[4, 44, 220],⟨areaIndex (0,1,4),true,(101627/250000)⟩⟩, .regular ⟨.polynomial 35,[5, 10, 11],⟨areaIndex (0,1,8),true,(352197/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[5, 235, 17],⟨areaIndex (0,2,3),true,(79109/200000)⟩⟩, .regular ⟨.polynomial 37,[6, 47, 22],⟨areaIndex (0,2,4),true,(210957/500000)⟩⟩,
   .regular ⟨.polynomial 38,[7, 13, 18],⟨areaIndex (0,2,8),true,(73941/200000)⟩⟩, .regular ⟨.polynomial 40,[24, 36, 16],⟨areaIndex (2,4,5),true,(426127/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[37, 20, 19],⟨areaIndex (2,5,8),true,(14293/40000)⟩⟩, .regular ⟨.polynomial 0,[214, 211, 12],⟨areaIndex (3,4,5),true,(171893/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (3,4,5),true,(171893/500000)⟩, ⟨areaIndex (2,5,8),true,(14293/40000)⟩, ⟨areaIndex (2,4,5),true,(426127/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(73941/200000)⟩, ⟨areaIndex (0,2,4),true,(210957/500000)⟩, ⟨areaIndex (0,2,3),true,(79109/200000)⟩,
   ⟨areaIndex (0,1,8),true,(352197/1000000)⟩, ⟨areaIndex (0,1,4),true,(101627/250000)⟩, ⟨areaIndex (4,5,9),true,(725483/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(352451/500000)⟩, ⟨areaIndex (2,4,7),false,(172631/500000)⟩, ⟨areaIndex (0,2,7),true,(70971/500000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 67,[21, 205, 46],⟨areaIndex (5,8,9),true,(345889/1000000)⟩⟩, .regular ⟨.polynomial 44,[252, 35, 5, 231, 202],⟨areaIndex (1,2,4),true,(52947/500000)⟩⟩,
   .regular ⟨.polynomial 46,[54, 208, 11, 210, 18],⟨areaIndex (0,4,8),true,(7437/50000)⟩⟩, .regular ⟨.polynomial 47,[22, 209, 11, 211, 19],⟨areaIndex (4,5,8),true,(158573/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[251, 4, 244, 227, 29],⟨areaIndex (0,3,5),true,(51137/500000)⟩⟩, .regular ⟨.polynomial 48,[252, 13, 245, 60, 30],⟨areaIndex (0,5,9),true,(14767/125000)⟩⟩,
   .regular ⟨.polynomial 6,[50, 40, 15, 236, 203],⟨areaIndex (0,2,9),true,(34357/250000)⟩⟩, .regular ⟨.polynomial 7,[0, 15, 1, 41, 206],⟨areaIndex (2,5,9),true,(40679/250000)⟩⟩,
   .regular ⟨.polynomial 49,[44, 246, 8, 19, 10, 249, 34],⟨areaIndex (0,4,7),true,(44527/250000)⟩⟩, .regular ⟨.polynomial 10,[17, 29, 1, 237, 43, 49, 34],⟨areaIndex (1,7,9),true,(181971/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[248, 44, 215, 14, 4, 37, 35],⟨areaIndex (0,7,9),true,(62703/500000)⟩⟩, .regular ⟨.polynomial 50,[56, 45, 216, 47, 42, 38, 36],⟨areaIndex (3,7,9),true,(171711/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(171711/1000000)⟩, ⟨areaIndex (0,7,9),true,(62703/500000)⟩, ⟨areaIndex (1,7,9),true,(181971/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(44527/250000)⟩, ⟨areaIndex (2,5,9),true,(40679/250000)⟩, ⟨areaIndex (0,2,9),true,(34357/250000)⟩,
   ⟨areaIndex (0,5,9),true,(14767/125000)⟩, ⟨areaIndex (0,3,5),true,(51137/500000)⟩, ⟨areaIndex (4,5,8),true,(158573/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(7437/50000)⟩, ⟨areaIndex (1,2,4),true,(52947/500000)⟩, ⟨areaIndex (5,8,9),true,(345889/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 69,[33, 46, 11, 39, 217, 231, 37],⟨areaIndex (7,8,9),true,(67607/500000)⟩⟩, .regular ⟨.polynomial 11,[56, 44, 219, 242, 50, 225, 207],⟨areaIndex (1,8,9),true,(185597/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[233, 45, 220, 237, 48, 226, 208],⟨areaIndex (2,8,9),true,(23171/125000)⟩⟩, .regular ⟨.polynomial 14,[255, 3, 23, 256, 9, 231, 214],⟨areaIndex (3,5,7),true,(529/4000)⟩⟩,
   .regular ⟨.polynomial 51,[267, 45, 246, 7, 9, 244, 26],⟨areaIndex (0,1,9),true,(169371/1000000)⟩⟩, .regular ⟨.polynomial 63,[251, 13, 246, 236, 250, 232, 43],⟨areaIndex (1,4,8),true,(47181/500000)⟩⟩,
   .regular ⟨.polynomial 64,[44, 217, 13, 52, 265, 232, 26],⟨areaIndex (0,2,3),false,(734303/1000000)⟩⟩, .regular ⟨.polynomial 52,[242, 225, 231, 53, 20, 233, 211],⟨areaIndex (2,3,8),true,(125633/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[27, 225, 57, 258, 3, 39, 219],⟨areaIndex (1,5,7),true,(30379/250000)⟩⟩, .regular ⟨.polynomial 54,[25, 226, 55, 259, 14, 40, 220],⟨areaIndex (2,5,7),true,(115643/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[19, 221, 228],⟨areaIndex (0,8,9),false,(638397/1000000)⟩⟩, .regular ⟨.polynomial 20,[5, 9, 229],⟨areaIndex (1,4,9),true,(372959/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(372959/1000000)⟩, ⟨areaIndex (0,8,9),false,(638397/1000000)⟩, ⟨areaIndex (2,5,7),true,(115643/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(30379/250000)⟩, ⟨areaIndex (2,3,8),true,(125633/1000000)⟩, ⟨areaIndex (0,2,3),false,(734303/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(47181/500000)⟩, ⟨areaIndex (0,1,9),true,(169371/1000000)⟩, ⟨areaIndex (3,5,7),true,(529/4000)⟩,
   ⟨areaIndex (2,8,9),true,(23171/125000)⟩, ⟨areaIndex (1,8,9),true,(185597/1000000)⟩, ⟨areaIndex (7,8,9),true,(67607/500000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 21,[4, 243, 239],⟨areaIndex (2,3,4),true,(311633/1000000)⟩⟩, .regular ⟨.polynomial 22,[52, 3, 44],⟨areaIndex (2,4,5),true,(432789/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[245, 11, 232],⟨areaIndex (2,4,9),true,(46421/125000)⟩⟩, .regular ⟨.polynomial 66,[5, 49, 48],⟨areaIndex (2,5,8),true,(363987/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[243, 240, 24],⟨areaIndex (3,4,5),true,(344573/1000000)⟩⟩, .regular ⟨.polynomial 25,[13, 17, 234],⟨areaIndex (3,5,9),true,(396961/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[26, 222, 236],⟨areaIndex (5,8,9),false,(593499/1000000)⟩⟩, .regular ⟨.polynomial 26,[239, 237, 18],⟨areaIndex (4,7,9),true,(160607/500000)⟩⟩,
   .regular ⟨.polynomial 27,[53, 237, 19],⟨areaIndex (5,8,9),true,(353847/1000000)⟩⟩, .support 57 ⟨areaIndex (3,4,7), areaIndex (2,3,4), areaIndex (2,4,7), (1023/1000)⟩ [249, 57] ⟨areaIndex (2,4,7),true,(58839/500000)⟩,
   .regular ⟨.polynomial 29,[5],⟨areaIndex (2,3,5),false,(655427/1000000)⟩⟩, .regular ⟨.polynomial 30,[10],⟨areaIndex (2,4,5),false,(688367/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(688367/1000000)⟩, ⟨areaIndex (2,3,5),false,(655427/1000000)⟩, ⟨areaIndex (2,4,7),true,(58839/500000)⟩,
   ⟨areaIndex (5,8,9),true,(353847/1000000)⟩, ⟨areaIndex (4,7,9),true,(160607/500000)⟩, ⟨areaIndex (5,8,9),false,(593499/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(396961/1000000)⟩, ⟨areaIndex (3,4,5),true,(344573/1000000)⟩, ⟨areaIndex (2,5,8),true,(363987/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(46421/125000)⟩, ⟨areaIndex (2,4,5),true,(432789/1000000)⟩, ⟨areaIndex (2,3,4),true,(311633/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 30,[10],⟨areaIndex (2,3,4),false,(567211/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,3, false⟩,[241, 265, 28, 49, 42, 271, 12],⟨areaIndex (2,3,7),true,(82283/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,8, false⟩,[242, 266, 29, 50, 41, 53, 257],⟨areaIndex (2,7,8),true,(124479/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[20, 1, 280, 50, 53, 11, 251],⟨areaIndex (5,7,8),true,(64079/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[239, 8, 29, 31, 291, 38, 270],⟨areaIndex (1,2,7),true,(94837/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,4,5, false⟩,[18, 28, 30, 58, 281, 37, 49],⟨areaIndex (4,5,7),true,(209959/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,1,7, true⟩,[237, 248, 27, 261, 1, 270, 32],⟨areaIndex (1,7,8),true,(103743/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[237, 39, 255, 258, 284, 34, 281],⟨areaIndex (0,7,8),true,(13319/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,4,5, true⟩,[236, 249, 12, 2, 236],⟨areaIndex (4,5,7),false,(215429/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,4,9, false⟩,[237, 250, 13, 3, 237],⟨areaIndex (4,7,9),false,(542113/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,1,2, false⟩,[238, 13, 252, 42, 44, 279, 276],⟨areaIndex (1,2,8),true,(49199/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,0,5, true⟩,[1, 34, 253, 255, 287, 285, 41],⟨areaIndex (0,5,8),true,(3041/31250)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(3041/31250)⟩, ⟨areaIndex (1,2,8),true,(49199/500000)⟩, ⟨areaIndex (4,7,9),false,(542113/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(215429/500000)⟩, ⟨areaIndex (0,7,8),true,(13319/125000)⟩, ⟨areaIndex (1,7,8),true,(103743/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(209959/1000000)⟩, ⟨areaIndex (1,2,7),true,(94837/1000000)⟩, ⟨areaIndex (5,7,8),true,(64079/500000)⟩,
   ⟨areaIndex (2,7,8),true,(124479/1000000)⟩, ⟨areaIndex (2,3,7),true,(82283/500000)⟩, ⟨areaIndex (2,3,4),false,(567211/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(4,7,9), 8,4,5, false⟩,[2, 35, 254, 256, 6, 56],⟨areaIndex (4,5,8),true,(6419/40000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,8), 7,0,1, false⟩,[18, 36, 254, 9, 298, 55, 32],⟨areaIndex (0,1,7),true,(75053/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,8), 7,0,2, false⟩,[19, 37, 255, 10, 297, 53, 43],⟨areaIndex (0,2,7),true,(4561/31250)⟩⟩, .regular ⟨.barycentric ⟨(5,9,8), 7,2,4, true⟩,[20, 38, 256, 11, 15, 270, 24],⟨areaIndex (2,4,7),false,(168547/500000)⟩⟩,
   .regular ⟨.polynomial 32,[8, 260],⟨areaIndex (0,4,9),true,(353201/500000)⟩⟩, .regular ⟨.polynomial 33,[261, 13],⟨areaIndex (4,5,9),true,(91001/125000)⟩⟩,
   .regular ⟨.polynomial 34,[4, 45, 282],⟨areaIndex (0,1,4),true,(210607/500000)⟩⟩, .regular ⟨.polynomial 35,[5, 11, 12],⟨areaIndex (0,1,8),true,(360401/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[5, 297, 18],⟨areaIndex (0,2,3),true,(201759/500000)⟩⟩, .regular ⟨.polynomial 37,[6, 48, 23],⟨areaIndex (0,2,4),true,(220869/500000)⟩⟩,
   .regular ⟨.polynomial 38,[7, 14, 19],⟨areaIndex (0,2,8),true,(376983/1000000)⟩⟩, .regular ⟨.polynomial 40,[25, 37, 17],⟨areaIndex (2,4,5),true,(5541/12500)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(5541/12500)⟩, ⟨areaIndex (0,2,8),true,(376983/1000000)⟩, ⟨areaIndex (0,2,4),true,(220869/500000)⟩,
   ⟨areaIndex (0,2,3),true,(201759/500000)⟩, ⟨areaIndex (0,1,8),true,(360401/1000000)⟩, ⟨areaIndex (0,1,4),true,(210607/500000)⟩,
   ⟨areaIndex (4,5,9),true,(91001/125000)⟩, ⟨areaIndex (0,4,9),true,(353201/500000)⟩, ⟨areaIndex (2,4,7),false,(168547/500000)⟩,
   ⟨areaIndex (0,2,7),true,(4561/31250)⟩, ⟨areaIndex (0,1,7),true,(75053/500000)⟩, ⟨areaIndex (4,5,8),true,(6419/40000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 41,[38, 21, 20],⟨areaIndex (2,5,8),true,(9207/25000)⟩⟩, .regular ⟨.polynomial 0,[276, 273, 12],⟨areaIndex (3,4,5),true,(13859/40000)⟩⟩,
   .regular ⟨.polynomial 67,[22, 267, 49],⟨areaIndex (5,8,9),true,(89093/250000)⟩⟩, .regular ⟨.polynomial 44,[314, 36, 5, 293, 264],⟨areaIndex (1,2,4),true,(681/6250)⟩⟩,
   .regular ⟨.polynomial 46,[55, 270, 11, 272, 18],⟨areaIndex (0,4,8),true,(75869/500000)⟩⟩, .regular ⟨.polynomial 47,[23, 271, 11, 273, 19],⟨areaIndex (4,5,8),true,(160909/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[313, 12, 306, 58, 30],⟨areaIndex (0,5,9),true,(60169/500000)⟩⟩, .regular ⟨.polynomial 70,[307, 51, 305, 5, 22],⟨areaIndex (0,3,5),true,(25833/250000)⟩⟩,
   .regular ⟨.polynomial 6,[51, 41, 15, 298, 265],⟨areaIndex (0,2,9),true,(8987/62500)⟩⟩, .regular ⟨.polynomial 7,[0, 15, 2, 42, 268],⟨areaIndex (2,5,9),true,(169713/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[45, 308, 8, 19, 10, 311, 35],⟨areaIndex (0,4,7),true,(18427/100000)⟩⟩, .regular ⟨.polynomial 71,[46, 50, 9, 30, 294, 299, 35],⟨areaIndex (1,3,7),true,(158943/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(158943/1000000)⟩, ⟨areaIndex (0,4,7),true,(18427/100000)⟩, ⟨areaIndex (2,5,9),true,(169713/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(8987/62500)⟩, ⟨areaIndex (0,3,5),true,(25833/250000)⟩, ⟨areaIndex (0,5,9),true,(60169/500000)⟩,
   ⟨areaIndex (4,5,8),true,(160909/1000000)⟩, ⟨areaIndex (0,4,8),true,(75869/500000)⟩, ⟨areaIndex (1,2,4),true,(681/6250)⟩,
   ⟨areaIndex (5,8,9),true,(89093/250000)⟩, ⟨areaIndex (3,4,5),true,(13859/40000)⟩, ⟨areaIndex (2,5,8),true,(9207/25000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 10,[18, 31, 2, 300, 45, 51, 36],⟨areaIndex (1,7,9),true,(188783/1000000)⟩⟩, .regular ⟨.polynomial 68,[311, 46, 278, 15, 6, 39, 37],⟨areaIndex (0,7,9),true,(16303/125000)⟩⟩,
   .regular ⟨.polynomial 50,[58, 47, 279, 49, 44, 40, 38],⟨areaIndex (3,7,9),true,(181311/1000000)⟩⟩, .regular ⟨.polynomial 69,[35, 48, 12, 41, 280, 294, 39],⟨areaIndex (7,8,9),true,(142627/1000000)⟩⟩,
   .regular ⟨.polynomial 72,[29, 46, 61, 305, 306, 288, 41],⟨areaIndex (1,8,9),true,(95217/500000)⟩⟩, .regular ⟨.polynomial 12,[296, 47, 283, 300, 50, 289, 271],⟨areaIndex (2,8,9),true,(188583/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[318, 3, 24, 319, 11, 294, 277],⟨areaIndex (3,5,7),true,(13423/100000)⟩⟩, .regular ⟨.polynomial 51,[330, 47, 309, 8, 10, 307, 27],⟨areaIndex (0,1,9),true,(179127/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[314, 14, 309, 299, 313, 295, 45],⟨areaIndex (1,4,8),true,(95049/1000000)⟩⟩, .regular ⟨.polynomial 64,[46, 280, 13, 54, 328, 295, 27],⟨areaIndex (0,2,3),false,(363899/500000)⟩⟩,
   .regular ⟨.polynomial 52,[305, 288, 294, 55, 21, 296, 274],⟨areaIndex (2,3,8),true,(5087/40000)⟩⟩, .regular ⟨.polynomial 53,[28, 288, 59, 321, 3, 41, 282],⟨areaIndex (1,5,7),true,(126647/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(126647/1000000)⟩, ⟨areaIndex (2,3,8),true,(5087/40000)⟩, ⟨areaIndex (0,2,3),false,(363899/500000)⟩,
   ⟨areaIndex (1,4,8),true,(95049/1000000)⟩, ⟨areaIndex (0,1,9),true,(179127/1000000)⟩, ⟨areaIndex (3,5,7),true,(13423/100000)⟩,
   ⟨areaIndex (2,8,9),true,(188583/1000000)⟩, ⟨areaIndex (1,8,9),true,(95217/500000)⟩, ⟨areaIndex (7,8,9),true,(142627/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(181311/1000000)⟩, ⟨areaIndex (0,7,9),true,(16303/125000)⟩, ⟨areaIndex (1,7,9),true,(188783/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 54,[26, 289, 57, 322, 15, 42, 283],⟨areaIndex (2,5,7),true,(120219/1000000)⟩⟩, .regular ⟨.polynomial 65,[20, 284, 291],⟨areaIndex (0,8,9),false,(635399/1000000)⟩⟩,
   .regular ⟨.polynomial 73,[42, 12, 10],⟨areaIndex (0,8,9),true,(379603/1000000)⟩⟩, .regular ⟨.polynomial 74,[15, 3, 8],⟨areaIndex (1,3,5),true,(20991/50000)⟩⟩,
   .regular ⟨.polynomial 20,[7, 11, 294],⟨areaIndex (1,4,9),true,(378483/1000000)⟩⟩, .regular ⟨.polynomial 21,[6, 308, 304],⟨areaIndex (2,3,4),true,(12527/40000)⟩⟩,
   .regular ⟨.polynomial 75,[52, 5, 11],⟨areaIndex (2,3,5),true,(83803/200000)⟩⟩, .regular ⟨.polynomial 22,[57, 6, 49],⟨areaIndex (2,4,5),true,(27991/62500)⟩⟩,
   .regular ⟨.polynomial 23,[311, 14, 298],⟨areaIndex (2,4,9),true,(374583/1000000)⟩⟩, .regular ⟨.polynomial 66,[8, 54, 53],⟨areaIndex (2,5,8),true,(46607/125000)⟩⟩,
   .regular ⟨.polynomial 24,[309, 306, 28],⟨areaIndex (3,4,5),true,(346909/1000000)⟩⟩, .regular ⟨.polynomial 25,[16, 20, 300],⟨areaIndex (3,5,9),true,(408541/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(408541/1000000)⟩, ⟨areaIndex (3,4,5),true,(346909/1000000)⟩, ⟨areaIndex (2,5,8),true,(46607/125000)⟩,
   ⟨areaIndex (2,4,9),true,(374583/1000000)⟩, ⟨areaIndex (2,4,5),true,(27991/62500)⟩, ⟨areaIndex (2,3,5),true,(83803/200000)⟩,
   ⟨areaIndex (2,3,4),true,(12527/40000)⟩, ⟨areaIndex (1,4,9),true,(378483/1000000)⟩, ⟨areaIndex (1,3,5),true,(20991/50000)⟩,
   ⟨areaIndex (0,8,9),true,(379603/1000000)⟩, ⟨areaIndex (0,8,9),false,(635399/1000000)⟩, ⟨areaIndex (2,5,7),true,(120219/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 56,[30, 288, 302],⟨areaIndex (5,8,9),false,(591163/1000000)⟩⟩, .regular ⟨.polynomial 26,[305, 303, 21],⟨areaIndex (4,7,9),true,(328627/1000000)⟩⟩,
   .support 57 ⟨areaIndex (3,4,7), areaIndex (2,3,4), areaIndex (2,4,7), (1023/1000)⟩ [314, 61] ⟨areaIndex (2,4,7),true,(62153/500000)⟩, .regular ⟨.polynomial 29,[4],⟨areaIndex (2,3,5),false,(653091/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[9],⟨areaIndex (3,4,5),false,(116197/200000)⟩⟩, .regular ⟨.polynomial 30,[11],⟨areaIndex (2,4,5),false,(27473/40000)⟩⟩,
   .regular ⟨.polynomial 30,[10],⟨areaIndex (2,3,4),false,(34509/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,3, false⟩,[307, 331, 32, 53, 46, 337, 13],⟨areaIndex (2,3,7),true,(167113/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,8, false⟩,[308, 332, 33, 54, 45, 57, 323],⟨areaIndex (2,7,8),true,(125797/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[23, 1, 346, 54, 57, 11, 317],⟨areaIndex (5,7,8),true,(519/4000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[305, 8, 32, 35, 357, 42, 336],⟨areaIndex (1,2,7),true,(19073/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[306, 313, 20, 42, 358, 43, 337],⟨areaIndex (1,2,8),true,(99883/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(99883/1000000)⟩, ⟨areaIndex (1,2,7),true,(19073/200000)⟩, ⟨areaIndex (5,7,8),true,(519/4000)⟩,
   ⟨areaIndex (2,7,8),true,(125797/1000000)⟩, ⟨areaIndex (2,3,7),true,(167113/1000000)⟩, ⟨areaIndex (2,3,4),false,(34509/62500)⟩,
   ⟨areaIndex (2,4,5),false,(27473/40000)⟩, ⟨areaIndex (3,4,5),false,(116197/200000)⟩, ⟨areaIndex (2,3,5),false,(653091/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(62153/500000)⟩, ⟨areaIndex (4,7,9),true,(328627/1000000)⟩, ⟨areaIndex (5,8,9),false,(591163/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,8), 7,4,5, false⟩,[22, 32, 34, 64, 348, 42, 54],⟨areaIndex (4,5,7),true,(8537/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[9, 30, 24, 5, 6, 8],⟨areaIndex (3,4,7),false,(29257/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,1,7, true⟩,[305, 316, 32, 329, 3, 338, 37],⟨areaIndex (1,7,8),true,(104611/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[10, 45, 323, 326, 352, 40, 349],⟨areaIndex (0,7,8),true,(107609/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,4,5, true⟩,[304, 317, 14, 3, 304],⟨areaIndex (4,5,7),false,(84689/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,4,9, false⟩,[305, 318, 15, 4, 305],⟨areaIndex (4,7,9),false,(538647/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,7,9), 8,0,5, true⟩,[0, 38, 320, 322, 354, 352, 47],⟨areaIndex (0,5,8),true,(2443/25000)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,4,5, false⟩,[1, 39, 321, 323, 6, 61],⟨areaIndex (4,5,8),true,(81271/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,8), 7,0,1, false⟩,[19, 40, 321, 10, 365, 60, 36],⟨areaIndex (0,1,7),true,(15397/100000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,8), 7,0,2, false⟩,[20, 41, 322, 11, 364, 58, 48],⟨areaIndex (0,2,7),true,(148823/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,8), 7,2,4, true⟩,[21, 42, 323, 12, 16, 337, 25],⟨areaIndex (2,4,7),false,(66237/200000)⟩⟩, .regular ⟨.polynomial 32,[7, 327],⟨areaIndex (0,4,9),true,(707459/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(707459/1000000)⟩, ⟨areaIndex (2,4,7),false,(66237/200000)⟩, ⟨areaIndex (0,2,7),true,(148823/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(15397/100000)⟩, ⟨areaIndex (4,5,8),true,(81271/500000)⟩, ⟨areaIndex (0,5,8),true,(2443/25000)⟩,
   ⟨areaIndex (4,7,9),false,(538647/1000000)⟩, ⟨areaIndex (4,5,7),false,(84689/200000)⟩, ⟨areaIndex (0,7,8),true,(107609/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(104611/1000000)⟩, ⟨areaIndex (3,4,7),false,(29257/62500)⟩, ⟨areaIndex (4,5,7),true,(8537/40000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 33,[328, 14],⟨areaIndex (4,5,9),true,(456/625)⟩⟩, .regular ⟨.polynomial 34,[4, 50, 349],⟨areaIndex (0,1,4),true,(10781/25000)⟩⟩,
   .regular ⟨.polynomial 35,[5, 10, 11],⟨areaIndex (0,1,8),true,(36619/100000)⟩⟩, .regular ⟨.polynomial 37,[5, 52, 24],⟨areaIndex (0,2,4),true,(457399/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[6, 12, 19],⟨areaIndex (0,2,8),true,(382229/1000000)⟩⟩, .regular ⟨.polynomial 76,[21, 40, 46],⟨areaIndex (2,3,5),true,(210781/500000)⟩⟩,
   .regular ⟨.polynomial 40,[27, 41, 17],⟨areaIndex (2,4,5),true,(9159/20000)⟩⟩, .regular ⟨.polynomial 41,[42, 22, 21],⟨areaIndex (2,5,8),true,(187883/500000)⟩⟩,
   .regular ⟨.polynomial 0,[343, 340, 12],⟨areaIndex (3,4,5),true,(174271/500000)⟩⟩, .regular ⟨.polynomial 67,[23, 334, 53],⟨areaIndex (5,8,9),true,(365377/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[381, 37, 6, 360, 331],⟨areaIndex (1,2,4),true,(11149/100000)⟩⟩, .regular ⟨.polynomial 46,[60, 337, 11, 339, 17],⟨areaIndex (0,4,8),true,(153961/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(153961/1000000)⟩, ⟨areaIndex (1,2,4),true,(11149/100000)⟩, ⟨areaIndex (5,8,9),true,(365377/1000000)⟩,
   ⟨areaIndex (3,4,5),true,(174271/500000)⟩, ⟨areaIndex (2,5,8),true,(187883/500000)⟩, ⟨areaIndex (2,4,5),true,(9159/20000)⟩,
   ⟨areaIndex (2,3,5),true,(210781/500000)⟩, ⟨areaIndex (0,2,8),true,(382229/1000000)⟩, ⟨areaIndex (0,2,4),true,(457399/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(36619/100000)⟩, ⟨areaIndex (0,1,4),true,(10781/25000)⟩, ⟨areaIndex (4,5,9),true,(456/625)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 47,[23, 338, 11, 340, 18],⟨areaIndex (4,5,8),true,(162817/1000000)⟩⟩, .regular ⟨.polynomial 48,[380, 12, 373, 63, 31],⟨areaIndex (0,5,9),true,(30443/250000)⟩⟩,
   .regular ⟨.polynomial 70,[374, 55, 372, 5, 21],⟨areaIndex (0,3,5),true,(106029/1000000)⟩⟩, .regular ⟨.polynomial 6,[55, 42, 15, 365, 332],⟨areaIndex (0,2,9),true,(148597/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[0, 15, 2, 43, 335],⟨areaIndex (2,5,9),true,(87503/500000)⟩⟩, .regular ⟨.polynomial 49,[47, 375, 8, 19, 10, 378, 37],⟨areaIndex (0,4,7),true,(189231/1000000)⟩⟩,
   .regular ⟨.polynomial 71,[48, 54, 9, 31, 12, 366, 36],⟨areaIndex (1,3,7),true,(20403/125000)⟩⟩, .regular ⟨.polynomial 68,[377, 46, 344, 15, 5, 40, 37],⟨areaIndex (0,7,9),true,(67347/500000)⟩⟩,
   .regular ⟨.polynomial 50,[61, 47, 345, 50, 44, 41, 38],⟨areaIndex (3,7,9),true,(11847/62500)⟩⟩, .regular ⟨.polynomial 69,[35, 48, 11, 42, 346, 360, 39],⟨areaIndex (7,8,9),true,(37371/250000)⟩⟩,
   .regular ⟨.polynomial 72,[34, 46, 64, 54, 372, 354, 42],⟨areaIndex (1,8,9),true,(196949/1000000)⟩⟩, .regular ⟨.polynomial 12,[362, 47, 349, 17, 50, 355, 42],⟨areaIndex (2,8,9),true,(192837/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(192837/1000000)⟩, ⟨areaIndex (1,8,9),true,(196949/1000000)⟩, ⟨areaIndex (7,8,9),true,(37371/250000)⟩,
   ⟨areaIndex (3,7,9),true,(11847/62500)⟩, ⟨areaIndex (0,7,9),true,(67347/500000)⟩, ⟨areaIndex (1,3,7),true,(20403/125000)⟩,
   ⟨areaIndex (0,4,7),true,(189231/1000000)⟩, ⟨areaIndex (2,5,9),true,(87503/500000)⟩, ⟨areaIndex (0,2,9),true,(148597/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(106029/1000000)⟩, ⟨areaIndex (0,5,9),true,(30443/250000)⟩, ⟨areaIndex (4,5,8),true,(162817/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 14,[384, 3, 23, 385, 10, 360, 343],⟨areaIndex (3,5,7),true,(135723/1000000)⟩⟩, .regular ⟨.polynomial 51,[396, 47, 375, 7, 9, 373, 26],⟨areaIndex (0,1,9),true,(187147/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[380, 13, 58, 365, 379, 361, 46],⟨areaIndex (1,4,8),true,(9621/100000)⟩⟩, .regular ⟨.polynomial 64,[47, 346, 12, 54, 394, 361, 26],⟨areaIndex (0,2,3),false,(45097/62500)⟩⟩,
   .regular ⟨.polynomial 52,[22, 354, 360, 55, 20, 362, 340],⟨areaIndex (2,3,8),true,(16121/125000)⟩⟩, .regular ⟨.polynomial 53,[27, 354, 60, 387, 3, 40, 348],⟨areaIndex (1,5,7),true,(130941/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[26, 355, 57, 388, 14, 41, 349],⟨areaIndex (2,5,7),true,(24789/200000)⟩⟩, .regular ⟨.polynomial 65,[19, 350, 357],⟨areaIndex (0,8,9),false,(79147/125000)⟩⟩,
   .regular ⟨.polynomial 73,[40, 12, 10],⟨areaIndex (0,8,9),true,(391787/1000000)⟩⟩, .regular ⟨.polynomial 74,[14, 3, 8],⟨areaIndex (1,3,5),true,(6717/15625)⟩⟩,
   .regular ⟨.polynomial 20,[7, 11, 360],⟨areaIndex (1,4,9),true,(386159/1000000)⟩⟩, .regular ⟨.polynomial 21,[6, 374, 370],⟨areaIndex (2,3,4),true,(39371/125000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(39371/125000)⟩, ⟨areaIndex (1,4,9),true,(386159/1000000)⟩, ⟨areaIndex (1,3,5),true,(6717/15625)⟩,
   ⟨areaIndex (0,8,9),true,(391787/1000000)⟩, ⟨areaIndex (0,8,9),false,(79147/125000)⟩, ⟨areaIndex (2,5,7),true,(24789/200000)⟩,
   ⟨areaIndex (1,5,7),true,(130941/1000000)⟩, ⟨areaIndex (2,3,8),true,(16121/125000)⟩, ⟨areaIndex (0,2,3),false,(45097/62500)⟩,
   ⟨areaIndex (1,4,8),true,(9621/100000)⟩, ⟨areaIndex (0,1,9),true,(187147/1000000)⟩, ⟨areaIndex (3,5,7),true,(135723/1000000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 75,[52, 5, 11],⟨areaIndex (2,3,5),true,(426781/1000000)⟩⟩, .regular ⟨.polynomial 22,[58, 6, 48],⟨areaIndex (2,4,5),true,(115419/250000)⟩⟩,
   .regular ⟨.polynomial 23,[377, 14, 364],⟨areaIndex (2,4,9),true,(378837/1000000)⟩⟩, .regular ⟨.polynomial 66,[8, 54, 53],⟨areaIndex (2,5,8),true,(94873/250000)⟩⟩,
   .regular ⟨.polynomial 24,[375, 372, 27],⟨areaIndex (3,4,5),true,(348817/1000000)⟩⟩, .regular ⟨.polynomial 25,[16, 20, 366],⟨areaIndex (3,5,9),true,(16731/40000)⟩⟩,
   .regular ⟨.polynomial 56,[29, 354, 368],⟨areaIndex (5,8,9),false,(117851/200000)⟩⟩, .regular ⟨.polynomial 26,[371, 369, 21],⟨areaIndex (4,7,9),true,(83871/250000)⟩⟩,
   .support 57 ⟨areaIndex (3,4,7), areaIndex (2,3,4), areaIndex (2,4,7), (1023/1000)⟩ [380, 61] ⟨areaIndex (2,4,7),true,(25683/200000)⟩, .support 77 ⟨areaIndex (2,3,4), areaIndex (3,4,7), areaIndex (2,3,7), (1023/1000)⟩ [9, 55] ⟨areaIndex (2,3,7),true,(85421/500000)⟩,
   .regular ⟨.polynomial 29,[5],⟨areaIndex (2,3,5),false,(651183/1000000)⟩⟩, .regular ⟨.polynomial 29,[10],⟨areaIndex (3,4,5),false,(573219/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(573219/1000000)⟩, ⟨areaIndex (2,3,5),false,(651183/1000000)⟩, ⟨areaIndex (2,3,7),true,(85421/500000)⟩,
   ⟨areaIndex (2,4,7),true,(25683/200000)⟩, ⟨areaIndex (4,7,9),true,(83871/250000)⟩, ⟨areaIndex (5,8,9),false,(117851/200000)⟩,
   ⟨areaIndex (3,5,9),true,(16731/40000)⟩, ⟨areaIndex (3,4,5),true,(348817/1000000)⟩, ⟨areaIndex (2,5,8),true,(94873/250000)⟩,
   ⟨areaIndex (2,4,9),true,(378837/1000000)⟩, ⟨areaIndex (2,4,5),true,(115419/250000)⟩, ⟨areaIndex (2,3,5),true,(426781/1000000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 30,[12],⟨areaIndex (2,4,5),false,(85629/125000)⟩⟩, .regular ⟨.polynomial 30,[11],⟨areaIndex (2,3,4),false,(134581/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,8, false⟩,[374, 398, 32, 53, 45, 62, 389],⟨areaIndex (2,7,8),true,(126749/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[23, 5, 412, 53, 56, 11, 383],⟨areaIndex (5,7,8),true,(131043/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[371, 8, 32, 34, 423, 41, 402],⟨areaIndex (1,2,7),true,(95829/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[372, 379, 20, 41, 424, 42, 403],⟨areaIndex (1,2,8),true,(10123/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,4,5, false⟩,[22, 32, 34, 62, 414, 41, 53],⟨areaIndex (4,5,7),true,(108021/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[5, 390, 394, 26, 2, 36, 403],⟨areaIndex (1,7,8),true,(5281/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[9, 31, 25, 10, 6, 8],⟨areaIndex (3,4,7),false,(456841/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[9, 44, 389, 392, 418, 39, 415],⟨areaIndex (0,7,8),true,(27153/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,4,5, true⟩,[370, 383, 14, 3, 370],⟨areaIndex (4,5,7),false,(104147/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,4,9, false⟩,[371, 384, 15, 4, 371],⟨areaIndex (4,7,9),false,(53603/100000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (4,7,9),false,(53603/100000)⟩, ⟨areaIndex (4,5,7),false,(104147/250000)⟩, ⟨areaIndex (0,7,8),true,(27153/250000)⟩,
   ⟨areaIndex (3,4,7),false,(456841/1000000)⟩, ⟨areaIndex (1,7,8),true,(5281/50000)⟩, ⟨areaIndex (4,5,7),true,(108021/500000)⟩,
   ⟨areaIndex (1,2,8),true,(10123/100000)⟩, ⟨areaIndex (1,2,7),true,(95829/1000000)⟩, ⟨areaIndex (5,7,8),true,(131043/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(126749/1000000)⟩, ⟨areaIndex (2,3,4),false,(134581/250000)⟩, ⟨areaIndex (2,4,5),false,(85629/125000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.barycentric ⟨(4,7,9), 8,0,5, true⟩,[0, 38, 386, 388, 420, 418, 46],⟨areaIndex (0,5,8),true,(97991/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,4,5, false⟩,[1, 39, 387, 389, 6, 60],⟨areaIndex (4,5,8),true,(82033/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,8), 7,0,1, false⟩,[19, 40, 387, 10, 431, 59, 36],⟨areaIndex (0,1,7),true,(157053/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,8), 7,0,2, false⟩,[20, 41, 388, 11, 430, 58, 47],⟨areaIndex (0,2,7),true,(37753/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,8), 7,2,4, true⟩,[21, 42, 389, 12, 15, 403, 25],⟨areaIndex (2,4,7),false,(325647/1000000)⟩⟩, .regular ⟨.polynomial 32,[7, 393],⟨areaIndex (0,4,9),true,(354231/500000)⟩⟩,
   .regular ⟨.polynomial 33,[394, 14],⟨areaIndex (4,5,9),true,(730893/1000000)⟩⟩, .regular ⟨.polynomial 34,[4, 49, 415],⟨areaIndex (0,1,4),true,(109821/250000)⟩⟩,
   .regular ⟨.polynomial 35,[5, 10, 12],⟨areaIndex (0,1,8),true,(74257/200000)⟩⟩, .regular ⟨.polynomial 37,[5, 51, 24],⟨areaIndex (0,2,4),true,(234329/500000)⟩⟩,
   .regular ⟨.polynomial 38,[6, 12, 19],⟨areaIndex (0,2,8),true,(386373/1000000)⟩⟩, .regular ⟨.polynomial 76,[25, 40, 46],⟨areaIndex (2,3,5),true,(43051/100000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(43051/100000)⟩, ⟨areaIndex (0,2,8),true,(386373/1000000)⟩, ⟨areaIndex (0,2,4),true,(234329/500000)⟩,
   ⟨areaIndex (0,1,8),true,(74257/200000)⟩, ⟨areaIndex (0,1,4),true,(109821/250000)⟩, ⟨areaIndex (4,5,9),true,(730893/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(354231/500000)⟩, ⟨areaIndex (2,4,7),false,(325647/1000000)⟩, ⟨areaIndex (0,2,7),true,(37753/250000)⟩,
   ⟨areaIndex (0,1,7),true,(157053/1000000)⟩, ⟨areaIndex (4,5,8),true,(82033/500000)⟩, ⟨areaIndex (0,5,8),true,(97991/1000000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 40,[27, 41, 17],⟨areaIndex (2,4,5),true,(234201/500000)⟩⟩, .regular ⟨.polynomial 41,[42, 22, 21],⟨areaIndex (2,5,8),true,(381737/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[409, 406, 12],⟨areaIndex (3,4,5),true,(175033/500000)⟩⟩, .regular ⟨.polynomial 67,[23, 400, 53],⟨areaIndex (5,8,9),true,(373527/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[447, 37, 6, 426, 397],⟨areaIndex (1,2,4),true,(113569/1000000)⟩⟩, .regular ⟨.polynomial 46,[59, 403, 11, 405, 17],⟨areaIndex (0,4,8),true,(155747/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[23, 404, 11, 406, 18],⟨areaIndex (4,5,8),true,(164291/1000000)⟩⟩, .regular ⟨.polynomial 48,[446, 12, 439, 62, 30],⟨areaIndex (0,5,9),true,(15373/125000)⟩⟩,
   .regular ⟨.polynomial 70,[440, 55, 438, 5, 21],⟨areaIndex (0,3,5),true,(3389/31250)⟩⟩, .regular ⟨.polynomial 6,[55, 42, 15, 431, 398],⟨areaIndex (0,2,9),true,(152951/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[0, 15, 2, 43, 401],⟨areaIndex (2,5,9),true,(179951/1000000)⟩⟩, .regular ⟨.polynomial 49,[47, 441, 8, 19, 10, 444, 36],⟨areaIndex (0,4,7),true,(9653/50000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(9653/50000)⟩, ⟨areaIndex (2,5,9),true,(179951/1000000)⟩, ⟨areaIndex (0,2,9),true,(152951/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(3389/31250)⟩, ⟨areaIndex (0,5,9),true,(15373/125000)⟩, ⟨areaIndex (4,5,8),true,(164291/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(155747/1000000)⟩, ⟨areaIndex (1,2,4),true,(113569/1000000)⟩, ⟨areaIndex (5,8,9),true,(373527/1000000)⟩,
   ⟨areaIndex (3,4,5),true,(175033/500000)⟩, ⟨areaIndex (2,5,8),true,(381737/1000000)⟩, ⟨areaIndex (2,4,5),true,(234201/500000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 71,[48, 54, 9, 31, 12, 432, 35],⟨areaIndex (1,3,7),true,(167621/1000000)⟩⟩, .regular ⟨.polynomial 68,[443, 46, 410, 15, 5, 40, 36],⟨areaIndex (0,7,9),true,(13811/100000)⟩⟩,
   .regular ⟨.polynomial 50,[61, 47, 411, 50, 44, 41, 37],⟨areaIndex (3,7,9),true,(98113/500000)⟩⟩, .regular ⟨.polynomial 69,[35, 48, 11, 42, 412, 426, 38],⟨areaIndex (7,8,9),true,(31023/200000)⟩⟩,
   .regular ⟨.polynomial 72,[34, 46, 64, 54, 438, 420, 41],⟨areaIndex (1,8,9),true,(205609/1000000)⟩⟩, .regular ⟨.polynomial 12,[428, 47, 415, 17, 50, 421, 41],⟨areaIndex (2,8,9),true,(199171/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[450, 3, 23, 451, 10, 426, 409],⟨areaIndex (3,5,7),true,(136949/1000000)⟩⟩, .regular ⟨.polynomial 51,[462, 47, 441, 7, 9, 439, 26],⟨areaIndex (0,1,9),true,(3041/15625)⟩⟩,
   .regular ⟨.polynomial 63,[446, 13, 58, 431, 445, 427, 45],⟨areaIndex (1,4,8),true,(4907/50000)⟩⟩, .regular ⟨.polynomial 64,[46, 412, 12, 54, 460, 427, 26],⟨areaIndex (0,2,3),false,(716107/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[22, 420, 426, 55, 20, 428, 406],⟨areaIndex (2,3,8),true,(65539/500000)⟩⟩, .regular ⟨.polynomial 53,[27, 420, 60, 453, 3, 40, 414],⟨areaIndex (1,5,7),true,(134993/1000000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(134993/1000000)⟩, ⟨areaIndex (2,3,8),true,(65539/500000)⟩, ⟨areaIndex (0,2,3),false,(716107/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(4907/50000)⟩, ⟨areaIndex (0,1,9),true,(3041/15625)⟩, ⟨areaIndex (3,5,7),true,(136949/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(199171/1000000)⟩, ⟨areaIndex (1,8,9),true,(205609/1000000)⟩, ⟨areaIndex (7,8,9),true,(31023/200000)⟩,
   ⟨areaIndex (3,7,9),true,(98113/500000)⟩, ⟨areaIndex (0,7,9),true,(13811/100000)⟩, ⟨areaIndex (1,3,7),true,(167621/1000000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 54,[26, 421, 57, 454, 14, 41, 415],⟨areaIndex (2,5,7),true,(63547/500000)⟩⟩, .regular ⟨.polynomial 65,[19, 416, 423],⟨areaIndex (0,8,9),false,(63139/100000)⟩⟩,
   .regular ⟨.polynomial 73,[40, 12, 10],⟨areaIndex (0,8,9),true,(401837/1000000)⟩⟩, .regular ⟨.polynomial 74,[14, 3, 8],⟨areaIndex (1,3,5),true,(439563/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[7, 11, 426],⟨areaIndex (1,4,9),true,(396749/1000000)⟩⟩, .regular ⟨.polynomial 21,[6, 440, 436],⟨areaIndex (2,3,4),true,(158539/500000)⟩⟩,
   .regular ⟨.polynomial 75,[56, 5, 11],⟨areaIndex (2,3,5),true,(86977/200000)⟩⟩, .regular ⟨.polynomial 22,[58, 6, 48],⟨areaIndex (2,4,5),true,(471551/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[443, 14, 430],⟨areaIndex (2,4,9),true,(385171/1000000)⟩⟩, .regular ⟨.polynomial 66,[8, 54, 53],⟨areaIndex (2,5,8),true,(192443/500000)⟩⟩,
   .regular ⟨.polynomial 24,[441, 438, 27],⟨areaIndex (3,4,5),true,(350291/1000000)⟩⟩, .regular ⟨.polynomial 25,[16, 20, 432],⟨areaIndex (3,5,9),true,(17047/40000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(17047/40000)⟩, ⟨areaIndex (3,4,5),true,(350291/1000000)⟩, ⟨areaIndex (2,5,8),true,(192443/500000)⟩,
   ⟨areaIndex (2,4,9),true,(385171/1000000)⟩, ⟨areaIndex (2,4,5),true,(471551/1000000)⟩, ⟨areaIndex (2,3,5),true,(86977/200000)⟩,
   ⟨areaIndex (2,3,4),true,(158539/500000)⟩, ⟨areaIndex (1,4,9),true,(396749/1000000)⟩, ⟨areaIndex (1,3,5),true,(439563/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(401837/1000000)⟩, ⟨areaIndex (0,8,9),false,(63139/100000)⟩, ⟨areaIndex (2,5,7),true,(63547/500000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 56,[29, 420, 434],⟨areaIndex (5,8,9),false,(587781/1000000)⟩⟩, .regular ⟨.polynomial 26,[437, 435, 21],⟨areaIndex (4,7,9),true,(68223/200000)⟩⟩,
   .support 57 ⟨areaIndex (3,4,7), areaIndex (2,3,4), areaIndex (2,4,7), (1023/1000)⟩ [446, 60] ⟨areaIndex (2,4,7),true,(16523/125000)⟩, .support 77 ⟨areaIndex (2,3,4), areaIndex (3,4,7), areaIndex (2,3,7), (1023/1000)⟩ [9, 54] ⟨areaIndex (2,3,7),true,(4387/25000)⟩,
   .regular ⟨.polynomial 29,[5],⟨areaIndex (2,3,5),false,(649709/1000000)⟩⟩, .regular ⟨.polynomial 29,[10],⟨areaIndex (3,4,5),false,(113023/200000)⟩⟩,
   .regular ⟨.polynomial 30,[12],⟨areaIndex (2,4,5),false,(341461/500000)⟩⟩, .regular ⟨.polynomial 30,[11],⟨areaIndex (2,3,4),false,(528449/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,8, false⟩,[440, 464, 32, 53, 45, 62, 455],⟨areaIndex (2,7,8),true,(127553/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[23, 5, 478, 53, 56, 11, 449],⟨areaIndex (5,7,8),true,(132129/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[437, 8, 32, 34, 489, 41, 468],⟨areaIndex (1,2,7),true,(96227/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[438, 445, 20, 41, 490, 42, 469],⟨areaIndex (1,2,8),true,(102391/1000000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(102391/1000000)⟩, ⟨areaIndex (1,2,7),true,(96227/1000000)⟩, ⟨areaIndex (5,7,8),true,(132129/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(127553/1000000)⟩, ⟨areaIndex (2,3,4),false,(528449/1000000)⟩, ⟨areaIndex (2,4,5),false,(341461/500000)⟩,
   ⟨areaIndex (3,4,5),false,(113023/200000)⟩, ⟨areaIndex (2,3,5),false,(649709/1000000)⟩, ⟨areaIndex (2,3,7),true,(4387/25000)⟩,
   ⟨areaIndex (2,4,7),true,(16523/125000)⟩, ⟨areaIndex (4,7,9),true,(68223/200000)⟩, ⟨areaIndex (5,8,9),false,(587781/1000000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,8), 7,4,5, false⟩,[22, 32, 34, 62, 480, 41, 53],⟨areaIndex (4,5,7),true,(54581/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[5, 456, 460, 26, 2, 36, 469],⟨areaIndex (1,7,8),true,(1067/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[9, 31, 25, 10, 6, 8],⟨areaIndex (3,4,7),false,(446841/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[9, 44, 455, 458, 484, 39, 481],⟨areaIndex (0,7,8),true,(54733/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,4,5, true⟩,[436, 449, 14, 3, 436],⟨areaIndex (4,5,7),false,(410957/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,4,9, false⟩,[437, 450, 15, 4, 437],⟨areaIndex (4,7,9),false,(133437/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,7,9), 8,0,5, true⟩,[0, 38, 452, 454, 486, 484, 46],⟨areaIndex (0,5,8),true,(6139/62500)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,4,5, false⟩,[1, 39, 453, 455, 6, 60],⟨areaIndex (4,5,8),true,(165391/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,8), 7,0,1, false⟩,[19, 40, 453, 10, 497, 59, 36],⟨areaIndex (0,1,7),true,(1279/8000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,8), 7,0,2, false⟩,[20, 41, 454, 11, 496, 58, 47],⟨areaIndex (0,2,7),true,(76447/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,8), 7,2,4, true⟩,[21, 42, 455, 12, 15, 469, 25],⟨areaIndex (2,4,7),false,(64011/200000)⟩⟩, .regular ⟨.polynomial 32,[7, 459],⟨areaIndex (0,4,9),true,(177329/250000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(177329/250000)⟩, ⟨areaIndex (2,4,7),false,(64011/200000)⟩, ⟨areaIndex (0,2,7),true,(76447/500000)⟩,
   ⟨areaIndex (0,1,7),true,(1279/8000)⟩, ⟨areaIndex (4,5,8),true,(165391/1000000)⟩, ⟨areaIndex (0,5,8),true,(6139/62500)⟩,
   ⟨areaIndex (4,7,9),false,(133437/250000)⟩, ⟨areaIndex (4,5,7),false,(410957/1000000)⟩, ⟨areaIndex (0,7,8),true,(54733/500000)⟩,
   ⟨areaIndex (3,4,7),false,(446841/1000000)⟩, ⟨areaIndex (1,7,8),true,(1067/10000)⟩, ⟨areaIndex (4,5,7),true,(54581/250000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 33,[460, 14],⟨areaIndex (4,5,9),true,(731979/1000000)⟩⟩, .regular ⟨.polynomial 34,[4, 49, 481],⟨areaIndex (0,1,4),true,(89187/200000)⟩⟩,
   .regular ⟨.polynomial 35,[5, 10, 12],⟨areaIndex (0,1,8),true,(376041/1000000)⟩⟩, .regular ⟨.polynomial 37,[5, 51, 24],⟨areaIndex (0,2,4),true,(239069/500000)⟩⟩,
   .regular ⟨.polynomial 38,[6, 12, 19],⟨areaIndex (0,2,8),true,(389913/1000000)⟩⟩, .regular ⟨.polynomial 76,[25, 40, 46],⟨areaIndex (2,3,5),true,(439523/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[27, 41, 17],⟨areaIndex (2,4,5),true,(238801/500000)⟩⟩, .regular ⟨.polynomial 41,[42, 22, 21],⟨areaIndex (2,5,8),true,(48347/125000)⟩⟩,
   .regular ⟨.polynomial 0,[475, 472, 12],⟨areaIndex (3,4,5),true,(351391/1000000)⟩⟩, .regular ⟨.polynomial 67,[23, 466, 53],⟨areaIndex (5,8,9),true,(95061/250000)⟩⟩,
   .regular ⟨.polynomial 44,[513, 37, 6, 492, 463],⟨areaIndex (1,2,4),true,(14461/125000)⟩⟩, .regular ⟨.polynomial 46,[59, 469, 11, 471, 17],⟨areaIndex (0,4,8),true,(157229/1000000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(157229/1000000)⟩, ⟨areaIndex (1,2,4),true,(14461/125000)⟩, ⟨areaIndex (5,8,9),true,(95061/250000)⟩,
   ⟨areaIndex (3,4,5),true,(351391/1000000)⟩, ⟨areaIndex (2,5,8),true,(48347/125000)⟩, ⟨areaIndex (2,4,5),true,(238801/500000)⟩,
   ⟨areaIndex (2,3,5),true,(439523/1000000)⟩, ⟨areaIndex (0,2,8),true,(389913/1000000)⟩, ⟨areaIndex (0,2,4),true,(239069/500000)⟩,
   ⟨areaIndex (0,1,8),true,(376041/1000000)⟩, ⟨areaIndex (0,1,4),true,(89187/200000)⟩, ⟨areaIndex (4,5,9),true,(731979/1000000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 47,[23, 470, 11, 472, 18],⟨areaIndex (4,5,8),true,(8279/50000)⟩⟩, .regular ⟨.polynomial 48,[512, 12, 505, 62, 30],⟨areaIndex (0,5,9),true,(62093/500000)⟩⟩,
   .regular ⟨.polynomial 70,[506, 55, 504, 5, 21],⟨areaIndex (0,3,5),true,(110511/1000000)⟩⟩, .regular ⟨.polynomial 6,[55, 42, 15, 497, 464],⟨areaIndex (0,2,9),true,(31517/200000)⟩⟩,
   .regular ⟨.polynomial 7,[0, 15, 2, 43, 467],⟨areaIndex (2,5,9),true,(46351/250000)⟩⟩, .regular ⟨.polynomial 49,[47, 507, 8, 19, 10, 510, 36],⟨areaIndex (0,4,7),true,(196443/1000000)⟩⟩,
   .regular ⟨.polynomial 71,[48, 54, 9, 31, 12, 498, 35],⟨areaIndex (1,3,7),true,(172043/1000000)⟩⟩, .regular ⟨.polynomial 68,[509, 46, 476, 15, 5, 40, 36],⟨areaIndex (0,7,9),true,(70801/500000)⟩⟩,
   .regular ⟨.polynomial 50,[61, 47, 477, 50, 44, 41, 37],⟨areaIndex (3,7,9),true,(50727/250000)⟩⟩, .regular ⟨.polynomial 69,[35, 48, 11, 42, 478, 492, 38],⟨areaIndex (7,8,9),true,(10049/62500)⟩⟩,
   .regular ⟨.polynomial 72,[34, 46, 64, 54, 504, 486, 41],⟨areaIndex (1,8,9),true,(8609/40000)⟩⟩, .regular ⟨.polynomial 12,[494, 47, 481, 17, 50, 487, 41],⟨areaIndex (2,8,9),true,(205853/1000000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(205853/1000000)⟩, ⟨areaIndex (1,8,9),true,(8609/40000)⟩, ⟨areaIndex (7,8,9),true,(10049/62500)⟩,
   ⟨areaIndex (3,7,9),true,(50727/250000)⟩, ⟨areaIndex (0,7,9),true,(70801/500000)⟩, ⟨areaIndex (1,3,7),true,(172043/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(196443/1000000)⟩, ⟨areaIndex (2,5,9),true,(46351/250000)⟩, ⟨areaIndex (0,2,9),true,(31517/200000)⟩,
   ⟨areaIndex (0,3,5),true,(110511/1000000)⟩, ⟨areaIndex (0,5,9),true,(62093/500000)⟩, ⟨areaIndex (4,5,8),true,(8279/50000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 14,[516, 3, 23, 517, 10, 492, 475],⟨areaIndex (3,5,7),true,(138151/1000000)⟩⟩, .regular ⟨.polynomial 51,[528, 47, 507, 7, 9, 505, 26],⟨areaIndex (0,1,9),true,(201991/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[512, 13, 58, 497, 511, 493, 45],⟨areaIndex (1,4,8),true,(24983/250000)⟩⟩, .regular ⟨.polynomial 64,[46, 478, 12, 54, 526, 493, 26],⟨areaIndex (0,2,3),false,(44453/62500)⟩⟩,
   .regular ⟨.polynomial 52,[22, 486, 492, 55, 20, 494, 472],⟨areaIndex (2,3,8),true,(66661/500000)⟩⟩, .regular ⟨.polynomial 53,[27, 486, 60, 519, 3, 40, 480],⟨areaIndex (1,5,7),true,(139147/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[26, 487, 57, 520, 14, 41, 481],⟨areaIndex (2,5,7),true,(130311/1000000)⟩⟩, .regular ⟨.polynomial 65,[19, 482, 489],⟨areaIndex (0,8,9),false,(157477/250000)⟩⟩,
   .regular ⟨.polynomial 73,[40, 12, 10],⟨areaIndex (0,8,9),true,(102963/250000)⟩⟩, .regular ⟨.polynomial 74,[14, 3, 8],⟨areaIndex (1,3,5),true,(449341/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[7, 11, 492],⟨areaIndex (1,4,9),true,(408157/1000000)⟩⟩, .regular ⟨.polynomial 21,[6, 506, 502],⟨areaIndex (2,3,4),true,(159661/500000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(159661/500000)⟩, ⟨areaIndex (1,4,9),true,(408157/1000000)⟩, ⟨areaIndex (1,3,5),true,(449341/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(102963/250000)⟩, ⟨areaIndex (0,8,9),false,(157477/250000)⟩, ⟨areaIndex (2,5,7),true,(130311/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(139147/1000000)⟩, ⟨areaIndex (2,3,8),true,(66661/500000)⟩, ⟨areaIndex (0,2,3),false,(44453/62500)⟩,
   ⟨areaIndex (1,4,8),true,(24983/250000)⟩, ⟨areaIndex (0,1,9),true,(201991/1000000)⟩, ⟨areaIndex (3,5,7),true,(138151/1000000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 75,[56, 5, 11],⟨areaIndex (2,3,5),true,(221971/500000)⟩⟩, .regular ⟨.polynomial 22,[58, 6, 48],⟨areaIndex (2,4,5),true,(480819/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[509, 14, 496],⟨areaIndex (2,4,9),true,(391853/1000000)⟩⟩, .regular ⟨.polynomial 66,[8, 54, 53],⟨areaIndex (2,5,8),true,(389993/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[507, 504, 27],⟨areaIndex (3,4,5),true,(17579/50000)⟩⟩, .regular ⟨.polynomial 25,[16, 20, 498],⟨areaIndex (3,5,9),true,(434059/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[29, 486, 500],⟨areaIndex (5,8,9),false,(146623/250000)⟩⟩, .regular ⟨.polynomial 26,[503, 501, 21],⟨areaIndex (4,7,9),true,(10837/31250)⟩⟩,
   .support 57 ⟨areaIndex (3,4,7), areaIndex (2,3,4), areaIndex (2,4,7), (1023/1000)⟩ [512, 60] ⟨areaIndex (2,4,7),true,(134877/1000000)⟩, .support 77 ⟨areaIndex (2,3,4), areaIndex (3,4,7), areaIndex (2,3,7), (1023/1000)⟩ [9, 54] ⟨areaIndex (2,3,7),true,(179843/1000000)⟩,
   .regular ⟨.polynomial 29,[5],⟨areaIndex (2,3,5),false,(32421/50000)⟩⟩, .regular ⟨.polynomial 29,[10],⟨areaIndex (3,4,5),false,(278029/500000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(278029/500000)⟩, ⟨areaIndex (2,3,5),false,(32421/50000)⟩, ⟨areaIndex (2,3,7),true,(179843/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(134877/1000000)⟩, ⟨areaIndex (4,7,9),true,(10837/31250)⟩, ⟨areaIndex (5,8,9),false,(146623/250000)⟩,
   ⟨areaIndex (3,5,9),true,(434059/1000000)⟩, ⟨areaIndex (3,4,5),true,(17579/50000)⟩, ⟨areaIndex (2,5,8),true,(389993/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(391853/1000000)⟩, ⟨areaIndex (2,4,5),true,(480819/1000000)⟩, ⟨areaIndex (2,3,5),true,(221971/500000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 30,[12],⟨areaIndex (2,4,5),false,(340339/500000)⟩⟩, .regular ⟨.polynomial 30,[11],⟨areaIndex (2,3,4),false,(519181/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,8, false⟩,[506, 530, 32, 53, 45, 62, 521],⟨areaIndex (2,7,8),true,(64127/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[23, 5, 544, 53, 56, 11, 515],⟨areaIndex (5,7,8),true,(66577/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[503, 8, 32, 34, 555, 41, 534],⟨areaIndex (1,2,7),true,(1933/20000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[504, 511, 20, 41, 556, 42, 535],⟨areaIndex (1,2,8),true,(1619/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,4,5, false⟩,[22, 32, 34, 62, 546, 41, 53],⟨areaIndex (4,5,7),true,(110179/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[5, 522, 526, 26, 2, 36, 535],⟨areaIndex (1,7,8),true,(26953/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[9, 31, 25, 10, 6, 8],⟨areaIndex (3,4,7),false,(109113/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[9, 44, 521, 524, 550, 39, 547],⟨areaIndex (0,7,8),true,(1103/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,4,5, true⟩,[502, 515, 14, 3, 502],⟨areaIndex (4,5,7),false,(50661/125000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,4,9, false⟩,[503, 516, 15, 4, 503],⟨areaIndex (4,7,9),false,(265857/500000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (4,7,9),false,(265857/500000)⟩, ⟨areaIndex (4,5,7),false,(50661/125000)⟩, ⟨areaIndex (0,7,8),true,(1103/10000)⟩,
   ⟨areaIndex (3,4,7),false,(109113/250000)⟩, ⟨areaIndex (1,7,8),true,(26953/250000)⟩, ⟨areaIndex (4,5,7),true,(110179/500000)⟩,
   ⟨areaIndex (1,2,8),true,(1619/15625)⟩, ⟨areaIndex (1,2,7),true,(1933/20000)⟩, ⟨areaIndex (5,7,8),true,(66577/500000)⟩,
   ⟨areaIndex (2,7,8),true,(64127/500000)⟩, ⟨areaIndex (2,3,4),false,(519181/1000000)⟩, ⟨areaIndex (2,4,5),false,(340339/500000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.barycentric ⟨(4,7,9), 8,0,5, true⟩,[0, 38, 518, 520, 552, 550, 46],⟨areaIndex (0,5,8),true,(49227/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,4,5, false⟩,[1, 39, 519, 521, 6, 60],⟨areaIndex (4,5,8),true,(166569/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,8), 7,0,1, false⟩,[19, 40, 519, 10, 563, 59, 36],⟨areaIndex (0,1,7),true,(81313/500000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,8), 7,0,2, false⟩,[20, 41, 520, 11, 562, 58, 47],⟨areaIndex (0,2,7),true,(19343/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,8), 7,2,4, true⟩,[21, 42, 521, 12, 15, 535, 25],⟨areaIndex (2,4,7),false,(62899/200000)⟩⟩, .regular ⟨.polynomial 32,[7, 525],⟨areaIndex (0,4,9),true,(14203/20000)⟩⟩,
   .regular ⟨.polynomial 33,[526, 14],⟨areaIndex (4,5,9),true,(183251/250000)⟩⟩, .regular ⟨.polynomial 34,[4, 49, 547],⟨areaIndex (0,1,4),true,(452069/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[5, 10, 12],⟨areaIndex (0,1,8),true,(190369/500000)⟩⟩, .regular ⟨.polynomial 37,[5, 51, 24],⟨areaIndex (0,2,4),true,(30379/62500)⟩⟩,
   .regular ⟨.polynomial 38,[6, 12, 19],⟨areaIndex (0,2,8),true,(196649/500000)⟩⟩, .regular ⟨.polynomial 76,[25, 40, 46],⟨areaIndex (2,3,5),true,(89661/200000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(89661/200000)⟩, ⟨areaIndex (0,2,8),true,(196649/500000)⟩, ⟨areaIndex (0,2,4),true,(30379/62500)⟩,
   ⟨areaIndex (0,1,8),true,(190369/500000)⟩, ⟨areaIndex (0,1,4),true,(452069/1000000)⟩, ⟨areaIndex (4,5,9),true,(183251/250000)⟩,
   ⟨areaIndex (0,4,9),true,(14203/20000)⟩, ⟨areaIndex (2,4,7),false,(62899/200000)⟩, ⟨areaIndex (0,2,7),true,(19343/125000)⟩,
   ⟨areaIndex (0,1,7),true,(81313/500000)⟩, ⟨areaIndex (4,5,8),true,(166569/1000000)⟩, ⟨areaIndex (0,5,8),true,(49227/500000)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.polynomial 40,[27, 41, 17],⟨areaIndex (2,4,5),true,(242773/500000)⟩⟩, .regular ⟨.polynomial 41,[42, 22, 21],⟨areaIndex (2,5,8),true,(391719/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[541, 538, 12],⟨areaIndex (3,4,5),true,(352569/1000000)⟩⟩, .regular ⟨.polynomial 67,[23, 532, 53],⟨areaIndex (5,8,9),true,(193469/500000)⟩⟩,
   .regular ⟨.polynomial 44,[579, 37, 6, 558, 529],⟨areaIndex (1,2,4),true,(23529/200000)⟩⟩, .regular ⟨.polynomial 46,[59, 535, 11, 537, 17],⟨areaIndex (0,4,8),true,(19821/125000)⟩⟩,
   .regular ⟨.polynomial 47,[23, 536, 11, 538, 18],⟨areaIndex (4,5,8),true,(41687/250000)⟩⟩, .regular ⟨.polynomial 48,[578, 12, 571, 62, 30],⟨areaIndex (0,5,9),true,(3137/25000)⟩⟩,
   .regular ⟨.polynomial 70,[572, 55, 570, 5, 21],⟨areaIndex (0,3,5),true,(112603/1000000)⟩⟩, .regular ⟨.polynomial 6,[55, 42, 15, 563, 530],⟨areaIndex (0,2,9),true,(81177/500000)⟩⟩,
   .regular ⟨.polynomial 7,[0, 15, 2, 43, 533],⟨areaIndex (2,5,9),true,(191079/1000000)⟩⟩, .regular ⟨.polynomial 49,[47, 573, 8, 19, 10, 576, 36],⟨areaIndex (0,4,7),true,(99789/500000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(99789/500000)⟩, ⟨areaIndex (2,5,9),true,(191079/1000000)⟩, ⟨areaIndex (0,2,9),true,(81177/500000)⟩,
   ⟨areaIndex (0,3,5),true,(112603/1000000)⟩, ⟨areaIndex (0,5,9),true,(3137/25000)⟩, ⟨areaIndex (4,5,8),true,(41687/250000)⟩,
   ⟨areaIndex (0,4,8),true,(19821/125000)⟩, ⟨areaIndex (1,2,4),true,(23529/200000)⟩, ⟨areaIndex (5,8,9),true,(193469/500000)⟩,
   ⟨areaIndex (3,4,5),true,(352569/1000000)⟩, ⟨areaIndex (2,5,8),true,(391719/1000000)⟩, ⟨areaIndex (2,4,5),true,(242773/500000)⟩] ++ state42

theorem steps43_checked : replay facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.polynomial 68,[574, 45, 541, 14, 4, 39, 35],⟨areaIndex (0,7,9),true,(36203/250000)⟩⟩, .regular ⟨.polynomial 50,[60, 46, 542, 49, 43, 40, 36],⟨areaIndex (3,7,9),true,(13073/62500)⟩⟩,
   .regular ⟨.polynomial 69,[34, 47, 10, 41, 543, 557, 37],⟨areaIndex (7,8,9),true,(10377/62500)⟩⟩, .regular ⟨.polynomial 72,[33, 45, 63, 53, 569, 551, 40],⟨areaIndex (1,8,9),true,(225351/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[559, 46, 546, 16, 49, 552, 40],⟨areaIndex (2,8,9),true,(213111/1000000)⟩⟩, .regular ⟨.polynomial 14,[581, 3, 22, 582, 9, 557, 540],⟨areaIndex (3,5,7),true,(139331/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[593, 46, 572, 6, 8, 570, 25],⟨areaIndex (0,1,9),true,(8383/40000)⟩⟩, .regular ⟨.polynomial 63,[577, 12, 57, 562, 576, 558, 44],⟨areaIndex (1,4,8),true,(101701/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[45, 543, 11, 53, 591, 558, 25],⟨areaIndex (0,2,3),false,(35329/50000)⟩⟩, .regular ⟨.polynomial 52,[21, 551, 557, 54, 19, 559, 537],⟨areaIndex (2,3,8),true,(135567/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[26, 551, 59, 584, 3, 39, 545],⟨areaIndex (1,5,7),true,(71683/500000)⟩⟩, .regular ⟨.polynomial 54,[25, 552, 56, 585, 13, 40, 546],⟨areaIndex (2,5,7),true,(133413/1000000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(133413/1000000)⟩, ⟨areaIndex (1,5,7),true,(71683/500000)⟩, ⟨areaIndex (2,3,8),true,(135567/1000000)⟩,
   ⟨areaIndex (0,2,3),false,(35329/50000)⟩, ⟨areaIndex (1,4,8),true,(101701/1000000)⟩, ⟨areaIndex (0,1,9),true,(8383/40000)⟩,
   ⟨areaIndex (3,5,7),true,(139331/1000000)⟩, ⟨areaIndex (2,8,9),true,(213111/1000000)⟩, ⟨areaIndex (1,8,9),true,(225351/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(10377/62500)⟩, ⟨areaIndex (3,7,9),true,(13073/62500)⟩, ⟨areaIndex (0,7,9),true,(36203/250000)⟩] ++ state43

theorem steps44_checked : replay facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.polynomial 65,[18, 547, 554],⟨areaIndex (0,8,9),false,(628569/1000000)⟩⟩, .regular ⟨.polynomial 20,[5, 9, 555],⟨areaIndex (1,4,9),true,(105013/250000)⟩⟩,
   .regular ⟨.polynomial 21,[4, 569, 565],⟨areaIndex (2,3,4),true,(321567/1000000)⟩⟩, .regular ⟨.polynomial 75,[53, 3, 9],⟨areaIndex (2,3,5),true,(452587/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[55, 4, 45],⟨areaIndex (2,4,5),true,(61081/125000)⟩⟩, .regular ⟨.polynomial 23,[572, 12, 559],⟨areaIndex (2,4,9),true,(399111/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[6, 51, 50],⟨areaIndex (2,5,8),true,(394821/1000000)⟩⟩, .regular ⟨.polynomial 24,[570, 567, 24],⟨areaIndex (3,4,5),true,(88187/250000)⟩⟩,
   .regular ⟨.polynomial 25,[14, 18, 561],⟨areaIndex (3,5,9),true,(441499/1000000)⟩⟩, .regular ⟨.polynomial 56,[26, 549, 563],⟨areaIndex (5,8,9),false,(146331/250000)⟩⟩,
   .regular ⟨.polynomial 26,[566, 564, 19],⟨areaIndex (4,7,9),true,(11001/31250)⟩⟩, .support 57 ⟨areaIndex (3,4,7), areaIndex (2,3,4), areaIndex (2,4,7), (1023/1000)⟩ [575, 57] ⟨areaIndex (2,4,7),true,(27481/200000)⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(27481/200000)⟩, ⟨areaIndex (4,7,9),true,(11001/31250)⟩, ⟨areaIndex (5,8,9),false,(146331/250000)⟩,
   ⟨areaIndex (3,5,9),true,(441499/1000000)⟩, ⟨areaIndex (3,4,5),true,(88187/250000)⟩, ⟨areaIndex (2,5,8),true,(394821/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(399111/1000000)⟩, ⟨areaIndex (2,4,5),true,(61081/125000)⟩, ⟨areaIndex (2,3,5),true,(452587/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(321567/1000000)⟩, ⟨areaIndex (1,4,9),true,(105013/250000)⟩, ⟨areaIndex (0,8,9),false,(628569/1000000)⟩] ++ state44

theorem steps45_checked : replay facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step :=
  [.support 77 ⟨areaIndex (2,3,4), areaIndex (3,4,7), areaIndex (2,3,7), (1023/1000)⟩ [9, 51] ⟨areaIndex (2,3,7),true,(184373/1000000)⟩, .regular ⟨.polynomial 29,[5],⟨areaIndex (2,3,5),false,(161813/250000)⟩⟩,
   .regular ⟨.polynomial 29,[10],⟨areaIndex (3,4,5),false,(547413/1000000)⟩⟩, .regular ⟨.polynomial 30,[12],⟨areaIndex (2,4,5),false,(678433/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[11],⟨areaIndex (2,3,4),false,(63919/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,8, false⟩,[569, 593, 29, 50, 42, 59, 584],⟨areaIndex (2,7,8),true,(64479/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[21, 5, 607, 50, 53, 11, 578],⟨areaIndex (5,7,8),true,(33537/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[566, 8, 30, 31, 618, 38, 597],⟨areaIndex (1,2,7),true,(48527/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,4,5, false⟩,[19, 29, 31, 58, 608, 37, 49],⟨areaIndex (4,5,7),true,(27787/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[7, 27, 21, 8, 4, 6],⟨areaIndex (3,4,7),false,(426817/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[7, 39, 582, 585, 611, 34, 608],⟨areaIndex (0,7,8),true,(55553/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,4,5, true⟩,[563, 576, 12, 2, 563],⟨areaIndex (4,5,7),false,(10001/25000)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(10001/25000)⟩, ⟨areaIndex (0,7,8),true,(55553/500000)⟩, ⟨areaIndex (3,4,7),false,(426817/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(27787/125000)⟩, ⟨areaIndex (1,2,7),true,(48527/500000)⟩, ⟨areaIndex (5,7,8),true,(33537/250000)⟩,
   ⟨areaIndex (2,7,8),true,(64479/500000)⟩, ⟨areaIndex (2,3,4),false,(63919/125000)⟩, ⟨areaIndex (2,4,5),false,(678433/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(547413/1000000)⟩, ⟨areaIndex (2,3,5),false,(161813/250000)⟩, ⟨areaIndex (2,3,7),true,(184373/1000000)⟩] ++ state45

theorem steps46_checked : replay facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,9), 7,4,9, false⟩,[564, 577, 13, 3, 564],⟨areaIndex (4,7,9),false,(33111/62500)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,0,5, true⟩,[0, 34, 579, 581, 613, 611, 41],⟨areaIndex (0,5,8),true,(98701/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,7,9), 8,4,5, false⟩,[1, 35, 580, 582, 5, 55],⟨areaIndex (4,5,8),true,(83849/500000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,8), 7,0,1, false⟩,[17, 36, 580, 8, 624, 54, 32],⟨areaIndex (0,1,7),true,(82717/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,8), 7,0,2, false⟩,[18, 37, 581, 9, 623, 53, 42],⟨areaIndex (0,2,7),true,(2447/15625)⟩⟩, .regular ⟨.barycentric ⟨(5,9,8), 7,2,4, true⟩,[19, 38, 582, 10, 13, 596, 23],⟨areaIndex (2,4,7),false,(61781/200000)⟩⟩,
   .regular ⟨.polynomial 32,[7, 586],⟨areaIndex (0,4,9),true,(177739/250000)⟩⟩, .regular ⟨.polynomial 33,[587, 12],⟨areaIndex (4,5,9),true,(366999/500000)⟩⟩,
   .regular ⟨.polynomial 34,[4, 44, 608],⟨areaIndex (0,1,4),true,(114503/250000)⟩⟩, .regular ⟨.polynomial 37,[4, 45, 21],⟨areaIndex (0,2,4),true,(493591/1000000)⟩⟩,
   .regular ⟨.polynomial 76,[21, 34, 40],⟨areaIndex (2,3,5),true,(457117/1000000)⟩⟩, .regular ⟨.polynomial 40,[23, 35, 14],⟨areaIndex (2,4,5),true,(246557/500000)⟩⟩]

def state47 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(246557/500000)⟩, ⟨areaIndex (2,3,5),true,(457117/1000000)⟩, ⟨areaIndex (0,2,4),true,(493591/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(114503/250000)⟩, ⟨areaIndex (4,5,9),true,(366999/500000)⟩, ⟨areaIndex (0,4,9),true,(177739/250000)⟩,
   ⟨areaIndex (2,4,7),false,(61781/200000)⟩, ⟨areaIndex (0,2,7),true,(2447/15625)⟩, ⟨areaIndex (0,1,7),true,(82717/500000)⟩,
   ⟨areaIndex (4,5,8),true,(83849/500000)⟩, ⟨areaIndex (0,5,8),true,(98701/1000000)⟩, ⟨areaIndex (4,7,9),false,(33111/62500)⟩] ++ state46

theorem steps47_checked : replay facts clauses state46 steps47 = some state47 := by decide +kernel

def steps48 : List Step :=
  [.regular ⟨.polynomial 41,[36, 18, 17],⟨areaIndex (2,5,8),true,(396519/1000000)⟩⟩, .regular ⟨.polynomial 0,[600, 597, 10],⟨areaIndex (3,4,5),true,(176849/500000)⟩⟩,
   .regular ⟨.polynomial 67,[19, 591, 47],⟨areaIndex (5,8,9),true,(19659/50000)⟩⟩, .regular ⟨.polynomial 46,[51, 593, 8, 595, 14],⟨areaIndex (0,4,8),true,(999/6250)⟩⟩,
   .regular ⟨.polynomial 47,[19, 594, 8, 596, 15],⟨areaIndex (4,5,8),true,(167873/1000000)⟩⟩, .regular ⟨.polynomial 48,[636, 9, 629, 54, 25],⟨areaIndex (0,5,9),true,(12681/100000)⟩⟩,
   .regular ⟨.polynomial 70,[630, 48, 628, 4, 18],⟨areaIndex (0,3,5),true,(114617/1000000)⟩⟩, .regular ⟨.polynomial 6,[48, 37, 12, 621, 588],⟨areaIndex (0,2,9),true,(83731/500000)⟩⟩,
   .regular ⟨.polynomial 7,[0, 12, 2, 38, 591],⟨areaIndex (2,5,9),true,(4929/25000)⟩⟩, .regular ⟨.polynomial 49,[42, 631, 7, 16, 9, 634, 31],⟨areaIndex (0,4,7),true,(202637/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[14, 26, 1, 622, 40, 47, 30],⟨areaIndex (1,7,9),true,(216369/1000000)⟩⟩, .regular ⟨.polynomial 68,[633, 41, 600, 13, 5, 35, 31],⟨areaIndex (0,7,9),true,(29611/200000)⟩⟩]

def state48 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(29611/200000)⟩, ⟨areaIndex (1,7,9),true,(216369/1000000)⟩, ⟨areaIndex (0,4,7),true,(202637/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(4929/25000)⟩, ⟨areaIndex (0,2,9),true,(83731/500000)⟩, ⟨areaIndex (0,3,5),true,(114617/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(12681/100000)⟩, ⟨areaIndex (4,5,8),true,(167873/1000000)⟩, ⟨areaIndex (0,4,8),true,(999/6250)⟩,
   ⟨areaIndex (5,8,9),true,(19659/50000)⟩, ⟨areaIndex (3,4,5),true,(176849/500000)⟩, ⟨areaIndex (2,5,8),true,(396519/1000000)⟩] ++ state47

theorem steps48_checked : replay facts clauses state47 steps48 = some state48 := by decide +kernel

def steps49 : List Step :=
  [.regular ⟨.polynomial 50,[54, 42, 601, 45, 39, 36, 32],⟨areaIndex (3,7,9),true,(26933/125000)⟩⟩, .regular ⟨.polynomial 69,[30, 43, 10, 37, 602, 616, 33],⟨areaIndex (7,8,9),true,(171297/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[617, 41, 604, 15, 44, 610, 35],⟨areaIndex (2,8,9),true,(22047/100000)⟩⟩, .regular ⟨.polynomial 14,[639, 2, 19, 640, 9, 615, 598],⟨areaIndex (3,5,7),true,(140523/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[651, 41, 630, 6, 8, 628, 22],⟨areaIndex (0,1,9),true,(217407/1000000)⟩⟩, .regular ⟨.polynomial 64,[39, 600, 10, 47, 648, 615, 21],⟨areaIndex (0,2,3),false,(351007/500000)⟩⟩,
   .regular ⟨.polynomial 52,[19, 608, 614, 48, 17, 616, 594],⟨areaIndex (2,3,8),true,(17233/125000)⟩⟩, .regular ⟨.polynomial 53,[22, 608, 53, 641, 2, 34, 602],⟨areaIndex (1,5,7),true,(147691/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[22, 609, 50, 642, 12, 35, 603],⟨areaIndex (2,5,7),true,(136623/1000000)⟩⟩, .regular ⟨.polynomial 19,[646, 9, 8],⟨areaIndex (0,3,9),true,(456519/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[18, 605, 612],⟨areaIndex (0,8,9),false,(627297/1000000)⟩⟩, .regular ⟨.polynomial 73,[36, 11, 9],⟨areaIndex (0,8,9),true,(215229/500000)⟩⟩]

def state49 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(215229/500000)⟩, ⟨areaIndex (0,8,9),false,(627297/1000000)⟩, ⟨areaIndex (0,3,9),true,(456519/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(136623/1000000)⟩, ⟨areaIndex (1,5,7),true,(147691/1000000)⟩, ⟨areaIndex (2,3,8),true,(17233/125000)⟩,
   ⟨areaIndex (0,2,3),false,(351007/500000)⟩, ⟨areaIndex (0,1,9),true,(217407/1000000)⟩, ⟨areaIndex (3,5,7),true,(140523/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(22047/100000)⟩, ⟨areaIndex (7,8,9),true,(171297/1000000)⟩, ⟨areaIndex (3,7,9),true,(26933/125000)⟩] ++ state48

theorem steps49_checked : replay facts clauses state48 steps49 = some state49 := by decide +kernel

def steps50 : List Step :=
  [.regular ⟨.polynomial 78,[636, 4, 39],⟨areaIndex (1,4,5),true,(462987/1000000)⟩⟩, .regular ⟨.polynomial 21,[6, 628, 624],⟨areaIndex (2,3,4),true,(40483/125000)⟩⟩,
   .regular ⟨.polynomial 22,[50, 5, 41],⟨areaIndex (2,4,5),true,(124081/250000)⟩⟩, .regular ⟨.polynomial 23,[630, 12, 617],⟨areaIndex (2,4,9),true,(40647/100000)⟩⟩,
   .regular ⟨.polynomial 66,[7, 46, 45],⟨areaIndex (2,5,8),true,(399729/1000000)⟩⟩, .regular ⟨.polynomial 24,[628, 625, 24],⟨areaIndex (3,4,5),true,(353873/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[14, 17, 619],⟨areaIndex (3,5,9),true,(448987/1000000)⟩⟩, .regular ⟨.polynomial 56,[26, 607, 621],⟨areaIndex (5,8,9),false,(584199/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[624, 622, 18],⟨areaIndex (4,7,9),true,(357297/1000000)⟩⟩, .support 77 ⟨areaIndex (2,3,4), areaIndex (3,4,7), areaIndex (2,3,7), (1023/1000)⟩ [7, 47] ⟨areaIndex (2,3,7),true,(188741/1000000)⟩,
   .regular ⟨.polynomial 29,[4],⟨areaIndex (2,3,5),false,(646127/1000000)⟩⟩, .regular ⟨.polynomial 30,[9],⟨areaIndex (2,4,5),false,(84517/125000)⟩⟩]

def state50 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(84517/125000)⟩, ⟨areaIndex (2,3,5),false,(646127/1000000)⟩, ⟨areaIndex (2,3,7),true,(188741/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(357297/1000000)⟩, ⟨areaIndex (5,8,9),false,(584199/1000000)⟩, ⟨areaIndex (3,5,9),true,(448987/1000000)⟩,
   ⟨areaIndex (3,4,5),true,(353873/1000000)⟩, ⟨areaIndex (2,5,8),true,(399729/1000000)⟩, ⟨areaIndex (2,4,9),true,(40647/100000)⟩,
   ⟨areaIndex (2,4,5),true,(124081/250000)⟩, ⟨areaIndex (2,3,4),true,(40483/125000)⟩, ⟨areaIndex (1,4,5),true,(462987/1000000)⟩] ++ state49

theorem steps50_checked : replay facts clauses state49 steps50 = some state50 := by decide +kernel

def steps51 : List Step :=
  [.regular ⟨.polynomial 30,[9],⟨areaIndex (2,3,4),false,(125919/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[19, 3, 662, 44, 47, 8, 633],⟨areaIndex (5,7,8),true,(67583/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,4,5, false⟩,[15, 24, 26, 51, 662, 33, 42],⟨areaIndex (4,5,7),true,(56051/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[2, 638, 642, 20, 2],⟨areaIndex (2,3,8),false,(79419/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,8), 7,2,4, true⟩,[8, 26, 629, 2, 4, 643, 12],⟨areaIndex (2,4,7),false,(151607/500000)⟩⟩]

def state51 : List Endpoint :=
  [⟨areaIndex (2,4,7),false,(151607/500000)⟩, ⟨areaIndex (2,3,8),false,(79419/250000)⟩, ⟨areaIndex (4,5,7),true,(56051/250000)⟩,
   ⟨areaIndex (5,7,8),true,(67583/500000)⟩, ⟨areaIndex (2,3,4),false,(125919/250000)⟩] ++ state50

theorem steps51_checked : replay facts clauses state50 steps51 = some state51 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,9),true,(217407/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(456519/1000000)⟩, ⟨areaIndex (0,4,7),true,(202637/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(177739/250000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(29611/200000)⟩,
   ⟨areaIndex (0,8,9),true,(215229/500000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(462987/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(216369/1000000)⟩, ⟨areaIndex (2,3,5),false,(646127/1000000)⟩, ⟨areaIndex (2,3,8),false,(79419/250000)⟩,
   ⟨areaIndex (2,4,7),false,(151607/500000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(40647/100000)⟩,
   ⟨areaIndex (3,4,5),true,(353873/1000000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(448987/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(26933/125000)⟩, ⟨areaIndex (4,5,7),true,(56051/250000)⟩, ⟨areaIndex (4,5,9),true,(366999/500000)⟩,
   ⟨areaIndex (4,7,9),true,(357297/1000000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩]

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
  have hb43 := replay_sound hs hx hr hb42 steps42_checked
  have hb44 := replay_sound hs hx hr hb43 steps43_checked
  have hb45 := replay_sound hs hx hr hb44 steps44_checked
  have hb46 := replay_sound hs hx hr hb45 steps45_checked
  have hb47 := replay_sound hs hx hr hb46 steps46_checked
  have hb48 := replay_sound hs hx hr hb47 steps47_checked
  have hb49 := replay_sound hs hx hr hb48 steps48_checked
  have hb50 := replay_sound hs hx hr hb49 steps49_checked
  have hb51 := replay_sound hs hx hr hb50 steps50_checked
  have hb52 := replay_sound hs hx hr hb51 steps51_checked
  have hsub : exported.all (state51.contains) = true := by decide +kernel
  intro e he
  exact hb52 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmppmmmppmStage0
