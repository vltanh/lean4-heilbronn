module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage AB_EF/rmppmmmpmp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmppmmmpmpStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(836079/1000000)), ((21139/200000),(589857/1000000)), ((93/250),(881577/1000000)), ((83193/200000),(907/1000)), ((21139/200000),(135963/200000)), ((83193/200000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((105659/1000000),(567323/1000000)), ((212863/1000000),(195829/250000)), ((137607/500000),(907/1000)), ((101793/200000),(907/1000)), ((71/100),(1)), ((119863/1000000),(277953/500000))]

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
   Bracket.fact (1,4,7) true, Bracket.fact (4,8,9) false, Bracket.fact (5,7,9) true,
   Bracket.fact (0,2,8) true, Bracket.fact (1,5,8) false, Bracket.fact (0,8,9) false,
   Bracket.fact (0,2,7) true, Bracket.fact (3,5,7) true, Bracket.fact (1,5,7) false,
   Bracket.fact (1,4,8) false, Bracket.fact (4,7,9) true, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(78532958113/100000000000)⟩, ⟨areaIndex (3,5,9),false,(814107/1000000)⟩, ⟨areaIndex (3,4,9),false,(347/500)⟩,
   ⟨areaIndex (3,4,5),false,(116807/200000)⟩, ⟨areaIndex (2,4,5),false,(79765106967/100000000000)⟩, ⟨areaIndex (2,3,5),false,(241351/250000)⟩,
   ⟨areaIndex (2,3,4),false,(173907727/200000000)⟩, ⟨areaIndex (1,5,9),false,(95306148467/100000000000)⟩, ⟨areaIndex (1,4,5),false,(135963/200000)⟩,
   ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,2,3),false,(898601322417/1000000000000)⟩,
   ⟨areaIndex (0,1,4),false,(332534497341/500000000000)⟩, ⟨areaIndex (0,1,3),false,(877912248297/1000000000000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(279/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(279/1000)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(83193/200000)⟩,
   ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,5,9),true,(279/1000)⟩,
   ⟨areaIndex (1,5,8),true,(279/1000)⟩, ⟨areaIndex (1,5,7),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩,
   ⟨areaIndex (1,4,5),true,(279/1000)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩, ⟨areaIndex (1,3,4),true,(164275547/500000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,5),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(279/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,2,8),true,(279/1000)⟩,
   ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,1,8),true,(279/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (78532958113/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cap_seed hs (3,4,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.2
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (116807/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (79765106967/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (173907727/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (95306148467/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (135963/200000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (787137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (898601322417/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (332534497341/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (877912248297/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (164275547/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .plucker ⟨1,3,4,5,9⟩

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨3,2,4,5,8⟩

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨5,0,3,4,9⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨5,2,3,4,9⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨9,2,3,4,5⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .six 1 4 0 3 7 9

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .six 2 5 1 3 4 7

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .affine (0,3,7,9)

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .affine (2,3,4,8)

def clause9 : Clause := [(relation9.index facts true).getD []]

def terms10 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause10 : Clause := [(terms10.index facts).getD []]

theorem clause10_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause10).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms10 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms10,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms11 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause11 : Clause := [(terms11.index facts).getD []]

theorem clause11_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause11).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms11 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms11,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms12 : SignedPoly := [((1),[(0,5,9),(0,3,9)]), ((1156/625),[(0,5,9)]), ((1156/625),[(0,3,5)])]

def clause12 : Clause := [(terms12.index facts).getD []]

theorem clause12_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause12).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms12 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 9) (b := 3)
        (c := 4) (d := 5) (e := 0) (by decide +kernel)
      have he0 := UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (3,4,9) true hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((66/125) : ℝ)^2 ≤ sarea (W 9) (W 3) (W 4) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((66/125) : ℝ)^2 ≤ sarea (W 3) (W 4) (W 5) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (0,4,5) true hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((38/125) : ℝ)^2 ≤ sarea (W 4) (W 5) (W 0) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (66/125)) (v := (66/125))
        (w := (38/125)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms12,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms13 : SignedPoly := [((-1),[(2,5,9),(2,4,5)]), ((1156/625),[(2,5,9)]), ((-1156/625),[(2,4,9)])]

def clause13 : Clause := [(terms13.index facts).getD []]

theorem clause13_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause13).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms13 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 2) (b := 9)
        (c := 3) (d := 4) (e := 5) (by decide +kernel)
      have he0 := UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (2,3,9) false hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((38/125) : ℝ)^2 ≤ sarea (W 2) (W 9) (W 3) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (3,4,9) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((66/125) : ℝ)^2 ≤ sarea (W 9) (W 3) (W 4) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((66/125) : ℝ)^2 ≤ sarea (W 3) (W 4) (W 5) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (38/125)) (v := (66/125))
        (w := (66/125)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms13,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation14 : Relation := .fan (0,1,8) 7

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .fan (0,2,3) 7

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .fan (0,3,9) 7

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .fan (1,4,5) 7

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .fan (2,3,4) 8

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .fan (2,4,5) 7

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .fan (2,5,8) 7

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .fan (2,5,9) 7

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .six 0 7 2 3 4 5

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .six 4 8 2 3 5 9

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .six 1 7 2 3 5 9

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .six 5 8 2 3 4 9

def clause25 : Clause := [(relation25.index facts false).getD []]

def terms26 : SignedPoly := [((1),[(3,4,7),(2,3,4)]), ((-1023/1000),[(3,4,7)]), ((1023/1000),[(2,4,7)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 4) (b := 7) (c := 1) (d := 2) (e := 3) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation27 : Relation := .six 1 7 2 5 8 9

def clause27 : Clause := [(relation27.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   clause10_holds S hs,
   clause11_holds S hs,
   clause12_holds S hs,
   clause13_holds S hs,
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   clause26_holds S hs,
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[38, 32, 37, 36, 9],⟨areaIndex (1,4,9),true,(5939/50000)⟩⟩, .regular ⟨.polynomial 1,[31, 19, 30, 21, 4],⟨areaIndex (2,3,8),true,(13833/125000)⟩⟩,
   .regular ⟨.polynomial 2,[31, 21, 30, 24, 8],⟨areaIndex (3,5,9),true,(81653/500000)⟩⟩, .regular ⟨.polynomial 3,[53, 0, 49, 25, 3],⟨areaIndex (0,3,5),true,(118457/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[31, 1, 27, 26, 9],⟨areaIndex (4,5,9),true,(5113/40000)⟩⟩, .regular ⟨.polynomial 5,[33, 0, 28, 24, 6],⟨areaIndex (2,4,9),true,(110217/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[58, 5, 50, 44, 57, 41, 18],⟨areaIndex (3,7,9),true,(50783/500000)⟩⟩, .regular ⟨.polynomial 7,[45, 31, 28, 49, 42, 36, 11],⟨areaIndex (1,3,7),true,(59667/500000)⟩⟩,
   .regular ⟨.polynomial 8,[60, 52, 1],⟨areaIndex (0,3,9),true,(143783/500000)⟩⟩, .regular ⟨.polynomial 9,[7, 34, 29],⟨areaIndex (2,3,4),true,(37083/125000)⟩⟩,
   .regular ⟨.polynomial 10,[32],⟨areaIndex (2,3,5),false,(721/1000)⟩⟩, .regular ⟨.polynomial 11,[1],⟨areaIndex (2,4,5),false,(87917/125000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(87917/125000)⟩, ⟨areaIndex (2,3,5),false,(721/1000)⟩, ⟨areaIndex (2,3,4),true,(37083/125000)⟩,
   ⟨areaIndex (0,3,9),true,(143783/500000)⟩, ⟨areaIndex (1,3,7),true,(59667/500000)⟩, ⟨areaIndex (3,7,9),true,(50783/500000)⟩,
   ⟨areaIndex (2,4,9),true,(110217/1000000)⟩, ⟨areaIndex (4,5,9),true,(5113/40000)⟩, ⟨areaIndex (0,3,5),true,(118457/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(81653/500000)⟩, ⟨areaIndex (2,3,8),true,(13833/125000)⟩, ⟨areaIndex (1,4,9),true,(5939/50000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[39],⟨areaIndex (2,3,4),false,(721/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[26, 5, 65, 69, 63, 49, 35],⟨areaIndex (4,5,7),true,(132407/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,5,8, true⟩,[27, 6, 66, 70, 61, 47, 32],⟨areaIndex (5,7,8),true,(112703/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,8, false⟩,[27, 50, 64, 71, 68, 55, 40],⟨areaIndex (2,7,8),true,(119009/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,3,9, true⟩,[28, 51, 65, 72, 7, 53, 35],⟨areaIndex (3,7,9),true,(18277/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[25, 3, 51, 52, 60, 7, 46],⟨areaIndex (2,3,7),true,(165043/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,9, false⟩,[26, 4, 52, 53, 57, 12, 41],⟨areaIndex (2,7,9),true,(151/1250)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,3,4, false⟩,[26, 33, 50, 53, 57, 41, 38],⟨areaIndex (3,4,7),true,(56767/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,2,5, false⟩,[7, 40, 45, 18, 9, 8],⟨areaIndex (2,5,8),false,(625289/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[0, 6, 5, 45, 79, 78, 76],⟨areaIndex (0,1,7),true,(15083/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, false⟩,[25, 38, 40, 42, 12, 51],⟨areaIndex (2,3,8),true,(28369/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[26, 39, 41, 43, 12, 11],⟨areaIndex (2,5,8),false,(301689/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(301689/500000)⟩, ⟨areaIndex (2,3,8),true,(28369/250000)⟩, ⟨areaIndex (0,1,7),true,(15083/125000)⟩,
   ⟨areaIndex (2,5,8),false,(625289/1000000)⟩, ⟨areaIndex (3,4,7),true,(56767/200000)⟩, ⟨areaIndex (2,7,9),true,(151/1250)⟩,
   ⟨areaIndex (2,3,7),true,(165043/1000000)⟩, ⟨areaIndex (3,7,9),true,(18277/125000)⟩, ⟨areaIndex (2,7,8),true,(119009/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(112703/1000000)⟩, ⟨areaIndex (4,5,7),true,(132407/1000000)⟩, ⟨areaIndex (2,3,4),false,(721/1000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 8,0,5, true⟩,[26, 39, 41, 44, 20, 74, 70],⟨areaIndex (0,5,8),true,(15167/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,1,7, true⟩,[27, 40, 42, 45, 17, 60, 56],⟨areaIndex (1,7,8),true,(6033/62500)⟩⟩,
   .support 12 ⟨areaIndex (0,5,9), areaIndex (0,3,9), areaIndex (0,3,5), (1156/625)⟩ [72, 36] ⟨areaIndex (0,3,5),true,(32053/200000)⟩, .support 13 ⟨areaIndex (2,5,9), areaIndex (2,4,5), areaIndex (2,4,9), (1156/625)⟩ [50, 15] ⟨areaIndex (2,4,9),true,(86453/500000)⟩,
   .regular ⟨.polynomial 14,[6, 73, 2],⟨areaIndex (0,1,8),true,(19387/62500)⟩⟩, .regular ⟨.polynomial 15,[83, 81, 11],⟨areaIndex (0,2,3),true,(351043/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[82, 74, 13],⟨areaIndex (0,3,9),true,(41527/125000)⟩⟩, .regular ⟨.polynomial 17,[66, 65, 17],⟨areaIndex (1,4,5),true,(318407/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[9, 57, 52],⟨areaIndex (2,3,4),true,(74869/250000)⟩⟩, .regular ⟨.polynomial 19,[59, 57, 19],⟨areaIndex (2,4,5),true,(318407/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[58, 18, 19],⟨areaIndex (2,5,8),true,(40589/125000)⟩⟩, .regular ⟨.polynomial 21,[59, 16, 49],⟨areaIndex (2,5,9),true,(767/2500)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(767/2500)⟩, ⟨areaIndex (2,5,8),true,(40589/125000)⟩, ⟨areaIndex (2,4,5),true,(318407/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(74869/250000)⟩, ⟨areaIndex (1,4,5),true,(318407/1000000)⟩, ⟨areaIndex (0,3,9),true,(41527/125000)⟩,
   ⟨areaIndex (0,2,3),true,(351043/1000000)⟩, ⟨areaIndex (0,1,8),true,(19387/62500)⟩, ⟨areaIndex (2,4,9),true,(86453/500000)⟩,
   ⟨areaIndex (0,3,5),true,(32053/200000)⟩, ⟨areaIndex (1,7,8),true,(6033/62500)⟩, ⟨areaIndex (0,5,8),true,(15167/125000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 1,[3, 54, 65, 56, 39],⟨areaIndex (2,3,8),true,(28481/250000)⟩⟩, .regular ⟨.polynomial 22,[4, 85, 59, 91, 3, 89, 26],⟨areaIndex (0,4,7),true,(57843/500000)⟩⟩,
   .regular ⟨.polynomial 7,[76, 62, 18, 80, 73, 67, 26],⟨areaIndex (1,3,7),true,(5439/40000)⟩⟩, .regular ⟨.polynomial 23,[68, 54, 3, 59, 67, 55, 40],⟨areaIndex (2,4,8),true,(93189/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[3, 0, 60],⟨areaIndex (2,3,4),true,(300113/1000000)⟩⟩, .regular ⟨.polynomial 11,[0],⟨areaIndex (2,4,5),false,(699887/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[8],⟨areaIndex (2,3,4),false,(681593/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[56, 4, 95, 21, 93, 11, 65],⟨areaIndex (4,5,7),true,(71221/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,3, false⟩,[56, 79, 6, 22, 14, 87, 3],⟨areaIndex (2,3,7),true,(8333/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,3,9, true⟩,[57, 80, 7, 23, 14, 82, 64],⟨areaIndex (3,7,9),true,(40049/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[57, 1, 98, 100, 21, 11, 64],⟨areaIndex (5,7,8),true,(30559/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,8, false⟩,[55, 3, 81, 82, 87, 7, 12],⟨areaIndex (2,7,8),true,(31181/250000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(31181/250000)⟩, ⟨areaIndex (5,7,8),true,(30559/250000)⟩, ⟨areaIndex (3,7,9),true,(40049/250000)⟩,
   ⟨areaIndex (2,3,7),true,(8333/50000)⟩, ⟨areaIndex (4,5,7),true,(71221/500000)⟩, ⟨areaIndex (2,3,4),false,(681593/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(699887/1000000)⟩, ⟨areaIndex (2,3,4),true,(300113/1000000)⟩, ⟨areaIndex (2,4,8),true,(93189/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(5439/40000)⟩, ⟨areaIndex (0,4,7),true,(57843/500000)⟩, ⟨areaIndex (2,3,8),true,(28481/250000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 7,2,9, false⟩,[56, 4, 82, 83, 87, 20, 12],⟨areaIndex (2,7,9),true,(133179/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[6, 69, 9, 12, 90, 10, 84],⟨areaIndex (1,7,8),true,(791/8000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[26, 3, 2, 74, 108, 107, 21],⟨areaIndex (0,1,7),true,(31619/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[54, 67, 69, 71, 103, 13, 99],⟨areaIndex (0,7,8),true,(24153/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, false⟩,[55, 68, 70, 72, 11, 81],⟨areaIndex (2,3,8),true,(57013/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[56, 69, 71, 73, 42, 11],⟨areaIndex (2,5,8),false,(602829/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,0,5, true⟩,[56, 69, 71, 74, 27, 104, 100],⟨areaIndex (0,5,8),true,(63469/500000)⟩⟩, .support 13 ⟨areaIndex (2,5,9), areaIndex (2,4,5), areaIndex (2,4,9), (1156/625)⟩ [19, 13] ⟨areaIndex (2,4,9),true,(190707/1000000)⟩,
   .regular ⟨.polynomial 14,[5, 4, 6],⟨areaIndex (0,1,8),true,(321963/1000000)⟩⟩, .regular ⟨.polynomial 15,[111, 109, 12],⟨areaIndex (0,2,3),true,(17633/50000)⟩⟩,
   .regular ⟨.polynomial 16,[110, 102, 12],⟨areaIndex (0,3,9),true,(86549/250000)⟩⟩, .regular ⟨.polynomial 17,[94, 93, 15],⟨areaIndex (1,4,5),true,(164221/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(164221/500000)⟩, ⟨areaIndex (0,3,9),true,(86549/250000)⟩, ⟨areaIndex (0,2,3),true,(17633/50000)⟩,
   ⟨areaIndex (0,1,8),true,(321963/1000000)⟩, ⟨areaIndex (2,4,9),true,(190707/1000000)⟩, ⟨areaIndex (0,5,8),true,(63469/500000)⟩,
   ⟨areaIndex (2,5,8),false,(602829/1000000)⟩, ⟨areaIndex (2,3,8),true,(57013/500000)⟩, ⟨areaIndex (0,7,8),true,(24153/250000)⟩,
   ⟨areaIndex (0,1,7),true,(31619/250000)⟩, ⟨areaIndex (1,7,8),true,(791/8000)⟩, ⟨areaIndex (2,7,9),true,(133179/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 18,[7, 20, 80],⟨areaIndex (2,3,4),true,(60043/200000)⟩⟩, .regular ⟨.polynomial 19,[87, 85, 17],⟨areaIndex (2,4,5),true,(164221/500000)⟩⟩,
   .regular ⟨.polynomial 20,[86, 14, 15],⟨areaIndex (2,5,8),true,(8499/25000)⟩⟩, .regular ⟨.polynomial 21,[87, 14, 77],⟨areaIndex (2,5,9),true,(319179/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[3, 82, 93, 84, 67],⟨areaIndex (2,3,8),true,(57021/500000)⟩⟩, .regular ⟨.polynomial 2,[94, 84, 93, 87, 22],⟨areaIndex (3,5,9),true,(208337/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[5, 114, 88, 120, 4, 118, 55],⟨areaIndex (0,4,7),true,(29269/250000)⟩⟩, .regular ⟨.polynomial 24,[1, 108, 3, 28, 95, 101, 56],⟨areaIndex (1,7,9),true,(99063/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[106, 92, 48, 110, 103, 97, 26],⟨areaIndex (1,3,7),true,(27329/200000)⟩⟩, .regular ⟨.polynomial 23,[98, 84, 5, 89, 97, 85, 70],⟨areaIndex (2,4,8),true,(94603/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[89, 7, 14, 88, 98, 86, 27],⟨areaIndex (5,8,9),true,(44467/250000)⟩⟩, .regular ⟨.polynomial 9,[6, 1, 91],⟨areaIndex (2,3,4),true,(60329/200000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(60329/200000)⟩, ⟨areaIndex (5,8,9),true,(44467/250000)⟩, ⟨areaIndex (2,4,8),true,(94603/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(27329/200000)⟩, ⟨areaIndex (1,7,9),true,(99063/1000000)⟩, ⟨areaIndex (0,4,7),true,(29269/250000)⟩,
   ⟨areaIndex (3,5,9),true,(208337/1000000)⟩, ⟨areaIndex (2,3,8),true,(57021/500000)⟩, ⟨areaIndex (2,5,9),true,(319179/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(8499/25000)⟩, ⟨areaIndex (2,4,5),true,(164221/500000)⟩, ⟨areaIndex (2,3,4),true,(60043/200000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.support 26 ⟨areaIndex (3,4,7), areaIndex (2,3,4), areaIndex (2,4,7), (1023/1000)⟩ [52, 29] ⟨areaIndex (2,4,7),true,(23681/250000)⟩, .regular ⟨.polynomial 11,[1],⟨areaIndex (2,4,5),false,(139671/200000)⟩⟩,
   .regular ⟨.polynomial 11,[12],⟨areaIndex (2,3,4),false,(335779/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[88, 6, 127, 24, 125, 15, 97],⟨areaIndex (4,5,7),true,(144737/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,3, false⟩,[88, 111, 9, 25, 18, 119, 4],⟨areaIndex (2,3,7),true,(168987/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,3,9, true⟩,[89, 112, 10, 26, 18, 114, 96],⟨areaIndex (3,7,9),true,(163777/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[89, 1, 130, 132, 23, 15, 96],⟨areaIndex (5,7,8),true,(124941/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,8, false⟩,[87, 3, 113, 114, 119, 9, 16],⟨areaIndex (2,7,8),true,(127003/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,9, false⟩,[88, 4, 114, 115, 119, 24, 16],⟨areaIndex (2,7,9),true,(34327/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[27, 2, 1, 105, 139, 138, 24],⟨areaIndex (0,1,7),true,(64161/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[85, 98, 100, 102, 134, 15, 130],⟨areaIndex (0,7,8),true,(96833/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, false⟩,[86, 99, 101, 103, 11, 112],⟨areaIndex (2,3,8),true,(11427/100000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(11427/100000)⟩, ⟨areaIndex (0,7,8),true,(96833/1000000)⟩, ⟨areaIndex (0,1,7),true,(64161/500000)⟩,
   ⟨areaIndex (2,7,9),true,(34327/250000)⟩, ⟨areaIndex (2,7,8),true,(127003/1000000)⟩, ⟨areaIndex (5,7,8),true,(124941/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(163777/1000000)⟩, ⟨areaIndex (2,3,7),true,(168987/1000000)⟩, ⟨areaIndex (4,5,7),true,(144737/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(335779/500000)⟩, ⟨areaIndex (2,4,5),false,(139671/200000)⟩, ⟨areaIndex (2,4,7),true,(23681/250000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[87, 100, 102, 104, 73, 10],⟨areaIndex (2,5,8),false,(120517/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,9, false⟩,[88, 101, 103, 105, 113, 29, 21],⟨areaIndex (2,8,9),true,(72287/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,1,7, true⟩,[88, 101, 103, 106, 17, 121, 18],⟨areaIndex (1,7,8),true,(99661/1000000)⟩⟩, .support 13 ⟨areaIndex (2,5,9), areaIndex (2,4,5), areaIndex (2,4,9), (1156/625)⟩ [23, 13] ⟨areaIndex (2,4,9),true,(99333/500000)⟩,
   .regular ⟨.polynomial 14,[6, 5, 1],⟨areaIndex (0,1,8),true,(20301/62500)⟩⟩, .regular ⟨.polynomial 15,[143, 141, 12],⟨areaIndex (0,2,3),true,(354987/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[142, 134, 12],⟨areaIndex (0,3,9),true,(349777/1000000)⟩⟩, .regular ⟨.polynomial 17,[126, 125, 15],⟨areaIndex (1,4,5),true,(330737/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[8, 22, 112],⟨areaIndex (2,3,4),true,(301873/1000000)⟩⟩, .regular ⟨.polynomial 19,[20, 117, 17],⟨areaIndex (2,4,5),true,(332461/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[118, 14, 15],⟨areaIndex (2,5,8),true,(21559/62500)⟩⟩, .regular ⟨.polynomial 21,[119, 14, 109],⟨areaIndex (2,5,9),true,(80827/250000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(80827/250000)⟩, ⟨areaIndex (2,5,8),true,(21559/62500)⟩, ⟨areaIndex (2,4,5),true,(332461/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(301873/1000000)⟩, ⟨areaIndex (1,4,5),true,(330737/1000000)⟩, ⟨areaIndex (0,3,9),true,(349777/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(354987/1000000)⟩, ⟨areaIndex (0,1,8),true,(20301/62500)⟩, ⟨areaIndex (2,4,9),true,(99333/500000)⟩,
   ⟨areaIndex (1,7,8),true,(99661/1000000)⟩, ⟨areaIndex (2,8,9),true,(72287/500000)⟩, ⟨areaIndex (2,5,8),false,(120517/200000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 1,[3, 114, 125, 116, 99],⟨areaIndex (2,3,8),true,(57153/500000)⟩⟩, .regular ⟨.polynomial 22,[4, 145, 119, 151, 3, 149, 86],⟨areaIndex (0,4,7),true,(7363/62500)⟩⟩,
   .regular ⟨.polynomial 27,[27, 139, 12, 132, 2, 11, 13],⟨areaIndex (1,7,9),true,(20647/200000)⟩⟩, .regular ⟨.polynomial 7,[137, 123, 79, 141, 134, 128, 25],⟨areaIndex (1,3,7),true,(27389/200000)⟩⟩,
   .regular ⟨.polynomial 23,[129, 115, 4, 120, 128, 116, 101],⟨areaIndex (2,4,8),true,(3803/40000)⟩⟩, .regular ⟨.polynomial 25,[120, 6, 13, 119, 129, 117, 26],⟨areaIndex (5,8,9),true,(91849/500000)⟩⟩,
   .regular ⟨.polynomial 9,[5, 1, 122],⟨areaIndex (2,3,4),true,(302381/1000000)⟩⟩, .support 26 ⟨areaIndex (3,4,7), areaIndex (2,3,4), areaIndex (2,4,7), (1023/1000)⟩ [83, 28] ⟨areaIndex (2,4,7),true,(24377/250000)⟩,
   .regular ⟨.polynomial 11,[1],⟨areaIndex (2,4,5),false,(697619/1000000)⟩⟩, .regular ⟨.polynomial 11,[11],⟨areaIndex (2,3,4),false,(667539/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[119, 6, 158, 24, 156, 14, 128],⟨areaIndex (4,5,7),true,(145371/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,3, false⟩,[119, 142, 9, 25, 17, 150, 4],⟨areaIndex (2,3,7),true,(85017/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(85017/500000)⟩, ⟨areaIndex (4,5,7),true,(145371/1000000)⟩, ⟨areaIndex (2,3,4),false,(667539/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(697619/1000000)⟩, ⟨areaIndex (2,4,7),true,(24377/250000)⟩, ⟨areaIndex (2,3,4),true,(302381/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(91849/500000)⟩, ⟨areaIndex (2,4,8),true,(3803/40000)⟩, ⟨areaIndex (1,3,7),true,(27389/200000)⟩,
   ⟨areaIndex (1,7,9),true,(20647/200000)⟩, ⟨areaIndex (0,4,7),true,(7363/62500)⟩, ⟨areaIndex (2,3,8),true,(57153/500000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 7,3,9, true⟩,[120, 143, 10, 26, 17, 145, 127],⟨areaIndex (3,7,9),true,(82397/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[120, 1, 161, 163, 54, 14, 127],⟨areaIndex (5,7,8),true,(15687/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,8, false⟩,[118, 3, 144, 145, 150, 9, 15],⟨areaIndex (2,7,8),true,(511/4000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,9, false⟩,[119, 4, 145, 146, 150, 23, 15],⟨areaIndex (2,7,9),true,(138961/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[27, 2, 1, 136, 170, 169, 23],⟨areaIndex (0,1,7),true,(128777/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[116, 129, 131, 133, 165, 15, 161],⟨areaIndex (0,7,8),true,(1939/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, false⟩,[117, 130, 132, 134, 11, 143],⟨areaIndex (2,3,8),true,(114387/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[118, 131, 133, 135, 104, 10],⟨areaIndex (2,5,8),false,(602467/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,9, false⟩,[119, 132, 134, 136, 144, 28, 20],⟨areaIndex (2,8,9),true,(146499/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,1,7, true⟩,[119, 132, 134, 137, 17, 152, 18],⟨areaIndex (1,7,8),true,(5013/50000)⟩⟩,
   .support 13 ⟨areaIndex (2,5,9), areaIndex (2,4,5), areaIndex (2,4,9), (1156/625)⟩ [22, 13] ⟨areaIndex (2,4,9),true,(50341/250000)⟩, .regular ⟨.polynomial 14,[6, 5, 1],⟨areaIndex (0,1,8),true,(325987/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(325987/1000000)⟩, ⟨areaIndex (2,4,9),true,(50341/250000)⟩, ⟨areaIndex (1,7,8),true,(5013/50000)⟩,
   ⟨areaIndex (2,8,9),true,(146499/1000000)⟩, ⟨areaIndex (2,5,8),false,(602467/1000000)⟩, ⟨areaIndex (2,3,8),true,(114387/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(1939/20000)⟩, ⟨areaIndex (0,1,7),true,(128777/1000000)⟩, ⟨areaIndex (2,7,9),true,(138961/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(511/4000)⟩, ⟨areaIndex (5,7,8),true,(15687/125000)⟩, ⟨areaIndex (3,7,9),true,(82397/500000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 15,[174, 172, 12],⟨areaIndex (0,2,3),true,(178017/500000)⟩⟩, .regular ⟨.polynomial 16,[173, 165, 12],⟨areaIndex (0,3,9),true,(175397/500000)⟩⟩,
   .regular ⟨.polynomial 17,[157, 156, 15],⟨areaIndex (1,4,5),true,(331371/1000000)⟩⟩, .regular ⟨.polynomial 18,[8, 22, 143],⟨areaIndex (2,3,4),true,(151231/500000)⟩⟩,
   .regular ⟨.polynomial 19,[20, 148, 17],⟨areaIndex (2,4,5),true,(335879/1000000)⟩⟩, .regular ⟨.polynomial 20,[149, 14, 15],⟨areaIndex (2,5,8),true,(173123/500000)⟩⟩,
   .regular ⟨.polynomial 21,[150, 14, 140],⟨areaIndex (2,5,9),true,(324961/1000000)⟩⟩, .regular ⟨.polynomial 1,[3, 145, 156, 147, 130],⟨areaIndex (2,3,8),true,(143/1250)⟩⟩,
   .regular ⟨.polynomial 22,[4, 176, 150, 182, 3, 180, 117],⟨areaIndex (0,4,7),true,(4733/40000)⟩⟩, .regular ⟨.polynomial 27,[27, 170, 12, 163, 2, 11, 13],⟨areaIndex (1,7,9),true,(105049/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[168, 154, 110, 172, 165, 159, 25],⟨areaIndex (1,3,7),true,(13709/100000)⟩⟩, .regular ⟨.polynomial 23,[160, 146, 4, 151, 159, 147, 132],⟨areaIndex (2,4,8),true,(2977/31250)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(2977/31250)⟩, ⟨areaIndex (1,3,7),true,(13709/100000)⟩, ⟨areaIndex (1,7,9),true,(105049/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(4733/40000)⟩, ⟨areaIndex (2,3,8),true,(143/1250)⟩, ⟨areaIndex (2,5,9),true,(324961/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(173123/500000)⟩, ⟨areaIndex (2,4,5),true,(335879/1000000)⟩, ⟨areaIndex (2,3,4),true,(151231/500000)⟩,
   ⟨areaIndex (1,4,5),true,(331371/1000000)⟩, ⟨areaIndex (0,3,9),true,(175397/500000)⟩, ⟨areaIndex (0,2,3),true,(178017/500000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 25,[151, 6, 13, 150, 160, 148, 26],⟨areaIndex (5,8,9),true,(46431/250000)⟩⟩, .regular ⟨.polynomial 9,[5, 1, 153],⟨areaIndex (2,3,4),true,(37833/125000)⟩⟩,
   .support 26 ⟨areaIndex (3,4,7), areaIndex (2,3,4), areaIndex (2,4,7), (1023/1000)⟩ [114, 28] ⟨areaIndex (2,4,7),true,(98623/1000000)⟩, .regular ⟨.polynomial 11,[1],⟨areaIndex (2,4,5),false,(87167/125000)⟩⟩,
   .regular ⟨.polynomial 11,[11],⟨areaIndex (2,3,4),false,(664121/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[150, 6, 189, 24, 187, 14, 159],⟨areaIndex (4,5,7),true,(72767/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,3, false⟩,[150, 173, 9, 25, 17, 181, 4],⟨areaIndex (2,3,7),true,(85189/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,3,9, true⟩,[151, 174, 10, 26, 17, 176, 158],⟨areaIndex (3,7,9),true,(165063/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[151, 1, 192, 194, 85, 14, 158],⟨areaIndex (5,7,8),true,(31411/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,8, false⟩,[149, 3, 175, 176, 181, 9, 15],⟨areaIndex (2,7,8),true,(63977/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,9, false⟩,[150, 4, 176, 177, 181, 23, 15],⟨areaIndex (2,7,9),true,(139557/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[27, 2, 1, 167, 201, 200, 23],⟨areaIndex (0,1,7),true,(25793/200000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(25793/200000)⟩, ⟨areaIndex (2,7,9),true,(139557/1000000)⟩, ⟨areaIndex (2,7,8),true,(63977/500000)⟩,
   ⟨areaIndex (5,7,8),true,(31411/250000)⟩, ⟨areaIndex (3,7,9),true,(165063/1000000)⟩, ⟨areaIndex (2,3,7),true,(85189/500000)⟩,
   ⟨areaIndex (4,5,7),true,(72767/500000)⟩, ⟨areaIndex (2,3,4),false,(664121/1000000)⟩, ⟨areaIndex (2,4,5),false,(87167/125000)⟩,
   ⟨areaIndex (2,4,7),true,(98623/1000000)⟩, ⟨areaIndex (2,3,4),true,(37833/125000)⟩, ⟨areaIndex (5,8,9),true,(46431/250000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[147, 160, 162, 164, 196, 15, 192],⟨areaIndex (0,7,8),true,(12129/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, false⟩,[148, 161, 163, 165, 11, 174],⟨areaIndex (2,3,8),true,(1788/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[149, 162, 164, 166, 135, 10],⟨areaIndex (2,5,8),false,(301211/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,9, false⟩,[150, 163, 165, 167, 175, 28, 20],⟨areaIndex (2,8,9),true,(18399/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,1,7, true⟩,[150, 163, 165, 168, 17, 183, 18],⟨areaIndex (1,7,8),true,(50261/500000)⟩⟩, .support 13 ⟨areaIndex (2,5,9), areaIndex (2,4,5), areaIndex (2,4,9), (1156/625)⟩ [22, 13] ⟨areaIndex (2,4,9),true,(50611/250000)⟩,
   .regular ⟨.polynomial 14,[6, 5, 1],⟨areaIndex (0,1,8),true,(326519/1000000)⟩⟩, .regular ⟨.polynomial 15,[205, 203, 12],⟨areaIndex (0,2,3),true,(178189/500000)⟩⟩,
   .regular ⟨.polynomial 16,[204, 196, 12],⟨areaIndex (0,3,9),true,(351063/1000000)⟩⟩, .regular ⟨.polynomial 17,[188, 187, 15],⟨areaIndex (1,4,5),true,(165767/500000)⟩⟩,
   .regular ⟨.polynomial 18,[8, 22, 174],⟨areaIndex (2,3,4),true,(37837/125000)⟩⟩, .regular ⟨.polynomial 19,[20, 179, 17],⟨areaIndex (2,4,5),true,(337157/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(337157/1000000)⟩, ⟨areaIndex (2,3,4),true,(37837/125000)⟩, ⟨areaIndex (1,4,5),true,(165767/500000)⟩,
   ⟨areaIndex (0,3,9),true,(351063/1000000)⟩, ⟨areaIndex (0,2,3),true,(178189/500000)⟩, ⟨areaIndex (0,1,8),true,(326519/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(50611/250000)⟩, ⟨areaIndex (1,7,8),true,(50261/500000)⟩, ⟨areaIndex (2,8,9),true,(18399/125000)⟩,
   ⟨areaIndex (2,5,8),false,(301211/500000)⟩, ⟨areaIndex (2,3,8),true,(1788/15625)⟩, ⟨areaIndex (0,7,8),true,(12129/125000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 20,[180, 14, 15],⟨areaIndex (2,5,8),true,(173299/500000)⟩⟩, .regular ⟨.polynomial 21,[181, 14, 171],⟨areaIndex (2,5,9),true,(325557/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[3, 176, 187, 178, 161],⟨areaIndex (2,3,8),true,(114437/1000000)⟩⟩, .regular ⟨.polynomial 22,[4, 207, 181, 213, 3, 211, 148],⟨areaIndex (0,4,7),true,(2963/25000)⟩⟩,
   .regular ⟨.polynomial 27,[27, 201, 12, 194, 2, 11, 13],⟨areaIndex (1,7,9),true,(105717/1000000)⟩⟩, .regular ⟨.polynomial 7,[199, 185, 141, 203, 196, 190, 25],⟨areaIndex (1,3,7),true,(27429/200000)⟩⟩,
   .regular ⟨.polynomial 23,[191, 177, 4, 182, 190, 178, 163],⟨areaIndex (2,4,8),true,(23833/250000)⟩⟩, .regular ⟨.polynomial 25,[182, 6, 13, 181, 191, 179, 26],⟨areaIndex (5,8,9),true,(186979/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[5, 1, 184],⟨areaIndex (2,3,4),true,(302769/1000000)⟩⟩, .support 26 ⟨areaIndex (3,4,7), areaIndex (2,3,4), areaIndex (2,4,7), (1023/1000)⟩ [145, 28] ⟨areaIndex (2,4,7),true,(24893/250000)⟩,
   .regular ⟨.polynomial 11,[1],⟨areaIndex (2,4,5),false,(697231/1000000)⟩⟩, .regular ⟨.polynomial 11,[11],⟨areaIndex (2,3,4),false,(662843/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(662843/1000000)⟩, ⟨areaIndex (2,4,5),false,(697231/1000000)⟩, ⟨areaIndex (2,4,7),true,(24893/250000)⟩,
   ⟨areaIndex (2,3,4),true,(302769/1000000)⟩, ⟨areaIndex (5,8,9),true,(186979/1000000)⟩, ⟨areaIndex (2,4,8),true,(23833/250000)⟩,
   ⟨areaIndex (1,3,7),true,(27429/200000)⟩, ⟨areaIndex (1,7,9),true,(105717/1000000)⟩, ⟨areaIndex (0,4,7),true,(2963/25000)⟩,
   ⟨areaIndex (2,3,8),true,(114437/1000000)⟩, ⟨areaIndex (2,5,9),true,(325557/1000000)⟩, ⟨areaIndex (2,5,8),true,(173299/500000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[181, 6, 220, 24, 218, 14, 190],⟨areaIndex (4,5,7),true,(145591/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,3, false⟩,[181, 204, 9, 25, 17, 212, 4],⟨areaIndex (2,3,7),true,(85253/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,3,9, true⟩,[182, 205, 10, 26, 17, 207, 189],⟨areaIndex (3,7,9),true,(165153/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[182, 1, 223, 225, 116, 14, 189],⟨areaIndex (5,7,8),true,(25137/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,8, false⟩,[180, 3, 206, 207, 212, 9, 15],⟨areaIndex (2,7,8),true,(128011/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,9, false⟩,[181, 4, 207, 208, 212, 23, 15],⟨areaIndex (2,7,9),true,(69893/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[27, 2, 1, 198, 232, 231, 23],⟨areaIndex (0,1,7),true,(129049/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[178, 191, 193, 195, 227, 15, 223],⟨areaIndex (0,7,8),true,(97063/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, false⟩,[179, 192, 194, 196, 11, 205],⟨areaIndex (2,3,8),true,(114449/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[180, 193, 195, 197, 166, 10],⟨areaIndex (2,5,8),false,(301203/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,9, false⟩,[181, 194, 196, 198, 206, 28, 20],⟨areaIndex (2,8,9),true,(147459/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,1,7, true⟩,[181, 194, 196, 199, 17, 214, 18],⟨areaIndex (1,7,8),true,(100619/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(100619/1000000)⟩, ⟨areaIndex (2,8,9),true,(147459/1000000)⟩, ⟨areaIndex (2,5,8),false,(301203/500000)⟩,
   ⟨areaIndex (2,3,8),true,(114449/1000000)⟩, ⟨areaIndex (0,7,8),true,(97063/1000000)⟩, ⟨areaIndex (0,1,7),true,(129049/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(69893/500000)⟩, ⟨areaIndex (2,7,8),true,(128011/1000000)⟩, ⟨areaIndex (5,7,8),true,(25137/200000)⟩,
   ⟨areaIndex (3,7,9),true,(165153/1000000)⟩, ⟨areaIndex (2,3,7),true,(85253/500000)⟩, ⟨areaIndex (4,5,7),true,(145591/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.support 13 ⟨areaIndex (2,5,9), areaIndex (2,4,5), areaIndex (2,4,9), (1156/625)⟩ [22, 13] ⟨areaIndex (2,4,9),true,(101417/500000)⟩, .regular ⟨.polynomial 14,[6, 5, 1],⟨areaIndex (0,1,8),true,(326731/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[236, 234, 12],⟨areaIndex (0,2,3),true,(178253/500000)⟩⟩, .regular ⟨.polynomial 16,[235, 227, 12],⟨areaIndex (0,3,9),true,(351153/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[219, 218, 15],⟨areaIndex (1,4,5),true,(331591/1000000)⟩⟩, .regular ⟨.polynomial 18,[8, 22, 205],⟨areaIndex (2,3,4),true,(302781/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[20, 210, 17],⟨areaIndex (2,4,5),true,(338163/1000000)⟩⟩, .regular ⟨.polynomial 20,[211, 14, 15],⟨areaIndex (2,5,8),true,(43337/125000)⟩⟩,
   .regular ⟨.polynomial 21,[212, 14, 202],⟨areaIndex (2,5,9),true,(162893/500000)⟩⟩, .regular ⟨.polynomial 1,[3, 207, 218, 209, 192],⟨areaIndex (2,3,8),true,(2289/20000)⟩⟩,
   .regular ⟨.polynomial 22,[4, 238, 212, 244, 3, 242, 179],⟨areaIndex (0,4,7),true,(118661/1000000)⟩⟩, .regular ⟨.polynomial 27,[27, 232, 12, 225, 2, 11, 13],⟨areaIndex (1,7,9),true,(53023/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(53023/500000)⟩, ⟨areaIndex (0,4,7),true,(118661/1000000)⟩, ⟨areaIndex (2,3,8),true,(2289/20000)⟩,
   ⟨areaIndex (2,5,9),true,(162893/500000)⟩, ⟨areaIndex (2,5,8),true,(43337/125000)⟩, ⟨areaIndex (2,4,5),true,(338163/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(302781/1000000)⟩, ⟨areaIndex (1,4,5),true,(331591/1000000)⟩, ⟨areaIndex (0,3,9),true,(351153/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(178253/500000)⟩, ⟨areaIndex (0,1,8),true,(326731/1000000)⟩, ⟨areaIndex (2,4,9),true,(101417/500000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 7,[230, 216, 172, 234, 227, 221, 25],⟨areaIndex (1,3,7),true,(68583/500000)⟩⟩, .regular ⟨.polynomial 23,[222, 208, 4, 213, 221, 209, 194],⟨areaIndex (2,4,8),true,(47679/500000)⟩⟩,
   .regular ⟨.polynomial 9,[4, 0, 214],⟨areaIndex (2,3,4),true,(37851/125000)⟩⟩, .support 26 ⟨areaIndex (3,4,7), areaIndex (2,3,4), areaIndex (2,4,7), (1023/1000)⟩ [175, 27] ⟨areaIndex (2,4,7),true,(49963/500000)⟩,
   .regular ⟨.polynomial 11,[1],⟨areaIndex (2,4,5),false,(87149/125000)⟩⟩, .regular ⟨.polynomial 11,[10],⟨areaIndex (2,3,4),false,(661837/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[211, 5, 250, 23, 248, 13, 220],⟨areaIndex (4,5,7),true,(29123/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,3, false⟩,[211, 234, 8, 24, 16, 242, 4],⟨areaIndex (2,3,7),true,(85279/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,3,9, true⟩,[212, 235, 9, 25, 16, 237, 219],⟨areaIndex (3,7,9),true,(16519/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[212, 1, 253, 255, 146, 13, 219],⟨areaIndex (5,7,8),true,(125697/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,8, false⟩,[210, 3, 236, 237, 242, 8, 14],⟨areaIndex (2,7,8),true,(32007/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,9, false⟩,[211, 4, 237, 238, 242, 22, 14],⟨areaIndex (2,7,9),true,(139871/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(139871/1000000)⟩, ⟨areaIndex (2,7,8),true,(32007/250000)⟩, ⟨areaIndex (5,7,8),true,(125697/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(16519/100000)⟩, ⟨areaIndex (2,3,7),true,(85279/500000)⟩, ⟨areaIndex (4,5,7),true,(29123/200000)⟩,
   ⟨areaIndex (2,3,4),false,(661837/1000000)⟩, ⟨areaIndex (2,4,5),false,(87149/125000)⟩, ⟨areaIndex (2,4,7),true,(49963/500000)⟩,
   ⟨areaIndex (2,3,4),true,(37851/125000)⟩, ⟨areaIndex (2,4,8),true,(47679/500000)⟩, ⟨areaIndex (1,3,7),true,(68583/500000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[26, 2, 1, 228, 262, 261, 22],⟨areaIndex (0,1,7),true,(129083/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[208, 221, 223, 225, 257, 14, 253],⟨areaIndex (0,7,8),true,(48543/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, false⟩,[209, 222, 224, 226, 11, 235],⟨areaIndex (2,3,8),true,(22891/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[210, 223, 225, 227, 196, 10],⟨areaIndex (2,5,8),false,(602399/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,1,7, true⟩,[210, 223, 225, 228, 15, 243, 16],⟨areaIndex (1,7,8),true,(50333/500000)⟩⟩, .regular ⟨.polynomial 14,[4, 3, 0],⟨areaIndex (0,1,8),true,(65367/200000)⟩⟩,
   .regular ⟨.polynomial 15,[264, 262, 10],⟨areaIndex (0,2,3),true,(178279/500000)⟩⟩, .regular ⟨.polynomial 16,[263, 255, 10],⟨areaIndex (0,3,9),true,(35119/100000)⟩⟩,
   .regular ⟨.polynomial 17,[247, 246, 13],⟨areaIndex (1,4,5),true,(66323/200000)⟩⟩, .regular ⟨.polynomial 18,[6, 19, 233],⟨areaIndex (2,3,4),true,(302813/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[18, 238, 15],⟨areaIndex (2,4,5),true,(338541/1000000)⟩⟩, .regular ⟨.polynomial 20,[239, 12, 13],⟨areaIndex (2,5,8),true,(13869/40000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(13869/40000)⟩, ⟨areaIndex (2,4,5),true,(338541/1000000)⟩, ⟨areaIndex (2,3,4),true,(302813/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(66323/200000)⟩, ⟨areaIndex (0,3,9),true,(35119/100000)⟩, ⟨areaIndex (0,2,3),true,(178279/500000)⟩,
   ⟨areaIndex (0,1,8),true,(65367/200000)⟩, ⟨areaIndex (1,7,8),true,(50333/500000)⟩, ⟨areaIndex (2,5,8),false,(602399/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(22891/200000)⟩, ⟨areaIndex (0,7,8),true,(48543/500000)⟩, ⟨areaIndex (0,1,7),true,(129083/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 21,[240, 12, 230],⟨areaIndex (2,5,9),true,(325871/1000000)⟩⟩, .regular ⟨.polynomial 1,[3, 235, 246, 237, 220],⟨areaIndex (2,3,8),true,(14307/125000)⟩⟩,
   .regular ⟨.polynomial 22,[4, 266, 240, 272, 3, 270, 207],⟨areaIndex (0,4,7),true,(59357/500000)⟩⟩, .regular ⟨.polynomial 7,[257, 243, 199, 261, 254, 248, 22],⟨areaIndex (1,3,7),true,(68587/500000)⟩⟩,
   .regular ⟨.polynomial 23,[249, 235, 3, 240, 248, 236, 221],⟨areaIndex (2,4,8),true,(95367/1000000)⟩⟩, .regular ⟨.polynomial 9,[3, 0, 241],⟨areaIndex (2,3,4),true,(302823/1000000)⟩⟩,
   .support 26 ⟨areaIndex (3,4,7), areaIndex (2,3,4), areaIndex (2,4,7), (1023/1000)⟩ [202, 24] ⟨areaIndex (2,4,7),true,(20041/200000)⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[236, 3, 275, 18, 273, 10, 245],⟨areaIndex (4,5,7),true,(233/1600)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,3, false⟩,[236, 259, 5, 19, 13, 267, 2],⟨areaIndex (2,3,7),true,(170579/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,3,9, true⟩,[237, 260, 6, 20, 13, 262, 244],⟨areaIndex (3,7,9),true,(41301/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[237, 1, 278, 280, 171, 10, 244],⟨areaIndex (5,7,8),true,(125701/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,8, false⟩,[235, 3, 261, 262, 267, 6, 11],⟨areaIndex (2,7,8),true,(128033/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(128033/1000000)⟩, ⟨areaIndex (5,7,8),true,(125701/1000000)⟩, ⟨areaIndex (3,7,9),true,(41301/250000)⟩,
   ⟨areaIndex (2,3,7),true,(170579/1000000)⟩, ⟨areaIndex (4,5,7),true,(233/1600)⟩, ⟨areaIndex (2,4,7),true,(20041/200000)⟩,
   ⟨areaIndex (2,3,4),true,(302823/1000000)⟩, ⟨areaIndex (2,4,8),true,(95367/1000000)⟩, ⟨areaIndex (1,3,7),true,(68587/500000)⟩,
   ⟨areaIndex (0,4,7),true,(59357/500000)⟩, ⟨areaIndex (2,3,8),true,(14307/125000)⟩, ⟨areaIndex (2,5,9),true,(325871/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[20, 1, 0, 252, 286, 285, 18],⟨areaIndex (0,1,7),true,(1291/10000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, false⟩,[232, 245, 247, 249, 7, 258],⟨areaIndex (2,3,8),true,(114457/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[282, 274, 4],⟨areaIndex (0,3,9),true,(87801/250000)⟩⟩, .regular ⟨.polynomial 18,[1, 10, 251],⟨areaIndex (2,3,4),true,(37853/125000)⟩⟩,
   .regular ⟨.polynomial 19,[9, 256, 8],⟨areaIndex (2,4,5),true,(33883/100000)⟩⟩, .regular ⟨.polynomial 22,[1, 281, 255, 287, 0, 285, 222],⟨areaIndex (0,4,7),true,(3711/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,3,9, true⟩,[246, 269, 0, 5, 3, 271, 253],⟨areaIndex (3,7,9),true,(165211/1000000)⟩⟩, .regular ⟨.polynomial 16,[287, 279, 0],⟨areaIndex (0,3,9),true,(351211/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(351211/1000000)⟩, ⟨areaIndex (3,7,9),true,(165211/1000000)⟩, ⟨areaIndex (0,4,7),true,(3711/31250)⟩,
   ⟨areaIndex (2,4,5),true,(33883/100000)⟩, ⟨areaIndex (2,3,4),true,(37853/125000)⟩, ⟨areaIndex (0,3,9),true,(87801/250000)⟩,
   ⟨areaIndex (2,3,8),true,(114457/1000000)⟩, ⟨areaIndex (0,1,7),true,(1291/10000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(351211/1000000)⟩, ⟨areaIndex (0,5,9),true,(279/1000)⟩,
   ⟨areaIndex (1,4,7),true,(93/1000)⟩]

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
  have hsub : exported.all (state19.contains) = true := by decide +kernel
  intro e he
  exact hb20 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmppmmmpmpStage0
