module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage CS_FH/rmpmpmpmmpp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmpmpmmppStage0

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(168467/200000)), ((21139/200000),(589857/1000000)), ((93/250),(881577/1000000)), ((83193/200000),(907/1000)), ((21139/200000),(881577/1000000)), ((83193/200000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((249829/1000000),(907/1000)), ((121491/1000000),(807987/1000000)), ((21133/200000),(95181/125000)), ((101793/200000),(907/1000)), ((71/100),(1)), ((119863/1000000),(157/250))]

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
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (0,4,8) false,
   Bracket.fact (1,3,7) true, Bracket.fact (2,4,7) false, Bracket.fact (2,4,8) true,
   Bracket.fact (3,5,8) false, Bracket.fact (0,7,9) false, Bracket.fact (1,4,8) true,
   Bracket.fact (5,7,9) true, Bracket.fact (0,4,7) false, Bracket.fact (1,7,9) false,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (3,5,7) true,
   Bracket.fact (1,4,7) false, Bracket.fact (0,8,9) false, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(422535856427/500000000000)⟩, ⟨areaIndex (3,4,5),false,(116807/200000)⟩, ⟨areaIndex (1,4,9),false,(178861/200000)⟩,
   ⟨areaIndex (1,3,4),false,(178861/200000)⟩, ⟨areaIndex (0,5,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩,
   ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,3,4),false,(84884049911/100000000000)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩,
   ⟨areaIndex (0,1,4),false,(4177914831/5000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(279/1000)⟩, ⟨areaIndex (2,8,9),true,(279/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,9),true,(279/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(279/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(83193/200000)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩,
   ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,4,9),true,(279/1000)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(279/1000)⟩,
   ⟨areaIndex (1,3,8),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(83193/200000)⟩,
   ⟨areaIndex (1,3,4),true,(279/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(93/1000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,5),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(279/1000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,7),true,(279/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(279/1000)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩,
   ⟨areaIndex (0,2,4),true,(279/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(279/1000)⟩,
   ⟨areaIndex (0,1,3),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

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
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (178861/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (178861/200000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (83193/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (83193/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,4,9) 7

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .fan (0,4,9) 8

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨0,1,2,4,9⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨0,3,4,5,9⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨4,0,1,8,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨5,1,3,4,8⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨5,2,3,4,8⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨7,0,4,5,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨9,0,1,2,4⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨9,0,4,7,8⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 1 3 2 4 5 7

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 2 7 0 1 4 9

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 3 5 0 1 4 8

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 3 5 0 2 4 8

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 3 8 0 4 5 9

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 5 8 0 3 4 9

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .affine (0,1,4,8)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (0,2,3,7)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (0,2,4,8)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (0,3,4,8)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (0,4,7,9)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (0,5,7,9)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (1,4,5,8)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (1,4,7,9)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (2,4,5,8)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (2,4,7,9)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (2,5,7,9)

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (4,5,8,9)

def clause27 : Clause := [(relation27.index facts false).getD []]

def terms28 : SignedPoly := [((1),[]), ((-1),[(0,1,3)]), ((-1),[(0,3,4)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms29 : SignedPoly := [((1),[]), ((-1),[(0,1,4)]), ((-1),[(1,3,4)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms30 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms31 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause31 : Clause := [(terms31.index facts).getD []]

theorem clause31_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause31).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms31 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms31,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms32 : SignedPoly := [((-1),[(0,1,4),(0,4,7)]), ((-1023/1000),[(0,1,4)]), ((1023/1000),[(0,1,7)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 0) (b := 1) (c := 2) (d := 7) (e := 4) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms33 : SignedPoly := [((1),[(0,5,9),(2,5,9)]), ((1023/1000),[(0,5,9)]), ((1023/1000),[(0,2,5)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 0) (c := 1) (d := 2) (e := 9) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms34 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms34 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms34,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms35 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms36 : SignedPoly := [((-1),[(0,4,9),(0,1,4)]), ((20164/15625),[(0,4,9)]), ((-20164/15625),[(1,4,9)])]

def clause36 : Clause := [(terms36.index facts).getD []]

theorem clause36_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause36).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms36 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 0) (b := 1)
        (c := 2) (d := 9) (e := 4) (by decide +kernel)
      have he0 := UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (0,1,2) true hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((38/125) : ℝ)^2 ≤ sarea (W 0) (W 1) (W 2) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (1,2,9) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((38/125) : ℝ)^2 ≤ sarea (W 1) (W 2) (W 9) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (2,4,9) false hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((66/125) : ℝ)^2 ≤ sarea (W 2) (W 9) (W 4) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (38/125)) (v := (38/125))
        (w := (66/125)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms36,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms37 : SignedPoly := [((-10137/20000),[]), ((-1),[(0,4,9)]), ((1),[(4,7,8)]), ((1),[(7,8,9)])]

def clause37 : Clause := [(terms37.index facts).getD []]

theorem clause37_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause37).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms37 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 0 9 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms37,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation38 : Relation := .fan (0,1,3) 7

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .fan (0,1,4) 8

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .fan (0,2,4) 8

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .fan (0,4,7) 8

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .fan (0,5,9) 7

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .fan (1,3,8) 7

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .fan (1,5,9) 7

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .fan (2,3,4) 7

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .fan (2,3,8) 7

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .fan (2,4,5) 8

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .fan (2,8,9) 7

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .fan (4,5,7) 8

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .six 0 4 1 3 5 8

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .six 0 4 2 3 5 8

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .six 1 3 0 2 4 7

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .six 2 4 0 5 7 9

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .six 4 7 1 2 3 5

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .six 7 9 2 3 4 5

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .affine (1,3,4,7)

def clause56 : Clause := [(relation56.index facts true).getD []]

def terms57 : SignedPoly := [((-1),[(0,4,7),(0,1,4)]), ((1023/1000),[(0,4,7)]), ((-1023/1000),[(1,4,7)])]

def clause57 : Clause := [(terms57.index facts).getD []]

theorem clause57_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause57).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms57 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 4) (b := 7) (c := 2) (d := 1) (e := 0) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms57,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms58 : SignedPoly := [((1),[(2,8,9),(0,8,9)]), ((1023/1000),[(2,8,9)]), ((1023/1000),[(0,2,9)])]

def clause58 : Clause := [(terms58.index facts).getD []]

theorem clause58_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause58).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms58 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 9) (b := 2) (c := 1) (d := 0) (e := 8) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms58,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation59 : Relation := .fan (0,3,4) 8

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .fan (1,3,4) 7

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .fan (3,4,5) 8

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .fan (4,5,9) 8

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .plucker ⟨1,0,2,3,4⟩

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .plucker ⟨4,0,1,3,8⟩

def clause64 : Clause := [(relation64.index facts false).getD []]

def relation65 : Relation := .six 2 7 0 1 3 4

def clause65 : Clause := [(relation65.index facts false).getD []]

def relation66 : Relation := .six 2 7 1 3 4 5

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .six 5 9 0 1 4 8

def clause67 : Clause := [(relation67.index facts false).getD []]

def relation68 : Relation := .six 5 9 1 2 4 7

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .affine (3,4,5,8)

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .plucker ⟨4,0,3,5,9⟩

def clause70 : Clause := [(relation70.index facts true).getD []]

def relation71 : Relation := .plucker ⟨9,0,3,4,5⟩

def clause71 : Clause := [(relation71.index facts true).getD []]

def relation72 : Relation := .six 1 7 2 3 8 9

def clause72 : Clause := [(relation72.index facts false).getD []]

def relation73 : Relation := .six 5 7 0 3 4 9

def clause73 : Clause := [(relation73.index facts false).getD []]

def relation74 : Relation := .six 5 9 0 4 7 8

def clause74 : Clause := [(relation74.index facts true).getD []]

def relation75 : Relation := .affine (0,4,7,8)

def clause75 : Clause := [(relation75.index facts false).getD []]

def relation76 : Relation := .affine (1,5,7,9)

def clause76 : Clause := [(relation76.index facts true).getD []]

def terms77 : SignedPoly := [((-1),[(0,3,9),(0,1,3)]), ((1023/1000),[(0,3,9)]), ((-1023/1000),[(1,3,9)])]

def clause77 : Clause := [(terms77.index facts).getD []]

theorem clause77_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause77).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms77 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 9) (c := 2) (d := 1) (e := 0) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms77,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation78 : Relation := .fan (1,3,5) 7

def clause78 : Clause := [(relation78.index facts true).getD []]

def relation79 : Relation := .fan (1,4,9) 7

def clause79 : Clause := [(relation79.index facts false).getD []]

def relation80 : Relation := .plucker ⟨5,0,3,4,9⟩

def clause80 : Clause := [(relation80.index facts false).getD []]

def relation81 : Relation := .fan (2,4,9) 7

def clause81 : Clause := [(relation81.index facts false).getD []]

def relation82 : Relation := .fan (2,5,9) 7

def clause82 : Clause := [(relation82.index facts false).getD []]

def relation83 : Relation := .plucker ⟨3,0,4,5,9⟩

def clause83 : Clause := [(relation83.index facts false).getD []]

def relation84 : Relation := .plucker ⟨9,2,4,5,7⟩

def clause84 : Clause := [(relation84.index facts true).getD []]

def relation85 : Relation := .six 1 7 2 3 5 9

def clause85 : Clause := [(relation85.index facts false).getD []]

def terms86 : SignedPoly := [((1),[(1,4,5),(4,5,7)]), ((-1023/1000),[(1,4,5)]), ((-1023/1000),[(1,5,7)])]

def clause86 : Clause := [(terms86.index facts).getD []]

theorem clause86_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause86).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms86 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 1) (c := 2) (d := 7) (e := 4) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms86,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation87 : Relation := .plucker ⟨1,0,2,4,7⟩

def clause87 : Clause := [(relation87.index facts false).getD []]

def relation88 : Relation := .plucker ⟨7,0,1,8,9⟩

def clause88 : Clause := [(relation88.index facts true).getD []]

def relation89 : Relation := .six 4 8 0 1 2 3

def clause89 : Clause := [(relation89.index facts false).getD []]

def relation90 : Relation := .six 5 8 0 1 3 4

def clause90 : Clause := [(relation90.index facts false).getD []]

def relation91 : Relation := .fan (0,2,3) 7

def clause91 : Clause := [(relation91.index facts true).getD []]

def relation92 : Relation := .fan (2,3,5) 7

def clause92 : Clause := [(relation92.index facts true).getD []]

def relation93 : Relation := .plucker ⟨7,1,2,3,8⟩

def clause93 : Clause := [(relation93.index facts false).getD []]

def relation94 : Relation := .six 5 9 0 2 4 8

def clause94 : Clause := [(relation94.index facts false).getD []]

def relation95 : Relation := .six 5 9 0 2 7 8

def clause95 : Clause := [(relation95.index facts false).getD []]

def relation96 : Relation := .affine (2,3,4,7)

def clause96 : Clause := [(relation96.index facts true).getD []]

def relation97 : Relation := .affine (2,3,5,7)

def clause97 : Clause := [(relation97.index facts true).getD []]

def relation98 : Relation := .affine (2,3,7,8)

def clause98 : Clause := [(relation98.index facts false).getD []]

def relation99 : Relation := .six 4 8 0 1 2 7

def clause99 : Clause := [(relation99.index facts false).getD []]

def relation100 : Relation := .affine (0,7,8,9)

def clause100 : Clause := [(relation100.index facts false).getD []]

def relation101 : Relation := .plucker ⟨4,0,1,2,3⟩

def clause101 : Clause := [(relation101.index facts false).getD []]

def relation102 : Relation := .plucker ⟨4,1,2,3,5⟩

def clause102 : Clause := [(relation102.index facts true).getD []]

def relation103 : Relation := .plucker ⟨7,0,1,2,4⟩

def clause103 : Clause := [(relation103.index facts true).getD []]

def relation104 : Relation := .plucker ⟨7,0,2,8,9⟩

def clause104 : Clause := [(relation104.index facts true).getD []]

def relation105 : Relation := .six 1 7 0 3 4 5

def clause105 : Clause := [(relation105.index facts true).getD []]

def relation106 : Relation := .six 5 9 0 1 4 7

def clause106 : Clause := [(relation106.index facts true).getD []]

def relation107 : Relation := .six 5 9 0 1 7 8

def clause107 : Clause := [(relation107.index facts false).getD []]

def relation108 : Relation := .six 5 9 2 3 4 7

def clause108 : Clause := [(relation108.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90, clause91, clause92, clause93, clause94, clause95, clause96, clause97, clause98, clause99, clause100, clause101, clause102, clause103, clause104, clause105, clause106, clause107, clause108]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   clause28_holds S hbox hs,
   clause29_holds S hbox hs,
   clause30_holds S hbox hs,
   clause31_holds S hbox hs,
   clause32_holds S hs,
   clause33_holds S hs,
   clause34_holds S hs,
   clause35_holds S hs,
   clause36_holds S hs,
   clause37_holds S hs,
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   clause57_holds S hs,
   clause58_holds S hs,
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 true (by decide) (by decide +kernel),
   clause77_holds S hs,
   UpperPairSidePair.equation_clause hs relation78 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 false (by decide) (by decide +kernel),
   clause86_holds S hs,
   UpperPairSidePair.equation_clause hs relation87 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation88 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation89 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation90 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation91 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation92 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation93 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation94 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation95 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation96 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation97 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation98 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation99 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation100 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation101 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation102 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation103 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation104 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation105 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation106 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation107 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation108 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[5, 54, 48],⟨areaIndex (4,7,9),false,(508137/1000000)⟩⟩, .regular ⟨.polynomial 1,[6, 54, 13],⟨areaIndex (0,8,9),false,(694137/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[66, 54, 64, 61, 10],⟨areaIndex (0,1,9),true,(25661/250000)⟩⟩, .regular ⟨.polynomial 3,[61, 53, 59, 58, 8],⟨areaIndex (0,3,5),true,(58961/500000)⟩⟩,
   .regular ⟨.polynomial 4,[57, 39, 56, 40, 13],⟨areaIndex (4,8,9),true,(54147/500000)⟩⟩, .regular ⟨.polynomial 5,[46, 19, 43, 23, 6],⟨areaIndex (1,5,8),true,(13833/125000)⟩⟩,
   .regular ⟨.polynomial 6,[37, 20, 33, 24, 7],⟨areaIndex (2,5,8),true,(13833/125000)⟩⟩, .regular ⟨.polynomial 7,[61, 18, 55, 22, 6],⟨areaIndex (0,5,7),true,(51063/500000)⟩⟩,
   .regular ⟨.polynomial 8,[5, 32, 60, 51, 10],⟨areaIndex (0,2,9),true,(1628/15625)⟩⟩, .regular ⟨.polynomial 9,[61, 19, 57, 4, 7],⟨areaIndex (4,7,9),true,(10749/100000)⟩⟩,
   .regular ⟨.polynomial 10,[37, 50, 25, 57, 36, 51, 13],⟨areaIndex (2,5,7),true,(101283/1000000)⟩⟩, .regular ⟨.polynomial 11,[73, 34, 63, 56, 8, 37, 13],⟨areaIndex (0,2,7),true,(111857/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(111857/1000000)⟩, ⟨areaIndex (2,5,7),true,(101283/1000000)⟩, ⟨areaIndex (4,7,9),true,(10749/100000)⟩,
   ⟨areaIndex (0,2,9),true,(1628/15625)⟩, ⟨areaIndex (0,5,7),true,(51063/500000)⟩, ⟨areaIndex (2,5,8),true,(13833/125000)⟩,
   ⟨areaIndex (1,5,8),true,(13833/125000)⟩, ⟨areaIndex (4,8,9),true,(54147/500000)⟩, ⟨areaIndex (0,3,5),true,(58961/500000)⟩,
   ⟨areaIndex (0,1,9),true,(25661/250000)⟩, ⟨areaIndex (0,8,9),false,(694137/1000000)⟩, ⟨areaIndex (4,7,9),false,(508137/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[74, 30, 48, 8, 65, 53, 13],⟨areaIndex (0,1,8),true,(129441/1000000)⟩⟩, .regular ⟨.polynomial 13,[73, 31, 38, 9, 66, 44, 14],⟨areaIndex (0,2,8),true,(129441/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[69, 30, 64, 34, 66, 32, 14],⟨areaIndex (0,3,8),true,(117313/1000000)⟩⟩, .regular ⟨.polynomial 15,[34, 66, 67, 33, 71, 29, 22],⟨areaIndex (5,8,9),true,(14599/125000)⟩⟩,
   .regular ⟨.polynomial 16,[3, 69, 52],⟨areaIndex (0,1,4),true,(315441/1000000)⟩⟩, .regular ⟨.polynomial 17,[5, 74, 47],⟨areaIndex (0,2,3),true,(297857/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[4, 71, 43],⟨areaIndex (0,2,4),true,(315441/1000000)⟩⟩, .regular ⟨.polynomial 19,[4, 72, 39],⟨areaIndex (0,3,4),true,(303313/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[25, 68, 10],⟨areaIndex (0,4,7),false,(679647/1000000)⟩⟩, .regular ⟨.polynomial 21,[13, 69, 32],⟨areaIndex (0,5,9),true,(144063/500000)⟩⟩,
   .regular ⟨.polynomial 22,[58, 16, 36],⟨areaIndex (1,4,5),true,(37083/125000)⟩⟩, .regular ⟨.polynomial 23,[60, 56, 13],⟨areaIndex (1,4,9),true,(29349/100000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(29349/100000)⟩, ⟨areaIndex (1,4,5),true,(37083/125000)⟩, ⟨areaIndex (0,5,9),true,(144063/500000)⟩,
   ⟨areaIndex (0,4,7),false,(679647/1000000)⟩, ⟨areaIndex (0,3,4),true,(303313/1000000)⟩, ⟨areaIndex (0,2,4),true,(315441/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(297857/1000000)⟩, ⟨areaIndex (0,1,4),true,(315441/1000000)⟩, ⟨areaIndex (5,8,9),true,(14599/125000)⟩,
   ⟨areaIndex (0,3,8),true,(117313/1000000)⟩, ⟨areaIndex (0,2,8),true,(129441/1000000)⟩, ⟨areaIndex (0,1,8),true,(129441/1000000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[49, 17, 38],⟨areaIndex (2,4,5),true,(37083/125000)⟩⟩, .regular ⟨.polynomial 25,[51, 48, 15],⟨areaIndex (2,4,9),true,(29349/100000)⟩⟩,
   .regular ⟨.polynomial 26,[15, 49, 37],⟨areaIndex (2,5,9),true,(287283/1000000)⟩⟩, .regular ⟨.polynomial 27,[41, 22, 11],⟨areaIndex (4,5,9),true,(159043/500000)⟩⟩,
   .regular ⟨.polynomial 28,[8],⟨areaIndex (0,1,3),false,(696687/1000000)⟩⟩, .regular ⟨.polynomial 28,[92],⟨areaIndex (0,3,4),false,(721/1000)⟩⟩,
   .regular ⟨.polynomial 29,[72],⟨areaIndex (0,1,4),false,(721/1000)⟩⟩, .regular ⟨.polynomial 29,[14],⟨areaIndex (1,3,4),false,(684559/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[7],⟨areaIndex (2,4,9),false,(87917/125000)⟩⟩, .regular ⟨.polynomial 30,[7],⟨areaIndex (2,4,5),false,(70651/100000)⟩⟩,
   .regular ⟨.polynomial 31,[6],⟨areaIndex (2,5,9),false,(340957/500000)⟩⟩, .regular ⟨.polynomial 31,[8],⟨areaIndex (4,5,9),false,(712717/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(712717/1000000)⟩, ⟨areaIndex (2,5,9),false,(340957/500000)⟩, ⟨areaIndex (2,4,5),false,(70651/100000)⟩,
   ⟨areaIndex (2,4,9),false,(87917/125000)⟩, ⟨areaIndex (1,3,4),false,(684559/1000000)⟩, ⟨areaIndex (0,1,4),false,(721/1000)⟩,
   ⟨areaIndex (0,3,4),false,(721/1000)⟩, ⟨areaIndex (0,1,3),false,(696687/1000000)⟩, ⟨areaIndex (4,5,9),true,(159043/500000)⟩,
   ⟨areaIndex (2,5,9),true,(287283/1000000)⟩, ⟨areaIndex (2,4,9),true,(29349/100000)⟩, ⟨areaIndex (2,4,5),true,(37083/125000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.support 32 ⟨areaIndex (0,1,4), areaIndex (0,4,7), areaIndex (0,1,7), (1023/1000)⟩ [19, 15] ⟨areaIndex (0,1,7),true,(6617/62500)⟩, .support 33 ⟨areaIndex (0,5,9), areaIndex (2,5,9), areaIndex (0,2,5), (1023/1000)⟩ [15, 2] ⟨areaIndex (0,2,5),true,(48033/500000)⟩,
   .regular ⟨.polynomial 34,[59],⟨areaIndex (2,3,5),false,(721/1000)⟩⟩, .regular ⟨.polynomial 35,[14],⟨areaIndex (2,3,4),false,(87917/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,0,4, false⟩,[11, 80, 97, 3, 9, 10],⟨areaIndex (0,4,7),false,(124951/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[10, 77, 94, 28, 38, 46],⟨areaIndex (0,8,9),false,(159961/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,1,3, true⟩,[11, 78, 95, 29, 13, 10],⟨areaIndex (1,3,8),false,(302323/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,7, false⟩,[12, 79, 96, 30, 31, 88, 69],⟨areaIndex (2,7,8),true,(11929/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[13, 80, 97, 31, 96, 20],⟨areaIndex (4,8,9),true,(127373/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,5,8, true⟩,[51, 62, 93, 102, 96, 63, 29],⟨areaIndex (5,7,8),true,(95811/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[5, 59, 95, 99, 102, 65, 63],⟨areaIndex (3,8,9),true,(120687/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,3,4, false⟩,[51, 58, 95, 39, 27, 68, 66],⟨areaIndex (3,4,7),true,(33719/250000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(33719/250000)⟩, ⟨areaIndex (3,8,9),true,(120687/1000000)⟩, ⟨areaIndex (5,7,8),true,(95811/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(127373/1000000)⟩, ⟨areaIndex (2,7,8),true,(11929/125000)⟩, ⟨areaIndex (1,3,8),false,(302323/500000)⟩,
   ⟨areaIndex (0,8,9),false,(159961/250000)⟩, ⟨areaIndex (0,4,7),false,(124951/200000)⟩, ⟨areaIndex (2,3,4),false,(87917/125000)⟩,
   ⟨areaIndex (2,3,5),false,(721/1000)⟩, ⟨areaIndex (0,2,5),true,(48033/500000)⟩, ⟨areaIndex (0,1,7),true,(6617/62500)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,5), 7,3,8, false⟩,[52, 59, 96, 40, 33, 66, 1],⟨areaIndex (3,7,8),true,(98781/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,4,9, true⟩,[7, 59, 97, 98, 101, 4],⟨areaIndex (4,7,9),true,(14923/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[7, 1, 84, 90, 93, 78, 72],⟨areaIndex (2,7,9),true,(15201/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[11, 3, 77, 81, 115, 114, 34],⟨areaIndex (0,1,7),true,(73503/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[12, 4, 78, 82, 98, 93, 29],⟨areaIndex (1,5,7),true,(81317/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[13, 5, 79, 83, 97, 92, 89],⟨areaIndex (1,7,8),true,(58797/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,9, true⟩,[20, 68, 47, 79, 21, 19],⟨areaIndex (2,8,9),false,(303967/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,3,4, false⟩,[20, 66, 4, 44, 87, 76, 74],⟨areaIndex (3,4,7),true,(9471/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,3,8, false⟩,[21, 67, 5, 45, 85, 74, 9],⟨areaIndex (3,7,8),true,(122479/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[2, 67, 6, 13, 19, 108, 35],⟨areaIndex (0,5,7),true,(124099/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,1, false⟩,[59, 72, 76, 78, 121, 41, 119],⟨areaIndex (0,1,8),true,(79019/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[60, 73, 77, 79, 41, 40, 21],⟨areaIndex (0,2,8),true,(163131/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(163131/1000000)⟩, ⟨areaIndex (0,1,8),true,(79019/500000)⟩, ⟨areaIndex (0,5,7),true,(124099/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(122479/1000000)⟩, ⟨areaIndex (3,4,7),true,(9471/62500)⟩, ⟨areaIndex (2,8,9),false,(303967/500000)⟩,
   ⟨areaIndex (1,7,8),true,(58797/500000)⟩, ⟨areaIndex (1,5,7),true,(81317/500000)⟩, ⟨areaIndex (0,1,7),true,(73503/500000)⟩,
   ⟨areaIndex (2,7,9),true,(15201/125000)⟩, ⟨areaIndex (4,7,9),true,(14923/125000)⟩, ⟨areaIndex (3,7,8),true,(98781/1000000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[61, 74, 78, 80, 117, 114, 2],⟨areaIndex (0,7,8),true,(12757/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, true⟩,[62, 75, 79, 81, 92, 36],⟨areaIndex (2,5,8),true,(28369/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[63, 76, 80, 82, 79, 12, 73],⟨areaIndex (7,8,9),true,(97201/1000000)⟩⟩, .support 36 ⟨areaIndex (0,4,9), areaIndex (0,1,4), areaIndex (1,4,9), (20164/15625)⟩ [115, 32] ⟨areaIndex (1,4,9),true,(153131/500000)⟩,
   .regular ⟨.polynomial 37,[77, 1],⟨areaIndex (0,4,9),true,(697051/1000000)⟩⟩, .regular ⟨.polynomial 38,[13, 122, 105],⟨areaIndex (0,1,3),true,(166503/500000)⟩⟩,
   .regular ⟨.polynomial 39,[7, 119, 102],⟨areaIndex (0,1,4),true,(172019/500000)⟩⟩, .regular ⟨.polynomial 40,[7, 120, 92],⟨areaIndex (0,2,4),true,(349131/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[121, 7, 81],⟨areaIndex (0,4,7),true,(31357/100000)⟩⟩, .regular ⟨.polynomial 42,[11, 117, 80],⟨areaIndex (0,5,9),true,(310099/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[110, 16, 13],⟨areaIndex (1,3,8),true,(333073/1000000)⟩⟩, .regular ⟨.polynomial 44,[18, 104, 82],⟨areaIndex (1,5,9),true,(174317/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,5,9),true,(174317/500000)⟩, ⟨areaIndex (1,3,8),true,(333073/1000000)⟩, ⟨areaIndex (0,5,9),true,(310099/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(31357/100000)⟩, ⟨areaIndex (0,2,4),true,(349131/1000000)⟩, ⟨areaIndex (0,1,4),true,(172019/500000)⟩,
   ⟨areaIndex (0,1,3),true,(166503/500000)⟩, ⟨areaIndex (0,4,9),true,(697051/1000000)⟩, ⟨areaIndex (1,4,9),true,(153131/500000)⟩,
   ⟨areaIndex (7,8,9),true,(97201/1000000)⟩, ⟨areaIndex (2,5,8),true,(28369/250000)⟩, ⟨areaIndex (0,7,8),true,(12757/100000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 45,[102, 98, 16],⟨areaIndex (2,3,4),true,(5274/15625)⟩⟩, .regular ⟨.polynomial 46,[103, 29, 16],⟨areaIndex (2,3,8),true,(310911/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[99, 12, 88],⟨areaIndex (2,4,5),true,(74869/250000)⟩⟩, .regular ⟨.polynomial 48,[31, 24, 12],⟨areaIndex (2,8,9),true,(314241/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[90, 89, 30],⟨areaIndex (4,5,7),true,(281811/1000000)⟩⟩, .regular ⟨.polynomial 2,[141, 12, 10, 68, 85],⟨areaIndex (0,1,9),true,(22839/200000)⟩⟩,
   .regular ⟨.polynomial 4,[131, 14, 13, 114, 47],⟨areaIndex (4,8,9),true,(64707/500000)⟩⟩, .regular ⟨.polynomial 50,[120, 132, 97, 12, 8, 134, 49],⟨areaIndex (1,5,8),true,(140993/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[111, 133, 98, 12, 6, 135, 50],⟨areaIndex (2,5,8),true,(138791/1000000)⟩⟩, .regular ⟨.polynomial 52,[13, 121, 107, 15, 12, 128, 49],⟨areaIndex (0,2,7),true,(13527/100000)⟩⟩,
   .regular ⟨.polynomial 10,[7, 122, 5, 129, 108, 123, 50],⟨areaIndex (2,5,7),true,(3387/25000)⟩⟩, .regular ⟨.polynomial 53,[94, 15, 131, 8, 13, 109, 50],⟨areaIndex (0,5,7),true,(63383/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(63383/500000)⟩, ⟨areaIndex (2,5,7),true,(3387/25000)⟩, ⟨areaIndex (0,2,7),true,(13527/100000)⟩,
   ⟨areaIndex (2,5,8),true,(138791/1000000)⟩, ⟨areaIndex (1,5,8),true,(140993/1000000)⟩, ⟨areaIndex (4,8,9),true,(64707/500000)⟩,
   ⟨areaIndex (0,1,9),true,(22839/200000)⟩, ⟨areaIndex (4,5,7),true,(281811/1000000)⟩, ⟨areaIndex (2,8,9),true,(314241/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(74869/250000)⟩, ⟨areaIndex (2,3,8),true,(310911/1000000)⟩, ⟨areaIndex (2,3,4),true,(5274/15625)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 14,[139, 37, 14, 104, 19, 102, 48],⟨areaIndex (0,3,8),true,(147167/1000000)⟩⟩, .regular ⟨.polynomial 54,[132, 8, 126, 111, 131, 29, 46],⟨areaIndex (1,4,7),true,(2191/20000)⟩⟩,
   .regular ⟨.polynomial 15,[105, 137, 21, 104, 142, 100, 56],⟨areaIndex (5,8,9),true,(68947/500000)⟩⟩, .regular ⟨.polynomial 55,[14, 98, 108, 36, 12, 104, 48],⟨areaIndex (4,7,9),true,(16153/125000)⟩⟩,
   .regular ⟨.polynomial 17,[6, 145, 118],⟨areaIndex (0,2,3),true,(32127/100000)⟩⟩, .regular ⟨.polynomial 19,[4, 142, 109],⟨areaIndex (0,3,4),true,(333167/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[6, 138, 101],⟨areaIndex (0,5,9),true,(156383/500000)⟩⟩, .regular ⟨.polynomial 56,[131, 5, 35],⟨areaIndex (1,3,4),true,(177043/500000)⟩⟩,
   .regular ⟨.polynomial 22,[128, 12, 106],⟨areaIndex (1,4,5),true,(326993/1000000)⟩⟩, .regular ⟨.polynomial 23,[7, 126, 5],⟨areaIndex (1,4,9),true,(165887/500000)⟩⟩,
   .regular ⟨.polynomial 24,[119, 13, 108],⟨areaIndex (2,4,5),true,(324791/1000000)⟩⟩, .regular ⟨.polynomial 25,[121, 44, 7],⟨areaIndex (2,4,9),true,(42979/125000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(42979/125000)⟩, ⟨areaIndex (2,4,5),true,(324791/1000000)⟩, ⟨areaIndex (1,4,9),true,(165887/500000)⟩,
   ⟨areaIndex (1,4,5),true,(326993/1000000)⟩, ⟨areaIndex (1,3,4),true,(177043/500000)⟩, ⟨areaIndex (0,5,9),true,(156383/500000)⟩,
   ⟨areaIndex (0,3,4),true,(333167/1000000)⟩, ⟨areaIndex (0,2,3),true,(32127/100000)⟩, ⟨areaIndex (4,7,9),true,(16153/125000)⟩,
   ⟨areaIndex (5,8,9),true,(68947/500000)⟩, ⟨areaIndex (1,4,7),true,(2191/20000)⟩, ⟨areaIndex (0,3,8),true,(147167/1000000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 26,[13, 45, 107],⟨areaIndex (2,5,9),true,(43761/125000)⟩⟩, .regular ⟨.polynomial 27,[111, 18, 10],⟨areaIndex (4,5,9),true,(90077/250000)⟩⟩,
   .regular ⟨.polynomial 28,[8],⟨areaIndex (0,1,3),false,(666833/1000000)⟩⟩, .regular ⟨.polynomial 28,[33],⟨areaIndex (0,3,4),false,(333497/500000)⟩⟩,
   .regular ⟨.polynomial 29,[8],⟨areaIndex (0,1,4),false,(322957/500000)⟩⟩, .regular ⟨.polynomial 29,[34],⟨areaIndex (1,3,4),false,(327981/500000)⟩⟩,
   .regular ⟨.polynomial 30,[7],⟨areaIndex (2,4,9),false,(675209/1000000)⟩⟩, .regular ⟨.polynomial 30,[7],⟨areaIndex (2,4,5),false,(82021/125000)⟩⟩,
   .regular ⟨.polynomial 31,[6],⟨areaIndex (2,5,9),false,(159923/250000)⟩⟩, .regular ⟨.polynomial 31,[8],⟨areaIndex (4,5,9),false,(81239/125000)⟩⟩,
   .support 57 ⟨areaIndex (0,4,7), areaIndex (0,1,4), areaIndex (1,4,7), (1023/1000)⟩ [37, 5] ⟨areaIndex (1,4,7),true,(1806/15625)⟩, .support 33 ⟨areaIndex (0,5,9), areaIndex (2,5,9), areaIndex (0,2,5), (1023/1000)⟩ [16, 2] ⟨areaIndex (0,2,5),true,(11719/100000)⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(11719/100000)⟩, ⟨areaIndex (1,4,7),true,(1806/15625)⟩, ⟨areaIndex (4,5,9),false,(81239/125000)⟩,
   ⟨areaIndex (2,5,9),false,(159923/250000)⟩, ⟨areaIndex (2,4,5),false,(82021/125000)⟩, ⟨areaIndex (2,4,9),false,(675209/1000000)⟩,
   ⟨areaIndex (1,3,4),false,(327981/500000)⟩, ⟨areaIndex (0,1,4),false,(322957/500000)⟩, ⟨areaIndex (0,3,4),false,(333497/500000)⟩,
   ⟨areaIndex (0,1,3),false,(666833/1000000)⟩, ⟨areaIndex (4,5,9),true,(90077/250000)⟩, ⟨areaIndex (2,5,9),true,(43761/125000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.support 58 ⟨areaIndex (2,8,9), areaIndex (0,8,9), areaIndex (0,2,9), (1023/1000)⟩ [32, 66] ⟨areaIndex (0,2,9),true,(1839/15625)⟩, .regular ⟨.polynomial 35,[14],⟨areaIndex (2,3,4),false,(675209/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,0,4, false⟩,[11, 150, 167, 58, 9, 10],⟨areaIndex (0,4,7),false,(71379/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[10, 147, 164, 52, 33, 116],⟨areaIndex (0,8,9),false,(76281/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,1,3, true⟩,[11, 148, 165, 53, 13, 10],⟨areaIndex (1,3,8),false,(284081/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,7, false⟩,[12, 149, 166, 54, 31, 158, 139],⟨areaIndex (2,7,8),true,(49543/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,3,4, false⟩,[13, 150, 167, 55, 24, 22],⟨areaIndex (3,4,8),true,(12369/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[14, 151, 168, 56, 50, 21],⟨areaIndex (4,8,9),true,(37033/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[5, 129, 55, 169, 172, 135, 133],⟨areaIndex (3,8,9),true,(30823/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,4,9, true⟩,[5, 54, 165, 56, 52, 1],⟨areaIndex (4,7,9),true,(133601/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,4, false⟩,[16, 62, 11, 158, 17, 18],⟨areaIndex (0,4,7),false,(567561/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[6, 62, 65, 159, 162, 147, 43],⟨areaIndex (2,7,9),true,(129213/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(129213/1000000)⟩, ⟨areaIndex (0,4,7),false,(567561/1000000)⟩, ⟨areaIndex (4,7,9),true,(133601/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(30823/250000)⟩, ⟨areaIndex (4,8,9),true,(37033/250000)⟩, ⟨areaIndex (3,4,8),true,(12369/125000)⟩,
   ⟨areaIndex (2,7,8),true,(49543/500000)⟩, ⟨areaIndex (1,3,8),false,(284081/500000)⟩, ⟨areaIndex (0,8,9),false,(76281/125000)⟩,
   ⟨areaIndex (0,4,7),false,(71379/125000)⟩, ⟨areaIndex (2,3,4),false,(675209/1000000)⟩, ⟨areaIndex (0,2,9),true,(1839/15625)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[10, 64, 146, 150, 184, 54, 53],⟨areaIndex (0,1,7),true,(80317/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[11, 65, 147, 151, 165, 50, 157],⟨areaIndex (1,7,8),true,(63033/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,9, true⟩,[18, 136, 41, 147, 19, 17],⟨areaIndex (2,8,9),false,(574477/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,1,5, true⟩,[20, 5, 3, 149, 169, 30, 51],⟨areaIndex (1,5,7),true,(43247/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,3,4, false⟩,[19, 135, 4, 41, 51, 145, 143],⟨areaIndex (3,4,7),true,(166121/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,3,8, false⟩,[20, 136, 5, 42, 51, 143, 8],⟨areaIndex (3,7,8),true,(26219/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[3, 63, 6, 12, 18, 177, 35],⟨areaIndex (0,5,7),true,(67499/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,1, false⟩,[128, 141, 145, 12, 61, 60, 188],⟨areaIndex (0,1,8),true,(21399/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[129, 142, 146, 13, 39, 60, 20],⟨areaIndex (0,2,8),true,(9331/50000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[130, 143, 147, 14, 186, 60, 2],⟨areaIndex (0,7,8),true,(67619/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,9, false⟩,[131, 144, 148, 15, 186, 65, 39],⟨areaIndex (0,8,9),true,(35129/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[132, 145, 149, 16, 148, 13, 142],⟨areaIndex (7,8,9),true,(19893/200000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(19893/200000)⟩, ⟨areaIndex (0,8,9),true,(35129/100000)⟩, ⟨areaIndex (0,7,8),true,(67619/500000)⟩,
   ⟨areaIndex (0,2,8),true,(9331/50000)⟩, ⟨areaIndex (0,1,8),true,(21399/125000)⟩, ⟨areaIndex (0,5,7),true,(67499/500000)⟩,
   ⟨areaIndex (3,7,8),true,(26219/200000)⟩, ⟨areaIndex (3,4,7),true,(166121/1000000)⟩, ⟨areaIndex (1,5,7),true,(43247/250000)⟩,
   ⟨areaIndex (2,8,9),false,(574477/1000000)⟩, ⟨areaIndex (1,7,8),true,(63033/500000)⟩, ⟨areaIndex (0,1,7),true,(80317/500000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.support 36 ⟨areaIndex (0,4,9), areaIndex (0,1,4), areaIndex (1,4,9), (20164/15625)⟩ [67, 31] ⟨areaIndex (1,4,9),true,(69633/200000)⟩, .regular ⟨.polynomial 37,[146, 1],⟨areaIndex (0,4,9),true,(139863/200000)⟩⟩,
   .regular ⟨.polynomial 38,[13, 191, 174],⟨areaIndex (0,1,3),true,(173317/500000)⟩⟩, .regular ⟨.polynomial 39,[7, 188, 171],⟨areaIndex (0,1,4),true,(44649/125000)⟩⟩,
   .regular ⟨.polynomial 40,[7, 189, 161],⟨areaIndex (0,2,4),true,(18631/50000)⟩⟩, .regular ⟨.polynomial 59,[52, 190, 22],⟨areaIndex (0,3,4),true,(339119/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[191, 8, 151],⟨areaIndex (0,4,7),true,(160619/500000)⟩⟩, .regular ⟨.polynomial 42,[12, 187, 150],⟨areaIndex (0,5,9),true,(160499/500000)⟩⟩,
   .regular ⟨.polynomial 60,[180, 33, 15],⟨areaIndex (1,3,4),true,(74941/200000)⟩⟩, .regular ⟨.polynomial 43,[181, 19, 15],⟨areaIndex (1,3,8),true,(350161/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[18, 175, 153],⟨areaIndex (1,5,9),true,(89747/250000)⟩⟩, .regular ⟨.polynomial 45,[173, 169, 18],⟨areaIndex (2,3,4),true,(352121/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(352121/1000000)⟩, ⟨areaIndex (1,5,9),true,(89747/250000)⟩, ⟨areaIndex (1,3,8),true,(350161/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(74941/200000)⟩, ⟨areaIndex (0,5,9),true,(160499/500000)⟩, ⟨areaIndex (0,4,7),true,(160619/500000)⟩,
   ⟨areaIndex (0,3,4),true,(339119/1000000)⟩, ⟨areaIndex (0,2,4),true,(18631/50000)⟩, ⟨areaIndex (0,1,4),true,(44649/125000)⟩,
   ⟨areaIndex (0,1,3),true,(173317/500000)⟩, ⟨areaIndex (0,4,9),true,(139863/200000)⟩, ⟨areaIndex (1,4,9),true,(69633/200000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 46,[174, 30, 18],⟨areaIndex (2,3,8),true,(323181/1000000)⟩⟩, .regular ⟨.polynomial 48,[31, 25, 13],⟨areaIndex (2,8,9),true,(81941/250000)⟩⟩,
   .regular ⟨.polynomial 61,[31, 164, 160],⟨areaIndex (3,4,5),true,(35619/125000)⟩⟩, .regular ⟨.polynomial 62,[161, 31, 60],⟨areaIndex (4,5,9),true,(189513/500000)⟩⟩,
   .regular ⟨.polynomial 2,[212, 14, 12, 39, 156],⟨areaIndex (0,1,9),true,(6073/50000)⟩⟩, .regular ⟨.polynomial 63,[213, 8, 13, 196, 50],⟨areaIndex (1,2,4),true,(51037/500000)⟩⟩,
   .regular ⟨.polynomial 64,[12, 186, 203, 9, 49],⟨areaIndex (3,4,8),true,(102777/1000000)⟩⟩, .regular ⟨.polynomial 4,[204, 18, 17, 187, 50],⟨areaIndex (4,8,9),true,(75409/500000)⟩⟩,
   .regular ⟨.polynomial 50,[193, 205, 170, 16, 10, 207, 52],⟨areaIndex (1,5,8),true,(1253/8000)⟩⟩, .regular ⟨.polynomial 51,[184, 206, 171, 16, 8, 208, 53],⟨areaIndex (2,5,8),true,(31003/200000)⟩⟩,
   .regular ⟨.polynomial 53,[165, 17, 202, 59, 14, 180, 51],⟨areaIndex (0,5,7),true,(14027/100000)⟩⟩, .regular ⟨.polynomial 65,[20, 181, 17, 200, 19, 185, 53],⟨areaIndex (0,2,7),true,(29573/200000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(29573/200000)⟩, ⟨areaIndex (0,5,7),true,(14027/100000)⟩, ⟨areaIndex (2,5,8),true,(31003/200000)⟩,
   ⟨areaIndex (1,5,8),true,(1253/8000)⟩, ⟨areaIndex (4,8,9),true,(75409/500000)⟩, ⟨areaIndex (3,4,8),true,(102777/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(51037/500000)⟩, ⟨areaIndex (0,1,9),true,(6073/50000)⟩, ⟨areaIndex (4,5,9),true,(189513/500000)⟩,
   ⟨areaIndex (3,4,5),true,(35619/125000)⟩, ⟨areaIndex (2,8,9),true,(81941/250000)⟩, ⟨areaIndex (2,3,8),true,(323181/1000000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 66,[9, 201, 63, 186, 197, 182, 54],⟨areaIndex (2,5,7),true,(145733/1000000)⟩⟩, .regular ⟨.polynomial 14,[212, 40, 17, 6, 23, 175, 51],⟨areaIndex (0,3,8),true,(84237/500000)⟩⟩,
   .regular ⟨.polynomial 15,[177, 209, 24, 176, 214, 172, 58],⟨areaIndex (5,8,9),true,(239/1600)⟩⟩, .regular ⟨.polynomial 67,[23, 0, 195, 19, 212, 16, 53],⟨areaIndex (0,1,8),true,(897/5000)⟩⟩,
   .regular ⟨.polynomial 68,[10, 171, 186, 17, 205, 12, 55],⟨areaIndex (1,4,7),true,(61067/500000)⟩⟩, .regular ⟨.polynomial 55,[17, 172, 14, 41, 66, 178, 122],⟨areaIndex (4,7,9),true,(6919/50000)⟩⟩,
   .regular ⟨.polynomial 16,[2, 215, 198],⟨areaIndex (0,1,4),true,(1827/5000)⟩⟩, .regular ⟨.polynomial 17,[7, 220, 193],⟨areaIndex (0,2,3),true,(66773/200000)⟩⟩,
   .regular ⟨.polynomial 19,[6, 217, 13],⟨areaIndex (0,3,4),true,(364251/1000000)⟩⟩, .regular ⟨.polynomial 21,[10, 213, 176],⟨areaIndex (0,5,9),true,(32627/100000)⟩⟩,
   .regular ⟨.polynomial 56,[206, 5, 41],⟨areaIndex (1,3,4),true,(76251/200000)⟩⟩, .regular ⟨.polynomial 22,[203, 14, 181],⟨areaIndex (1,4,5),true,(2741/8000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(2741/8000)⟩, ⟨areaIndex (1,3,4),true,(76251/200000)⟩, ⟨areaIndex (0,5,9),true,(32627/100000)⟩,
   ⟨areaIndex (0,3,4),true,(364251/1000000)⟩, ⟨areaIndex (0,2,3),true,(66773/200000)⟩, ⟨areaIndex (0,1,4),true,(1827/5000)⟩,
   ⟨areaIndex (4,7,9),true,(6919/50000)⟩, ⟨areaIndex (1,4,7),true,(61067/500000)⟩, ⟨areaIndex (0,1,8),true,(897/5000)⟩,
   ⟨areaIndex (5,8,9),true,(239/1600)⟩, ⟨areaIndex (0,3,8),true,(84237/500000)⟩, ⟨areaIndex (2,5,7),true,(145733/1000000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 23,[7, 201, 6],⟨areaIndex (1,4,9),true,(176757/500000)⟩⟩, .regular ⟨.polynomial 24,[194, 15, 183],⟨areaIndex (2,4,5),true,(68203/200000)⟩⟩,
   .regular ⟨.polynomial 25,[196, 50, 8],⟨areaIndex (2,4,9),true,(360593/1000000)⟩⟩, .regular ⟨.polynomial 26,[14, 51, 182],⟨areaIndex (2,5,9),true,(183973/500000)⟩⟩,
   .regular ⟨.polynomial 69,[21, 190, 186],⟨areaIndex (3,4,5),true,(288777/1000000)⟩⟩, .regular ⟨.polynomial 27,[187, 21, 14],⟨areaIndex (4,5,9),true,(393193/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[9],⟨areaIndex (0,1,3),false,(635749/1000000)⟩⟩, .regular ⟨.polynomial 28,[40],⟨areaIndex (0,3,4),false,(326683/500000)⟩⟩,
   .regular ⟨.polynomial 29,[9],⟨areaIndex (0,1,4),false,(123749/200000)⟩⟩, .regular ⟨.polynomial 29,[14],⟨areaIndex (1,3,4),false,(3173/5000)⟩⟩,
   .regular ⟨.polynomial 30,[8],⟨areaIndex (2,4,9),false,(131797/200000)⟩⟩, .regular ⟨.polynomial 30,[8],⟨areaIndex (2,4,5),false,(639407/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(639407/1000000)⟩, ⟨areaIndex (2,4,9),false,(131797/200000)⟩, ⟨areaIndex (1,3,4),false,(3173/5000)⟩,
   ⟨areaIndex (0,1,4),false,(123749/200000)⟩, ⟨areaIndex (0,3,4),false,(326683/500000)⟩, ⟨areaIndex (0,1,3),false,(635749/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(393193/1000000)⟩, ⟨areaIndex (3,4,5),true,(288777/1000000)⟩, ⟨areaIndex (2,5,9),true,(183973/500000)⟩,
   ⟨areaIndex (2,4,9),true,(360593/1000000)⟩, ⟨areaIndex (2,4,5),true,(68203/200000)⟩, ⟨areaIndex (1,4,9),true,(176757/500000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 31,[6],⟨areaIndex (2,5,9),false,(606807/1000000)⟩⟩, .regular ⟨.polynomial 31,[9],⟨areaIndex (4,5,9),false,(316027/500000)⟩⟩,
   .support 32 ⟨areaIndex (0,1,4), areaIndex (0,4,7), areaIndex (0,1,7), (1023/1000)⟩ [19, 63] ⟨areaIndex (0,1,7),true,(6507/40000)⟩, .support 57 ⟨areaIndex (0,4,7), areaIndex (0,1,4), areaIndex (1,4,7), (1023/1000)⟩ [44, 6] ⟨areaIndex (1,4,7),true,(63471/500000)⟩,
   .support 33 ⟨areaIndex (0,5,9), areaIndex (2,5,9), areaIndex (0,2,5), (1023/1000)⟩ [18, 3] ⟨areaIndex (0,2,5),true,(66369/500000)⟩, .regular ⟨.polynomial 34,[12],⟨areaIndex (2,3,5),false,(711223/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[16],⟨areaIndex (2,3,4),false,(131797/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,4, false⟩,[12, 227, 244, 4, 10, 11],⟨areaIndex (0,4,7),false,(22109/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,5,8, true⟩,[13, 228, 245, 5, 239, 35, 206],⟨areaIndex (5,7,8),true,(102307/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[12, 225, 242, 29, 40, 194],⟨areaIndex (0,8,9),false,(119461/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,1,3, true⟩,[13, 226, 243, 30, 15, 12],⟨areaIndex (1,3,8),false,(539861/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,7, false⟩,[14, 227, 244, 31, 35, 236, 217],⟨areaIndex (2,7,8),true,(50623/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(50623/500000)⟩, ⟨areaIndex (1,3,8),false,(539861/1000000)⟩, ⟨areaIndex (0,8,9),false,(119461/200000)⟩,
   ⟨areaIndex (5,7,8),true,(102307/1000000)⟩, ⟨areaIndex (0,4,7),false,(22109/40000)⟩, ⟨areaIndex (2,3,4),false,(131797/200000)⟩,
   ⟨areaIndex (2,3,5),false,(711223/1000000)⟩, ⟨areaIndex (0,2,5),true,(66369/500000)⟩, ⟨areaIndex (1,4,7),true,(63471/500000)⟩,
   ⟨areaIndex (0,1,7),true,(6507/40000)⟩, ⟨areaIndex (4,5,9),false,(316027/500000)⟩, ⟨areaIndex (2,5,9),false,(606807/1000000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 8,3,4, false⟩,[15, 228, 245, 32, 27, 25],⟨areaIndex (3,4,8),true,(28013/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[16, 229, 246, 33, 59, 24],⟨areaIndex (4,8,9),true,(39561/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[6, 207, 64, 247, 250, 213, 211],⟨areaIndex (3,8,9),true,(24859/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[200, 33, 243, 56, 259, 45, 238],⟨areaIndex (1,2,7),true,(46979/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[201, 2, 65, 249, 260, 46, 239],⟨areaIndex (1,2,8),true,(96621/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,4,9, true⟩,[7, 65, 245, 67, 63, 3],⟨areaIndex (4,7,9),true,(14109/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,4, false⟩,[20, 73, 14, 238, 21, 22],⟨areaIndex (0,4,7),false,(274277/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[8, 73, 77, 239, 242, 227, 53],⟨areaIndex (2,7,9),true,(133441/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[13, 75, 226, 230, 264, 65, 37],⟨areaIndex (0,1,7),true,(167237/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[14, 76, 227, 231, 4, 59, 237],⟨areaIndex (1,7,8),true,(32551/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,9, true⟩,[22, 216, 48, 227, 23, 21],⟨areaIndex (2,8,9),false,(555549/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,1,5, true⟩,[24, 5, 3, 229, 249, 35, 60],⟨areaIndex (1,5,7),true,(36217/200000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(36217/200000)⟩, ⟨areaIndex (2,8,9),false,(555549/1000000)⟩, ⟨areaIndex (1,7,8),true,(32551/250000)⟩,
   ⟨areaIndex (0,1,7),true,(167237/1000000)⟩, ⟨areaIndex (2,7,9),true,(133441/1000000)⟩, ⟨areaIndex (0,4,7),false,(274277/500000)⟩,
   ⟨areaIndex (4,7,9),true,(14109/100000)⟩, ⟨areaIndex (1,2,8),true,(96621/1000000)⟩, ⟨areaIndex (1,2,7),true,(46979/500000)⟩,
   ⟨areaIndex (3,8,9),true,(24859/200000)⟩, ⟨areaIndex (4,8,9),true,(39561/250000)⟩, ⟨areaIndex (3,4,8),true,(28013/250000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,5), 7,3,4, false⟩,[23, 215, 4, 47, 60, 31, 223],⟨areaIndex (3,4,7),true,(35153/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,3,8, false⟩,[24, 216, 5, 48, 60, 223, 10],⟨areaIndex (3,7,8),true,(135793/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,4,9, true⟩,[25, 217, 6, 49, 35, 32],⟨areaIndex (4,7,9),true,(14173/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[4, 75, 7, 15, 22, 258, 41],⟨areaIndex (0,5,7),true,(71313/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[209, 222, 226, 15, 44, 71, 23],⟨areaIndex (0,2,8),true,(101481/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[210, 223, 227, 16, 266, 70, 1],⟨areaIndex (0,7,8),true,(27773/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,9, false⟩,[211, 224, 228, 17, 266, 76, 44],⟨areaIndex (0,8,9),true,(177499/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[212, 225, 229, 18, 228, 4, 222],⟨areaIndex (7,8,9),true,(100759/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,2,3, true⟩,[30, 53, 18, 226, 25, 26, 240],⟨areaIndex (2,3,8),false,(116109/200000)⟩⟩, .support 36 ⟨areaIndex (0,4,9), areaIndex (0,1,4), areaIndex (1,4,9), (20164/15625)⟩ [79, 36] ⟨areaIndex (1,4,9),true,(364019/1000000)⟩,
   .regular ⟨.polynomial 37,[227, 2],⟨areaIndex (0,4,9),true,(700609/1000000)⟩⟩, .regular ⟨.polynomial 38,[14, 272, 255],⟨areaIndex (0,1,3),true,(353237/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(353237/1000000)⟩, ⟨areaIndex (0,4,9),true,(700609/1000000)⟩, ⟨areaIndex (1,4,9),true,(364019/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(116109/200000)⟩, ⟨areaIndex (7,8,9),true,(100759/1000000)⟩, ⟨areaIndex (0,8,9),true,(177499/500000)⟩,
   ⟨areaIndex (0,7,8),true,(27773/200000)⟩, ⟨areaIndex (0,2,8),true,(101481/500000)⟩, ⟨areaIndex (0,5,7),true,(71313/500000)⟩,
   ⟨areaIndex (4,7,9),true,(14173/100000)⟩, ⟨areaIndex (3,7,8),true,(135793/1000000)⟩, ⟨areaIndex (3,4,7),true,(35153/200000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 40,[7, 269, 241],⟨areaIndex (0,2,4),true,(194481/500000)⟩⟩, .regular ⟨.polynomial 59,[59, 270, 24],⟨areaIndex (0,3,4),true,(186763/500000)⟩⟩,
   .regular ⟨.polynomial 41,[271, 8, 231],⟨areaIndex (0,4,7),true,(64973/200000)⟩⟩, .regular ⟨.polynomial 42,[11, 267, 230],⟨areaIndex (0,5,9),true,(164313/500000)⟩⟩,
   .regular ⟨.polynomial 60,[260, 36, 15],⟨areaIndex (1,3,4),true,(395707/1000000)⟩⟩, .regular ⟨.polynomial 43,[261, 19, 15],⟨areaIndex (1,3,8),true,(358997/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[18, 255, 233],⟨areaIndex (1,5,9),true,(73417/200000)⟩⟩, .regular ⟨.polynomial 45,[253, 249, 18],⟨areaIndex (2,3,4),true,(72353/200000)⟩⟩,
   .regular ⟨.polynomial 46,[254, 32, 18],⟨areaIndex (2,3,8),true,(330039/1000000)⟩⟩, .regular ⟨.polynomial 48,[33, 25, 13],⟨areaIndex (2,8,9),true,(167723/500000)⟩⟩,
   .regular ⟨.polynomial 61,[33, 244, 240],⟨areaIndex (3,4,5),true,(74513/250000)⟩⟩, .regular ⟨.polynomial 49,[241, 240, 38],⟨areaIndex (4,5,7),true,(288307/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(288307/1000000)⟩, ⟨areaIndex (3,4,5),true,(74513/250000)⟩, ⟨areaIndex (2,8,9),true,(167723/500000)⟩,
   ⟨areaIndex (2,3,8),true,(330039/1000000)⟩, ⟨areaIndex (2,3,4),true,(72353/200000)⟩, ⟨areaIndex (1,5,9),true,(73417/200000)⟩,
   ⟨areaIndex (1,3,8),true,(358997/1000000)⟩, ⟨areaIndex (1,3,4),true,(395707/1000000)⟩, ⟨areaIndex (0,5,9),true,(164313/500000)⟩,
   ⟨areaIndex (0,4,7),true,(64973/200000)⟩, ⟨areaIndex (0,3,4),true,(186763/500000)⟩, ⟨areaIndex (0,2,4),true,(194481/500000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 62,[242, 34, 69],⟨areaIndex (4,5,9),true,(400619/1000000)⟩⟩, .regular ⟨.polynomial 63,[293, 8, 66, 276, 54],⟨areaIndex (1,2,4),true,(111337/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[12, 266, 283, 9, 53],⟨areaIndex (3,4,8),true,(57809/500000)⟩⟩, .regular ⟨.polynomial 4,[284, 17, 16, 267, 54],⟨areaIndex (4,8,9),true,(80009/500000)⟩⟩,
   .regular ⟨.polynomial 70,[56, 50, 287, 251, 17],⟨areaIndex (3,4,5),false,(577089/1000000)⟩⟩, .regular ⟨.polynomial 71,[289, 4, 13, 252, 238],⟨areaIndex (3,5,9),true,(161719/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[275, 287, 252, 71, 12, 289, 58],⟨areaIndex (1,5,8),true,(81159/500000)⟩⟩, .regular ⟨.polynomial 51,[266, 288, 253, 18, 10, 290, 59],⟨areaIndex (2,5,8),true,(3231/20000)⟩⟩,
   .regular ⟨.polynomial 72,[41, 40, 10, 276, 264, 34, 23],⟨areaIndex (1,7,9),true,(9471/100000)⟩⟩, .regular ⟨.polynomial 53,[248, 20, 285, 67, 17, 263, 58],⟨areaIndex (0,5,7),true,(37349/250000)⟩⟩,
   .regular ⟨.polynomial 65,[22, 264, 20, 42, 75, 268, 60],⟨areaIndex (0,2,7),true,(160619/1000000)⟩⟩, .regular ⟨.polynomial 66,[12, 43, 71, 269, 280, 265, 61],⟨areaIndex (2,5,7),true,(155299/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(155299/1000000)⟩, ⟨areaIndex (0,2,7),true,(160619/1000000)⟩, ⟨areaIndex (0,5,7),true,(37349/250000)⟩,
   ⟨areaIndex (1,7,9),true,(9471/100000)⟩, ⟨areaIndex (2,5,8),true,(3231/20000)⟩, ⟨areaIndex (1,5,8),true,(81159/500000)⟩,
   ⟨areaIndex (3,5,9),true,(161719/1000000)⟩, ⟨areaIndex (3,4,5),false,(577089/1000000)⟩, ⟨areaIndex (4,8,9),true,(80009/500000)⟩,
   ⟨areaIndex (3,4,8),true,(57809/500000)⟩, ⟨areaIndex (1,2,4),true,(111337/1000000)⟩, ⟨areaIndex (4,5,9),true,(400619/1000000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 14,[295, 45, 20, 9, 25, 258, 58],⟨areaIndex (0,3,8),true,(181489/1000000)⟩⟩, .regular ⟨.polynomial 73,[23, 252, 260, 3, 297, 13, 246],⟨areaIndex (3,5,7),true,(73323/500000)⟩⟩,
   .regular ⟨.polynomial 15,[261, 293, 27, 260, 298, 256, 66],⟨areaIndex (5,8,9),true,(76337/500000)⟩⟩, .regular ⟨.polynomial 67,[80, 0, 279, 23, 296, 20, 61],⟨areaIndex (0,1,8),true,(190629/1000000)⟩⟩,
   .regular ⟨.polynomial 74,[25, 1, 257, 24, 297, 255, 62],⟨areaIndex (0,7,8),true,(140509/1000000)⟩⟩, .regular ⟨.polynomial 68,[15, 256, 271, 22, 49, 16, 64],⟨areaIndex (1,4,7),true,(27071/200000)⟩⟩,
   .regular ⟨.polynomial 55,[22, 257, 19, 46, 76, 263, 60],⟨areaIndex (4,7,9),true,(147817/1000000)⟩⟩, .regular ⟨.polynomial 16,[3, 300, 283],⟨areaIndex (0,1,4),true,(376629/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[9, 305, 278],⟨areaIndex (0,2,3),true,(346619/1000000)⟩⟩, .regular ⟨.polynomial 19,[8, 302, 18],⟨areaIndex (0,3,4),true,(390107/1000000)⟩⟩,
   .regular ⟨.polynomial 75,[303, 5, 263],⟨areaIndex (0,4,7),true,(326509/1000000)⟩⟩, .regular ⟨.polynomial 21,[13, 299, 262],⟨areaIndex (0,5,9),true,(83849/250000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(83849/250000)⟩, ⟨areaIndex (0,4,7),true,(326509/1000000)⟩, ⟨areaIndex (0,3,4),true,(390107/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(346619/1000000)⟩, ⟨areaIndex (0,1,4),true,(376629/1000000)⟩, ⟨areaIndex (4,7,9),true,(147817/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(27071/200000)⟩, ⟨areaIndex (0,7,8),true,(140509/1000000)⟩, ⟨areaIndex (0,1,8),true,(190629/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(76337/500000)⟩, ⟨areaIndex (3,5,7),true,(73323/500000)⟩, ⟨areaIndex (0,3,8),true,(181489/1000000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 56,[292, 6, 47],⟨areaIndex (1,3,4),true,(10103/25000)⟩⟩, .regular ⟨.polynomial 22,[289, 18, 267],⟨areaIndex (1,4,5),true,(174159/500000)⟩⟩,
   .regular ⟨.polynomial 23,[8, 17, 7],⟨areaIndex (1,4,9),true,(188941/500000)⟩⟩, .regular ⟨.polynomial 76,[51, 18, 266],⟨areaIndex (1,5,9),true,(73759/200000)⟩⟩,
   .regular ⟨.polynomial 24,[281, 20, 270],⟨areaIndex (2,4,5),true,(6951/20000)⟩⟩, .regular ⟨.polynomial 25,[283, 57, 10],⟨areaIndex (2,4,9),true,(187129/500000)⟩⟩,
   .regular ⟨.polynomial 26,[18, 58, 269],⟨areaIndex (2,5,9),true,(19087/50000)⟩⟩, .regular ⟨.polynomial 69,[28, 277, 273],⟨areaIndex (3,4,5),true,(150809/500000)⟩⟩,
   .regular ⟨.polynomial 27,[274, 28, 17],⟨areaIndex (4,5,9),true,(101423/250000)⟩⟩, .regular ⟨.polynomial 28,[11],⟨areaIndex (0,1,3),false,(609893/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[46],⟨areaIndex (0,3,4),false,(646763/1000000)⟩⟩, .regular ⟨.polynomial 29,[10],⟨areaIndex (0,1,4),false,(14897/25000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,1,4),false,(14897/25000)⟩, ⟨areaIndex (0,3,4),false,(646763/1000000)⟩, ⟨areaIndex (0,1,3),false,(609893/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(101423/250000)⟩, ⟨areaIndex (3,4,5),true,(150809/500000)⟩, ⟨areaIndex (2,5,9),true,(19087/50000)⟩,
   ⟨areaIndex (2,4,9),true,(187129/500000)⟩, ⟨areaIndex (2,4,5),true,(6951/20000)⟩, ⟨areaIndex (1,5,9),true,(73759/200000)⟩,
   ⟨areaIndex (1,4,9),true,(188941/500000)⟩, ⟨areaIndex (1,4,5),true,(174159/500000)⟩, ⟨areaIndex (1,3,4),true,(10103/25000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 29,[16],⟨areaIndex (1,3,4),false,(623371/1000000)⟩⟩, .regular ⟨.polynomial 30,[8],⟨areaIndex (2,4,9),false,(13049/20000)⟩⟩,
   .regular ⟨.polynomial 31,[5],⟨areaIndex (2,5,9),false,(148577/250000)⟩⟩, .regular ⟨.polynomial 31,[8],⟨areaIndex (4,5,9),false,(30913/50000)⟩⟩,
   .support 77 ⟨areaIndex (0,3,9), areaIndex (0,1,3), areaIndex (1,3,9), (1023/1000)⟩ [324, 6] ⟨areaIndex (1,3,9),true,(22533/200000)⟩, .support 32 ⟨areaIndex (0,1,4), areaIndex (0,4,7), areaIndex (0,1,7), (1023/1000)⟩ [21, 70] ⟨areaIndex (0,1,7),true,(10917/62500)⟩,
   .support 57 ⟨areaIndex (0,4,7), areaIndex (0,1,4), areaIndex (1,4,7), (1023/1000)⟩ [19, 6] ⟨areaIndex (1,4,7),true,(136323/1000000)⟩, .support 33 ⟨areaIndex (0,5,9), areaIndex (2,5,9), areaIndex (0,2,5), (1023/1000)⟩ [19, 4] ⟨areaIndex (0,2,5),true,(35137/250000)⟩,
   .regular ⟨.polynomial 34,[12],⟨areaIndex (2,3,5),false,(349191/500000)⟩⟩, .regular ⟨.polynomial 35,[16],⟨areaIndex (2,3,4),false,(13049/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,5,8, true⟩,[12, 314, 331, 4, 325, 39, 292],⟨areaIndex (5,7,8),true,(10357/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,1,3, true⟩,[11, 311, 328, 31, 13, 10],⟨areaIndex (1,3,8),false,(523977/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (1,3,8),false,(523977/1000000)⟩, ⟨areaIndex (5,7,8),true,(10357/100000)⟩, ⟨areaIndex (2,3,4),false,(13049/20000)⟩,
   ⟨areaIndex (2,3,5),false,(349191/500000)⟩, ⟨areaIndex (0,2,5),true,(35137/250000)⟩, ⟨areaIndex (1,4,7),true,(136323/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(10917/62500)⟩, ⟨areaIndex (1,3,9),true,(22533/200000)⟩, ⟨areaIndex (4,5,9),false,(30913/50000)⟩,
   ⟨areaIndex (2,5,9),false,(148577/250000)⟩, ⟨areaIndex (2,4,9),false,(13049/20000)⟩, ⟨areaIndex (1,3,4),false,(623371/1000000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 8,2,7, false⟩,[12, 312, 329, 32, 37, 80, 302],⟨areaIndex (2,7,8),true,(51851/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,4, false⟩,[13, 313, 330, 33, 27, 24],⟨areaIndex (3,4,8),true,(30989/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[14, 314, 331, 34, 334, 9, 297],⟨areaIndex (3,8,9),true,(62549/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[15, 315, 332, 35, 64, 24],⟨areaIndex (4,8,9),true,(168321/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[285, 33, 328, 29, 344, 50, 323],⟨areaIndex (1,2,7),true,(94937/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[286, 1, 70, 334, 345, 51, 324],⟨areaIndex (1,2,8),true,(25099/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,4, false⟩,[17, 77, 11, 322, 18, 19],⟨areaIndex (0,4,7),false,(535927/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[7, 77, 81, 323, 326, 311, 57],⟨areaIndex (2,7,9),true,(136031/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[10, 79, 310, 314, 2, 62, 320],⟨areaIndex (1,7,8),true,(132907/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,1,5, true⟩,[19, 38, 1, 311, 331, 31, 29],⟨areaIndex (1,5,7),true,(185543/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,3,4, false⟩,[19, 297, 2, 46, 62, 26, 305],⟨areaIndex (3,4,7),true,(22851/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,3,8, false⟩,[20, 298, 3, 47, 62, 305, 8],⟨areaIndex (3,7,8),true,(1731/12500)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(1731/12500)⟩, ⟨areaIndex (3,4,7),true,(22851/125000)⟩, ⟨areaIndex (1,5,7),true,(185543/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(132907/1000000)⟩, ⟨areaIndex (2,7,9),true,(136031/1000000)⟩, ⟨areaIndex (0,4,7),false,(535927/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(25099/250000)⟩, ⟨areaIndex (1,2,7),true,(94937/1000000)⟩, ⟨areaIndex (4,8,9),true,(168321/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(62549/500000)⟩, ⟨areaIndex (3,4,8),true,(30989/250000)⟩, ⟨areaIndex (2,7,8),true,(51851/500000)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,5), 7,4,9, true⟩,[21, 299, 4, 48, 30, 27],⟨areaIndex (4,7,9),true,(2366/15625)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[56, 303, 307, 11, 40, 72, 17],⟨areaIndex (0,2,8),true,(213789/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[57, 304, 308, 12, 347, 39, 52],⟨areaIndex (0,7,8),true,(17843/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,9, false⟩,[58, 305, 309, 13, 347, 76, 39],⟨areaIndex (0,8,9),true,(359057/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[59, 306, 310, 14, 309, 3, 303],⟨areaIndex (7,8,9),true,(20483/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,2,3, true⟩,[25, 50, 13, 307, 19, 20, 321],⟨areaIndex (2,3,8),false,(567999/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[307, 1],⟨areaIndex (0,4,9),true,(140453/200000)⟩⟩, .regular ⟨.polynomial 38,[25, 352, 335],⟨areaIndex (0,1,3),true,(11271/31250)⟩⟩,
   .regular ⟨.polynomial 40,[6, 349, 321],⟨areaIndex (0,2,4),true,(399789/1000000)⟩⟩, .regular ⟨.polynomial 59,[56, 350, 19],⟨areaIndex (0,3,4),true,(79689/200000)⟩⟩,
   .regular ⟨.polynomial 41,[351, 7, 311],⟨areaIndex (0,4,7),true,(41093/125000)⟩⟩, .regular ⟨.polynomial 60,[339, 28, 12],⟨areaIndex (1,3,4),true,(412131/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(412131/1000000)⟩, ⟨areaIndex (0,4,7),true,(41093/125000)⟩, ⟨areaIndex (0,3,4),true,(79689/200000)⟩,
   ⟨areaIndex (0,2,4),true,(399789/1000000)⟩, ⟨areaIndex (0,1,3),true,(11271/31250)⟩, ⟨areaIndex (0,4,9),true,(140453/200000)⟩,
   ⟨areaIndex (2,3,8),false,(567999/1000000)⟩, ⟨areaIndex (7,8,9),true,(20483/200000)⟩, ⟨areaIndex (0,8,9),true,(359057/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(17843/125000)⟩, ⟨areaIndex (0,2,8),true,(213789/1000000)⟩, ⟨areaIndex (4,7,9),true,(2366/15625)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 78,[340, 14, 58],⟨areaIndex (1,3,5),true,(425189/1000000)⟩⟩, .regular ⟨.polynomial 43,[341, 16, 13],⟨areaIndex (1,3,8),true,(364387/1000000)⟩⟩,
   .regular ⟨.polynomial 79,[31, 65, 13],⟨areaIndex (1,4,9),true,(382457/1000000)⟩⟩, .regular ⟨.polynomial 44,[17, 66, 314],⟨areaIndex (1,5,9),true,(373253/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[334, 330, 17],⟨areaIndex (2,3,4),true,(46101/125000)⟩⟩, .regular ⟨.polynomial 46,[335, 28, 17],⟨areaIndex (2,3,8),true,(167591/500000)⟩⟩,
   .regular ⟨.polynomial 48,[29, 22, 13],⟨areaIndex (2,8,9),true,(85537/250000)⟩⟩, .regular ⟨.polynomial 61,[29, 325, 321],⟨areaIndex (3,4,5),true,(77489/250000)⟩⟩,
   .regular ⟨.polynomial 49,[322, 321, 33],⟨areaIndex (4,5,7),true,(28957/100000)⟩⟩, .regular ⟨.polynomial 62,[323, 29, 66],⟨areaIndex (4,5,9),true,(82799/200000)⟩⟩,
   .regular ⟨.polynomial 63,[374, 10, 62, 357, 48],⟨areaIndex (1,2,4),true,(60137/500000)⟩⟩, .regular ⟨.polynomial 64,[13, 347, 364, 11, 47],⟨areaIndex (3,4,8),true,(126507/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(126507/1000000)⟩, ⟨areaIndex (1,2,4),true,(60137/500000)⟩, ⟨areaIndex (4,5,9),true,(82799/200000)⟩,
   ⟨areaIndex (4,5,7),true,(28957/100000)⟩, ⟨areaIndex (3,4,5),true,(77489/250000)⟩, ⟨areaIndex (2,8,9),true,(85537/250000)⟩,
   ⟨areaIndex (2,3,8),true,(167591/500000)⟩, ⟨areaIndex (2,3,4),true,(46101/125000)⟩, ⟨areaIndex (1,5,9),true,(373253/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(382457/1000000)⟩, ⟨areaIndex (1,3,8),true,(364387/1000000)⟩, ⟨areaIndex (1,3,5),true,(425189/1000000)⟩] ++ state24

theorem steps25_checked : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 4,[365, 9, 17, 348, 48],⟨areaIndex (4,8,9),true,(84647/500000)⟩⟩, .regular ⟨.polynomial 70,[50, 45, 368, 332, 18],⟨areaIndex (3,4,5),false,(278541/500000)⟩⟩,
   .regular ⟨.polynomial 80,[369, 80, 62, 6, 46],⟨areaIndex (0,3,5),true,(24059/125000)⟩⟩, .regular ⟨.polynomial 50,[14, 368, 333, 67, 13, 370, 52],⟨areaIndex (1,5,8),true,(41923/250000)⟩⟩,
   .regular ⟨.polynomial 51,[347, 369, 334, 19, 10, 371, 53],⟨areaIndex (2,5,8),true,(20687/125000)⟩⟩, .regular ⟨.polynomial 72,[38, 36, 10, 357, 345, 32, 23],⟨areaIndex (1,7,9),true,(98691/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[329, 21, 366, 61, 66, 344, 52],⟨areaIndex (0,5,7),true,(38583/250000)⟩⟩, .regular ⟨.polynomial 65,[23, 345, 21, 38, 71, 349, 54],⟨areaIndex (0,2,7),true,(85339/500000)⟩⟩,
   .regular ⟨.polynomial 66,[12, 39, 66, 350, 19, 346, 55],⟨areaIndex (2,5,7),true,(162603/1000000)⟩⟩, .regular ⟨.polynomial 14,[376, 42, 69, 9, 26, 339, 53],⟨areaIndex (0,3,8),true,(193081/1000000)⟩⟩,
   .regular ⟨.polynomial 73,[24, 333, 341, 3, 378, 13, 327],⟨areaIndex (3,5,7),true,(150201/1000000)⟩⟩, .regular ⟨.polynomial 15,[342, 374, 28, 341, 379, 337, 60],⟨areaIndex (5,8,9),true,(154471/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(154471/1000000)⟩, ⟨areaIndex (3,5,7),true,(150201/1000000)⟩, ⟨areaIndex (0,3,8),true,(193081/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(162603/1000000)⟩, ⟨areaIndex (0,2,7),true,(85339/500000)⟩, ⟨areaIndex (0,5,7),true,(38583/250000)⟩,
   ⟨areaIndex (1,7,9),true,(98691/1000000)⟩, ⟨areaIndex (2,5,8),true,(20687/125000)⟩, ⟨areaIndex (1,5,8),true,(41923/250000)⟩,
   ⟨areaIndex (0,3,5),true,(24059/125000)⟩, ⟨areaIndex (3,4,5),false,(278541/500000)⟩, ⟨areaIndex (4,8,9),true,(84647/500000)⟩] ++ state25

theorem steps26_checked : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 67,[76, 0, 360, 72, 377, 20, 56],⟨areaIndex (0,1,8),true,(25087/125000)⟩⟩, .regular ⟨.polynomial 74,[26, 1, 338, 73, 378, 336, 57],⟨areaIndex (0,7,8),true,(9161/62500)⟩⟩,
   .regular ⟨.polynomial 68,[15, 337, 352, 22, 45, 16, 59],⟨areaIndex (1,4,7),true,(71681/500000)⟩⟩, .regular ⟨.polynomial 55,[22, 338, 19, 43, 70, 344, 54],⟨areaIndex (4,7,9),true,(155767/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[3, 381, 364],⟨areaIndex (0,1,4),true,(48337/125000)⟩⟩, .regular ⟨.polynomial 17,[9, 386, 359],⟨areaIndex (0,2,3),true,(178339/500000)⟩⟩,
   .regular ⟨.polynomial 19,[8, 383, 18],⟨areaIndex (0,3,4),true,(103147/250000)⟩⟩, .regular ⟨.polynomial 75,[384, 5, 344],⟨areaIndex (0,4,7),true,(10393/31250)⟩⟩,
   .regular ⟨.polynomial 21,[13, 380, 343],⟨areaIndex (0,5,9),true,(85083/250000)⟩⟩, .regular ⟨.polynomial 56,[373, 6, 46],⟨areaIndex (1,3,4),true,(41917/100000)⟩⟩,
   .regular ⟨.polynomial 22,[370, 18, 348],⟨areaIndex (1,4,5),true,(88423/250000)⟩⟩, .regular ⟨.polynomial 23,[8, 17, 7],⟨areaIndex (1,4,9),true,(19891/50000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(19891/50000)⟩, ⟨areaIndex (1,4,5),true,(88423/250000)⟩, ⟨areaIndex (1,3,4),true,(41917/100000)⟩,
   ⟨areaIndex (0,5,9),true,(85083/250000)⟩, ⟨areaIndex (0,4,7),true,(10393/31250)⟩, ⟨areaIndex (0,3,4),true,(103147/250000)⟩,
   ⟨areaIndex (0,2,3),true,(178339/500000)⟩, ⟨areaIndex (0,1,4),true,(48337/125000)⟩, ⟨areaIndex (4,7,9),true,(155767/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(71681/500000)⟩, ⟨areaIndex (0,7,8),true,(9161/62500)⟩, ⟨areaIndex (0,1,8),true,(25087/125000)⟩] ++ state26

theorem steps27_checked : replayFast facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 76,[50, 18, 347],⟨areaIndex (1,5,9),true,(188617/500000)⟩⟩, .regular ⟨.polynomial 24,[362, 20, 351],⟨areaIndex (2,4,5),true,(43937/125000)⟩⟩,
   .regular ⟨.polynomial 25,[364, 54, 10],⟨areaIndex (2,4,9),true,(192399/500000)⟩⟩, .regular ⟨.polynomial 26,[18, 55, 350],⟨areaIndex (2,5,9),true,(195817/500000)⟩⟩,
   .regular ⟨.polynomial 69,[28, 358, 354],⟨areaIndex (3,4,5),true,(312507/1000000)⟩⟩, .regular ⟨.polynomial 27,[355, 28, 17],⟨areaIndex (4,5,9),true,(83353/200000)⟩⟩,
   .regular ⟨.polynomial 28,[11],⟨areaIndex (0,1,3),false,(146853/250000)⟩⟩, .regular ⟨.polynomial 28,[47],⟨areaIndex (0,3,4),false,(19979/31250)⟩⟩,
   .regular ⟨.polynomial 29,[10],⟨areaIndex (0,1,4),false,(58083/100000)⟩⟩, .regular ⟨.polynomial 29,[16],⟨areaIndex (1,3,4),false,(76663/125000)⟩⟩,
   .regular ⟨.polynomial 30,[8],⟨areaIndex (2,4,9),false,(81063/125000)⟩⟩, .regular ⟨.polynomial 30,[8],⟨areaIndex (2,4,5),false,(307601/500000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(307601/500000)⟩, ⟨areaIndex (2,4,9),false,(81063/125000)⟩, ⟨areaIndex (1,3,4),false,(76663/125000)⟩,
   ⟨areaIndex (0,1,4),false,(58083/100000)⟩, ⟨areaIndex (0,3,4),false,(19979/31250)⟩, ⟨areaIndex (0,1,3),false,(146853/250000)⟩,
   ⟨areaIndex (4,5,9),true,(83353/200000)⟩, ⟨areaIndex (3,4,5),true,(312507/1000000)⟩, ⟨areaIndex (2,5,9),true,(195817/500000)⟩,
   ⟨areaIndex (2,4,9),true,(192399/500000)⟩, ⟨areaIndex (2,4,5),true,(43937/125000)⟩, ⟨areaIndex (1,5,9),true,(188617/500000)⟩] ++ state27

theorem steps28_checked : replayFast facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 31,[6],⟨areaIndex (2,5,9),false,(116647/200000)⟩⟩, .regular ⟨.polynomial 31,[9],⟨areaIndex (4,5,9),false,(304183/500000)⟩⟩,
   .support 77 ⟨areaIndex (0,3,9), areaIndex (0,1,3), areaIndex (1,3,9), (1023/1000)⟩ [406, 7] ⟨areaIndex (1,3,9),true,(29699/250000)⟩, .support 32 ⟨areaIndex (0,1,4), areaIndex (0,4,7), areaIndex (0,1,7), (1023/1000)⟩ [22, 68] ⟨areaIndex (0,1,7),true,(92057/500000)⟩,
   .support 57 ⟨areaIndex (0,4,7), areaIndex (0,1,4), areaIndex (1,4,7), (1023/1000)⟩ [20, 7] ⟨areaIndex (1,4,7),true,(35937/250000)⟩, .support 33 ⟨areaIndex (0,5,9), areaIndex (2,5,9), areaIndex (0,2,5), (1023/1000)⟩ [20, 4] ⟨areaIndex (0,2,5),true,(146301/1000000)⟩,
   .regular ⟨.polynomial 34,[13],⟨areaIndex (2,3,5),false,(687493/1000000)⟩⟩, .regular ⟨.polynomial 35,[17],⟨areaIndex (2,3,4),false,(81063/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,5,8, true⟩,[13, 396, 413, 4, 407, 40, 374],⟨areaIndex (5,7,8),true,(4193/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,1,3, true⟩,[12, 393, 410, 32, 14, 11],⟨areaIndex (1,3,8),false,(510959/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,7, false⟩,[13, 394, 411, 33, 38, 77, 384],⟨areaIndex (2,7,8),true,(105747/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,4, false⟩,[14, 395, 412, 34, 28, 25],⟨areaIndex (3,4,8),true,(133177/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(133177/1000000)⟩, ⟨areaIndex (2,7,8),true,(105747/1000000)⟩, ⟨areaIndex (1,3,8),false,(510959/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(4193/40000)⟩, ⟨areaIndex (2,3,4),false,(81063/125000)⟩, ⟨areaIndex (2,3,5),false,(687493/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(146301/1000000)⟩, ⟨areaIndex (1,4,7),true,(35937/250000)⟩, ⟨areaIndex (0,1,7),true,(92057/500000)⟩,
   ⟨areaIndex (1,3,9),true,(29699/250000)⟩, ⟨areaIndex (4,5,9),false,(304183/500000)⟩, ⟨areaIndex (2,5,9),false,(116647/200000)⟩] ++ state28

theorem steps29_checked : replayFast facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[15, 396, 413, 35, 416, 9, 379],⟨areaIndex (3,8,9),true,(126911/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[16, 397, 414, 36, 66, 25],⟨areaIndex (4,8,9),true,(8807/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[367, 34, 410, 30, 426, 51, 405],⟨areaIndex (1,2,7),true,(95881/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[368, 1, 71, 416, 427, 52, 406],⟨areaIndex (1,2,8),true,(52063/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,4, false⟩,[18, 77, 11, 404, 19, 20],⟨areaIndex (0,4,7),false,(262473/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[7, 77, 80, 405, 408, 393, 58],⟨areaIndex (2,7,9),true,(138347/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[10, 79, 392, 396, 2, 64, 402],⟨areaIndex (1,7,8),true,(27011/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,1,5, true⟩,[20, 39, 1, 393, 413, 32, 30],⟨areaIndex (1,5,7),true,(303/1600)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,3,4, false⟩,[19, 379, 2, 47, 63, 27, 387],⟨areaIndex (3,4,7),true,(189047/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,3,8, false⟩,[20, 380, 3, 48, 63, 387, 8],⟨areaIndex (3,7,8),true,(141071/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,4,5, true⟩,[21, 381, 4, 49, 22, 20],⟨areaIndex (4,5,7),false,(467367/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,4,9, true⟩,[22, 382, 5, 50, 32, 29],⟨areaIndex (4,7,9),true,(160217/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(160217/1000000)⟩, ⟨areaIndex (4,5,7),false,(467367/1000000)⟩, ⟨areaIndex (3,7,8),true,(141071/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(189047/1000000)⟩, ⟨areaIndex (1,5,7),true,(303/1600)⟩, ⟨areaIndex (1,7,8),true,(27011/200000)⟩,
   ⟨areaIndex (2,7,9),true,(138347/1000000)⟩, ⟨areaIndex (0,4,7),false,(262473/500000)⟩, ⟨areaIndex (1,2,8),true,(52063/500000)⟩,
   ⟨areaIndex (1,2,7),true,(95881/1000000)⟩, ⟨areaIndex (4,8,9),true,(8807/50000)⟩, ⟨areaIndex (3,8,9),true,(126911/1000000)⟩] ++ state29

theorem steps30_checked : replayFast facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[58, 386, 390, 12, 42, 75, 18],⟨areaIndex (0,2,8),true,(223739/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[59, 387, 391, 13, 430, 41, 54],⟨areaIndex (0,7,8),true,(147657/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,9, false⟩,[60, 388, 392, 14, 430, 79, 41],⟨areaIndex (0,8,9),true,(182161/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[61, 389, 393, 15, 392, 3, 386],⟨areaIndex (7,8,9),true,(104221/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[389, 0],⟨areaIndex (0,4,9),true,(704071/1000000)⟩⟩, .regular ⟨.polynomial 38,[25, 434, 417],⟨areaIndex (0,1,3),true,(185057/500000)⟩⟩,
   .regular ⟨.polynomial 40,[5, 431, 403],⟨areaIndex (0,2,4),true,(409739/1000000)⟩⟩, .regular ⟨.polynomial 59,[57, 432, 19],⟨areaIndex (0,3,4),true,(209629/500000)⟩⟩,
   .regular ⟨.polynomial 41,[433, 6, 393],⟨areaIndex (0,4,7),true,(333657/1000000)⟩⟩, .regular ⟨.polynomial 60,[421, 28, 12],⟨areaIndex (1,3,4),true,(85159/200000)⟩⟩,
   .regular ⟨.polynomial 78,[422, 14, 59],⟨areaIndex (1,3,5),true,(6759/15625)⟩⟩, .regular ⟨.polynomial 43,[423, 16, 13],⟨areaIndex (1,3,8),true,(184563/500000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(184563/500000)⟩, ⟨areaIndex (1,3,5),true,(6759/15625)⟩, ⟨areaIndex (1,3,4),true,(85159/200000)⟩,
   ⟨areaIndex (0,4,7),true,(333657/1000000)⟩, ⟨areaIndex (0,3,4),true,(209629/500000)⟩, ⟨areaIndex (0,2,4),true,(409739/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(185057/500000)⟩, ⟨areaIndex (0,4,9),true,(704071/1000000)⟩, ⟨areaIndex (7,8,9),true,(104221/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(182161/500000)⟩, ⟨areaIndex (0,7,8),true,(147657/1000000)⟩, ⟨areaIndex (0,2,8),true,(223739/1000000)⟩] ++ state30

theorem steps31_checked : replayFast facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 79,[31, 66, 12],⟨areaIndex (1,4,9),true,(12583/31250)⟩⟩, .regular ⟨.polynomial 44,[17, 67, 396],⟨areaIndex (1,5,9),true,(190533/500000)⟩⟩,
   .regular ⟨.polynomial 45,[416, 412, 17],⟨areaIndex (2,3,4),true,(375047/1000000)⟩⟩, .regular ⟨.polynomial 46,[417, 28, 17],⟨areaIndex (2,3,8),true,(169909/500000)⟩⟩,
   .regular ⟨.polynomial 81,[414, 22, 16],⟨areaIndex (2,4,9),true,(97891/250000)⟩⟩, .regular ⟨.polynomial 82,[68, 23, 400],⟨areaIndex (2,5,9),true,(7879/20000)⟩⟩,
   .regular ⟨.polynomial 48,[31, 24, 14],⟨areaIndex (2,8,9),true,(69663/200000)⟩⟩, .regular ⟨.polynomial 61,[31, 409, 405],⟨areaIndex (3,4,5),true,(319177/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[406, 405, 35],⟨areaIndex (4,5,7),true,(11633/40000)⟩⟩, .regular ⟨.polynomial 62,[407, 31, 69],⟨areaIndex (4,5,9),true,(423611/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[458, 12, 65, 441, 51],⟨areaIndex (1,2,4),true,(64317/500000)⟩⟩, .regular ⟨.polynomial 83,[80, 414, 451, 3, 51],⟨areaIndex (3,5,9),true,(33457/200000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(33457/200000)⟩, ⟨areaIndex (1,2,4),true,(64317/500000)⟩, ⟨areaIndex (4,5,9),true,(423611/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(11633/40000)⟩, ⟨areaIndex (3,4,5),true,(319177/1000000)⟩, ⟨areaIndex (2,8,9),true,(69663/200000)⟩,
   ⟨areaIndex (2,5,9),true,(7879/20000)⟩, ⟨areaIndex (2,4,9),true,(97891/250000)⟩, ⟨areaIndex (2,3,8),true,(169909/500000)⟩,
   ⟨areaIndex (2,3,4),true,(375047/1000000)⟩, ⟨areaIndex (1,5,9),true,(190533/500000)⟩, ⟨areaIndex (1,4,9),true,(12583/31250)⟩] ++ state31

theorem steps32_checked : replayFast facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 64,[16, 432, 449, 14, 51],⟨areaIndex (3,4,8),true,(67653/500000)⟩⟩, .regular ⟨.polynomial 4,[450, 12, 20, 433, 52],⟨areaIndex (4,8,9),true,(44301/250000)⟩⟩,
   .regular ⟨.polynomial 70,[54, 48, 453, 417, 21],⟨areaIndex (3,4,5),false,(27007/50000)⟩⟩, .regular ⟨.polynomial 80,[454, 3, 66, 7, 49],⟨areaIndex (0,3,5),true,(102063/500000)⟩⟩,
   .regular ⟨.polynomial 71,[456, 6, 67, 419, 405],⟨areaIndex (3,5,9),true,(42561/250000)⟩⟩, .regular ⟨.polynomial 84,[12, 412, 35, 7, 52],⟨areaIndex (4,7,9),true,(4073/25000)⟩⟩,
   .regular ⟨.polynomial 50,[19, 455, 420, 73, 18, 457, 58],⟨areaIndex (1,5,8),true,(17287/100000)⟩⟩, .regular ⟨.polynomial 51,[434, 456, 421, 24, 15, 458, 59],⟨areaIndex (2,5,8),true,(84771/500000)⟩⟩,
   .regular ⟨.polynomial 85,[3, 41, 14, 444, 432, 36, 49],⟨areaIndex (1,7,9),true,(102651/1000000)⟩⟩, .regular ⟨.polynomial 53,[416, 26, 453, 67, 72, 431, 58],⟨areaIndex (0,5,7),true,(39493/250000)⟩⟩,
   .regular ⟨.polynomial 65,[28, 432, 26, 43, 77, 436, 60],⟨areaIndex (0,2,7),true,(36061/200000)⟩⟩, .regular ⟨.polynomial 66,[15, 44, 72, 437, 24, 433, 61],⟨areaIndex (2,5,7),true,(84563/500000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(84563/500000)⟩, ⟨areaIndex (0,2,7),true,(36061/200000)⟩, ⟨areaIndex (0,5,7),true,(39493/250000)⟩,
   ⟨areaIndex (1,7,9),true,(102651/1000000)⟩, ⟨areaIndex (2,5,8),true,(84771/500000)⟩, ⟨areaIndex (1,5,8),true,(17287/100000)⟩,
   ⟨areaIndex (4,7,9),true,(4073/25000)⟩, ⟨areaIndex (3,5,9),true,(42561/250000)⟩, ⟨areaIndex (0,3,5),true,(102063/500000)⟩,
   ⟨areaIndex (3,4,5),false,(27007/50000)⟩, ⟨areaIndex (4,8,9),true,(44301/250000)⟩, ⟨areaIndex (3,4,8),true,(67653/500000)⟩] ++ state32

theorem steps33_checked : replayFast facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 14,[463, 47, 75, 11, 31, 426, 58],⟨areaIndex (0,3,8),true,(202723/1000000)⟩⟩, .regular ⟨.polynomial 73,[29, 420, 428, 3, 465, 16, 414],⟨areaIndex (3,5,7),true,(153183/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[429, 461, 33, 428, 466, 424, 66],⟨areaIndex (5,8,9),true,(15653/100000)⟩⟩, .regular ⟨.polynomial 67,[82, 0, 447, 78, 464, 25, 61],⟨areaIndex (0,1,8),true,(104887/500000)⟩⟩,
   .regular ⟨.polynomial 74,[31, 1, 425, 79, 465, 423, 62],⟨areaIndex (0,7,8),true,(152091/1000000)⟩⟩, .regular ⟨.polynomial 68,[18, 424, 439, 27, 50, 19, 64],⟨areaIndex (1,4,7),true,(75457/500000)⟩⟩,
   .regular ⟨.polynomial 16,[2, 467, 450],⟨areaIndex (0,1,4),true,(197887/500000)⟩⟩, .regular ⟨.polynomial 17,[8, 472, 445],⟨areaIndex (0,2,3),true,(73261/200000)⟩⟩,
   .regular ⟨.polynomial 19,[7, 469, 19],⟨areaIndex (0,3,4),true,(431029/1000000)⟩⟩, .regular ⟨.polynomial 75,[470, 4, 430],⟨areaIndex (0,4,7),true,(338091/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[12, 466, 429],⟨areaIndex (0,5,9),true,(85993/250000)⟩⟩, .regular ⟨.polynomial 56,[459, 5, 50],⟨areaIndex (1,3,4),true,(432961/1000000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(432961/1000000)⟩, ⟨areaIndex (0,5,9),true,(85993/250000)⟩, ⟨areaIndex (0,4,7),true,(338091/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(431029/1000000)⟩, ⟨areaIndex (0,2,3),true,(73261/200000)⟩, ⟨areaIndex (0,1,4),true,(197887/500000)⟩,
   ⟨areaIndex (1,4,7),true,(75457/500000)⟩, ⟨areaIndex (0,7,8),true,(152091/1000000)⟩, ⟨areaIndex (0,1,8),true,(104887/500000)⟩,
   ⟨areaIndex (5,8,9),true,(15653/100000)⟩, ⟨areaIndex (3,5,7),true,(153183/1000000)⟩, ⟨areaIndex (0,3,8),true,(202723/1000000)⟩] ++ state33

theorem steps34_checked : replayFast facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 22,[456, 17, 434],⟨areaIndex (1,4,5),true,(35887/100000)⟩⟩, .regular ⟨.polynomial 23,[7, 16, 19],⟨areaIndex (1,4,9),true,(83297/200000)⟩⟩,
   .regular ⟨.polynomial 24,[447, 18, 436],⟨areaIndex (2,4,5),true,(177771/500000)⟩⟩, .regular ⟨.polynomial 25,[449, 57, 21],⟨areaIndex (2,4,9),true,(394267/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[16, 58, 435],⟨areaIndex (2,5,9),true,(400473/1000000)⟩⟩, .regular ⟨.polynomial 69,[28, 443, 439],⟨areaIndex (3,4,5),true,(160653/500000)⟩⟩,
   .regular ⟨.polynomial 27,[440, 28, 15],⟨areaIndex (4,5,9),true,(213367/500000)⟩⟩, .regular ⟨.polynomial 28,[10],⟨areaIndex (0,1,3),false,(568971/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[50],⟨areaIndex (0,3,4),false,(314943/500000)⟩⟩, .regular ⟨.polynomial 29,[9],⟨areaIndex (0,1,4),false,(567039/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[15],⟨areaIndex (1,3,4),false,(302113/500000)⟩⟩, .regular ⟨.polynomial 30,[8],⟨areaIndex (2,4,9),false,(322229/500000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (2,4,9),false,(322229/500000)⟩, ⟨areaIndex (1,3,4),false,(302113/500000)⟩, ⟨areaIndex (0,1,4),false,(567039/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(314943/500000)⟩, ⟨areaIndex (0,1,3),false,(568971/1000000)⟩, ⟨areaIndex (4,5,9),true,(213367/500000)⟩,
   ⟨areaIndex (3,4,5),true,(160653/500000)⟩, ⟨areaIndex (2,5,9),true,(400473/1000000)⟩, ⟨areaIndex (2,4,9),true,(394267/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(177771/500000)⟩, ⟨areaIndex (1,4,9),true,(83297/200000)⟩, ⟨areaIndex (1,4,5),true,(35887/100000)⟩] ++ state34

theorem steps35_checked : replayFast facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 30,[8],⟨areaIndex (2,4,5),false,(605733/1000000)⟩⟩, .regular ⟨.polynomial 31,[6],⟨areaIndex (2,5,9),false,(286633/500000)⟩⟩,
   .regular ⟨.polynomial 31,[9],⟨areaIndex (4,5,9),false,(599527/1000000)⟩⟩, .support 77 ⟨areaIndex (0,3,9), areaIndex (0,1,3), areaIndex (1,3,9), (1023/1000)⟩ [491, 7] ⟨areaIndex (1,3,9),true,(61913/500000)⟩,
   .support 32 ⟨areaIndex (0,1,4), areaIndex (0,4,7), areaIndex (0,1,7), (1023/1000)⟩ [21, 71] ⟨areaIndex (0,1,7),true,(38537/200000)⟩, .support 33 ⟨areaIndex (0,5,9), areaIndex (2,5,9), areaIndex (0,2,5), (1023/1000)⟩ [18, 3] ⟨areaIndex (0,2,5),true,(151217/1000000)⟩,
   .support 86 ⟨areaIndex (1,4,5), areaIndex (4,5,7), areaIndex (1,5,7), (1023/1000)⟩ [17, 67] ⟨areaIndex (1,5,7),true,(48729/250000)⟩, .regular ⟨.polynomial 35,[16],⟨areaIndex (2,3,4),false,(322229/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,5,8, true⟩,[12, 480, 497, 3, 491, 37, 458],⟨areaIndex (5,7,8),true,(53027/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,1, true⟩,[11, 477, 494, 29, 11],⟨areaIndex (0,1,8),false,(381039/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,0,3, true⟩,[12, 478, 495, 30, 64, 13],⟨areaIndex (0,3,8),false,(362569/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,1,3, true⟩,[13, 479, 496, 31, 15, 12],⟨areaIndex (1,3,8),false,(99869/200000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (1,3,8),false,(99869/200000)⟩, ⟨areaIndex (0,3,8),false,(362569/1000000)⟩, ⟨areaIndex (0,1,8),false,(381039/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(53027/500000)⟩, ⟨areaIndex (2,3,4),false,(322229/500000)⟩, ⟨areaIndex (1,5,7),true,(48729/250000)⟩,
   ⟨areaIndex (0,2,5),true,(151217/1000000)⟩, ⟨areaIndex (0,1,7),true,(38537/200000)⟩, ⟨areaIndex (1,3,9),true,(61913/500000)⟩,
   ⟨areaIndex (4,5,9),false,(599527/1000000)⟩, ⟨areaIndex (2,5,9),false,(286633/500000)⟩, ⟨areaIndex (2,4,5),false,(605733/1000000)⟩] ++ state35

theorem steps36_checked : replayFast facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 8,2,7, false⟩,[14, 480, 497, 32, 37, 81, 470],⟨areaIndex (2,7,8),true,(107791/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,4, false⟩,[15, 481, 498, 33, 28, 25],⟨areaIndex (3,4,8),true,(70851/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[16, 482, 499, 34, 502, 10, 465],⟨areaIndex (3,8,9),true,(128561/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[17, 483, 500, 35, 70, 25],⟨areaIndex (4,8,9),true,(91891/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[453, 46, 496, 30, 512, 53, 491],⟨areaIndex (1,2,7),true,(19353/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[454, 1, 74, 502, 513, 54, 492],⟨areaIndex (1,2,8),true,(431/4000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,4, false⟩,[19, 81, 36, 490, 20, 21],⟨areaIndex (0,4,7),false,(256637/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,8, false⟩,[20, 82, 37, 491, 9, 8, 504],⟨areaIndex (0,7,8),false,(37933/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,1, true⟩,[8, 82, 85, 492, 24, 10],⟨areaIndex (0,1,7),false,(373229/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[9, 83, 86, 493, 496, 481, 62],⟨areaIndex (2,7,9),true,(2811/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[14, 85, 480, 484, 4, 70, 490],⟨areaIndex (1,7,8),true,(137173/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,3,4, false⟩,[21, 466, 1, 47, 68, 29, 474],⟨areaIndex (3,4,7),true,(19473/100000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(19473/100000)⟩, ⟨areaIndex (1,7,8),true,(137173/1000000)⟩, ⟨areaIndex (2,7,9),true,(2811/20000)⟩,
   ⟨areaIndex (0,1,7),false,(373229/1000000)⟩, ⟨areaIndex (0,7,8),false,(37933/125000)⟩, ⟨areaIndex (0,4,7),false,(256637/500000)⟩,
   ⟨areaIndex (1,2,8),true,(431/4000)⟩, ⟨areaIndex (1,2,7),true,(19353/200000)⟩, ⟨areaIndex (4,8,9),true,(91891/500000)⟩,
   ⟨areaIndex (3,8,9),true,(128561/1000000)⟩, ⟨areaIndex (3,4,8),true,(70851/500000)⟩, ⟨areaIndex (2,7,8),true,(107791/1000000)⟩] ++ state36

theorem steps37_checked : replayFast facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,5), 7,3,8, false⟩,[22, 467, 2, 48, 68, 474, 9],⟨areaIndex (3,7,8),true,(35883/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,4,5, true⟩,[23, 468, 3, 49, 24, 22],⟨areaIndex (4,5,7),false,(455393/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,4,9, true⟩,[24, 469, 4, 50, 34, 31],⟨areaIndex (4,7,9),true,(33717/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[60, 473, 477, 13, 43, 80, 21],⟨areaIndex (0,2,8),true,(116381/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[61, 474, 478, 14, 517, 42, 54],⟨areaIndex (0,7,8),true,(38061/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,9, false⟩,[62, 475, 479, 15, 517, 84, 42],⟨areaIndex (0,8,9),true,(23077/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[63, 476, 480, 16, 479, 3, 473],⟨areaIndex (7,8,9),true,(53007/500000)⟩⟩, .regular ⟨.polynomial 37,[476, 0],⟨areaIndex (0,4,9),true,(88233/125000)⟩⟩,
   .regular ⟨.polynomial 38,[27, 521, 504],⟨areaIndex (0,1,3),true,(75737/200000)⟩⟩, .regular ⟨.polynomial 40,[5, 518, 490],⟨areaIndex (0,2,4),true,(209381/500000)⟩⟩,
   .regular ⟨.polynomial 59,[57, 519, 20],⟨areaIndex (0,3,4),true,(17497/40000)⟩⟩, .regular ⟨.polynomial 41,[520, 6, 480],⟨areaIndex (0,4,7),true,(84561/250000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(84561/250000)⟩, ⟨areaIndex (0,3,4),true,(17497/40000)⟩, ⟨areaIndex (0,2,4),true,(209381/500000)⟩,
   ⟨areaIndex (0,1,3),true,(75737/200000)⟩, ⟨areaIndex (0,4,9),true,(88233/125000)⟩, ⟨areaIndex (7,8,9),true,(53007/500000)⟩,
   ⟨areaIndex (0,8,9),true,(23077/62500)⟩, ⟨areaIndex (0,7,8),true,(38061/250000)⟩, ⟨areaIndex (0,2,8),true,(116381/500000)⟩,
   ⟨areaIndex (4,7,9),true,(33717/200000)⟩, ⟨areaIndex (4,5,7),false,(455393/1000000)⟩, ⟨areaIndex (3,7,8),true,(35883/250000)⟩] ++ state37

theorem steps38_checked : replayFast facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 60,[508, 54, 12],⟨areaIndex (1,3,4),true,(109661/250000)⟩⟩, .regular ⟨.polynomial 78,[509, 30, 59],⟨areaIndex (1,3,5),true,(441099/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[510, 15, 13],⟨areaIndex (1,3,8),true,(74741/200000)⟩⟩, .regular ⟨.polynomial 79,[57, 66, 12],⟨areaIndex (1,4,9),true,(8443/20000)⟩⟩,
   .regular ⟨.polynomial 44,[33, 67, 483],⟨areaIndex (1,5,9),true,(390567/1000000)⟩⟩, .regular ⟨.polynomial 45,[503, 499, 17],⟨areaIndex (2,3,4),true,(38073/100000)⟩⟩,
   .regular ⟨.polynomial 46,[504, 29, 17],⟨areaIndex (2,3,8),true,(344323/1000000)⟩⟩, .regular ⟨.polynomial 81,[501, 21, 16],⟨areaIndex (2,4,9),true,(80427/200000)⟩⟩,
   .regular ⟨.polynomial 48,[31, 22, 13],⟨areaIndex (2,8,9),true,(70871/200000)⟩⟩, .regular ⟨.polynomial 61,[31, 495, 491],⟨areaIndex (3,4,5),true,(163851/500000)⟩⟩,
   .regular ⟨.polynomial 49,[492, 491, 37],⟨areaIndex (4,5,7),true,(146027/500000)⟩⟩, .regular ⟨.polynomial 62,[493, 31, 68],⟨areaIndex (4,5,9),true,(13541/31250)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(13541/31250)⟩, ⟨areaIndex (4,5,7),true,(146027/500000)⟩, ⟨areaIndex (3,4,5),true,(163851/500000)⟩,
   ⟨areaIndex (2,8,9),true,(70871/200000)⟩, ⟨areaIndex (2,4,9),true,(80427/200000)⟩, ⟨areaIndex (2,3,8),true,(344323/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(38073/100000)⟩, ⟨areaIndex (1,5,9),true,(390567/1000000)⟩, ⟨areaIndex (1,4,9),true,(8443/20000)⟩,
   ⟨areaIndex (1,3,8),true,(74741/200000)⟩, ⟨areaIndex (1,3,5),true,(441099/1000000)⟩, ⟨areaIndex (1,3,4),true,(109661/250000)⟩] ++ state38

theorem steps39_checked : replayFast facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 87,[544, 66, 65, 31, 27],⟨areaIndex (1,2,4),true,(70107/500000)⟩⟩, .regular ⟨.polynomial 83,[81, 500, 537, 3, 52],⟨areaIndex (3,5,9),true,(175289/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[15, 518, 535, 13, 52],⟨areaIndex (3,4,8),true,(143683/1000000)⟩⟩, .regular ⟨.polynomial 4,[536, 11, 19, 519, 53],⟨areaIndex (4,8,9),true,(37001/200000)⟩⟩,
   .regular ⟨.polynomial 70,[55, 49, 539, 503, 20],⟨areaIndex (3,4,5),false,(261371/500000)⟩⟩, .regular ⟨.polynomial 80,[540, 3, 66, 7, 50],⟨areaIndex (0,3,5),true,(107603/500000)⟩⟩,
   .regular ⟨.polynomial 88,[49, 23, 534, 31, 34],⟨areaIndex (1,7,9),true,(13669/125000)⟩⟩, .regular ⟨.polynomial 84,[11, 498, 33, 7, 53],⟨areaIndex (4,7,9),true,(85737/500000)⟩⟩,
   .regular ⟨.polynomial 51,[519, 541, 506, 22, 13, 543, 59],⟨areaIndex (2,5,8),true,(174081/1000000)⟩⟩, .regular ⟨.polynomial 53,[500, 23, 537, 66, 70, 515, 57],⟨areaIndex (0,5,7),true,(1291/8000)⟩⟩,
   .regular ⟨.polynomial 65,[25, 516, 23, 41, 75, 520, 59],⟨areaIndex (0,2,7),true,(189253/1000000)⟩⟩, .regular ⟨.polynomial 66,[13, 42, 70, 521, 21, 517, 60],⟨areaIndex (2,5,7),true,(21951/125000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(21951/125000)⟩, ⟨areaIndex (0,2,7),true,(189253/1000000)⟩, ⟨areaIndex (0,5,7),true,(1291/8000)⟩,
   ⟨areaIndex (2,5,8),true,(174081/1000000)⟩, ⟨areaIndex (4,7,9),true,(85737/500000)⟩, ⟨areaIndex (1,7,9),true,(13669/125000)⟩,
   ⟨areaIndex (0,3,5),true,(107603/500000)⟩, ⟨areaIndex (3,4,5),false,(261371/500000)⟩, ⟨areaIndex (4,8,9),true,(37001/200000)⟩,
   ⟨areaIndex (3,4,8),true,(143683/1000000)⟩, ⟨areaIndex (3,5,9),true,(175289/1000000)⟩, ⟨areaIndex (1,2,4),true,(70107/500000)⟩] ++ state39

theorem steps40_checked : replayFast facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 14,[547, 45, 73, 9, 28, 510, 57],⟨areaIndex (0,3,8),true,(105937/500000)⟩⟩, .regular ⟨.polynomial 89,[557, 10, 540, 546, 77, 529, 65],⟨areaIndex (2,4,8),true,(308/3125)⟩⟩,
   .regular ⟨.polynomial 73,[27, 505, 513, 4, 550, 15, 499],⟨areaIndex (3,5,7),true,(38963/250000)⟩⟩, .regular ⟨.polynomial 90,[30, 509, 26, 546, 80, 513, 66],⟨areaIndex (1,5,8),true,(179109/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[515, 547, 32, 514, 552, 510, 67],⟨areaIndex (5,8,9),true,(79571/500000)⟩⟩, .regular ⟨.polynomial 67,[82, 0, 533, 78, 550, 24, 62],⟨areaIndex (0,1,8),true,(218999/1000000)⟩⟩,
   .regular ⟨.polynomial 74,[30, 1, 511, 79, 551, 509, 63],⟨areaIndex (0,7,8),true,(157569/1000000)⟩⟩, .regular ⟨.polynomial 68,[18, 510, 525, 26, 50, 19, 65],⟨areaIndex (1,4,7),true,(159249/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[2, 553, 536],⟨areaIndex (0,1,4),true,(404999/1000000)⟩⟩, .regular ⟨.polynomial 17,[10, 558, 531],⟨areaIndex (0,2,3),true,(375253/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[42, 555, 8],⟨areaIndex (0,2,4),true,(212161/500000)⟩⟩, .regular ⟨.polynomial 19,[10, 556, 20],⟨areaIndex (0,3,4),true,(448557/1000000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(448557/1000000)⟩, ⟨areaIndex (0,2,4),true,(212161/500000)⟩, ⟨areaIndex (0,2,3),true,(375253/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(404999/1000000)⟩, ⟨areaIndex (1,4,7),true,(159249/1000000)⟩, ⟨areaIndex (0,7,8),true,(157569/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(218999/1000000)⟩, ⟨areaIndex (5,8,9),true,(79571/500000)⟩, ⟨areaIndex (1,5,8),true,(179109/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(38963/250000)⟩, ⟨areaIndex (2,4,8),true,(308/3125)⟩, ⟨areaIndex (0,3,8),true,(105937/500000)⟩] ++ state40

theorem steps41_checked : replayFast facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.polynomial 75,[557, 5, 517],⟨areaIndex (0,4,7),true,(343569/1000000)⟩⟩, .regular ⟨.polynomial 21,[15, 553, 516],⟨areaIndex (0,5,9),true,(2779/8000)⟩⟩,
   .regular ⟨.polynomial 56,[546, 6, 50],⟨areaIndex (1,3,4),true,(446979/1000000)⟩⟩, .regular ⟨.polynomial 22,[543, 11, 521],⟨areaIndex (1,4,5),true,(365109/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[8, 21, 20],⟨areaIndex (1,4,9),true,(17603/40000)⟩⟩, .regular ⟨.polynomial 24,[15, 20, 523],⟨areaIndex (2,4,5),true,(365641/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[536, 56, 22],⟨areaIndex (2,4,9),true,(12657/31250)⟩⟩, .regular ⟨.polynomial 26,[19, 57, 522],⟨areaIndex (2,5,9),true,(204579/500000)⟩⟩,
   .regular ⟨.polynomial 69,[29, 530, 526],⟨areaIndex (3,4,5),true,(329683/1000000)⟩⟩, .regular ⟨.polynomial 27,[527, 29, 16],⟨areaIndex (4,5,9),true,(437147/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[10],⟨areaIndex (0,1,3),false,(551443/1000000)⟩⟩, .regular ⟨.polynomial 28,[50],⟨areaIndex (0,3,4),false,(124263/200000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (0,3,4),false,(124263/200000)⟩, ⟨areaIndex (0,1,3),false,(551443/1000000)⟩, ⟨areaIndex (4,5,9),true,(437147/1000000)⟩,
   ⟨areaIndex (3,4,5),true,(329683/1000000)⟩, ⟨areaIndex (2,5,9),true,(204579/500000)⟩, ⟨areaIndex (2,4,9),true,(12657/31250)⟩,
   ⟨areaIndex (2,4,5),true,(365641/1000000)⟩, ⟨areaIndex (1,4,9),true,(17603/40000)⟩, ⟨areaIndex (1,4,5),true,(365109/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(446979/1000000)⟩, ⟨areaIndex (0,5,9),true,(2779/8000)⟩, ⟨areaIndex (0,4,7),true,(343569/1000000)⟩] ++ state41

theorem steps42_checked : replayFast facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.polynomial 29,[9],⟨areaIndex (0,1,4),false,(553021/1000000)⟩⟩, .regular ⟨.polynomial 29,[16],⟨areaIndex (1,3,4),false,(595001/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[8],⟨areaIndex (2,4,9),false,(634359/1000000)⟩⟩, .regular ⟨.polynomial 30,[8],⟨areaIndex (2,4,5),false,(18593/31250)⟩⟩,
   .regular ⟨.polynomial 31,[6],⟨areaIndex (2,5,9),false,(562853/1000000)⟩⟩, .regular ⟨.polynomial 31,[9],⟨areaIndex (4,5,9),false,(295421/500000)⟩⟩,
   .support 77 ⟨areaIndex (0,3,9), areaIndex (0,1,3), areaIndex (1,3,9), (1023/1000)⟩ [578, 7] ⟨areaIndex (1,3,9),true,(64303/500000)⟩, .support 32 ⟨areaIndex (0,1,4), areaIndex (0,4,7), areaIndex (0,1,7), (1023/1000)⟩ [22, 72] ⟨areaIndex (0,1,7),true,(201797/1000000)⟩,
   .support 33 ⟨areaIndex (0,5,9), areaIndex (2,5,9), areaIndex (0,2,5), (1023/1000)⟩ [18, 3] ⟨areaIndex (0,2,5),true,(156249/1000000)⟩, .support 86 ⟨areaIndex (1,4,5), areaIndex (4,5,7), areaIndex (1,5,7), (1023/1000)⟩ [17, 67] ⟨areaIndex (1,5,7),true,(202579/1000000)⟩,
   .regular ⟨.polynomial 35,[16],⟨areaIndex (2,3,4),false,(634359/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,5,8, true⟩,[12, 567, 584, 3, 578, 31, 545],⟨areaIndex (5,7,8),true,(53761/500000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(53761/500000)⟩, ⟨areaIndex (2,3,4),false,(634359/1000000)⟩, ⟨areaIndex (1,5,7),true,(202579/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(156249/1000000)⟩, ⟨areaIndex (0,1,7),true,(201797/1000000)⟩, ⟨areaIndex (1,3,9),true,(64303/500000)⟩,
   ⟨areaIndex (4,5,9),false,(295421/500000)⟩, ⟨areaIndex (2,5,9),false,(562853/1000000)⟩, ⟨areaIndex (2,4,5),false,(18593/31250)⟩,
   ⟨areaIndex (2,4,9),false,(634359/1000000)⟩, ⟨areaIndex (1,3,4),false,(595001/1000000)⟩, ⟨areaIndex (0,1,4),false,(553021/1000000)⟩] ++ state42

theorem steps43_checked : replayFast facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 8,0,1, true⟩,[11, 564, 581, 30, 11],⟨areaIndex (0,1,8),false,(367021/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,3, true⟩,[12, 565, 582, 31, 64, 13],⟨areaIndex (0,3,8),false,(348663/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,1,3, true⟩,[13, 566, 583, 32, 15, 12],⟨areaIndex (1,3,8),false,(487617/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,7, false⟩,[14, 567, 584, 33, 40, 82, 557],⟨areaIndex (2,7,8),true,(109819/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,3,4, false⟩,[15, 568, 585, 34, 28, 25],⟨areaIndex (3,4,8),true,(150599/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[16, 569, 586, 35, 589, 10, 552],⟨areaIndex (3,8,9),true,(65133/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[17, 570, 587, 36, 70, 25],⟨areaIndex (4,8,9),true,(192709/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[540, 47, 583, 30, 599, 54, 578],⟨areaIndex (1,2,7),true,(24497/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[541, 1, 74, 589, 600, 55, 579],⟨areaIndex (1,2,8),true,(112807/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,4, false⟩,[19, 81, 37, 577, 20, 21],⟨areaIndex (0,4,7),false,(125463/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,8, false⟩,[20, 82, 38, 578, 9, 8, 591],⟨areaIndex (0,7,8),false,(145103/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,1, true⟩,[8, 82, 84, 579, 24, 10],⟨areaIndex (0,1,7),false,(7079/20000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (0,1,7),false,(7079/20000)⟩, ⟨areaIndex (0,7,8),false,(145103/500000)⟩, ⟨areaIndex (0,4,7),false,(125463/250000)⟩,
   ⟨areaIndex (1,2,8),true,(112807/1000000)⟩, ⟨areaIndex (1,2,7),true,(24497/250000)⟩, ⟨areaIndex (4,8,9),true,(192709/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(65133/500000)⟩, ⟨areaIndex (3,4,8),true,(150599/1000000)⟩, ⟨areaIndex (2,7,8),true,(109819/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(487617/1000000)⟩, ⟨areaIndex (0,3,8),false,(348663/1000000)⟩, ⟨areaIndex (0,1,8),false,(367021/1000000)⟩] ++ state43

theorem steps44_checked : replayFast facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,8), 7,2,3, false⟩,[9, 83, 85, 580, 587, 65],⟨areaIndex (2,3,7),true,(18609/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[10, 84, 86, 581, 584, 569, 64],⟨areaIndex (2,7,9),true,(71423/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[15, 86, 568, 1, 5, 71, 578],⟨areaIndex (1,7,8),true,(17529/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,3,4, false⟩,[22, 554, 1, 51, 69, 30, 562],⟨areaIndex (3,4,7),true,(200609/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,3,8, false⟩,[23, 555, 2, 52, 69, 562, 10],⟨areaIndex (3,7,8),true,(18269/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,4,5, true⟩,[24, 556, 3, 53, 25, 23],⟨areaIndex (4,5,7),false,(6917/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,4,9, true⟩,[25, 557, 4, 54, 35, 32],⟨areaIndex (4,7,9),true,(35573/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[62, 561, 565, 14, 45, 44, 22],⟨areaIndex (0,2,8),true,(242903/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,9, false⟩,[63, 562, 566, 15, 604, 84, 42],⟨areaIndex (0,8,9),true,(4683/12500)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[64, 563, 567, 16, 566, 2, 560],⟨areaIndex (7,8,9),true,(54049/500000)⟩⟩,
   .regular ⟨.polynomial 37,[563, 0],⟨areaIndex (0,4,9),true,(176987/250000)⟩⟩, .regular ⟨.polynomial 38,[27, 608, 591],⟨areaIndex (0,1,3),true,(387797/1000000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(387797/1000000)⟩, ⟨areaIndex (0,4,9),true,(176987/250000)⟩, ⟨areaIndex (7,8,9),true,(54049/500000)⟩,
   ⟨areaIndex (0,8,9),true,(4683/12500)⟩, ⟨areaIndex (0,2,8),true,(242903/1000000)⟩, ⟨areaIndex (4,7,9),true,(35573/200000)⟩,
   ⟨areaIndex (4,5,7),false,(6917/15625)⟩, ⟨areaIndex (3,7,8),true,(18269/125000)⟩, ⟨areaIndex (3,4,7),true,(200609/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(17529/125000)⟩, ⟨areaIndex (2,7,9),true,(71423/500000)⟩, ⟨areaIndex (2,3,7),true,(18609/200000)⟩] ++ state44

theorem steps45_checked : replayFast facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step :=
  [.regular ⟨.polynomial 91,[61, 609, 11],⟨areaIndex (0,2,3),true,(187649/500000)⟩⟩, .regular ⟨.polynomial 40,[5, 606, 59],⟨areaIndex (0,2,4),true,(434463/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[61, 607, 21],⟨areaIndex (0,3,4),true,(455473/1000000)⟩⟩, .regular ⟨.polynomial 60,[595, 55, 11],⟨areaIndex (1,3,4),true,(226429/500000)⟩⟩,
   .regular ⟨.polynomial 78,[596, 30, 61],⟨areaIndex (1,3,5),true,(451431/1000000)⟩⟩, .regular ⟨.polynomial 43,[597, 14, 12],⟨areaIndex (1,3,8),true,(47423/125000)⟩⟩,
   .regular ⟨.polynomial 43,[27, 598, 13],⟨areaIndex (1,7,8),false,(49693/200000)⟩⟩, .regular ⟨.polynomial 79,[59, 72, 12],⟨areaIndex (1,4,9),true,(223233/500000)⟩⟩,
   .regular ⟨.polynomial 44,[34, 73, 571],⟨areaIndex (1,5,9),true,(404931/1000000)⟩⟩, .regular ⟨.polynomial 92,[20, 69, 66],⟨areaIndex (2,3,5),true,(84901/200000)⟩⟩,
   .regular ⟨.polynomial 46,[21, 30, 17],⟨areaIndex (2,3,8),true,(43627/125000)⟩⟩, .regular ⟨.polynomial 81,[589, 21, 16],⟨areaIndex (2,4,9),true,(413711/1000000)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(413711/1000000)⟩, ⟨areaIndex (2,3,8),true,(43627/125000)⟩, ⟨areaIndex (2,3,5),true,(84901/200000)⟩,
   ⟨areaIndex (1,5,9),true,(404931/1000000)⟩, ⟨areaIndex (1,4,9),true,(223233/500000)⟩, ⟨areaIndex (1,7,8),false,(49693/200000)⟩,
   ⟨areaIndex (1,3,8),true,(47423/125000)⟩, ⟨areaIndex (1,3,5),true,(451431/1000000)⟩, ⟨areaIndex (1,3,4),true,(226429/500000)⟩,
   ⟨areaIndex (0,3,4),true,(455473/1000000)⟩, ⟨areaIndex (0,2,4),true,(434463/1000000)⟩, ⟨areaIndex (0,2,3),true,(187649/500000)⟩] ++ state45

theorem steps46_checked : replayFast facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step :=
  [.regular ⟨.polynomial 82,[72, 22, 575],⟨areaIndex (2,5,9),true,(205727/500000)⟩⟩, .regular ⟨.polynomial 48,[33, 23, 15],⟨areaIndex (2,8,9),true,(360763/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[33, 584, 580],⟨areaIndex (3,4,5),true,(336599/1000000)⟩⟩, .regular ⟨.polynomial 49,[581, 580, 39],⟨areaIndex (4,5,7),true,(146761/500000)⟩⟩,
   .regular ⟨.polynomial 62,[582, 33, 71],⟨areaIndex (4,5,9),true,(444851/1000000)⟩⟩, .regular ⟨.polynomial 87,[633, 69, 68, 33, 29],⟨areaIndex (1,2,4),true,(76981/500000)⟩⟩,
   .regular ⟨.polynomial 83,[84, 589, 626, 3, 54],⟨areaIndex (3,5,9),true,(183361/1000000)⟩⟩, .regular ⟨.polynomial 64,[16, 607, 624, 15, 54],⟨areaIndex (3,4,8),true,(152751/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[625, 12, 21, 608, 55],⟨areaIndex (4,8,9),true,(97067/500000)⟩⟩, .regular ⟨.polynomial 70,[57, 51, 628, 592, 22],⟨areaIndex (3,4,5),false,(506323/1000000)⟩⟩,
   .regular ⟨.polynomial 80,[629, 3, 68, 7, 52],⟨areaIndex (0,3,5),true,(113379/500000)⟩⟩, .regular ⟨.polynomial 88,[51, 25, 623, 32, 36],⟨areaIndex (1,7,9),true,(24021/200000)⟩⟩]

def state47 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(24021/200000)⟩, ⟨areaIndex (0,3,5),true,(113379/500000)⟩, ⟨areaIndex (3,4,5),false,(506323/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(97067/500000)⟩, ⟨areaIndex (3,4,8),true,(152751/1000000)⟩, ⟨areaIndex (3,5,9),true,(183361/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(76981/500000)⟩, ⟨areaIndex (4,5,9),true,(444851/1000000)⟩, ⟨areaIndex (4,5,7),true,(146761/500000)⟩,
   ⟨areaIndex (3,4,5),true,(336599/1000000)⟩, ⟨areaIndex (2,8,9),true,(360763/1000000)⟩, ⟨areaIndex (2,5,9),true,(205727/500000)⟩] ++ state46

theorem steps47_checked : replayFast facts clauses state46 steps47 = some state47 := by decide +kernel

def steps48 : List Step :=
  [.regular ⟨.polynomial 93,[40, 31, 616, 44, 17],⟨areaIndex (2,3,7),true,(98743/1000000)⟩⟩, .regular ⟨.polynomial 84,[13, 588, 35, 8, 56],⟨areaIndex (4,7,9),true,(36251/200000)⟩⟩,
   .regular ⟨.polynomial 51,[16, 631, 596, 24, 15, 633, 62],⟨areaIndex (2,5,8),true,(90407/500000)⟩⟩, .regular ⟨.polynomial 53,[590, 25, 627, 69, 73, 605, 60],⟨areaIndex (0,5,7),true,(6729/40000)⟩⟩,
   .regular ⟨.polynomial 65,[28, 606, 25, 44, 79, 3, 62],⟨areaIndex (0,2,7),true,(101417/500000)⟩⟩, .regular ⟨.polynomial 66,[14, 45, 73, 4, 24, 607, 63],⟨areaIndex (2,5,7),true,(23323/125000)⟩⟩,
   .regular ⟨.polynomial 14,[637, 48, 76, 10, 31, 600, 60],⟨areaIndex (0,3,8),true,(13859/62500)⟩⟩, .regular ⟨.polynomial 89,[647, 11, 630, 636, 30, 619, 68],⟨areaIndex (2,4,8),true,(52369/500000)⟩⟩,
   .regular ⟨.polynomial 73,[29, 595, 603, 4, 640, 16, 589],⟨areaIndex (3,5,7),true,(39737/250000)⟩⟩, .regular ⟨.polynomial 90,[33, 599, 29, 636, 84, 603, 69],⟨areaIndex (1,5,8),true,(46613/250000)⟩⟩,
   .regular ⟨.polynomial 15,[605, 637, 35, 604, 642, 600, 70],⟨areaIndex (5,8,9),true,(161649/1000000)⟩⟩, .regular ⟨.polynomial 67,[86, 0, 623, 81, 640, 26, 65],⟨areaIndex (0,1,8),true,(114609/500000)⟩⟩]

def state48 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(114609/500000)⟩, ⟨areaIndex (5,8,9),true,(161649/1000000)⟩, ⟨areaIndex (1,5,8),true,(46613/250000)⟩,
   ⟨areaIndex (3,5,7),true,(39737/250000)⟩, ⟨areaIndex (2,4,8),true,(52369/500000)⟩, ⟨areaIndex (0,3,8),true,(13859/62500)⟩,
   ⟨areaIndex (2,5,7),true,(23323/125000)⟩, ⟨areaIndex (0,2,7),true,(101417/500000)⟩, ⟨areaIndex (0,5,7),true,(6729/40000)⟩,
   ⟨areaIndex (2,5,8),true,(90407/500000)⟩, ⟨areaIndex (4,7,9),true,(36251/200000)⟩, ⟨areaIndex (2,3,7),true,(98743/1000000)⟩] ++ state47

theorem steps48_checked : replayFast facts clauses state47 steps48 = some state48 := by decide +kernel

def steps49 : List Step :=
  [.regular ⟨.polynomial 94,[34, 1, 4, 82, 641, 23, 66],⟨areaIndex (0,2,8),true,(245207/1000000)⟩⟩, .regular ⟨.polynomial 95,[8, 2, 57, 83, 0, 600, 68],⟨areaIndex (0,7,8),true,(33309/200000)⟩⟩,
   .regular ⟨.polynomial 68,[20, 601, 616, 29, 54, 21, 69],⟨areaIndex (1,4,7),true,(16979/100000)⟩⟩, .regular ⟨.polynomial 16,[3, 644, 627],⟨areaIndex (0,1,4),true,(207609/500000)⟩⟩,
   .regular ⟨.polynomial 17,[11, 649, 15],⟨areaIndex (0,2,3),true,(394577/1000000)⟩⟩, .regular ⟨.polynomial 18,[4, 646, 9],⟨areaIndex (0,2,4),true,(88589/200000)⟩⟩,
   .regular ⟨.polynomial 19,[11, 647, 22],⟨areaIndex (0,3,4),true,(93499/200000)⟩⟩, .regular ⟨.polynomial 75,[648, 5, 608],⟨areaIndex (0,4,7),true,(70509/200000)⟩⟩,
   .regular ⟨.polynomial 21,[16, 644, 607],⟨areaIndex (0,5,9),true,(14169/40000)⟩⟩, .regular ⟨.polynomial 56,[637, 6, 53],⟨areaIndex (1,3,4),true,(463399/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[634, 12, 612],⟨areaIndex (1,4,5),true,(93113/250000)⟩⟩, .regular ⟨.polynomial 23,[8, 23, 21],⟨areaIndex (1,4,9),true,(9423/20000)⟩⟩]

def state49 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(9423/20000)⟩, ⟨areaIndex (1,4,5),true,(93113/250000)⟩, ⟨areaIndex (1,3,4),true,(463399/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(14169/40000)⟩, ⟨areaIndex (0,4,7),true,(70509/200000)⟩, ⟨areaIndex (0,3,4),true,(93499/200000)⟩,
   ⟨areaIndex (0,2,4),true,(88589/200000)⟩, ⟨areaIndex (0,2,3),true,(394577/1000000)⟩, ⟨areaIndex (0,1,4),true,(207609/500000)⟩,
   ⟨areaIndex (1,4,7),true,(16979/100000)⟩, ⟨areaIndex (0,7,8),true,(33309/200000)⟩, ⟨areaIndex (0,2,8),true,(245207/1000000)⟩] ++ state48

theorem steps49_checked : replayFast facts clauses state48 steps49 = some state49 := by decide +kernel

def steps50 : List Step :=
  [.regular ⟨.polynomial 96,[23, 626, 56],⟨areaIndex (2,3,4),true,(12261/31250)⟩⟩, .regular ⟨.polynomial 97,[24, 19, 16],⟨areaIndex (2,3,5),true,(17771/40000)⟩⟩,
   .regular ⟨.polynomial 98,[25, 70, 57],⟨areaIndex (2,3,8),true,(177357/500000)⟩⟩, .regular ⟨.polynomial 24,[19, 24, 617],⟨areaIndex (2,4,5),true,(47319/125000)⟩⟩,
   .regular ⟨.polynomial 25,[630, 62, 26],⟨areaIndex (2,4,9),true,(417101/1000000)⟩⟩, .regular ⟨.polynomial 26,[23, 63, 616],⟨areaIndex (2,5,9),true,(42243/100000)⟩⟩,
   .regular ⟨.polynomial 69,[34, 624, 620],⟨areaIndex (3,4,5),true,(338751/1000000)⟩⟩, .regular ⟨.polynomial 27,[621, 34, 20],⟨areaIndex (4,5,9),true,(448783/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[13],⟨areaIndex (0,1,3),false,(106501/200000)⟩⟩, .regular ⟨.polynomial 28,[57],⟨areaIndex (0,3,4),false,(612203/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[12],⟨areaIndex (0,1,4),false,(536601/1000000)⟩⟩, .regular ⟨.polynomial 29,[19],⟨areaIndex (1,3,4),false,(292391/500000)⟩⟩]

def state50 : List Endpoint :=
  [⟨areaIndex (1,3,4),false,(292391/500000)⟩, ⟨areaIndex (0,1,4),false,(536601/1000000)⟩, ⟨areaIndex (0,3,4),false,(612203/1000000)⟩,
   ⟨areaIndex (0,1,3),false,(106501/200000)⟩, ⟨areaIndex (4,5,9),true,(448783/1000000)⟩, ⟨areaIndex (3,4,5),true,(338751/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(42243/100000)⟩, ⟨areaIndex (2,4,9),true,(417101/1000000)⟩, ⟨areaIndex (2,4,5),true,(47319/125000)⟩,
   ⟨areaIndex (2,3,8),true,(177357/500000)⟩, ⟨areaIndex (2,3,5),true,(17771/40000)⟩, ⟨areaIndex (2,3,4),true,(12261/31250)⟩] ++ state49

theorem steps50_checked : replayFast facts clauses state49 steps50 = some state50 := by decide +kernel

def steps51 : List Step :=
  [.regular ⟨.polynomial 30,[8],⟨areaIndex (2,4,9),false,(77681/125000)⟩⟩, .regular ⟨.polynomial 30,[8],⟨areaIndex (2,4,5),false,(582899/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[6],⟨areaIndex (2,5,9),false,(551217/1000000)⟩⟩, .regular ⟨.polynomial 31,[9],⟨areaIndex (4,5,9),false,(57757/100000)⟩⟩,
   .support 77 ⟨areaIndex (0,3,9), areaIndex (0,1,3), areaIndex (1,3,9), (1023/1000)⟩ [672, 7] ⟨areaIndex (1,3,9),true,(133771/1000000)⟩, .support 32 ⟨areaIndex (0,1,4), areaIndex (0,4,7), areaIndex (0,1,7), (1023/1000)⟩ [25, 79] ⟨areaIndex (0,1,7),true,(52881/250000)⟩,
   .support 33 ⟨areaIndex (0,5,9), areaIndex (2,5,9), areaIndex (0,2,5), (1023/1000)⟩ [21, 3] ⟨areaIndex (0,2,5),true,(1021/6250)⟩, .support 86 ⟨areaIndex (1,4,5), areaIndex (4,5,7), areaIndex (1,5,7), (1023/1000)⟩ [20, 73] ⟨areaIndex (1,5,7),true,(105639/500000)⟩,
   .regular ⟨.polynomial 35,[16],⟨areaIndex (2,3,4),false,(77681/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,5,8, true⟩,[12, 661, 678, 3, 672, 35, 639],⟨areaIndex (5,7,8),true,(109321/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,0,1, true⟩,[11, 658, 675, 34, 11],⟨areaIndex (0,1,8),false,(350601/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,3, true⟩,[12, 659, 676, 35, 71, 13],⟨areaIndex (0,3,8),false,(83197/250000)⟩⟩]

def state51 : List Endpoint :=
  [⟨areaIndex (0,3,8),false,(83197/250000)⟩, ⟨areaIndex (0,1,8),false,(350601/1000000)⟩, ⟨areaIndex (5,7,8),true,(109321/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(77681/125000)⟩, ⟨areaIndex (1,5,7),true,(105639/500000)⟩, ⟨areaIndex (0,2,5),true,(1021/6250)⟩,
   ⟨areaIndex (0,1,7),true,(52881/250000)⟩, ⟨areaIndex (1,3,9),true,(133771/1000000)⟩, ⟨areaIndex (4,5,9),false,(57757/100000)⟩,
   ⟨areaIndex (2,5,9),false,(551217/1000000)⟩, ⟨areaIndex (2,4,5),false,(582899/1000000)⟩, ⟨areaIndex (2,4,9),false,(77681/125000)⟩] ++ state50

theorem steps51_checked : replayFast facts clauses state50 steps51 = some state51 := by decide +kernel

def steps52 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 8,1,3, true⟩,[13, 660, 677, 36, 15, 12],⟨areaIndex (1,3,8),false,(118593/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,7, false⟩,[14, 661, 678, 37, 44, 89, 651],⟨areaIndex (2,7,8),true,(1129/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,3,4, false⟩,[15, 662, 679, 38, 31, 28],⟨areaIndex (3,4,8),true,(20167/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[16, 663, 680, 39, 683, 10, 646],⟨areaIndex (3,8,9),true,(66151/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[17, 664, 681, 40, 77, 28],⟨areaIndex (4,8,9),true,(204353/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[634, 51, 677, 33, 693, 59, 672],⟨areaIndex (1,2,7),true,(99441/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[635, 1, 81, 683, 694, 60, 673],⟨areaIndex (1,2,8),true,(118949/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,4, false⟩,[19, 87, 40, 671, 20, 21],⟨areaIndex (0,4,7),false,(488907/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,8, false⟩,[20, 88, 41, 672, 9, 8, 685],⟨areaIndex (0,7,8),false,(137441/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,1, true⟩,[8, 88, 90, 673, 24, 10],⟨areaIndex (0,1,7),false,(332781/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[9, 89, 91, 674, 677, 662, 68],⟨areaIndex (2,7,9),true,(72747/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[14, 91, 661, 58, 4, 77, 671],⟨areaIndex (1,7,8),true,(72117/500000)⟩⟩]

def state52 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(72117/500000)⟩, ⟨areaIndex (2,7,9),true,(72747/500000)⟩, ⟨areaIndex (0,1,7),false,(332781/1000000)⟩,
   ⟨areaIndex (0,7,8),false,(137441/500000)⟩, ⟨areaIndex (0,4,7),false,(488907/1000000)⟩, ⟨areaIndex (1,2,8),true,(118949/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(99441/1000000)⟩, ⟨areaIndex (4,8,9),true,(204353/1000000)⟩, ⟨areaIndex (3,8,9),true,(66151/500000)⟩,
   ⟨areaIndex (3,4,8),true,(20167/125000)⟩, ⟨areaIndex (2,7,8),true,(1129/10000)⟩, ⟨areaIndex (1,3,8),false,(118593/250000)⟩] ++ state51

theorem steps52_checked : replayFast facts clauses state51 steps52 = some state52 := by decide +kernel

def steps53 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,5), 7,3,4, false⟩,[21, 647, 1, 54, 35, 29, 655],⟨areaIndex (3,4,7),true,(52093/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,3,8, false⟩,[22, 648, 2, 55, 34, 655, 9],⟨areaIndex (3,7,8),true,(150459/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,4,5, true⟩,[23, 649, 3, 56, 24, 22],⟨areaIndex (4,5,7),false,(427239/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,4,9, true⟩,[24, 650, 4, 57, 34, 31],⟨areaIndex (4,7,9),true,(47207/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[66, 654, 658, 13, 47, 46, 21],⟨areaIndex (0,2,8),true,(128591/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[67, 655, 659, 14, 658, 1, 652],⟨areaIndex (7,8,9),true,(110601/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[655, 0],⟨areaIndex (0,4,9),true,(710451/1000000)⟩⟩, .regular ⟨.polynomial 38,[25, 700, 683],⟨areaIndex (0,1,3),true,(99381/250000)⟩⟩,
   .regular ⟨.polynomial 40,[3, 697, 60],⟨areaIndex (0,2,4),true,(11373/25000)⟩⟩, .regular ⟨.polynomial 59,[62, 698, 18],⟨areaIndex (0,3,4),true,(5951/12500)⟩⟩,
   .regular ⟨.polynomial 60,[686, 55, 9],⟨areaIndex (1,3,4),true,(235581/500000)⟩⟩, .regular ⟨.polynomial 78,[687, 27, 62],⟨areaIndex (1,3,5),true,(231613/500000)⟩⟩]

def state53 : List Endpoint :=
  [⟨areaIndex (1,3,5),true,(231613/500000)⟩, ⟨areaIndex (1,3,4),true,(235581/500000)⟩, ⟨areaIndex (0,3,4),true,(5951/12500)⟩,
   ⟨areaIndex (0,2,4),true,(11373/25000)⟩, ⟨areaIndex (0,1,3),true,(99381/250000)⟩, ⟨areaIndex (0,4,9),true,(710451/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(110601/1000000)⟩, ⟨areaIndex (0,2,8),true,(128591/500000)⟩, ⟨areaIndex (4,7,9),true,(47207/250000)⟩,
   ⟨areaIndex (4,5,7),false,(427239/1000000)⟩, ⟨areaIndex (3,7,8),true,(150459/1000000)⟩, ⟨areaIndex (3,4,7),true,(52093/250000)⟩] ++ state52

theorem steps53_checked : replayFast facts clauses state52 steps53 = some state53 := by decide +kernel

def steps54 : List Step :=
  [.regular ⟨.polynomial 43,[688, 12, 10],⟨areaIndex (1,3,8),true,(387693/1000000)⟩⟩, .regular ⟨.polynomial 43,[24, 689, 11],⟨areaIndex (1,7,8),false,(230913/1000000)⟩⟩,
   .regular ⟨.polynomial 79,[59, 74, 10],⟨areaIndex (1,4,9),true,(478723/1000000)⟩⟩, .regular ⟨.polynomial 44,[31, 75, 662],⟨areaIndex (1,5,9),true,(424383/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[75, 26, 14],⟨areaIndex (2,3,8),true,(181051/500000)⟩⟩, .regular ⟨.polynomial 81,[679, 18, 13],⟨areaIndex (2,4,9),true,(213661/500000)⟩⟩,
   .regular ⟨.polynomial 82,[72, 19, 665],⟨areaIndex (2,5,9),true,(212539/500000)⟩⟩, .regular ⟨.polynomial 48,[29, 20, 13],⟨areaIndex (2,8,9),true,(73799/200000)⟩⟩,
   .regular ⟨.polynomial 61,[29, 674, 670],⟨areaIndex (3,4,5),true,(43417/125000)⟩⟩, .regular ⟨.polynomial 49,[671, 670, 35],⟨areaIndex (4,5,7),true,(295321/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[672, 29, 71],⟨areaIndex (4,5,9),true,(229501/500000)⟩⟩, .regular ⟨.polynomial 87,[723, 68, 67, 29, 25],⟨areaIndex (1,2,4),true,(42881/250000)⟩⟩]

def state54 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(42881/250000)⟩, ⟨areaIndex (4,5,9),true,(229501/500000)⟩, ⟨areaIndex (4,5,7),true,(295321/1000000)⟩,
   ⟨areaIndex (3,4,5),true,(43417/125000)⟩, ⟨areaIndex (2,8,9),true,(73799/200000)⟩, ⟨areaIndex (2,5,9),true,(212539/500000)⟩,
   ⟨areaIndex (2,4,9),true,(213661/500000)⟩, ⟨areaIndex (2,3,8),true,(181051/500000)⟩, ⟨areaIndex (1,5,9),true,(424383/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(478723/1000000)⟩, ⟨areaIndex (1,7,8),false,(230913/1000000)⟩, ⟨areaIndex (1,3,8),true,(387693/1000000)⟩] ++ state53

theorem steps54_checked : replayFast facts clauses state53 steps54 = some state54 := by decide +kernel

def steps55 : List Step :=
  [.regular ⟨.polynomial 83,[85, 679, 716, 3, 50],⟨areaIndex (3,5,9),true,(96369/500000)⟩⟩, .regular ⟨.polynomial 64,[15, 697, 714, 14, 50],⟨areaIndex (3,4,8),true,(164169/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[715, 11, 19, 698, 51],⟨areaIndex (4,8,9),true,(206099/1000000)⟩⟩, .regular ⟨.polynomial 70,[53, 47, 718, 682, 20],⟨areaIndex (3,4,5),false,(19421/40000)⟩⟩,
   .regular ⟨.polynomial 80,[719, 3, 67, 7, 48],⟨areaIndex (0,3,5),true,(30507/125000)⟩⟩, .regular ⟨.polynomial 88,[47, 23, 713, 29, 32],⟨areaIndex (1,7,9),true,(66953/500000)⟩⟩,
   .regular ⟨.polynomial 93,[36, 28, 706, 40, 16],⟨areaIndex (2,3,7),true,(13783/125000)⟩⟩, .regular ⟨.polynomial 84,[13, 678, 32, 8, 52],⟨areaIndex (4,7,9),true,(773/4000)⟩⟩,
   .regular ⟨.polynomial 51,[66, 721, 686, 23, 15, 723, 58],⟨areaIndex (2,5,8),true,(47901/250000)⟩⟩, .regular ⟨.polynomial 53,[680, 24, 717, 65, 72, 695, 56],⟨areaIndex (0,5,7),true,(177739/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[26, 696, 24, 40, 78, 3, 58],⟨areaIndex (0,2,7),true,(222467/1000000)⟩⟩, .regular ⟨.polynomial 66,[14, 41, 72, 4, 23, 697, 59],⟨areaIndex (2,5,7),true,(2537/12500)⟩⟩]

def state55 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(2537/12500)⟩, ⟨areaIndex (0,2,7),true,(222467/1000000)⟩, ⟨areaIndex (0,5,7),true,(177739/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(47901/250000)⟩, ⟨areaIndex (4,7,9),true,(773/4000)⟩, ⟨areaIndex (2,3,7),true,(13783/125000)⟩,
   ⟨areaIndex (1,7,9),true,(66953/500000)⟩, ⟨areaIndex (0,3,5),true,(30507/125000)⟩, ⟨areaIndex (3,4,5),false,(19421/40000)⟩,
   ⟨areaIndex (4,8,9),true,(206099/1000000)⟩, ⟨areaIndex (3,4,8),true,(164169/1000000)⟩, ⟨areaIndex (3,5,9),true,(96369/500000)⟩] ++ state54

theorem steps55_checked : replayFast facts clauses state54 steps55 = some state55 := by decide +kernel

def steps56 : List Step :=
  [.regular ⟨.polynomial 14,[727, 44, 75, 10, 29, 690, 56],⟨areaIndex (0,3,8),true,(7387/31250)⟩⟩, .regular ⟨.polynomial 99,[737, 686, 43, 726, 2, 709, 39],⟨areaIndex (2,4,8),true,(115951/1000000)⟩⟩,
   .regular ⟨.polynomial 73,[28, 685, 693, 4, 730, 16, 679],⟨areaIndex (3,5,7),true,(162701/1000000)⟩⟩, .regular ⟨.polynomial 90,[31, 689, 28, 726, 83, 693, 65],⟨areaIndex (1,5,8),true,(97519/500000)⟩⟩,
   .regular ⟨.polynomial 15,[695, 727, 33, 694, 732, 690, 66],⟨areaIndex (5,8,9),true,(32887/200000)⟩⟩, .regular ⟨.polynomial 67,[85, 0, 713, 80, 730, 25, 61],⟨areaIndex (0,1,8),true,(3806/15625)⟩⟩,
   .regular ⟨.polynomial 94,[33, 1, 4, 81, 731, 23, 62],⟨areaIndex (0,2,8),true,(10763/40000)⟩⟩, .regular ⟨.polynomial 95,[8, 2, 53, 82, 0, 690, 64],⟨areaIndex (0,7,8),true,(92157/500000)⟩⟩,
   .regular ⟨.polynomial 68,[20, 691, 706, 28, 50, 21, 65],⟨areaIndex (1,4,7),true,(36669/200000)⟩⟩, .regular ⟨.polynomial 16,[3, 734, 717],⟨areaIndex (0,1,4),true,(26849/62500)⟩⟩,
   .regular ⟨.polynomial 19,[9, 735, 20],⟨areaIndex (0,3,4),true,(493553/1000000)⟩⟩, .regular ⟨.polynomial 75,[736, 3, 696],⟨areaIndex (0,4,7),true,(185157/500000)⟩⟩]

def state56 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(185157/500000)⟩, ⟨areaIndex (0,3,4),true,(493553/1000000)⟩, ⟨areaIndex (0,1,4),true,(26849/62500)⟩,
   ⟨areaIndex (1,4,7),true,(36669/200000)⟩, ⟨areaIndex (0,7,8),true,(92157/500000)⟩, ⟨areaIndex (0,2,8),true,(10763/40000)⟩,
   ⟨areaIndex (0,1,8),true,(3806/15625)⟩, ⟨areaIndex (5,8,9),true,(32887/200000)⟩, ⟨areaIndex (1,5,8),true,(97519/500000)⟩,
   ⟨areaIndex (3,5,7),true,(162701/1000000)⟩, ⟨areaIndex (2,4,8),true,(115951/1000000)⟩, ⟨areaIndex (0,3,8),true,(7387/31250)⟩] ++ state55

theorem steps56_checked : replayFast facts clauses state55 steps56 = some state56 := by decide +kernel

def steps57 : List Step :=
  [.regular ⟨.polynomial 21,[14, 732, 695],⟨areaIndex (0,5,9),true,(363739/1000000)⟩⟩, .regular ⟨.polynomial 100,[5, 733, 43],⟨areaIndex (0,8,9),true,(77583/200000)⟩⟩,
   .regular ⟨.polynomial 56,[726, 5, 49],⟨areaIndex (1,3,4),true,(484717/1000000)⟩⟩, .regular ⟨.polynomial 22,[723, 11, 701],⟨areaIndex (1,4,5),true,(190519/500000)⟩⟩,
   .regular ⟨.polynomial 23,[7, 22, 20],⟨areaIndex (1,4,9),true,(510501/1000000)⟩⟩, .regular ⟨.polynomial 96,[22, 715, 52],⟨areaIndex (2,3,4),true,(102909/250000)⟩⟩,
   .regular ⟨.polynomial 98,[23, 64, 52],⟨areaIndex (2,3,8),true,(373623/1000000)⟩⟩, .regular ⟨.polynomial 24,[17, 22, 705],⟨areaIndex (2,4,5),true,(80111/200000)⟩⟩,
   .regular ⟨.polynomial 25,[718, 57, 24],⟨areaIndex (2,4,9),true,(6746/15625)⟩⟩, .regular ⟨.polynomial 26,[21, 58, 704],⟨areaIndex (2,5,9),true,(220727/500000)⟩⟩,
   .regular ⟨.polynomial 69,[32, 712, 708],⟨areaIndex (3,4,5),true,(350169/1000000)⟩⟩, .regular ⟨.polynomial 27,[709, 32, 18],⟨areaIndex (4,5,9),true,(231767/500000)⟩⟩]

def state57 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(231767/500000)⟩, ⟨areaIndex (3,4,5),true,(350169/1000000)⟩, ⟨areaIndex (2,5,9),true,(220727/500000)⟩,
   ⟨areaIndex (2,4,9),true,(6746/15625)⟩, ⟨areaIndex (2,4,5),true,(80111/200000)⟩, ⟨areaIndex (2,3,8),true,(373623/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(102909/250000)⟩, ⟨areaIndex (1,4,9),true,(510501/1000000)⟩, ⟨areaIndex (1,4,5),true,(190519/500000)⟩,
   ⟨areaIndex (1,3,4),true,(484717/1000000)⟩, ⟨areaIndex (0,8,9),true,(77583/200000)⟩, ⟨areaIndex (0,5,9),true,(363739/1000000)⟩] ++ state56

theorem steps57_checked : replayFast facts clauses state56 steps57 = some state57 := by decide +kernel

def steps58 : List Step :=
  [.regular ⟨.polynomial 28,[13],⟨areaIndex (0,1,3),false,(506447/1000000)⟩⟩, .regular ⟨.polynomial 28,[53],⟨areaIndex (0,3,4),false,(150619/250000)⟩⟩,
   .regular ⟨.polynomial 29,[11],⟨areaIndex (0,1,4),false,(515283/1000000)⟩⟩, .regular ⟨.polynomial 29,[17],⟨areaIndex (1,3,4),false,(35651/62500)⟩⟩,
   .regular ⟨.polynomial 30,[8],⟨areaIndex (2,4,9),false,(119889/200000)⟩⟩, .regular ⟨.polynomial 31,[5],⟨areaIndex (2,5,9),false,(268233/500000)⟩⟩,
   .regular ⟨.polynomial 31,[8],⟨areaIndex (4,5,9),false,(279273/500000)⟩⟩, .support 77 ⟨areaIndex (0,3,9), areaIndex (0,1,3), areaIndex (1,3,9), (1023/1000)⟩ [759, 6] ⟨areaIndex (1,3,9),true,(70439/500000)⟩,
   .support 32 ⟨areaIndex (0,1,4), areaIndex (0,4,7), areaIndex (0,1,7), (1023/1000)⟩ [22, 72] ⟨areaIndex (0,1,7),true,(224279/1000000)⟩, .support 57 ⟨areaIndex (0,4,7), areaIndex (0,1,4), areaIndex (1,4,7), (1023/1000)⟩ [21, 6] ⟨areaIndex (1,4,7),true,(183787/1000000)⟩,
   .support 86 ⟨areaIndex (1,4,5), areaIndex (4,5,7), areaIndex (1,5,7), (1023/1000)⟩ [18, 67] ⟨areaIndex (1,5,7),true,(221903/1000000)⟩, .regular ⟨.polynomial 35,[15],⟨areaIndex (2,3,4),false,(119889/200000)⟩⟩]

def state58 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(119889/200000)⟩, ⟨areaIndex (1,5,7),true,(221903/1000000)⟩, ⟨areaIndex (1,4,7),true,(183787/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(224279/1000000)⟩, ⟨areaIndex (1,3,9),true,(70439/500000)⟩, ⟨areaIndex (4,5,9),false,(279273/500000)⟩,
   ⟨areaIndex (2,5,9),false,(268233/500000)⟩, ⟨areaIndex (2,4,9),false,(119889/200000)⟩, ⟨areaIndex (1,3,4),false,(35651/62500)⟩,
   ⟨areaIndex (0,1,4),false,(515283/1000000)⟩, ⟨areaIndex (0,3,4),false,(150619/250000)⟩, ⟨areaIndex (0,1,3),false,(506447/1000000)⟩] ++ state57

theorem steps58_checked : replayFast facts clauses state57 steps58 = some state58 := by decide +kernel

def steps59 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 8,0,1, true⟩,[9, 744, 761, 30, 9],⟨areaIndex (0,1,8),false,(329283/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,3, true⟩,[10, 745, 762, 31, 65, 11],⟨areaIndex (0,3,8),false,(39157/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,1,3, true⟩,[11, 746, 763, 32, 13, 10],⟨areaIndex (1,3,8),false,(455921/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,7, false⟩,[12, 747, 764, 33, 40, 81, 737],⟨areaIndex (2,7,8),true,(117529/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,3,4, false⟩,[13, 748, 765, 34, 29, 25],⟨areaIndex (3,4,8),true,(176561/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[14, 749, 766, 35, 769, 9, 732],⟨areaIndex (3,8,9),true,(135211/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,4,7, true⟩,[15, 750, 767, 36, 30, 8],⟨areaIndex (4,7,8),true,(50003/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[16, 751, 768, 37, 72, 26],⟨areaIndex (4,8,9),true,(220361/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[721, 48, 764, 32, 780, 56, 759],⟨areaIndex (1,2,7),true,(101297/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[722, 1, 31, 770, 781, 57, 760],⟨areaIndex (1,2,8),true,(15951/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,4, false⟩,[18, 81, 12, 758, 19, 20],⟨areaIndex (0,4,7),false,(236199/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,8, false⟩,[19, 82, 13, 759, 10, 9, 772],⟨areaIndex (0,7,8),false,(255271/1000000)⟩⟩]

def state59 : List Endpoint :=
  [⟨areaIndex (0,7,8),false,(255271/1000000)⟩, ⟨areaIndex (0,4,7),false,(236199/500000)⟩, ⟨areaIndex (1,2,8),true,(15951/125000)⟩,
   ⟨areaIndex (1,2,7),true,(101297/1000000)⟩, ⟨areaIndex (4,8,9),true,(220361/1000000)⟩, ⟨areaIndex (4,7,8),true,(50003/500000)⟩,
   ⟨areaIndex (3,8,9),true,(135211/1000000)⟩, ⟨areaIndex (3,4,8),true,(176561/1000000)⟩, ⟨areaIndex (2,7,8),true,(117529/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(455921/1000000)⟩, ⟨areaIndex (0,3,8),false,(39157/125000)⟩, ⟨areaIndex (0,1,8),false,(329283/1000000)⟩] ++ state58

theorem steps59_checked : replayFast facts clauses state58 steps59 = some state59 := by decide +kernel

def steps60 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,8), 7,0,1, true⟩,[9, 82, 84, 760, 23, 11],⟨areaIndex (0,1,7),false,(37897/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,1,4, false⟩,[10, 83, 85, 761, 21, 757],⟨areaIndex (1,4,7),false,(246847/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[11, 84, 86, 762, 765, 750, 66],⟨areaIndex (2,7,9),true,(74649/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[15, 86, 749, 56, 5, 74, 759],⟨areaIndex (1,7,8),true,(150749/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,3,4, false⟩,[22, 735, 1, 52, 34, 29, 743],⟨areaIndex (3,4,7),true,(219807/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,3,8, false⟩,[23, 736, 2, 53, 34, 743, 11],⟨areaIndex (3,7,8),true,(157617/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,4,9, true⟩,[24, 737, 3, 54, 33, 30],⟨areaIndex (4,7,9),true,(101923/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[63, 741, 745, 14, 744, 0, 738],⟨areaIndex (7,8,9),true,(14279/125000)⟩⟩,
   .regular ⟨.polynomial 37,[13, 0],⟨areaIndex (0,4,9),true,(11267/15625)⟩⟩, .regular ⟨.polynomial 59,[56, 782, 16],⟨areaIndex (0,3,4),true,(101189/200000)⟩⟩,
   .regular ⟨.polynomial 41,[783, 50, 15],⟨areaIndex (0,4,7),true,(9433/25000)⟩⟩, .regular ⟨.polynomial 78,[771, 24, 56],⟨areaIndex (1,3,5),true,(119401/250000)⟩⟩]

def state60 : List Endpoint :=
  [⟨areaIndex (1,3,5),true,(119401/250000)⟩, ⟨areaIndex (0,4,7),true,(9433/25000)⟩, ⟨areaIndex (0,3,4),true,(101189/200000)⟩,
   ⟨areaIndex (0,4,9),true,(11267/15625)⟩, ⟨areaIndex (7,8,9),true,(14279/125000)⟩, ⟨areaIndex (4,7,9),true,(101923/500000)⟩,
   ⟨areaIndex (3,7,8),true,(157617/1000000)⟩, ⟨areaIndex (3,4,7),true,(219807/1000000)⟩, ⟨areaIndex (1,7,8),true,(150749/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(74649/500000)⟩, ⟨areaIndex (1,4,7),false,(246847/1000000)⟩, ⟨areaIndex (0,1,7),false,(37897/125000)⟩] ++ state59

theorem steps60_checked : replayFast facts clauses state59 steps60 = some state60 := by decide +kernel

def steps61 : List Step :=
  [.regular ⟨.polynomial 43,[21, 772, 6],⟨areaIndex (1,7,8),false,(25663/125000)⟩⟩, .regular ⟨.polynomial 45,[66, 759, 8],⟨areaIndex (2,3,4),true,(423071/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[21, 752, 748],⟨areaIndex (3,4,5),true,(362561/1000000)⟩⟩, .regular ⟨.polynomial 62,[749, 19, 58],⟨areaIndex (4,5,9),true,(119449/250000)⟩⟩,
   .regular ⟨.polynomial 87,[800, 30, 54, 19, 15],⟨areaIndex (1,2,4),true,(199909/1000000)⟩⟩, .regular ⟨.polynomial 83,[72, 756, 793, 2, 39],⟨areaIndex (3,5,9),true,(205571/1000000)⟩⟩,
   .regular ⟨.polynomial 101,[56, 4, 8, 1, 38],⟨areaIndex (0,2,4),true,(495931/1000000)⟩⟩, .regular ⟨.polynomial 102,[2, 4, 51, 5, 39],⟨areaIndex (2,4,5),true,(16387/40000)⟩⟩,
   .regular ⟨.polynomial 80,[795, 2, 55, 5, 37],⟨areaIndex (0,3,5),true,(270337/1000000)⟩⟩, .regular ⟨.polynomial 103,[36, 767, 10, 24, 19],⟨areaIndex (0,2,7),true,(47867/200000)⟩⟩,
   .regular ⟨.polynomial 88,[37, 14, 790, 18, 22],⟨areaIndex (1,7,9),true,(155283/1000000)⟩⟩, .regular ⟨.polynomial 104,[1, 15, 791, 31, 23],⟨areaIndex (2,7,9),true,(74959/500000)⟩⟩]

def state61 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(74959/500000)⟩, ⟨areaIndex (1,7,9),true,(155283/1000000)⟩, ⟨areaIndex (0,2,7),true,(47867/200000)⟩,
   ⟨areaIndex (0,3,5),true,(270337/1000000)⟩, ⟨areaIndex (2,4,5),true,(16387/40000)⟩, ⟨areaIndex (0,2,4),true,(495931/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(205571/1000000)⟩, ⟨areaIndex (1,2,4),true,(199909/1000000)⟩, ⟨areaIndex (4,5,9),true,(119449/250000)⟩,
   ⟨areaIndex (3,4,5),true,(362561/1000000)⟩, ⟨areaIndex (2,3,4),true,(423071/1000000)⟩, ⟨areaIndex (1,7,8),false,(25663/125000)⟩] ++ state60

theorem steps61_checked : replayFast facts clauses state60 steps61 = some state61 := by decide +kernel

def steps62 : List Step :=
  [.regular ⟨.polynomial 93,[27, 18, 784, 32, 11],⟨areaIndex (2,3,7),true,(131007/1000000)⟩⟩, .regular ⟨.polynomial 105,[10, 40, 800, 785, 4, 39, 47],⟨areaIndex (1,5,7),true,(23179/100000)⟩⟩,
   .regular ⟨.polynomial 53,[757, 7, 794, 6, 61, 772, 45],⟨areaIndex (0,5,7),true,(19693/100000)⟩⟩, .regular ⟨.polynomial 66,[12, 30, 59, 2, 15, 773, 47],⟨areaIndex (2,5,7),true,(45953/200000)⟩⟩,
   .regular ⟨.polynomial 15,[767, 799, 19, 766, 804, 762, 50],⟨areaIndex (5,8,9),true,(42183/250000)⟩⟩, .regular ⟨.polynomial 106,[67, 760, 43, 64, 44, 13, 30],⟨areaIndex (1,5,9),true,(226463/500000)⟩⟩,
   .regular ⟨.polynomial 67,[68, 1, 786, 65, 803, 0, 47],⟨areaIndex (0,1,8),true,(265751/1000000)⟩⟩, .regular ⟨.polynomial 107,[46, 2, 27, 66, 0, 762, 31],⟨areaIndex (1,5,9),true,(114967/250000)⟩⟩,
   .regular ⟨.polynomial 68,[15, 763, 778, 0, 35, 16, 50],⟨areaIndex (1,4,7),true,(40919/200000)⟩⟩, .regular ⟨.polynomial 108,[19, 764, 779, 15, 8, 17, 51],⟨areaIndex (3,4,7),true,(112829/500000)⟩⟩,
   .regular ⟨.polynomial 21,[7, 802, 765],⟨areaIndex (0,5,9),true,(38293/100000)⟩⟩, .regular ⟨.polynomial 56,[795, 2, 1],⟨areaIndex (1,3,4),true,(523253/1000000)⟩⟩]

def state62 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(523253/1000000)⟩, ⟨areaIndex (0,5,9),true,(38293/100000)⟩, ⟨areaIndex (3,4,7),true,(112829/500000)⟩,
   ⟨areaIndex (1,4,7),true,(40919/200000)⟩, ⟨areaIndex (1,5,9),true,(114967/250000)⟩, ⟨areaIndex (0,1,8),true,(265751/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(226463/500000)⟩, ⟨areaIndex (5,8,9),true,(42183/250000)⟩, ⟨areaIndex (2,5,7),true,(45953/200000)⟩,
   ⟨areaIndex (0,5,7),true,(19693/100000)⟩, ⟨areaIndex (1,5,7),true,(23179/100000)⟩, ⟨areaIndex (2,3,7),true,(131007/1000000)⟩] ++ state61

theorem steps62_checked : replayFast facts clauses state61 steps62 = some state62 := by decide +kernel

def steps63 : List Step :=
  [.regular ⟨.polynomial 76,[10, 13, 767],⟨areaIndex (1,5,9),true,(480073/1000000)⟩⟩, .regular ⟨.polynomial 26,[9, 13, 768],⟨areaIndex (2,5,9),true,(472683/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[2],⟨areaIndex (0,1,4),false,(476747/1000000)⟩⟩, .regular ⟨.polynomial 31,[1],⟨areaIndex (4,5,9),false,(527317/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,5,9, true⟩,[1, 796, 813, 9, 5, 3, 0],⟨areaIndex (5,8,9),false,(3831/25000)⟩⟩]

def state63 : List Endpoint :=
  [⟨areaIndex (5,8,9),false,(3831/25000)⟩, ⟨areaIndex (4,5,9),false,(527317/1000000)⟩, ⟨areaIndex (0,1,4),false,(476747/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(472683/1000000)⟩, ⟨areaIndex (1,5,9),true,(480073/1000000)⟩] ++ state62

theorem steps63_checked : replayFast facts clauses state62 steps63 = some state63 := by decide +kernel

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
  have hb42 := replayFast_sound hs hx hr hb41 steps41_checked
  have hb43 := replayFast_sound hs hx hr hb42 steps42_checked
  have hb44 := replayFast_sound hs hx hr hb43 steps43_checked
  have hb45 := replayFast_sound hs hx hr hb44 steps44_checked
  have hb46 := replayFast_sound hs hx hr hb45 steps45_checked
  have hb47 := replayFast_sound hs hx hr hb46 steps46_checked
  have hb48 := replayFast_sound hs hx hr hb47 steps47_checked
  have hb49 := replayFast_sound hs hx hr hb48 steps48_checked
  have hb50 := replayFast_sound hs hx hr hb49 steps49_checked
  have hb51 := replayFast_sound hs hx hr hb50 steps50_checked
  have hb52 := replayFast_sound hs hx hr hb51 steps51_checked
  have hb53 := replayFast_sound hs hx hr hb52 steps52_checked
  have hb54 := replayFast_sound hs hx hr hb53 steps53_checked
  have hb55 := replayFast_sound hs hx hr hb54 steps54_checked
  have hb56 := replayFast_sound hs hx hr hb55 steps55_checked
  have hb57 := replayFast_sound hs hx hr hb56 steps56_checked
  have hb58 := replayFast_sound hs hx hr hb57 steps57_checked
  have hb59 := replayFast_sound hs hx hr hb58 steps58_checked
  have hb60 := replayFast_sound hs hx hr hb59 steps59_checked
  have hb61 := replayFast_sound hs hx hr hb60 steps60_checked
  have hb62 := replayFast_sound hs hx hr hb61 steps61_checked
  have hb63 := replayFast_sound hs hx hr hb62 steps62_checked
  have hb64 := replayFast_sound hs hx hr hb63 steps63_checked
  exact false_of_endpoints (l := 12) (u := 0)
    (index := areaIndex (5,8,9)) (low := (42183/250000))
    (high := (3831/25000)) hb64
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmpmpmmppStage0
