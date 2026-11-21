module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage BC_EF/rmpppmmmpp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpppmmmppStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(530587/1000000)), ((21139/200000),(262141/500000)), ((46299/100000),(881577/1000000)), ((83193/200000),(907/1000)), ((21139/200000),(293619/500000)), ((83193/200000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((245107/1000000),(181481/250000)), ((212863/1000000),(667273/1000000)), ((125513/500000),(907/1000)), ((101793/200000),(907/1000)), ((807381/1000000),(1)), ((119863/1000000),(149961/250000))]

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
   Bracket.fact (1,7,8) true, Bracket.fact (2,7,8) false, Bracket.fact (7,8,9) false,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) true, Bracket.fact (5,7,8) true,
   Bracket.fact (1,4,7) false, Bracket.fact (1,4,8) false, Bracket.fact (0,4,7) false,
   Bracket.fact (1,5,7) false, Bracket.fact (0,4,8) false, Bracket.fact (1,5,8) false,
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (1,3,7) true,
   Bracket.fact (2,4,7) true, Bracket.fact (2,4,8) false, Bracket.fact (3,5,8) false,
   Bracket.fact (0,7,9) false, Bracket.fact (4,8,9) true, Bracket.fact (5,7,9) true,
   Bracket.fact (1,7,9) false, Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true,
   Bracket.fact (0,2,8) true, Bracket.fact (0,2,7) true, Bracket.fact (3,5,7) true,
   Bracket.fact (4,7,9) true, Bracket.fact (0,8,9) false, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(189479336569/250000000000)⟩, ⟨areaIndex (3,4,5),false,(116807/200000)⟩, ⟨areaIndex (2,4,9),false,(37566563099/50000000000)⟩,
   ⟨areaIndex (1,5,9),false,(47885275579/50000000000)⟩, ⟨areaIndex (1,4,9),false,(178861/200000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (1,3,4),false,(178861/200000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(84884049911/100000000000)⟩, ⟨areaIndex (0,2,9),false,(591642378289/1000000000000)⟩, ⟨areaIndex (0,2,8),false,(813079452301/1000000000000)⟩,
   ⟨areaIndex (0,2,4),false,(846296644443/1000000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(279/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,9),true,(279/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(279/1000)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(279/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(83193/200000)⟩,
   ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,5,7),true,(93/1000)⟩, ⟨areaIndex (1,4,9),true,(347/500)⟩,
   ⟨areaIndex (1,3,8),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,4),true,(347/500)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(279/1000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(279/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(279/1000)⟩, ⟨areaIndex (0,1,9),true,(96775108803/1000000000000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(21139/200000)⟩, ⟨areaIndex (0,1,3),true,(279/1000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (189479336569/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (37566563099/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (47885275579/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (198034073/200000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (591642378289/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,8) true false
      [((1),[2, 11]), ((-1),[0, 2]), ((1),[0, 10])] (813079452301/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (846296644443/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (83193/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,9) true true
      [((-1),[1, 13]), ((1),[0, 1]), ((-1),[0, 12])] (96775108803/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (21139/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,4,9) 7

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .fan (0,4,9) 8

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨4,0,2,8,9⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨4,1,2,8,9⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨7,0,3,4,9⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨9,0,1,2,4⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨9,0,1,4,7⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .six 0 7 3 4 5 9

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .six 0 9 1 4 7 8

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .six 3 5 2 4 8 9

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 3 7 0 4 5 9

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 3 8 0 4 5 9

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 5 8 0 3 4 9

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 7 8 0 1 4 9

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (0,3,4,8)

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (0,3,7,9)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (0,4,8,9)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (1,4,8,9)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (1,7,8,9)

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .affine (2,4,8,9)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (4,5,8,9)

def clause20 : Clause := [(relation20.index facts false).getD []]

def terms21 : SignedPoly := [((1),[]), ((-1),[(0,1,3)]), ((-1),[(0,3,4)])]

def clause21 : Clause := [(terms21.index facts).getD []]

theorem clause21_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause21).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms21 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms21,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms22 : SignedPoly := [((1),[]), ((-1),[(0,1,4)]), ((-1),[(1,3,4)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms23 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms24 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms25 : SignedPoly := [((-1),[(0,3,9),(0,1,3)]), ((1023/1000),[(0,3,9)]), ((-1023/1000),[(1,3,9)])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms25 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 9) (c := 2) (d := 1) (e := 0) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms26 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms27 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms27,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms28 : SignedPoly := [((-10137/20000),[]), ((-1),[(0,4,9)]), ((-1),[(0,7,8)]), ((-1),[(4,7,8)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 9 4 0 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation29 : Relation := .fan (0,1,3) 7

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .fan (0,2,4) 7

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .fan (0,3,9) 7

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .fan (0,5,9) 7

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .fan (1,2,4) 7

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .fan (1,2,8) 7

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .fan (1,3,8) 7

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .fan (2,4,5) 7

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .fan (2,4,9) 8

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .fan (2,5,9) 7

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .fan (3,4,7) 8

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .fan (4,7,9) 8

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .plucker ⟨1,2,3,4,9⟩

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .plucker ⟨3,1,2,4,9⟩

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .plucker ⟨4,0,1,3,5⟩

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .plucker ⟨4,1,2,3,8⟩

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .plucker ⟨9,0,3,4,7⟩

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .six 0 7 1 2 4 9

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .six 1 7 0 4 5 9

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .six 2 7 1 3 4 9

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .six 3 7 0 1 4 5

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .affine (0,4,7,9)

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .plucker ⟨1,0,3,4,5⟩

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .plucker ⟨7,0,1,4,9⟩

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .fan (3,4,5) 8

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .fan (4,5,9) 8

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .plucker ⟨4,2,5,8,9⟩

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .affine (3,4,5,8)

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .six 3 8 1 2 4 9

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .affine (1,2,4,7)

def clause58 : Clause := [(relation58.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   clause21_holds S hbox hs,
   clause22_holds S hbox hs,
   clause23_holds S hbox hs,
   clause24_holds S hbox hs,
   clause25_holds S hs,
   clause26_holds S hs,
   clause27_holds S hs,
   clause28_holds S hs,
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[7, 45, 16],⟨areaIndex (0,4,7),false,(508137/1000000)⟩⟩, .regular ⟨.polynomial 1,[8, 51, 16],⟨areaIndex (0,8,9),false,(694137/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[57, 17, 51, 32, 4],⟨areaIndex (0,4,8),true,(60219/500000)⟩⟩, .regular ⟨.polynomial 3,[47, 18, 41, 33, 5],⟨areaIndex (1,4,8),true,(60219/500000)⟩⟩,
   .regular ⟨.polynomial 4,[57, 20, 49, 28, 3],⟨areaIndex (3,7,9),true,(51063/500000)⟩⟩, .regular ⟨.polynomial 5,[61, 34, 54, 47, 9],⟨areaIndex (0,2,9),true,(102361/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[62, 22, 51, 44, 13],⟨areaIndex (1,7,9),true,(104009/1000000)⟩⟩, .regular ⟨.polynomial 7,[32, 52, 25, 60, 29, 55, 6],⟨areaIndex (3,5,9),true,(119147/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[25, 64, 44, 57, 4, 53, 6],⟨areaIndex (1,4,7),true,(122083/1000000)⟩⟩, .regular ⟨.polynomial 9,[39, 1, 24, 44, 38, 30, 10],⟨areaIndex (2,8,9),true,(32409/250000)⟩⟩,
   .regular ⟨.polynomial 10,[61, 5, 28, 63, 56, 34, 17],⟨areaIndex (3,5,7),true,(128713/1000000)⟩⟩, .regular ⟨.polynomial 11,[62, 31, 57, 34, 60, 32, 11],⟨areaIndex (0,3,8),true,(130803/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(130803/1000000)⟩, ⟨areaIndex (3,5,7),true,(128713/1000000)⟩, ⟨areaIndex (2,8,9),true,(32409/250000)⟩,
   ⟨areaIndex (1,4,7),true,(122083/1000000)⟩, ⟨areaIndex (3,5,9),true,(119147/1000000)⟩, ⟨areaIndex (1,7,9),true,(104009/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(102361/1000000)⟩, ⟨areaIndex (3,7,9),true,(51063/500000)⟩, ⟨areaIndex (1,4,8),true,(60219/500000)⟩,
   ⟨areaIndex (0,4,8),true,(60219/500000)⟩, ⟨areaIndex (0,8,9),false,(694137/1000000)⟩, ⟨areaIndex (0,4,7),false,(508137/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[34, 59, 61, 33, 64, 31, 21],⟨areaIndex (5,8,9),true,(14599/125000)⟩⟩, .regular ⟨.polynomial 13,[71, 26, 62, 49, 69, 30, 17],⟨areaIndex (0,7,8),true,(3729/40000)⟩⟩,
   .regular ⟨.polynomial 14,[2, 11, 37],⟨areaIndex (0,3,4),true,(344241/1000000)⟩⟩, .regular ⟨.polynomial 15,[68, 60, 10],⟨areaIndex (0,3,9),true,(144063/500000)⟩⟩,
   .regular ⟨.polynomial 16,[13, 23, 31],⟨areaIndex (0,8,9),false,(666699/1000000)⟩⟩, .regular ⟨.polynomial 17,[13, 21, 32],⟨areaIndex (1,8,9),false,(680867/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[54, 11, 31],⟨areaIndex (1,8,9),true,(290009/1000000)⟩⟩, .regular ⟨.polynomial 19,[49, 9, 34],⟨areaIndex (2,4,9),true,(78909/250000)⟩⟩,
   .regular ⟨.polynomial 20,[39, 35, 7],⟨areaIndex (4,5,9),true,(37849/125000)⟩⟩, .regular ⟨.polynomial 21,[6],⟨areaIndex (0,1,3),false,(655759/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[81],⟨areaIndex (0,3,4),false,(721/1000)⟩⟩, .regular ⟨.polynomial 22,[64],⟨areaIndex (0,1,4),false,(153/500)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,1,4),false,(153/500)⟩, ⟨areaIndex (0,3,4),false,(721/1000)⟩, ⟨areaIndex (0,1,3),false,(655759/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(37849/125000)⟩, ⟨areaIndex (2,4,9),true,(78909/250000)⟩, ⟨areaIndex (1,8,9),true,(290009/1000000)⟩,
   ⟨areaIndex (1,8,9),false,(680867/1000000)⟩, ⟨areaIndex (0,8,9),false,(666699/1000000)⟩, ⟨areaIndex (0,3,9),true,(144063/500000)⟩,
   ⟨areaIndex (0,3,4),true,(344241/1000000)⟩, ⟨areaIndex (0,7,8),true,(3729/40000)⟩, ⟨areaIndex (5,8,9),true,(14599/125000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[56],⟨areaIndex (2,4,9),false,(721/1000)⟩⟩, .regular ⟨.polynomial 24,[52],⟨areaIndex (4,5,9),false,(721/1000)⟩⟩,
   .support 25 ⟨areaIndex (0,3,9), areaIndex (0,1,3), areaIndex (1,3,9), (1023/1000)⟩ [10, 4] ⟨areaIndex (1,3,9),true,(12929/125000)⟩, .regular ⟨.polynomial 26,[52],⟨areaIndex (2,3,5),false,(721/1000)⟩⟩,
   .regular ⟨.polynomial 27,[60],⟨areaIndex (2,3,4),false,(721/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[40, 55, 15, 83, 13, 62, 49],⟨areaIndex (3,7,9),true,(57659/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,4,5, false⟩,[38, 0, 75, 83, 81, 55, 9],⟨areaIndex (4,5,7),true,(69881/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[14, 44, 76, 17, 91, 74, 73],⟨areaIndex (1,2,7),true,(23789/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[38, 56, 23, 72, 74, 65, 12],⟨areaIndex (2,7,9),true,(14519/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[39, 56, 29, 72, 75, 66, 13],⟨areaIndex (2,8,9),true,(20307/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,5, true⟩,[38, 49, 15, 30, 91, 85, 80],⟨areaIndex (0,5,8),true,(118049/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,3,8, false⟩,[38, 49, 28, 72, 74, 56, 55],⟨areaIndex (3,7,8),true,(111061/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(111061/1000000)⟩, ⟨areaIndex (0,5,8),true,(118049/1000000)⟩, ⟨areaIndex (2,8,9),true,(20307/125000)⟩,
   ⟨areaIndex (2,7,9),true,(14519/125000)⟩, ⟨areaIndex (1,2,7),true,(23789/200000)⟩, ⟨areaIndex (4,5,7),true,(69881/500000)⟩,
   ⟨areaIndex (3,7,9),true,(57659/500000)⟩, ⟨areaIndex (2,3,4),false,(721/1000)⟩, ⟨areaIndex (2,3,5),false,(721/1000)⟩,
   ⟨areaIndex (1,3,9),true,(12929/125000)⟩, ⟨areaIndex (4,5,9),false,(721/1000)⟩, ⟨areaIndex (2,4,9),false,(721/1000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,8), 7,0,4, true⟩,[18, 49, 29, 72, 94, 33, 85],⟨areaIndex (0,4,7),true,(11769/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,0,5, true⟩,[19, 50, 30, 73, 94, 2, 83],⟨areaIndex (0,5,7),true,(15279/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[10, 27, 66, 72, 98, 97, 95],⟨areaIndex (0,1,7),true,(116991/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,4,9, false⟩,[11, 28, 67, 73, 14, 61, 13],⟨areaIndex (4,7,9),false,(123201/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,0,2, true⟩,[15, 55, 6, 70, 52, 50],⟨areaIndex (0,2,8),false,(22009/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,0,9, true⟩,[16, 56, 7, 71, 35, 48],⟨areaIndex (0,8,9),false,(639881/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,1,9, true⟩,[17, 57, 8, 72, 84, 46],⟨areaIndex (1,8,9),false,(651601/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[44, 62, 64, 66, 96, 6, 5],⟨areaIndex (0,7,8),true,(11283/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[45, 63, 65, 67, 14, 60, 58],⟨areaIndex (7,8,9),true,(126171/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,0,5, true⟩,[5, 0, 60, 62, 96, 7, 91],⟨areaIndex (0,5,8),true,(62747/500000)⟩⟩,
   .regular ⟨.polynomial 28,[2, 63],⟨areaIndex (0,4,9),true,(17817/25000)⟩⟩, .regular ⟨.polynomial 29,[8, 100, 87],⟨areaIndex (0,1,3),true,(302991/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(302991/1000000)⟩, ⟨areaIndex (0,4,9),true,(17817/25000)⟩, ⟨areaIndex (0,5,8),true,(62747/500000)⟩,
   ⟨areaIndex (7,8,9),true,(126171/1000000)⟩, ⟨areaIndex (0,7,8),true,(11283/100000)⟩, ⟨areaIndex (1,8,9),false,(651601/1000000)⟩,
   ⟨areaIndex (0,8,9),false,(639881/1000000)⟩, ⟨areaIndex (0,2,8),false,(22009/31250)⟩, ⟨areaIndex (4,7,9),false,(123201/200000)⟩,
   ⟨areaIndex (0,1,7),true,(116991/1000000)⟩, ⟨areaIndex (0,5,7),true,(15279/125000)⟩, ⟨areaIndex (0,4,7),true,(11769/62500)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 30,[102, 11, 79],⟨areaIndex (0,2,4),true,(11697/31250)⟩⟩, .regular ⟨.polynomial 31,[102, 94, 19],⟨areaIndex (0,3,9),true,(150659/500000)⟩⟩,
   .regular ⟨.polynomial 32,[12, 95, 64],⟨areaIndex (0,5,9),true,(38529/125000)⟩⟩, .regular ⟨.polynomial 33,[19, 42, 82],⟨areaIndex (1,2,4),true,(83507/250000)⟩⟩,
   .regular ⟨.polynomial 34,[20, 88, 78],⟨areaIndex (1,2,8),true,(60989/200000)⟩⟩, .regular ⟨.polynomial 35,[93, 89, 17],⟨areaIndex (1,3,8),true,(297061/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[85, 82, 23],⟨areaIndex (2,4,5),true,(162881/500000)⟩⟩, .regular ⟨.polynomial 37,[85, 21, 70],⟨areaIndex (2,4,9),true,(43557/125000)⟩⟩,
   .regular ⟨.polynomial 38,[84, 23, 70],⟨areaIndex (2,5,9),true,(37769/125000)⟩⟩, .regular ⟨.polynomial 39,[80, 21, 74],⟨areaIndex (3,4,7),true,(297061/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[75, 73, 13],⟨areaIndex (4,7,9),true,(312171/1000000)⟩⟩, .regular ⟨.polynomial 41,[7, 32, 101, 100, 63],⟨areaIndex (1,2,3),true,(55401/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(55401/500000)⟩, ⟨areaIndex (4,7,9),true,(312171/1000000)⟩, ⟨areaIndex (3,4,7),true,(297061/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(37769/125000)⟩, ⟨areaIndex (2,4,9),true,(43557/125000)⟩, ⟨areaIndex (2,4,5),true,(162881/500000)⟩,
   ⟨areaIndex (1,3,8),true,(297061/1000000)⟩, ⟨areaIndex (1,2,8),true,(60989/200000)⟩, ⟨areaIndex (1,2,4),true,(83507/250000)⟩,
   ⟨areaIndex (0,5,9),true,(38529/125000)⟩, ⟨areaIndex (0,3,9),true,(150659/500000)⟩, ⟨areaIndex (0,2,4),true,(11697/31250)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 42,[0, 82, 101, 93, 31],⟨areaIndex (1,3,9),true,(103809/1000000)⟩⟩, .regular ⟨.polynomial 43,[119, 86, 112, 102, 38],⟨areaIndex (1,4,5),true,(130417/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[13, 77, 15, 92, 37],⟨areaIndex (0,4,8),true,(140207/1000000)⟩⟩, .regular ⟨.polynomial 44,[11, 86, 104, 93, 34],⟨areaIndex (1,4,8),true,(66301/500000)⟩⟩,
   .regular ⟨.polynomial 5,[120, 8, 17, 106, 68],⟨areaIndex (0,2,9),true,(111819/1000000)⟩⟩, .regular ⟨.polynomial 6,[121, 6, 110, 103, 72],⟨areaIndex (1,7,9),true,(13457/125000)⟩⟩,
   .regular ⟨.polynomial 45,[16, 7, 111, 88, 73],⟨areaIndex (3,7,9),true,(116699/1000000)⟩⟩, .regular ⟨.polynomial 46,[15, 112, 11, 28, 109, 30, 71],⟨areaIndex (0,2,7),true,(49951/500000)⟩⟩,
   .regular ⟨.polynomial 8,[85, 124, 104, 21, 4, 113, 26],⟨areaIndex (1,4,7),true,(68459/500000)⟩⟩, .regular ⟨.polynomial 47,[120, 3, 48, 30, 18, 0, 76],⟨areaIndex (1,5,7),true,(99573/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[111, 37, 92, 38, 9, 101, 74],⟨areaIndex (2,3,7),true,(1133/10000)⟩⟩, .regular ⟨.polynomial 49,[9, 124, 122, 111, 128, 13, 47],⟨areaIndex (3,5,7),true,(19773/125000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(19773/125000)⟩, ⟨areaIndex (2,3,7),true,(1133/10000)⟩, ⟨areaIndex (1,5,7),true,(99573/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(68459/500000)⟩, ⟨areaIndex (0,2,7),true,(49951/500000)⟩, ⟨areaIndex (3,7,9),true,(116699/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(13457/125000)⟩, ⟨areaIndex (0,2,9),true,(111819/1000000)⟩, ⟨areaIndex (1,4,8),true,(66301/500000)⟩,
   ⟨areaIndex (0,4,8),true,(140207/1000000)⟩, ⟨areaIndex (1,4,5),true,(130417/1000000)⟩, ⟨areaIndex (1,3,9),true,(103809/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 11,[123, 92, 21, 95, 25, 93, 46],⟨areaIndex (0,3,8),true,(449/3125)⟩⟩, .regular ⟨.polynomial 12,[95, 27, 26, 94, 23, 92, 50],⟨areaIndex (5,8,9),true,(7349/50000)⟩⟩,
   .regular ⟨.polynomial 14,[1, 11, 97],⟨areaIndex (0,3,4),true,(376887/1000000)⟩⟩, .regular ⟨.polynomial 15,[128, 120, 8],⟨areaIndex (0,3,9),true,(302699/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[83, 121, 17],⟨areaIndex (0,4,7),false,(237483/500000)⟩⟩, .regular ⟨.polynomial 20,[96, 92, 3],⟨areaIndex (4,5,9),true,(16649/50000)⟩⟩,
   .regular ⟨.polynomial 21,[3],⟨areaIndex (0,1,3),false,(623113/1000000)⟩⟩, .regular ⟨.polynomial 21,[31],⟨areaIndex (0,3,4),false,(697009/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[25],⟨areaIndex (2,4,9),false,(337119/500000)⟩⟩, .regular ⟨.polynomial 24,[24],⟨areaIndex (4,5,9),false,(87231/125000)⟩⟩,
   .support 25 ⟨areaIndex (0,3,9), areaIndex (0,1,3), areaIndex (1,3,9), (1023/1000)⟩ [6, 3] ⟨areaIndex (1,3,9),true,(118323/1000000)⟩, .regular ⟨.polynomial 27,[28],⟨areaIndex (2,3,4),false,(337119/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(337119/500000)⟩, ⟨areaIndex (1,3,9),true,(118323/1000000)⟩, ⟨areaIndex (4,5,9),false,(87231/125000)⟩,
   ⟨areaIndex (2,4,9),false,(337119/500000)⟩, ⟨areaIndex (0,3,4),false,(697009/1000000)⟩, ⟨areaIndex (0,1,3),false,(623113/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(16649/50000)⟩, ⟨areaIndex (0,4,7),false,(237483/500000)⟩, ⟨areaIndex (0,3,9),true,(302699/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(376887/1000000)⟩, ⟨areaIndex (5,8,9),true,(7349/50000)⟩, ⟨areaIndex (0,3,8),true,(449/3125)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[43, 110, 40, 16, 8, 117, 104],⟨areaIndex (3,7,9),true,(12069/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,4,5, false⟩,[93, 0, 130, 138, 136, 110, 7],⟨areaIndex (4,5,7),true,(143329/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[44, 41, 131, 42, 146, 33, 128],⟨areaIndex (1,2,7),true,(123803/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[93, 29, 18, 127, 129, 120, 31],⟨areaIndex (2,7,9),true,(23913/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[94, 111, 24, 34, 130, 121, 32],⟨areaIndex (2,8,9),true,(88927/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,3,8, false⟩,[92, 103, 23, 19, 35, 110, 109],⟨areaIndex (3,7,8),true,(22563/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,0,4, true⟩,[47, 45, 24, 126, 148, 27, 43],⟨areaIndex (0,4,7),true,(198029/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,0,5, true⟩,[48, 46, 25, 127, 148, 45, 40],⟨areaIndex (0,5,7),true,(129087/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[64, 20, 120, 21, 152, 44, 149],⟨areaIndex (0,1,7),true,(60043/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,4,9, false⟩,[65, 21, 121, 22, 12, 115, 11],⟨areaIndex (4,7,9),false,(590659/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,0,2, true⟩,[13, 109, 5, 124, 106, 104],⟨areaIndex (0,2,8),false,(694439/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,0,9, true⟩,[14, 110, 6, 125, 30, 102],⟨areaIndex (0,8,9),false,(621913/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,8,9),false,(621913/1000000)⟩, ⟨areaIndex (0,2,8),false,(694439/1000000)⟩, ⟨areaIndex (4,7,9),false,(590659/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(60043/500000)⟩, ⟨areaIndex (0,5,7),true,(129087/1000000)⟩, ⟨areaIndex (0,4,7),true,(198029/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(22563/200000)⟩, ⟨areaIndex (2,8,9),true,(88927/500000)⟩, ⟨areaIndex (2,7,9),true,(23913/200000)⟩,
   ⟨areaIndex (1,2,7),true,(123803/1000000)⟩, ⟨areaIndex (4,5,7),true,(143329/1000000)⟩, ⟨areaIndex (3,7,9),true,(12069/100000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,4), 8,1,9, true⟩,[15, 111, 7, 126, 138, 100],⟨areaIndex (1,8,9),false,(39673/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[98, 116, 118, 120, 150, 6, 5],⟨areaIndex (0,7,8),true,(11547/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[99, 117, 119, 121, 13, 39, 112],⟨areaIndex (7,8,9),true,(132309/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,0,5, true⟩,[5, 0, 114, 116, 150, 7, 48],⟨areaIndex (0,5,8),true,(13257/100000)⟩⟩,
   .regular ⟨.polynomial 28,[2, 117],⟨areaIndex (0,4,9),true,(17883/25000)⟩⟩, .regular ⟨.polynomial 29,[8, 154, 141],⟨areaIndex (0,1,3),true,(153043/500000)⟩⟩,
   .regular ⟨.polynomial 30,[34, 11, 133],⟨areaIndex (0,2,4),true,(390931/1000000)⟩⟩, .regular ⟨.polynomial 31,[156, 148, 18],⟨areaIndex (0,3,9),true,(30669/100000)⟩⟩,
   .regular ⟨.polynomial 32,[12, 149, 118],⟨areaIndex (0,5,9),true,(315087/1000000)⟩⟩, .regular ⟨.polynomial 33,[18, 36, 136],⟨areaIndex (1,2,4),true,(353721/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[19, 142, 132],⟨areaIndex (1,2,8),true,(309803/1000000)⟩⟩, .regular ⟨.polynomial 35,[147, 143, 17],⟨areaIndex (1,3,8),true,(59763/200000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(59763/200000)⟩, ⟨areaIndex (1,2,8),true,(309803/1000000)⟩, ⟨areaIndex (1,2,4),true,(353721/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(315087/1000000)⟩, ⟨areaIndex (0,3,9),true,(30669/100000)⟩, ⟨areaIndex (0,2,4),true,(390931/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(153043/500000)⟩, ⟨areaIndex (0,4,9),true,(17883/25000)⟩, ⟨areaIndex (0,5,8),true,(13257/100000)⟩,
   ⟨areaIndex (7,8,9),true,(132309/1000000)⟩, ⟨areaIndex (0,7,8),true,(11547/100000)⟩, ⟨areaIndex (1,8,9),false,(39673/62500)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 36,[139, 136, 22],⟨areaIndex (2,4,5),true,(329329/1000000)⟩⟩, .regular ⟨.polynomial 37,[139, 20, 124],⟨areaIndex (2,4,9),true,(181927/500000)⟩⟩,
   .regular ⟨.polynomial 38,[138, 22, 124],⟨areaIndex (2,5,9),true,(61113/200000)⟩⟩, .regular ⟨.polynomial 39,[134, 21, 128],⟨areaIndex (3,4,7),true,(59763/200000)⟩⟩,
   .regular ⟨.polynomial 40,[129, 127, 13],⟨areaIndex (4,7,9),true,(318309/1000000)⟩⟩, .regular ⟨.polynomial 43,[171, 138, 164, 154, 33],⟨areaIndex (1,4,5),true,(67453/500000)⟩⟩,
   .regular ⟨.polynomial 2,[11, 129, 13, 144, 33],⟨areaIndex (0,4,8),true,(152589/1000000)⟩⟩, .regular ⟨.polynomial 44,[9, 138, 156, 145, 31],⟨areaIndex (1,4,8),true,(28903/200000)⟩⟩,
   .regular ⟨.polynomial 4,[169, 3, 161, 4, 39],⟨areaIndex (3,7,9),true,(24167/200000)⟩⟩, .regular ⟨.polynomial 5,[173, 7, 16, 159, 121],⟨areaIndex (0,2,9),true,(711/6250)⟩⟩,
   .regular ⟨.polynomial 6,[174, 5, 163, 156, 125],⟨areaIndex (1,7,9),true,(108331/1000000)⟩⟩, .regular ⟨.polynomial 46,[13, 164, 9, 26, 161, 28, 123],⟨areaIndex (0,2,7),true,(21247/200000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(21247/200000)⟩, ⟨areaIndex (1,7,9),true,(108331/1000000)⟩, ⟨areaIndex (0,2,9),true,(711/6250)⟩,
   ⟨areaIndex (3,7,9),true,(24167/200000)⟩, ⟨areaIndex (1,4,8),true,(28903/200000)⟩, ⟨areaIndex (0,4,8),true,(152589/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(67453/500000)⟩, ⟨areaIndex (4,7,9),true,(318309/1000000)⟩, ⟨areaIndex (3,4,7),true,(59763/200000)⟩,
   ⟨areaIndex (2,5,9),true,(61113/200000)⟩, ⟨areaIndex (2,4,9),true,(181927/500000)⟩, ⟨areaIndex (2,4,5),true,(329329/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 8,[137, 176, 156, 19, 4, 165, 24],⟨areaIndex (1,4,7),true,(2861/20000)⟩⟩, .regular ⟨.polynomial 47,[172, 2, 43, 28, 16, 0, 128],⟨areaIndex (1,5,7),true,(10809/100000)⟩⟩,
   .regular ⟨.polynomial 48,[163, 34, 144, 35, 39, 153, 126],⟨areaIndex (2,3,7),true,(29491/250000)⟩⟩, .regular ⟨.polynomial 49,[9, 176, 174, 163, 180, 11, 99],⟨areaIndex (3,5,7),true,(160081/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[175, 144, 19, 147, 23, 145, 42],⟨areaIndex (0,3,8),true,(9357/62500)⟩⟩, .regular ⟨.polynomial 12,[147, 25, 24, 146, 21, 144, 45],⟨areaIndex (5,8,9),true,(38513/250000)⟩⟩,
   .regular ⟨.polynomial 14,[1, 11, 149],⟨areaIndex (0,3,4),true,(395301/1000000)⟩⟩, .regular ⟨.polynomial 15,[180, 172, 10],⟨areaIndex (0,3,9),true,(61367/200000)⟩⟩,
   .regular ⟨.polynomial 50,[135, 173, 15],⟨areaIndex (0,4,7),false,(117207/250000)⟩⟩, .regular ⟨.polynomial 20,[148, 144, 3],⟨areaIndex (4,5,9),true,(85013/250000)⟩⟩,
   .regular ⟨.polynomial 21,[3],⟨areaIndex (0,1,3),false,(604699/1000000)⟩⟩, .regular ⟨.polynomial 21,[29],⟨areaIndex (0,3,4),false,(346957/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,3,4),false,(346957/500000)⟩, ⟨areaIndex (0,1,3),false,(604699/1000000)⟩, ⟨areaIndex (4,5,9),true,(85013/250000)⟩,
   ⟨areaIndex (0,4,7),false,(117207/250000)⟩, ⟨areaIndex (0,3,9),true,(61367/200000)⟩, ⟨areaIndex (0,3,4),true,(395301/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(38513/250000)⟩, ⟨areaIndex (0,3,8),true,(9357/62500)⟩, ⟨areaIndex (3,5,7),true,(160081/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(29491/250000)⟩, ⟨areaIndex (1,5,7),true,(10809/100000)⟩, ⟨areaIndex (1,4,7),true,(2861/20000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 23,[23],⟨areaIndex (2,4,9),false,(670671/1000000)⟩⟩, .regular ⟨.polynomial 23,[23],⟨areaIndex (2,4,5),false,(318073/500000)⟩⟩,
   .regular ⟨.polynomial 24,[23],⟨areaIndex (4,5,9),false,(138887/200000)⟩⟩, .support 25 ⟨areaIndex (0,3,9), areaIndex (0,1,3), areaIndex (1,3,9), (1023/1000)⟩ [7, 4] ⟨areaIndex (1,3,9),true,(125463/1000000)⟩,
   .regular ⟨.polynomial 27,[27],⟨areaIndex (2,3,4),false,(670671/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[42, 163, 39, 17, 9, 170, 157],⟨areaIndex (3,7,9),true,(121637/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,4,5, false⟩,[146, 0, 183, 191, 189, 163, 8],⟨areaIndex (4,5,7),true,(36041/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[43, 40, 184, 41, 199, 32, 181],⟨areaIndex (1,2,7),true,(6271/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[146, 28, 19, 180, 182, 173, 30],⟨areaIndex (2,7,9),true,(60583/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[147, 164, 25, 33, 183, 174, 31],⟨areaIndex (2,8,9),true,(367/2000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,3,8, false⟩,[145, 156, 23, 20, 34, 163, 162],⟨areaIndex (3,7,8),true,(56493/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,0,4, true⟩,[46, 44, 24, 179, 201, 28, 42],⟨areaIndex (0,4,7),true,(101507/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(101507/500000)⟩, ⟨areaIndex (3,7,8),true,(56493/500000)⟩, ⟨areaIndex (2,8,9),true,(367/2000)⟩,
   ⟨areaIndex (2,7,9),true,(60583/500000)⟩, ⟨areaIndex (1,2,7),true,(6271/50000)⟩, ⟨areaIndex (4,5,7),true,(36041/250000)⟩,
   ⟨areaIndex (3,7,9),true,(121637/1000000)⟩, ⟨areaIndex (2,3,4),false,(670671/1000000)⟩, ⟨areaIndex (1,3,9),true,(125463/1000000)⟩,
   ⟨areaIndex (4,5,9),false,(138887/200000)⟩, ⟨areaIndex (2,4,5),false,(318073/500000)⟩, ⟨areaIndex (2,4,9),false,(670671/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,8), 7,0,5, true⟩,[47, 45, 25, 180, 201, 44, 39],⟨areaIndex (0,5,7),true,(132291/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[117, 21, 173, 22, 205, 43, 202],⟨areaIndex (0,1,7),true,(24097/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,4,9, false⟩,[12, 7, 174, 177, 13, 11],⟨areaIndex (4,7,9),false,(587529/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,0,9, true⟩,[14, 162, 5, 177, 29, 154],⟨areaIndex (0,8,9),false,(620271/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,1,9, true⟩,[15, 163, 6, 178, 190, 152],⟨areaIndex (1,8,9),false,(158347/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[150, 168, 170, 172, 202, 5, 4],⟨areaIndex (0,7,8),true,(58387/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[151, 169, 171, 173, 12, 37, 164],⟨areaIndex (7,8,9),true,(133437/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,0,5, true⟩,[4, 0, 166, 168, 202, 6, 46],⟨areaIndex (0,5,8),true,(134373/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[2, 169],⟨areaIndex (0,4,9),true,(44789/62500)⟩⟩, .regular ⟨.polynomial 29,[7, 206, 193],⟨areaIndex (0,1,3),true,(61297/200000)⟩⟩,
   .regular ⟨.polynomial 30,[34, 10, 185],⟨areaIndex (0,2,4),true,(402249/1000000)⟩⟩, .regular ⟨.polynomial 31,[208, 200, 17],⟨areaIndex (0,3,9),true,(307637/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(307637/1000000)⟩, ⟨areaIndex (0,2,4),true,(402249/1000000)⟩, ⟨areaIndex (0,1,3),true,(61297/200000)⟩,
   ⟨areaIndex (0,4,9),true,(44789/62500)⟩, ⟨areaIndex (0,5,8),true,(134373/1000000)⟩, ⟨areaIndex (7,8,9),true,(133437/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(58387/500000)⟩, ⟨areaIndex (1,8,9),false,(158347/250000)⟩, ⟨areaIndex (0,8,9),false,(620271/1000000)⟩,
   ⟨areaIndex (4,7,9),false,(587529/1000000)⟩, ⟨areaIndex (0,1,7),true,(24097/200000)⟩, ⟨areaIndex (0,5,7),true,(132291/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 0,[163, 12, 201],⟨areaIndex (4,7,9),false,(584123/1000000)⟩⟩, .regular ⟨.polynomial 32,[12, 202, 171],⟨areaIndex (0,5,9),true,(318291/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[18, 37, 189],⟨areaIndex (1,2,4),true,(36147/100000)⟩⟩, .regular ⟨.polynomial 34,[19, 195, 185],⟨areaIndex (1,2,8),true,(15571/50000)⟩⟩,
   .regular ⟨.polynomial 35,[200, 196, 17],⟨areaIndex (1,3,8),true,(149493/500000)⟩⟩, .regular ⟨.polynomial 36,[192, 189, 22],⟨areaIndex (2,4,5),true,(82541/250000)⟩⟩,
   .regular ⟨.polynomial 37,[192, 20, 177],⟨areaIndex (2,4,9),true,(739/2000)⟩⟩, .regular ⟨.polynomial 38,[191, 22, 177],⟨areaIndex (2,5,9),true,(153583/500000)⟩⟩,
   .regular ⟨.polynomial 39,[187, 21, 181],⟨areaIndex (3,4,7),true,(149493/500000)⟩⟩, .regular ⟨.polynomial 40,[182, 180, 14],⟨areaIndex (4,7,9),true,(319437/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[12, 52, 223, 207, 171],⟨areaIndex (0,1,4),true,(106939/1000000)⟩⟩, .regular ⟨.polynomial 43,[0, 192, 218, 208, 35],⟨areaIndex (1,4,5),true,(17001/125000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(17001/125000)⟩, ⟨areaIndex (0,1,4),true,(106939/1000000)⟩, ⟨areaIndex (4,7,9),true,(319437/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(149493/500000)⟩, ⟨areaIndex (2,5,9),true,(153583/500000)⟩, ⟨areaIndex (2,4,9),true,(739/2000)⟩,
   ⟨areaIndex (2,4,5),true,(82541/250000)⟩, ⟨areaIndex (1,3,8),true,(149493/500000)⟩, ⟨areaIndex (1,2,8),true,(15571/50000)⟩,
   ⟨areaIndex (1,2,4),true,(36147/100000)⟩, ⟨areaIndex (0,5,9),true,(318291/1000000)⟩, ⟨areaIndex (4,7,9),false,(584123/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 2,[13, 183, 15, 198, 35],⟨areaIndex (0,4,8),true,(3103/20000)⟩⟩, .regular ⟨.polynomial 44,[10, 192, 210, 199, 32],⟨areaIndex (1,4,8),true,(73179/500000)⟩⟩,
   .regular ⟨.polynomial 52,[24, 4, 215, 49, 41],⟨areaIndex (1,7,9),true,(110469/1000000)⟩⟩, .regular ⟨.polynomial 4,[224, 5, 216, 6, 42],⟨areaIndex (3,7,9),true,(61337/500000)⟩⟩,
   .regular ⟨.polynomial 5,[228, 9, 19, 214, 176],⟨areaIndex (0,2,9),true,(114507/1000000)⟩⟩, .regular ⟨.polynomial 46,[14, 218, 10, 27, 215, 29, 177],⟨areaIndex (0,2,7),true,(54241/500000)⟩⟩,
   .regular ⟨.polynomial 8,[191, 230, 210, 21, 4, 219, 26],⟨areaIndex (1,4,7),true,(1439/10000)⟩⟩, .regular ⟨.polynomial 47,[226, 4, 45, 29, 17, 0, 182],⟨areaIndex (1,5,7),true,(110263/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[217, 35, 198, 36, 40, 207, 180],⟨areaIndex (2,3,7),true,(120117/1000000)⟩⟩, .regular ⟨.polynomial 49,[9, 230, 228, 217, 234, 12, 153],⟨areaIndex (3,5,7),true,(40117/250000)⟩⟩,
   .regular ⟨.polynomial 11,[229, 198, 20, 201, 25, 199, 43],⟨areaIndex (0,3,8),true,(37763/250000)⟩⟩, .regular ⟨.polynomial 12,[201, 27, 26, 200, 23, 198, 47],⟨areaIndex (5,8,9),true,(77641/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(77641/500000)⟩, ⟨areaIndex (0,3,8),true,(37763/250000)⟩, ⟨areaIndex (3,5,7),true,(40117/250000)⟩,
   ⟨areaIndex (2,3,7),true,(120117/1000000)⟩, ⟨areaIndex (1,5,7),true,(110263/1000000)⟩, ⟨areaIndex (1,4,7),true,(1439/10000)⟩,
   ⟨areaIndex (0,2,7),true,(54241/500000)⟩, ⟨areaIndex (0,2,9),true,(114507/1000000)⟩, ⟨areaIndex (3,7,9),true,(61337/500000)⟩,
   ⟨areaIndex (1,7,9),true,(110469/1000000)⟩, ⟨areaIndex (1,4,8),true,(73179/500000)⟩, ⟨areaIndex (0,4,8),true,(3103/20000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 14,[1, 11, 203],⟨areaIndex (0,3,4),true,(199601/500000)⟩⟩, .regular ⟨.polynomial 15,[234, 226, 9],⟨areaIndex (0,3,9),true,(154337/500000)⟩⟩,
   .regular ⟨.polynomial 50,[189, 227, 16],⟨areaIndex (0,4,7),false,(4677/10000)⟩⟩, .regular ⟨.polynomial 20,[202, 198, 3],⟨areaIndex (4,5,9),true,(170641/500000)⟩⟩,
   .regular ⟨.polynomial 21,[3],⟨areaIndex (0,1,3),false,(300399/500000)⟩⟩, .regular ⟨.polynomial 21,[31],⟨areaIndex (0,3,4),false,(138703/200000)⟩⟩,
   .regular ⟨.polynomial 22,[19],⟨areaIndex (1,3,4),false,(893061/1000000)⟩⟩, .regular ⟨.polynomial 23,[25],⟨areaIndex (2,4,9),false,(167459/250000)⟩⟩,
   .regular ⟨.polynomial 24,[24],⟨areaIndex (4,5,9),false,(346417/500000)⟩⟩, .support 25 ⟨areaIndex (0,3,9), areaIndex (0,1,3), areaIndex (1,3,9), (1023/1000)⟩ [7, 4] ⟨areaIndex (1,3,9),true,(3981/31250)⟩,
   .regular ⟨.polynomial 27,[28],⟨areaIndex (2,3,4),false,(167459/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,4,5, false⟩,[199, 19, 236, 244, 242, 216, 7],⟨areaIndex (4,5,7),true,(14431/100000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(14431/100000)⟩, ⟨areaIndex (2,3,4),false,(167459/250000)⟩, ⟨areaIndex (1,3,9),true,(3981/31250)⟩,
   ⟨areaIndex (4,5,9),false,(346417/500000)⟩, ⟨areaIndex (2,4,9),false,(167459/250000)⟩, ⟨areaIndex (1,3,4),false,(893061/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(138703/200000)⟩, ⟨areaIndex (0,1,3),false,(300399/500000)⟩, ⟨areaIndex (4,5,9),true,(170641/500000)⟩,
   ⟨areaIndex (0,4,7),false,(4677/10000)⟩, ⟨areaIndex (0,3,9),true,(154337/500000)⟩, ⟨areaIndex (0,3,4),true,(199601/500000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[44, 41, 237, 42, 252, 32, 234],⟨areaIndex (1,2,7),true,(31437/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[6, 28, 18, 233, 235, 226, 30],⟨areaIndex (2,7,9),true,(121793/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[7, 217, 24, 33, 236, 227, 31],⟨areaIndex (2,8,9),true,(5799/31250)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,3,8, false⟩,[198, 209, 24, 19, 34, 216, 215],⟨areaIndex (3,7,8),true,(56501/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,0,4, true⟩,[47, 45, 25, 232, 29, 27, 43],⟨areaIndex (0,4,7),true,(204867/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,0,5, true⟩,[48, 46, 26, 233, 254, 45, 39],⟨areaIndex (0,5,7),true,(26659/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[170, 20, 226, 21, 258, 44, 255],⟨areaIndex (0,1,7),true,(15067/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,0,9, true⟩,[11, 214, 4, 229, 26, 206],⟨areaIndex (0,8,9),false,(619843/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,1,9, true⟩,[12, 215, 5, 230, 242, 204],⟨areaIndex (1,8,9),false,(633063/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,4,5, false⟩,[13, 216, 6, 231, 39, 17],⟨areaIndex (4,5,8),true,(93223/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[203, 0, 223, 225, 255, 5, 4],⟨areaIndex (0,7,8),true,(117229/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[204, 1, 224, 226, 31, 37, 217],⟨areaIndex (7,8,9),true,(133793/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(133793/1000000)⟩, ⟨areaIndex (0,7,8),true,(117229/1000000)⟩, ⟨areaIndex (4,5,8),true,(93223/1000000)⟩,
   ⟨areaIndex (1,8,9),false,(633063/1000000)⟩, ⟨areaIndex (0,8,9),false,(619843/1000000)⟩, ⟨areaIndex (0,1,7),true,(15067/125000)⟩,
   ⟨areaIndex (0,5,7),true,(26659/200000)⟩, ⟨areaIndex (0,4,7),true,(204867/1000000)⟩, ⟨areaIndex (3,7,8),true,(56501/500000)⟩,
   ⟨areaIndex (2,8,9),true,(5799/31250)⟩, ⟨areaIndex (2,7,9),true,(121793/1000000)⟩, ⟨areaIndex (1,2,7),true,(31437/250000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(4,7,9), 8,0,5, true⟩,[47, 0, 219, 221, 255, 6, 46],⟨areaIndex (0,5,8),true,(33821/250000)⟩⟩, .regular ⟨.polynomial 28,[2, 222],⟨areaIndex (0,4,9),true,(717079/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[7, 259, 246],⟨areaIndex (0,1,3),true,(38317/125000)⟩⟩, .regular ⟨.polynomial 30,[33, 10, 238],⟨areaIndex (0,2,4),true,(406349/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[215, 11, 253],⟨areaIndex (4,7,9),false,(58227/100000)⟩⟩, .regular ⟨.polynomial 32,[11, 254, 223],⟨areaIndex (0,5,9),true,(63859/200000)⟩⟩,
   .regular ⟨.polynomial 33,[17, 35, 241],⟨areaIndex (1,2,4),true,(45331/125000)⟩⟩, .regular ⟨.polynomial 34,[18, 247, 237],⟨areaIndex (1,2,8),true,(77937/250000)⟩⟩,
   .regular ⟨.polynomial 35,[252, 248, 16],⟨areaIndex (1,3,8),true,(149501/500000)⟩⟩, .regular ⟨.polynomial 36,[244, 241, 21],⟨areaIndex (2,4,5),true,(33031/100000)⟩⟩,
   .regular ⟨.polynomial 37,[244, 19, 229],⟨areaIndex (2,4,9),true,(23223/62500)⟩⟩, .regular ⟨.polynomial 38,[243, 21, 229],⟨areaIndex (2,5,9),true,(307793/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(307793/1000000)⟩, ⟨areaIndex (2,4,9),true,(23223/62500)⟩, ⟨areaIndex (2,4,5),true,(33031/100000)⟩,
   ⟨areaIndex (1,3,8),true,(149501/500000)⟩, ⟨areaIndex (1,2,8),true,(77937/250000)⟩, ⟨areaIndex (1,2,4),true,(45331/125000)⟩,
   ⟨areaIndex (0,5,9),true,(63859/200000)⟩, ⟨areaIndex (4,7,9),false,(58227/100000)⟩, ⟨areaIndex (0,2,4),true,(406349/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(38317/125000)⟩, ⟨areaIndex (0,4,9),true,(717079/1000000)⟩, ⟨areaIndex (0,5,8),true,(33821/250000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 53,[239, 237, 14],⟨areaIndex (3,4,5),true,(279223/1000000)⟩⟩, .regular ⟨.polynomial 39,[240, 21, 234],⟨areaIndex (3,4,7),true,(149501/500000)⟩⟩,
   .regular ⟨.polynomial 54,[16, 233, 38],⟨areaIndex (4,5,9),true,(68301/200000)⟩⟩, .regular ⟨.polynomial 40,[236, 234, 15],⟨areaIndex (4,7,9),true,(319793/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[13, 52, 277, 261, 225],⟨areaIndex (0,1,4),true,(107287/1000000)⟩⟩, .regular ⟨.polynomial 43,[0, 4, 272, 262, 35],⟨areaIndex (1,4,5),true,(6813/50000)⟩⟩,
   .regular ⟨.polynomial 2,[14, 237, 16, 252, 34],⟨areaIndex (0,4,8),true,(19497/125000)⟩⟩, .regular ⟨.polynomial 44,[12, 246, 264, 253, 32],⟨areaIndex (1,4,8),true,(9169/62500)⟩⟩,
   .regular ⟨.polynomial 55,[10, 239, 254, 5, 36],⟨areaIndex (4,5,8),true,(46637/500000)⟩⟩, .regular ⟨.polynomial 52,[26, 5, 270, 50, 42],⟨areaIndex (1,7,9),true,(111031/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[279, 6, 271, 8, 43],⟨areaIndex (3,7,9),true,(30761/250000)⟩⟩, .regular ⟨.polynomial 5,[283, 12, 21, 269, 231],⟨areaIndex (0,2,9),true,(57389/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(57389/500000)⟩, ⟨areaIndex (3,7,9),true,(30761/250000)⟩, ⟨areaIndex (1,7,9),true,(111031/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(46637/500000)⟩, ⟨areaIndex (1,4,8),true,(9169/62500)⟩, ⟨areaIndex (0,4,8),true,(19497/125000)⟩,
   ⟨areaIndex (1,4,5),true,(6813/50000)⟩, ⟨areaIndex (0,1,4),true,(107287/1000000)⟩, ⟨areaIndex (4,7,9),true,(319793/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(68301/200000)⟩, ⟨areaIndex (3,4,7),true,(149501/500000)⟩, ⟨areaIndex (3,4,5),true,(279223/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 46,[17, 273, 13, 29, 270, 31, 232],⟨areaIndex (0,2,7),true,(109097/1000000)⟩⟩, .regular ⟨.polynomial 8,[246, 285, 265, 23, 5, 274, 29],⟨areaIndex (1,4,7),true,(3603/25000)⟩⟩,
   .regular ⟨.polynomial 47,[281, 4, 11, 31, 20, 0, 237],⟨areaIndex (1,5,7),true,(22157/200000)⟩⟩, .regular ⟨.polynomial 48,[272, 37, 253, 38, 41, 262, 235],⟨areaIndex (2,3,7),true,(60419/500000)⟩⟩,
   .regular ⟨.polynomial 49,[10, 285, 283, 272, 289, 14, 208],⟨areaIndex (3,5,7),true,(3211/20000)⟩⟩, .regular ⟨.polynomial 11,[284, 253, 23, 256, 27, 254, 44],⟨areaIndex (0,3,8),true,(151597/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[256, 29, 28, 255, 52, 9, 48],⟨areaIndex (5,8,9),true,(19477/125000)⟩⟩, .regular ⟨.polynomial 14,[1, 12, 258],⟨areaIndex (0,3,4),true,(400573/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[289, 281, 9],⟨areaIndex (0,3,9),true,(77261/250000)⟩⟩, .regular ⟨.polynomial 50,[244, 282, 17],⟨areaIndex (0,4,7),false,(29209/62500)⟩⟩,
   .regular ⟨.polynomial 56,[261, 259, 13],⟨areaIndex (3,4,5),true,(139637/500000)⟩⟩, .regular ⟨.polynomial 20,[14, 254, 4],⟨areaIndex (4,5,9),true,(34209/100000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(34209/100000)⟩, ⟨areaIndex (3,4,5),true,(139637/500000)⟩, ⟨areaIndex (0,4,7),false,(29209/62500)⟩,
   ⟨areaIndex (0,3,9),true,(77261/250000)⟩, ⟨areaIndex (0,3,4),true,(400573/1000000)⟩, ⟨areaIndex (5,8,9),true,(19477/125000)⟩,
   ⟨areaIndex (0,3,8),true,(151597/1000000)⟩, ⟨areaIndex (3,5,7),true,(3211/20000)⟩, ⟨areaIndex (2,3,7),true,(60419/500000)⟩,
   ⟨areaIndex (1,5,7),true,(22157/200000)⟩, ⟨areaIndex (1,4,7),true,(3603/25000)⟩, ⟨areaIndex (0,2,7),true,(109097/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 21,[4],⟨areaIndex (0,1,3),false,(599427/1000000)⟩⟩, .regular ⟨.polynomial 21,[34],⟨areaIndex (0,3,4),false,(86683/125000)⟩⟩,
   .regular ⟨.polynomial 22,[21],⟨areaIndex (1,3,4),false,(892713/1000000)⟩⟩, .regular ⟨.polynomial 23,[29],⟨areaIndex (2,4,9),false,(66969/100000)⟩⟩,
   .regular ⟨.polynomial 24,[28],⟨areaIndex (4,5,9),false,(692207/1000000)⟩⟩, .support 25 ⟨areaIndex (0,3,9), areaIndex (0,1,3), areaIndex (1,3,9), (1023/1000)⟩ [8, 4] ⟨areaIndex (1,3,9),true,(127959/1000000)⟩,
   .regular ⟨.polynomial 26,[7],⟨areaIndex (2,3,5),false,(360363/500000)⟩⟩, .regular ⟨.polynomial 27,[33],⟨areaIndex (2,3,4),false,(66969/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,4,5, false⟩,[256, 21, 293, 301, 299, 9, 8],⟨areaIndex (4,5,7),true,(72219/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[49, 45, 294, 46, 309, 37, 291],⟨areaIndex (1,2,7),true,(6291/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[7, 32, 20, 290, 292, 283, 35],⟨areaIndex (2,7,9),true,(6101/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[8, 274, 27, 38, 293, 284, 36],⟨areaIndex (2,8,9),true,(93151/500000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(93151/500000)⟩, ⟨areaIndex (2,7,9),true,(6101/50000)⟩, ⟨areaIndex (1,2,7),true,(6291/50000)⟩,
   ⟨areaIndex (4,5,7),true,(72219/500000)⟩, ⟨areaIndex (2,3,4),false,(66969/100000)⟩, ⟨areaIndex (2,3,5),false,(360363/500000)⟩,
   ⟨areaIndex (1,3,9),true,(127959/1000000)⟩, ⟨areaIndex (4,5,9),false,(692207/1000000)⟩, ⟨areaIndex (2,4,9),false,(66969/100000)⟩,
   ⟨areaIndex (1,3,4),false,(892713/1000000)⟩, ⟨areaIndex (0,3,4),false,(86683/125000)⟩, ⟨areaIndex (0,1,3),false,(599427/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,5), 7,3,8, false⟩,[255, 266, 26, 21, 39, 273, 272],⟨areaIndex (3,7,8),true,(28251/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,0,4, true⟩,[52, 49, 27, 289, 32, 30, 47],⟨areaIndex (0,4,7),true,(205407/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,0,5, true⟩,[53, 50, 28, 290, 311, 49, 44],⟨areaIndex (0,5,7),true,(133659/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[8, 22, 283, 23, 315, 48, 312],⟨areaIndex (0,1,7),true,(120553/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,0,9, true⟩,[12, 271, 4, 286, 28, 263],⟨areaIndex (0,8,9),false,(619749/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,1,9, true⟩,[13, 272, 5, 287, 299, 261],⟨areaIndex (1,8,9),false,(316503/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,4,5, false⟩,[14, 273, 6, 288, 44, 18],⟨areaIndex (4,5,8),true,(1459/15625)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[260, 0, 280, 282, 312, 5, 4],⟨areaIndex (0,7,8),true,(117373/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[261, 1, 281, 283, 33, 40, 274],⟨areaIndex (7,8,9),true,(133917/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,0,5, true⟩,[52, 0, 276, 278, 312, 6, 51],⟨areaIndex (0,5,8),true,(135637/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[2, 279],⟨areaIndex (0,4,9),true,(717223/1000000)⟩⟩, .regular ⟨.polynomial 29,[7, 316, 303],⟨areaIndex (0,1,3),true,(306553/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(306553/1000000)⟩, ⟨areaIndex (0,4,9),true,(717223/1000000)⟩, ⟨areaIndex (0,5,8),true,(135637/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(133917/1000000)⟩, ⟨areaIndex (0,7,8),true,(117373/1000000)⟩, ⟨areaIndex (4,5,8),true,(1459/15625)⟩,
   ⟨areaIndex (1,8,9),false,(316503/500000)⟩, ⟨areaIndex (0,8,9),false,(619749/1000000)⟩, ⟨areaIndex (0,1,7),true,(120553/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(133659/1000000)⟩, ⟨areaIndex (0,4,7),true,(205407/1000000)⟩, ⟨areaIndex (3,7,8),true,(28251/250000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 30,[35, 10, 295],⟨areaIndex (0,2,4),true,(25469/62500)⟩⟩, .regular ⟨.polynomial 0,[272, 11, 310],⟨areaIndex (4,7,9),false,(58173/100000)⟩⟩,
   .regular ⟨.polynomial 32,[11, 311, 280],⟨areaIndex (0,5,9),true,(319659/1000000)⟩⟩, .regular ⟨.polynomial 33,[17, 37, 298],⟨areaIndex (1,2,4),true,(18147/50000)⟩⟩,
   .regular ⟨.polynomial 34,[18, 304, 294],⟨areaIndex (1,2,8),true,(15591/50000)⟩⟩, .regular ⟨.polynomial 35,[309, 305, 16],⟨areaIndex (1,3,8),true,(74751/250000)⟩⟩,
   .regular ⟨.polynomial 36,[301, 298, 21],⟨areaIndex (2,4,5),true,(165219/500000)⟩⟩, .regular ⟨.polynomial 37,[301, 19, 286],⟨areaIndex (2,4,9),true,(186151/500000)⟩⟩,
   .regular ⟨.polynomial 38,[300, 21, 286],⟨areaIndex (2,5,9),true,(15401/50000)⟩⟩, .regular ⟨.polynomial 53,[296, 294, 14],⟨areaIndex (3,4,5),true,(17461/62500)⟩⟩,
   .regular ⟨.polynomial 39,[297, 21, 291],⟨areaIndex (3,4,7),true,(74751/250000)⟩⟩, .regular ⟨.polynomial 54,[16, 290, 40],⟨areaIndex (4,5,9),true,(21387/62500)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(21387/62500)⟩, ⟨areaIndex (3,4,7),true,(74751/250000)⟩, ⟨areaIndex (3,4,5),true,(17461/62500)⟩,
   ⟨areaIndex (2,5,9),true,(15401/50000)⟩, ⟨areaIndex (2,4,9),true,(186151/500000)⟩, ⟨areaIndex (2,4,5),true,(165219/500000)⟩,
   ⟨areaIndex (1,3,8),true,(74751/250000)⟩, ⟨areaIndex (1,2,8),true,(15591/50000)⟩, ⟨areaIndex (1,2,4),true,(18147/50000)⟩,
   ⟨areaIndex (0,5,9),true,(319659/1000000)⟩, ⟨areaIndex (4,7,9),false,(58173/100000)⟩, ⟨areaIndex (0,2,4),true,(25469/62500)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 40,[293, 291, 15],⟨areaIndex (4,7,9),true,(319917/1000000)⟩⟩, .regular ⟨.polynomial 51,[13, 55, 334, 318, 282],⟨areaIndex (0,1,4),true,(13421/125000)⟩⟩,
   .regular ⟨.polynomial 43,[0, 4, 329, 319, 36],⟨areaIndex (1,4,5),true,(136327/1000000)⟩⟩, .regular ⟨.polynomial 2,[14, 294, 16, 309, 35],⟨areaIndex (0,4,8),true,(156191/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[12, 303, 321, 310, 32],⟨areaIndex (1,4,8),true,(146777/1000000)⟩⟩, .regular ⟨.polynomial 55,[10, 296, 311, 5, 37],⟨areaIndex (4,5,8),true,(2919/31250)⟩⟩,
   .regular ⟨.polynomial 52,[26, 5, 327, 52, 44],⟨areaIndex (1,7,9),true,(111203/1000000)⟩⟩, .regular ⟨.polynomial 4,[336, 6, 328, 8, 45],⟨areaIndex (3,7,9),true,(123163/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[340, 12, 21, 326, 288],⟨areaIndex (0,2,9),true,(14359/125000)⟩⟩, .regular ⟨.polynomial 46,[17, 330, 13, 29, 327, 31, 289],⟨areaIndex (0,2,7),true,(109289/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[303, 342, 322, 23, 5, 331, 29],⟨areaIndex (1,4,7),true,(72087/500000)⟩⟩, .regular ⟨.polynomial 48,[328, 36, 309, 37, 41, 318, 291],⟨areaIndex (2,3,7),true,(3027/25000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(3027/25000)⟩, ⟨areaIndex (1,4,7),true,(72087/500000)⟩, ⟨areaIndex (0,2,7),true,(109289/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(14359/125000)⟩, ⟨areaIndex (3,7,9),true,(123163/1000000)⟩, ⟨areaIndex (1,7,9),true,(111203/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(2919/31250)⟩, ⟨areaIndex (1,4,8),true,(146777/1000000)⟩, ⟨areaIndex (0,4,8),true,(156191/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(136327/1000000)⟩, ⟨areaIndex (0,1,4),true,(13421/125000)⟩, ⟨areaIndex (4,7,9),true,(319917/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 49,[9, 341, 339, 328, 345, 13, 264],⟨areaIndex (3,5,7),true,(160571/1000000)⟩⟩, .regular ⟨.polynomial 11,[340, 309, 22, 312, 26, 310, 44],⟨areaIndex (0,3,8),true,(75901/500000)⟩⟩,
   .regular ⟨.polynomial 12,[312, 28, 27, 311, 53, 8, 48],⟨areaIndex (5,8,9),true,(39001/250000)⟩⟩, .regular ⟨.polynomial 14,[1, 11, 314],⟨areaIndex (0,3,4),true,(400993/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[345, 337, 8],⟨areaIndex (0,3,9),true,(309163/1000000)⟩⟩, .regular ⟨.polynomial 50,[300, 338, 16],⟨areaIndex (0,4,7),false,(23361/50000)⟩⟩,
   .regular ⟨.polynomial 56,[317, 315, 12],⟨areaIndex (3,4,5),true,(17463/62500)⟩⟩, .regular ⟨.polynomial 20,[13, 310, 4],⟨areaIndex (4,5,9),true,(85603/250000)⟩⟩,
   .regular ⟨.polynomial 21,[4],⟨areaIndex (0,1,3),false,(599007/1000000)⟩⟩, .regular ⟨.polynomial 21,[33],⟨areaIndex (0,3,4),false,(693447/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[20],⟨areaIndex (1,3,4),false,(111579/125000)⟩⟩, .regular ⟨.polynomial 23,[28],⟨areaIndex (2,4,9),false,(334781/500000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (2,4,9),false,(334781/500000)⟩, ⟨areaIndex (1,3,4),false,(111579/125000)⟩, ⟨areaIndex (0,3,4),false,(693447/1000000)⟩,
   ⟨areaIndex (0,1,3),false,(599007/1000000)⟩, ⟨areaIndex (4,5,9),true,(85603/250000)⟩, ⟨areaIndex (3,4,5),true,(17463/62500)⟩,
   ⟨areaIndex (0,4,7),false,(23361/50000)⟩, ⟨areaIndex (0,3,9),true,(309163/1000000)⟩, ⟨areaIndex (0,3,4),true,(400993/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(39001/250000)⟩, ⟨areaIndex (0,3,8),true,(75901/500000)⟩, ⟨areaIndex (3,5,7),true,(160571/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 24,[27],⟨areaIndex (4,5,9),false,(34599/50000)⟩⟩, .support 25 ⟨areaIndex (0,3,9), areaIndex (0,1,3), areaIndex (1,3,9), (1023/1000)⟩ [8, 4] ⟨areaIndex (1,3,9),true,(25627/200000)⟩,
   .regular ⟨.polynomial 26,[7],⟨areaIndex (2,3,5),false,(45037/62500)⟩⟩, .regular ⟨.polynomial 27,[32],⟨areaIndex (2,3,4),false,(334781/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,4,5, false⟩,[312, 20, 349, 357, 355, 9, 8],⟨areaIndex (4,5,7),true,(36123/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[48, 44, 350, 45, 365, 36, 347],⟨areaIndex (1,2,7),true,(31459/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[7, 31, 19, 346, 348, 339, 34],⟨areaIndex (2,7,9),true,(122099/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[8, 330, 26, 37, 349, 340, 35],⟨areaIndex (2,8,9),true,(186557/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,0,4, true⟩,[50, 47, 25, 344, 30, 28, 45],⟨areaIndex (0,4,7),true,(205543/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,0,5, true⟩,[51, 48, 26, 345, 366, 47, 42],⟨areaIndex (0,5,7),true,(13379/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[7, 21, 338, 22, 370, 46, 367],⟨areaIndex (0,1,7),true,(120561/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,0,9, true⟩,[11, 326, 3, 341, 26, 318],⟨areaIndex (0,8,9),false,(309843/500000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,8,9),false,(309843/500000)⟩, ⟨areaIndex (0,1,7),true,(120561/1000000)⟩, ⟨areaIndex (0,5,7),true,(13379/100000)⟩,
   ⟨areaIndex (0,4,7),true,(205543/1000000)⟩, ⟨areaIndex (2,8,9),true,(186557/1000000)⟩, ⟨areaIndex (2,7,9),true,(122099/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(31459/250000)⟩, ⟨areaIndex (4,5,7),true,(36123/250000)⟩, ⟨areaIndex (2,3,4),false,(334781/500000)⟩,
   ⟨areaIndex (2,3,5),false,(45037/62500)⟩, ⟨areaIndex (1,3,9),true,(25627/200000)⟩, ⟨areaIndex (4,5,9),false,(34599/50000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,4), 8,1,9, true⟩,[12, 327, 4, 342, 354, 316],⟨areaIndex (1,8,9),false,(158239/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,4,5, false⟩,[13, 328, 5, 343, 42, 17],⟨areaIndex (4,5,8),true,(5841/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[315, 0, 335, 337, 367, 5, 4],⟨areaIndex (0,7,8),true,(14677/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[316, 1, 336, 338, 31, 38, 329],⟨areaIndex (7,8,9),true,(3349/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,7,9), 8,0,5, true⟩,[50, 0, 331, 333, 367, 6, 49],⟨areaIndex (0,5,8),true,(33939/250000)⟩⟩, .regular ⟨.polynomial 28,[2, 334],⟨areaIndex (0,4,9),true,(358633/500000)⟩⟩,
   .regular ⟨.polynomial 29,[7, 371, 358],⟨areaIndex (0,1,3),true,(306561/1000000)⟩⟩, .regular ⟨.polynomial 30,[33, 10, 350],⟨areaIndex (0,2,4),true,(50979/125000)⟩⟩,
   .regular ⟨.polynomial 0,[327, 11, 365],⟨areaIndex (4,7,9),false,(290797/500000)⟩⟩, .regular ⟨.polynomial 32,[11, 366, 335],⟨areaIndex (0,5,9),true,(31979/100000)⟩⟩,
   .regular ⟨.polynomial 33,[16, 35, 353],⟨areaIndex (1,2,4),true,(36301/100000)⟩⟩, .regular ⟨.polynomial 34,[17, 359, 349],⟨areaIndex (1,2,8),true,(77959/250000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(77959/250000)⟩, ⟨areaIndex (1,2,4),true,(36301/100000)⟩, ⟨areaIndex (0,5,9),true,(31979/100000)⟩,
   ⟨areaIndex (4,7,9),false,(290797/500000)⟩, ⟨areaIndex (0,2,4),true,(50979/125000)⟩, ⟨areaIndex (0,1,3),true,(306561/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(358633/500000)⟩, ⟨areaIndex (0,5,8),true,(33939/250000)⟩, ⟨areaIndex (7,8,9),true,(3349/25000)⟩,
   ⟨areaIndex (0,7,8),true,(14677/125000)⟩, ⟨areaIndex (4,5,8),true,(5841/62500)⟩, ⟨areaIndex (1,8,9),false,(158239/250000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 36,[355, 352, 19],⟨areaIndex (2,4,5),true,(82623/250000)⟩⟩, .regular ⟨.polynomial 37,[355, 17, 340],⟨areaIndex (2,4,9),true,(372557/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[349, 347, 12],⟨areaIndex (3,4,5),true,(8733/31250)⟩⟩, .regular ⟨.polynomial 54,[13, 342, 36],⟨areaIndex (4,5,9),true,(17123/50000)⟩⟩,
   .regular ⟨.polynomial 40,[345, 343, 12],⟨areaIndex (4,7,9),true,(7999/25000)⟩⟩, .regular ⟨.polynomial 51,[10, 50, 386, 370, 334],⟨areaIndex (0,1,4),true,(10739/100000)⟩⟩,
   .regular ⟨.polynomial 43,[0, 3, 381, 371, 32],⟨areaIndex (1,4,5),true,(136351/1000000)⟩⟩, .regular ⟨.polynomial 2,[11, 346, 13, 361, 31],⟨areaIndex (0,4,8),true,(9767/62500)⟩⟩,
   .regular ⟨.polynomial 44,[9, 355, 373, 362, 28],⟨areaIndex (1,4,8),true,(29363/200000)⟩⟩, .regular ⟨.polynomial 55,[8, 348, 363, 5, 33],⟨areaIndex (4,5,8),true,(9347/100000)⟩⟩,
   .regular ⟨.polynomial 52,[23, 5, 379, 47, 40],⟨areaIndex (1,7,9),true,(111259/1000000)⟩⟩, .regular ⟨.polynomial 4,[388, 6, 380, 60, 41],⟨areaIndex (3,7,9),true,(30801/250000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(30801/250000)⟩, ⟨areaIndex (1,7,9),true,(111259/1000000)⟩, ⟨areaIndex (4,5,8),true,(9347/100000)⟩,
   ⟨areaIndex (1,4,8),true,(29363/200000)⟩, ⟨areaIndex (0,4,8),true,(9767/62500)⟩, ⟨areaIndex (1,4,5),true,(136351/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(10739/100000)⟩, ⟨areaIndex (4,7,9),true,(7999/25000)⟩, ⟨areaIndex (4,5,9),true,(17123/50000)⟩,
   ⟨areaIndex (3,4,5),true,(8733/31250)⟩, ⟨areaIndex (2,4,9),true,(372557/1000000)⟩, ⟨areaIndex (2,4,5),true,(82623/250000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 5,[392, 10, 18, 378, 340],⟨areaIndex (0,2,9),true,(14363/125000)⟩⟩, .regular ⟨.polynomial 46,[14, 382, 11, 26, 379, 28, 341],⟨areaIndex (0,2,7),true,(27337/250000)⟩⟩,
   .regular ⟨.polynomial 8,[355, 394, 374, 20, 5, 383, 26],⟨areaIndex (1,4,7),true,(144201/1000000)⟩⟩, .regular ⟨.polynomial 48,[380, 32, 361, 33, 37, 370, 343],⟨areaIndex (2,3,7),true,(60581/500000)⟩⟩,
   .regular ⟨.polynomial 49,[9, 393, 391, 380, 397, 65, 316],⟨areaIndex (3,5,7),true,(80289/500000)⟩⟩, .regular ⟨.polynomial 11,[392, 361, 19, 364, 23, 362, 40],⟨areaIndex (0,3,8),true,(37969/250000)⟩⟩,
   .regular ⟨.polynomial 12,[364, 25, 24, 363, 49, 8, 44],⟨areaIndex (5,8,9),true,(156073/1000000)⟩⟩, .regular ⟨.polynomial 14,[1, 11, 366],⟨areaIndex (0,3,4),true,(100287/250000)⟩⟩,
   .regular ⟨.polynomial 15,[397, 389, 8],⟨areaIndex (0,3,9),true,(77301/250000)⟩⟩, .regular ⟨.polynomial 50,[352, 390, 16],⟨areaIndex (0,4,7),false,(467177/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[369, 367, 12],⟨areaIndex (3,4,5),true,(27947/100000)⟩⟩, .regular ⟨.polynomial 20,[13, 362, 4],⟨areaIndex (4,5,9),true,(342543/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(342543/1000000)⟩, ⟨areaIndex (3,4,5),true,(27947/100000)⟩, ⟨areaIndex (0,4,7),false,(467177/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(77301/250000)⟩, ⟨areaIndex (0,3,4),true,(100287/250000)⟩, ⟨areaIndex (5,8,9),true,(156073/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(37969/250000)⟩, ⟨areaIndex (3,5,7),true,(80289/500000)⟩, ⟨areaIndex (2,3,7),true,(60581/500000)⟩,
   ⟨areaIndex (1,4,7),true,(144201/1000000)⟩, ⟨areaIndex (0,2,7),true,(27337/250000)⟩, ⟨areaIndex (0,2,9),true,(14363/125000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 21,[4],⟨areaIndex (0,1,3),false,(149713/250000)⟩⟩, .regular ⟨.polynomial 21,[30],⟨areaIndex (0,3,4),false,(693439/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[20],⟨areaIndex (1,3,4),false,(89261/100000)⟩⟩, .regular ⟨.polynomial 23,[26],⟨areaIndex (2,4,9),false,(167377/250000)⟩⟩,
   .support 25 ⟨areaIndex (0,3,9), areaIndex (0,1,3), areaIndex (1,3,9), (1023/1000)⟩ [7, 3] ⟨areaIndex (1,3,9),true,(128199/1000000)⟩, .regular ⟨.polynomial 26,[6],⟨areaIndex (2,3,5),false,(72053/100000)⟩⟩,
   .regular ⟨.polynomial 27,[29],⟨areaIndex (2,3,4),false,(167377/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,4,5, false⟩,[363, 19, 400, 408, 406, 8, 7],⟨areaIndex (4,5,7),true,(72257/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[44, 40, 401, 41, 416, 32, 398],⟨areaIndex (1,2,7),true,(62921/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[6, 82, 18, 397, 399, 390, 31],⟨areaIndex (2,7,9),true,(61063/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[7, 381, 25, 88, 400, 391, 32],⟨areaIndex (2,8,9),true,(37329/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,0,4, true⟩,[46, 43, 24, 395, 29, 27, 41],⟨areaIndex (0,4,7),true,(205591/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(205591/1000000)⟩, ⟨areaIndex (2,8,9),true,(37329/200000)⟩, ⟨areaIndex (2,7,9),true,(61063/500000)⟩,
   ⟨areaIndex (1,2,7),true,(62921/500000)⟩, ⟨areaIndex (4,5,7),true,(72257/500000)⟩, ⟨areaIndex (2,3,4),false,(167377/250000)⟩,
   ⟨areaIndex (2,3,5),false,(72053/100000)⟩, ⟨areaIndex (1,3,9),true,(128199/1000000)⟩, ⟨areaIndex (2,4,9),false,(167377/250000)⟩,
   ⟨areaIndex (1,3,4),false,(89261/100000)⟩, ⟨areaIndex (0,3,4),false,(693439/1000000)⟩, ⟨areaIndex (0,1,3),false,(149713/250000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,8), 7,0,5, true⟩,[47, 44, 25, 396, 417, 43, 38],⟨areaIndex (0,5,7),true,(133837/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[7, 20, 389, 21, 421, 42, 418],⟨areaIndex (0,1,7),true,(30141/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,0,9, true⟩,[10, 377, 3, 392, 25, 369],⟨areaIndex (0,8,9),false,(30983/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,1,9, true⟩,[11, 378, 4, 393, 405, 367],⟨areaIndex (1,8,9),false,(126587/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,4,5, false⟩,[12, 379, 5, 394, 39, 16],⟨areaIndex (4,5,8),true,(93489/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[366, 0, 386, 388, 418, 5, 4],⟨areaIndex (0,7,8),true,(117431/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[367, 1, 387, 389, 30, 37, 380],⟨areaIndex (7,8,9),true,(5359/40000)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,0,5, true⟩,[46, 0, 382, 384, 418, 6, 45],⟨areaIndex (0,5,8),true,(67897/500000)⟩⟩,
   .regular ⟨.polynomial 28,[2, 385],⟨areaIndex (0,4,9),true,(717281/1000000)⟩⟩, .regular ⟨.polynomial 29,[7, 422, 409],⟨areaIndex (0,1,3),true,(76641/250000)⟩⟩,
   .regular ⟨.polynomial 30,[32, 10, 401],⟨areaIndex (0,2,4),true,(407939/1000000)⟩⟩, .regular ⟨.polynomial 0,[378, 11, 416],⟨areaIndex (4,7,9),false,(290773/500000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (4,7,9),false,(290773/500000)⟩, ⟨areaIndex (0,2,4),true,(407939/1000000)⟩, ⟨areaIndex (0,1,3),true,(76641/250000)⟩,
   ⟨areaIndex (0,4,9),true,(717281/1000000)⟩, ⟨areaIndex (0,5,8),true,(67897/500000)⟩, ⟨areaIndex (7,8,9),true,(5359/40000)⟩,
   ⟨areaIndex (0,7,8),true,(117431/1000000)⟩, ⟨areaIndex (4,5,8),true,(93489/1000000)⟩, ⟨areaIndex (1,8,9),false,(126587/200000)⟩,
   ⟨areaIndex (0,8,9),false,(30983/50000)⟩, ⟨areaIndex (0,1,7),true,(30141/250000)⟩, ⟨areaIndex (0,5,7),true,(133837/1000000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 32,[11, 417, 386],⟨areaIndex (0,5,9),true,(319837/1000000)⟩⟩, .regular ⟨.polynomial 33,[16, 34, 404],⟨areaIndex (1,2,4),true,(363043/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[17, 410, 400],⟨areaIndex (1,2,8),true,(155921/500000)⟩⟩, .regular ⟨.polynomial 36,[406, 403, 19],⟨areaIndex (2,4,5),true,(165257/500000)⟩⟩,
   .regular ⟨.polynomial 37,[406, 17, 391],⟨areaIndex (2,4,9),true,(74529/200000)⟩⟩, .regular ⟨.polynomial 53,[400, 398, 12],⟨areaIndex (3,4,5),true,(279489/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[13, 393, 35],⟨areaIndex (4,5,9),true,(171281/500000)⟩⟩, .regular ⟨.polynomial 40,[396, 394, 12],⟨areaIndex (4,7,9),true,(12799/40000)⟩⟩,
   .regular ⟨.polynomial 51,[10, 49, 437, 421, 385],⟨areaIndex (0,1,4),true,(107397/1000000)⟩⟩, .regular ⟨.polynomial 43,[0, 3, 432, 422, 31],⟨areaIndex (1,4,5),true,(136361/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[11, 397, 13, 412, 30],⟨areaIndex (0,4,8),true,(78151/500000)⟩⟩, .regular ⟨.polynomial 44,[9, 406, 424, 413, 28],⟨areaIndex (1,4,8),true,(146831/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(146831/1000000)⟩, ⟨areaIndex (0,4,8),true,(78151/500000)⟩, ⟨areaIndex (1,4,5),true,(136361/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(107397/1000000)⟩, ⟨areaIndex (4,7,9),true,(12799/40000)⟩, ⟨areaIndex (4,5,9),true,(171281/500000)⟩,
   ⟨areaIndex (3,4,5),true,(279489/1000000)⟩, ⟨areaIndex (2,4,9),true,(74529/200000)⟩, ⟨areaIndex (2,4,5),true,(165257/500000)⟩,
   ⟨areaIndex (1,2,8),true,(155921/500000)⟩, ⟨areaIndex (1,2,4),true,(363043/1000000)⟩, ⟨areaIndex (0,5,9),true,(319837/1000000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 55,[8, 399, 414, 5, 32],⟨areaIndex (4,5,8),true,(18699/200000)⟩⟩, .regular ⟨.polynomial 52,[23, 5, 430, 46, 39],⟨areaIndex (1,7,9),true,(111281/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[439, 6, 431, 111, 40],⟨areaIndex (3,7,9),true,(61609/500000)⟩⟩, .regular ⟨.polynomial 5,[443, 10, 18, 429, 391],⟨areaIndex (0,2,9),true,(22983/200000)⟩⟩,
   .regular ⟨.polynomial 46,[14, 433, 11, 26, 430, 28, 392],⟨areaIndex (0,2,7),true,(10937/100000)⟩⟩, .regular ⟨.polynomial 8,[406, 445, 425, 20, 5, 434, 26],⟨areaIndex (1,4,7),true,(36053/250000)⟩⟩,
   .regular ⟨.polynomial 48,[431, 32, 412, 33, 37, 421, 394],⟨areaIndex (2,3,7),true,(12119/100000)⟩⟩, .regular ⟨.polynomial 49,[9, 444, 442, 431, 448, 116, 367],⟨areaIndex (3,5,7),true,(160581/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[18, 412, 15, 122, 434, 415, 396],⟨areaIndex (2,3,8),true,(34403/200000)⟩⟩, .regular ⟨.polynomial 12,[415, 25, 24, 414, 48, 8, 43],⟨areaIndex (5,8,9),true,(78049/500000)⟩⟩,
   .regular ⟨.polynomial 15,[447, 439, 7],⟨areaIndex (0,3,9),true,(154609/500000)⟩⟩, .regular ⟨.polynomial 50,[402, 440, 15],⟨areaIndex (0,4,7),false,(233581/500000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (0,4,7),false,(233581/500000)⟩, ⟨areaIndex (0,3,9),true,(154609/500000)⟩, ⟨areaIndex (5,8,9),true,(78049/500000)⟩,
   ⟨areaIndex (2,3,8),true,(34403/200000)⟩, ⟨areaIndex (3,5,7),true,(160581/1000000)⟩, ⟨areaIndex (2,3,7),true,(12119/100000)⟩,
   ⟨areaIndex (1,4,7),true,(36053/250000)⟩, ⟨areaIndex (0,2,7),true,(10937/100000)⟩, ⟨areaIndex (0,2,9),true,(22983/200000)⟩,
   ⟨areaIndex (3,7,9),true,(61609/500000)⟩, ⟨areaIndex (1,7,9),true,(111281/1000000)⟩, ⟨areaIndex (4,5,8),true,(18699/200000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 58,[39, 6, 427],⟨areaIndex (1,2,4),true,(181527/500000)⟩⟩, .regular ⟨.polynomial 56,[420, 418, 12],⟨areaIndex (3,4,5),true,(55899/200000)⟩⟩,
   .regular ⟨.polynomial 20,[13, 413, 4],⟨areaIndex (4,5,9),true,(342593/1000000)⟩⟩, .regular ⟨.polynomial 21,[29],⟨areaIndex (0,3,4),false,(173359/250000)⟩⟩,
   .regular ⟨.polynomial 22,[19],⟨areaIndex (1,3,4),false,(892603/1000000)⟩⟩, .regular ⟨.polynomial 23,[25],⟨areaIndex (2,4,9),false,(334743/500000)⟩⟩,
   .regular ⟨.polynomial 26,[4],⟨areaIndex (2,3,5),false,(144101/200000)⟩⟩, .regular ⟨.polynomial 27,[27],⟨areaIndex (2,3,4),false,(334743/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,4,5, false⟩,[412, 17, 449, 457, 455, 6, 5],⟨areaIndex (4,5,7),true,(144523/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[42, 38, 450, 39, 465, 30, 447],⟨areaIndex (1,2,7),true,(31461/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[5, 429, 22, 136, 448, 439, 29],⟨areaIndex (2,8,9),true,(7467/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,0,4, true⟩,[43, 40, 21, 443, 26, 24, 38],⟨areaIndex (0,4,7),true,(25701/125000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(25701/125000)⟩, ⟨areaIndex (2,8,9),true,(7467/40000)⟩, ⟨areaIndex (1,2,7),true,(31461/250000)⟩,
   ⟨areaIndex (4,5,7),true,(144523/1000000)⟩, ⟨areaIndex (2,3,4),false,(334743/500000)⟩, ⟨areaIndex (2,3,5),false,(144101/200000)⟩,
   ⟨areaIndex (2,4,9),false,(334743/500000)⟩, ⟨areaIndex (1,3,4),false,(892603/1000000)⟩, ⟨areaIndex (0,3,4),false,(173359/250000)⟩,
   ⟨areaIndex (4,5,9),true,(342593/1000000)⟩, ⟨areaIndex (3,4,5),true,(55899/200000)⟩, ⟨areaIndex (1,2,4),true,(181527/500000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,8), 7,0,5, true⟩,[44, 41, 22, 444, 465, 40, 35],⟨areaIndex (0,5,7),true,(66927/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,4, true⟩,[5, 432, 439, 16, 12, 450],⟨areaIndex (1,4,8),true,(73419/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[7, 18, 438, 19, 470, 40, 467],⟨areaIndex (0,1,7),true,(60283/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,0,9, true⟩,[9, 426, 4, 441, 23, 418],⟨areaIndex (0,8,9),false,(12393/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,1,9, true⟩,[10, 427, 5, 442, 454, 416],⟨areaIndex (1,8,9),false,(316463/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,4,5, false⟩,[11, 428, 6, 443, 37, 14],⟨areaIndex (4,5,8),true,(93503/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[415, 0, 435, 437, 467, 6, 5],⟨areaIndex (0,7,8),true,(29359/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[416, 1, 436, 438, 28, 35, 429],⟨areaIndex (7,8,9),true,(6699/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,7,9), 8,0,5, true⟩,[44, 0, 431, 433, 467, 7, 43],⟨areaIndex (0,5,8),true,(2122/15625)⟩⟩, .regular ⟨.polynomial 28,[2, 434],⟨areaIndex (0,4,9),true,(358643/500000)⟩⟩,
   .regular ⟨.polynomial 29,[7, 471, 458],⟨areaIndex (0,1,3),true,(153283/500000)⟩⟩, .regular ⟨.polynomial 30,[30, 11, 450],⟨areaIndex (0,2,4),true,(203989/500000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(203989/500000)⟩, ⟨areaIndex (0,1,3),true,(153283/500000)⟩, ⟨areaIndex (0,4,9),true,(358643/500000)⟩,
   ⟨areaIndex (0,5,8),true,(2122/15625)⟩, ⟨areaIndex (7,8,9),true,(6699/50000)⟩, ⟨areaIndex (0,7,8),true,(29359/250000)⟩,
   ⟨areaIndex (4,5,8),true,(93503/1000000)⟩, ⟨areaIndex (1,8,9),false,(316463/500000)⟩, ⟨areaIndex (0,8,9),false,(12393/20000)⟩,
   ⟨areaIndex (0,1,7),true,(60283/500000)⟩, ⟨areaIndex (1,4,8),true,(73419/500000)⟩, ⟨areaIndex (0,5,7),true,(66927/500000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 32,[11, 465, 434],⟨areaIndex (0,5,9),true,(159927/500000)⟩⟩, .regular ⟨.polynomial 34,[15, 457, 447],⟨areaIndex (1,2,8),true,(77961/250000)⟩⟩,
   .regular ⟨.polynomial 36,[453, 450, 17],⟨areaIndex (2,4,5),true,(330523/1000000)⟩⟩, .regular ⟨.polynomial 37,[453, 16, 438],⟨areaIndex (2,4,9),true,(14907/40000)⟩⟩,
   .regular ⟨.polynomial 54,[10, 439, 30],⟨areaIndex (4,5,9),true,(342601/1000000)⟩⟩, .regular ⟨.polynomial 40,[442, 440, 9],⟨areaIndex (4,7,9),true,(15999/50000)⟩⟩,
   .regular ⟨.polynomial 51,[7, 44, 483, 467, 431],⟨areaIndex (0,1,4),true,(107401/1000000)⟩⟩, .regular ⟨.polynomial 2,[7, 442, 9, 457, 25],⟨areaIndex (0,4,8),true,(156313/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[5, 443, 458, 3, 26],⟨areaIndex (4,5,8),true,(18701/200000)⟩⟩, .regular ⟨.polynomial 52,[18, 3, 474, 39, 33],⟨areaIndex (1,7,9),true,(111289/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[483, 4, 475, 155, 34],⟨areaIndex (3,7,9),true,(123223/1000000)⟩⟩, .regular ⟨.polynomial 5,[487, 7, 13, 473, 435],⟨areaIndex (0,2,9),true,(114919/1000000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(114919/1000000)⟩, ⟨areaIndex (3,7,9),true,(123223/1000000)⟩, ⟨areaIndex (1,7,9),true,(111289/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(18701/200000)⟩, ⟨areaIndex (0,4,8),true,(156313/1000000)⟩, ⟨areaIndex (0,1,4),true,(107401/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(15999/50000)⟩, ⟨areaIndex (4,5,9),true,(342601/1000000)⟩, ⟨areaIndex (2,4,9),true,(14907/40000)⟩,
   ⟨areaIndex (2,4,5),true,(330523/1000000)⟩, ⟨areaIndex (1,2,8),true,(77961/250000)⟩, ⟨areaIndex (0,5,9),true,(159927/500000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 8,[449, 488, 468, 14, 22, 477, 20],⟨areaIndex (1,4,7),true,(18027/125000)⟩⟩, .regular ⟨.polynomial 12,[455, 16, 15, 454, 38, 4, 33],⟨areaIndex (5,8,9),true,(39027/250000)⟩⟩,
   .regular ⟨.polynomial 50,[441, 479, 8],⟨areaIndex (0,4,7),false,(467157/1000000)⟩⟩, .regular ⟨.polynomial 56,[458, 456, 6],⟨areaIndex (3,4,5),true,(55901/200000)⟩⟩,
   .regular ⟨.polynomial 20,[7, 451, 2],⟨areaIndex (4,5,9),true,(342613/1000000)⟩⟩, .regular ⟨.polynomial 22,[10],⟨areaIndex (1,3,4),false,(892599/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[15],⟨areaIndex (2,4,9),false,(669477/1000000)⟩⟩, .regular ⟨.polynomial 27,[16],⟨areaIndex (2,3,4),false,(669477/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,4,5, false⟩,[448, 9, 485, 493, 491, 4, 3],⟨areaIndex (4,5,7),true,(144527/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[29, 25, 486, 26, 501, 19, 483],⟨areaIndex (1,2,7),true,(25169/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[4, 465, 32, 172, 484, 475, 18],⟨areaIndex (2,8,9),true,(37337/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,0,4, true⟩,[30, 27, 13, 479, 16, 15, 25],⟨areaIndex (0,4,7),true,(41123/200000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(41123/200000)⟩, ⟨areaIndex (2,8,9),true,(37337/200000)⟩, ⟨areaIndex (1,2,7),true,(25169/200000)⟩,
   ⟨areaIndex (4,5,7),true,(144527/1000000)⟩, ⟨areaIndex (2,3,4),false,(669477/1000000)⟩, ⟨areaIndex (2,4,9),false,(669477/1000000)⟩,
   ⟨areaIndex (1,3,4),false,(892599/1000000)⟩, ⟨areaIndex (4,5,9),true,(342613/1000000)⟩, ⟨areaIndex (3,4,5),true,(55901/200000)⟩,
   ⟨areaIndex (0,4,7),false,(467157/1000000)⟩, ⟨areaIndex (5,8,9),true,(39027/250000)⟩, ⟨areaIndex (1,4,7),true,(18027/125000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,8), 7,0,5, true⟩,[31, 28, 14, 480, 501, 27, 23],⟨areaIndex (0,5,7),true,(6693/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,0,9, true⟩,[6, 460, 2, 475, 13, 452],⟨areaIndex (0,8,9),false,(309823/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,4,5, false⟩,[7, 461, 3, 476, 23, 9],⟨areaIndex (4,5,8),true,(23377/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[448, 0, 468, 470, 500, 3, 2],⟨areaIndex (0,7,8),true,(58719/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[449, 1, 469, 471, 17, 22, 462],⟨areaIndex (7,8,9),true,(66991/500000)⟩⟩, .regular ⟨.polynomial 28,[1, 466],⟨areaIndex (0,4,9),true,(89661/125000)⟩⟩,
   .regular ⟨.polynomial 32,[5, 495, 464],⟨areaIndex (0,5,9),true,(15993/50000)⟩⟩, .regular ⟨.polynomial 33,[9, 18, 482],⟨areaIndex (1,2,4),true,(363061/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[483, 480, 11],⟨areaIndex (2,4,5),true,(330527/1000000)⟩⟩, .regular ⟨.polynomial 37,[483, 10, 468],⟨areaIndex (2,4,9),true,(74537/200000)⟩⟩,
   .regular ⟨.polynomial 40,[471, 469, 5],⟨areaIndex (4,7,9),true,(159991/500000)⟩⟩, .regular ⟨.polynomial 44,[3, 478, 496, 485, 15],⟨areaIndex (1,4,8),true,(146841/1000000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(146841/1000000)⟩, ⟨areaIndex (4,7,9),true,(159991/500000)⟩, ⟨areaIndex (2,4,9),true,(74537/200000)⟩,
   ⟨areaIndex (2,4,5),true,(330527/1000000)⟩, ⟨areaIndex (1,2,4),true,(363061/1000000)⟩, ⟨areaIndex (0,5,9),true,(15993/50000)⟩,
   ⟨areaIndex (0,4,9),true,(89661/125000)⟩, ⟨areaIndex (7,8,9),true,(66991/500000)⟩, ⟨areaIndex (0,7,8),true,(58719/500000)⟩,
   ⟨areaIndex (4,5,8),true,(23377/250000)⟩, ⟨areaIndex (0,8,9),false,(309823/500000)⟩, ⟨areaIndex (0,5,7),true,(6693/50000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 4,[509, 1, 501, 181, 21],⟨areaIndex (3,7,9),true,(4929/40000)⟩⟩, .regular ⟨.polynomial 8,[474, 513, 493, 7, 1, 502, 11],⟨areaIndex (1,4,7),true,(144217/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[6, 478, 4, 188, 500, 481, 462],⟨areaIndex (2,3,8),true,(17203/100000)⟩⟩, .regular ⟨.polynomial 15,[512, 504, 2],⟨areaIndex (0,3,9),true,(12369/40000)⟩⟩,
   .regular ⟨.polynomial 58,[18, 2, 491],⟨areaIndex (1,2,4),true,(181531/500000)⟩⟩, .regular ⟨.polynomial 27,[8],⟨areaIndex (2,3,4),false,(669473/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,4, true⟩,[0, 485, 492, 3, 1, 503],⟨areaIndex (1,4,8),true,(73421/500000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(73421/500000)⟩, ⟨areaIndex (2,3,4),false,(669473/1000000)⟩, ⟨areaIndex (1,2,4),true,(181531/500000)⟩,
   ⟨areaIndex (0,3,9),true,(12369/40000)⟩, ⟨areaIndex (2,3,8),true,(17203/100000)⟩, ⟨areaIndex (1,4,7),true,(144217/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(4929/40000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,4),false,(153/500)⟩, ⟨areaIndex (0,3,9),true,(12369/40000)⟩, ⟨areaIndex (0,4,9),true,(89661/125000)⟩,
   ⟨areaIndex (0,5,9),true,(15993/50000)⟩, ⟨areaIndex (1,2,4),true,(181531/500000)⟩, ⟨areaIndex (1,4,7),true,(144217/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(73421/500000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩]

theorem exported_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : ∀ e ∈ exported, e.Holds (areaVars W) := by
  have hx := S.domain.area_vars
  have hr := clauses_hold S hbox hs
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
  have hsub : exported.all (state38.contains) = true := by decide +kernel
  intro e he
  exact hb39 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpppmmmppStage0
