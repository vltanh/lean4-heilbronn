module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_EF/rmpppmmmp-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpppmmmpStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(106209/200000)), ((21139/200000),(524559/1000000)), ((462713/1000000),(881577/1000000)), ((83193/200000),(907/1000)), ((21139/200000),(293619/500000)), ((83193/200000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((15303/62500),(181481/250000)), ((212863/1000000),(667273/1000000)), ((50161/200000),(907/1000)), ((101793/200000),(907/1000)), ((403583/500000),(1)), ((119863/1000000),(600583/1000000))]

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
   Bracket.fact (0,7,9) false, Bracket.fact (4,8,9) true, Bracket.fact (1,7,9) false,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (0,2,8) true,
   Bracket.fact (0,2,7) true, Bracket.fact (3,5,7) true, Bracket.fact (4,7,9) true,
   Bracket.fact (0,8,9) false, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(116807/200000)⟩, ⟨areaIndex (2,4,9),false,(375852970747/500000000000)⟩, ⟨areaIndex (1,4,9),false,(178861/200000)⟩,
   ⟨areaIndex (1,3,4),false,(178861/200000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(84884049911/100000000000)⟩, ⟨areaIndex (0,2,9),false,(296174050713/500000000000)⟩, ⟨areaIndex (0,2,8),false,(162618219207/200000000000)⟩,
   ⟨areaIndex (0,2,4),false,(846296644443/1000000000000)⟩, ⟨areaIndex (0,2,3),false,(172495656207/200000000000)⟩, ⟨areaIndex (0,1,4),false,(111568873911/200000000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(279/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(279/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(279/1000)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(279/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(83193/200000)⟩,
   ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,4,9),true,(347/500)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (1,3,9),true,(93/1000)⟩, ⟨areaIndex (1,3,8),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,4),true,(347/500)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(279/1000)⟩,
   ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(279/1000)⟩, ⟨areaIndex (0,1,9),true,(48374669129/500000000000)⟩,
   ⟨areaIndex (0,1,8),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(21139/200000)⟩,
   ⟨areaIndex (0,1,3),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (116807/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (375852970747/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (296174050713/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,8) true false
      [((1),[2, 11]), ((-1),[0, 2]), ((1),[0, 10])] (162618219207/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (172495656207/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (111568873911/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
      [((-1),[1, 13]), ((1),[0, 1]), ((-1),[0, 12])] (48374669129/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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

def relation2 : Relation := .fan (1,4,9) 8

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨0,1,4,5,9⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨1,2,3,4,9⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨4,0,2,8,9⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨4,1,2,8,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨7,0,3,4,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨9,0,1,2,4⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨9,0,1,4,7⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨9,1,2,3,4⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 0 7 3 4 5 9

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 0 9 1 4 7 8

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 1 8 0 4 7 9

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 3 5 2 4 8 9

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 5 8 0 3 4 9

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 7 8 0 1 4 9

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (0,3,7,9)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (0,4,7,9)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (0,4,8,9)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (1,4,8,9)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (1,7,8,9)

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .affine (2,4,8,9)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (4,5,8,9)

def clause23 : Clause := [(relation23.index facts false).getD []]

def terms24 : SignedPoly := [((1),[(3,4,7),(3,4,5)]), ((-1023/1000),[(3,4,7)]), ((1023/1000),[(3,5,7)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 7) (c := 0) (d := 5) (e := 4) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms25 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms25 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms26 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms27 : SignedPoly := [((-10137/20000),[]), ((-1),[(0,4,9)]), ((-1),[(0,7,8)]), ((-1),[(4,7,8)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 9 4 0 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms27,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation28 : Relation := .fan (0,1,3) 7

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .fan (0,3,9) 7

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .fan (1,2,4) 7

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .fan (1,2,8) 7

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .fan (2,4,5) 7

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .fan (2,4,9) 8

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .plucker ⟨3,1,2,4,9⟩

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .plucker ⟨4,0,7,8,9⟩

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .plucker ⟨4,1,2,3,8⟩

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .six 0 7 1 2 4 9

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .six 2 7 1 3 4 9

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .six 3 8 1 2 4 9

def clause39 : Clause := [(relation39.index facts false).getD []]

def terms40 : SignedPoly := [((1),[(1,2,8),(1,3,8)]), ((-1023/1000),[(1,2,8)]), ((1023/1000),[(1,2,3)])]

def clause40 : Clause := [(terms40.index facts).getD []]

theorem clause40_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause40).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms40 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 2) (c := 9) (d := 3) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms40,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation41 : Relation := .affine (1,2,4,7)

def clause41 : Clause := [(relation41.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   clause24_holds S hs,
   clause25_holds S hs,
   clause26_holds S hs,
   clause27_holds S hs,
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   clause40_holds S hs,
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[4, 43, 14],⟨areaIndex (0,4,7),false,(508137/1000000)⟩⟩, .regular ⟨.polynomial 1,[5, 48, 14],⟨areaIndex (0,8,9),false,(694137/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[4, 37, 15],⟨areaIndex (1,8,9),false,(141661/200000)⟩⟩, .regular ⟨.polynomial 3,[58, 49, 56, 51, 14],⟨areaIndex (0,5,9),true,(32957/250000)⟩⟩,
   .regular ⟨.polynomial 4,[46, 40, 44, 43, 6],⟨areaIndex (1,2,3),true,(101183/1000000)⟩⟩, .regular ⟨.polynomial 5,[57, 18, 51, 32, 6],⟨areaIndex (0,4,8),true,(60189/500000)⟩⟩,
   .regular ⟨.polynomial 6,[48, 19, 40, 33, 7],⟨areaIndex (1,4,8),true,(60189/500000)⟩⟩, .regular ⟨.polynomial 7,[57, 21, 50, 29, 6],⟨areaIndex (3,7,9),true,(51063/500000)⟩⟩,
   .regular ⟨.polynomial 8,[61, 34, 54, 48, 10],⟨areaIndex (0,2,9),true,(102353/1000000)⟩⟩, .regular ⟨.polynomial 9,[62, 23, 52, 43, 13],⟨areaIndex (1,7,9),true,(13/125)⟩⟩,
   .regular ⟨.polynomial 10,[50, 30, 44, 40, 11],⟨areaIndex (1,3,9),true,(48683/500000)⟩⟩, .regular ⟨.polynomial 11,[34, 54, 27, 61, 31, 56, 10],⟨areaIndex (3,5,9),true,(119147/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(119147/1000000)⟩, ⟨areaIndex (1,3,9),true,(48683/500000)⟩, ⟨areaIndex (1,7,9),true,(13/125)⟩,
   ⟨areaIndex (0,2,9),true,(102353/1000000)⟩, ⟨areaIndex (3,7,9),true,(51063/500000)⟩, ⟨areaIndex (1,4,8),true,(60189/500000)⟩,
   ⟨areaIndex (0,4,8),true,(60189/500000)⟩, ⟨areaIndex (1,2,3),true,(101183/1000000)⟩, ⟨areaIndex (0,5,9),true,(32957/250000)⟩,
   ⟨areaIndex (1,8,9),false,(141661/200000)⟩, ⟨areaIndex (0,8,9),false,(694137/1000000)⟩, ⟨areaIndex (0,4,7),false,(508137/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[27, 65, 45, 58, 5, 55, 10],⟨areaIndex (1,4,7),true,(15259/125000)⟩⟩, .regular ⟨.polynomial 13,[27, 67, 56, 6, 59, 46, 10],⟨areaIndex (0,4,7),true,(143559/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[41, 2, 27, 46, 40, 33, 14],⟨areaIndex (2,8,9),true,(32409/250000)⟩⟩, .regular ⟨.polynomial 15,[35, 59, 61, 34, 64, 32, 21],⟨areaIndex (5,8,9),true,(14599/125000)⟩⟩,
   .regular ⟨.polynomial 16,[72, 28, 62, 49, 69, 31, 18],⟨areaIndex (0,7,8),true,(46611/500000)⟩⟩, .regular ⟨.polynomial 17,[67, 60, 9],⟨areaIndex (0,3,9),true,(144063/500000)⟩⟩,
   .regular ⟨.polynomial 18,[4, 22, 61],⟨areaIndex (4,7,9),false,(321789/500000)⟩⟩, .regular ⟨.polynomial 19,[13, 23, 32],⟨areaIndex (0,8,9),false,(666759/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[13, 22, 33],⟨areaIndex (1,8,9),false,(680927/1000000)⟩⟩, .regular ⟨.polynomial 21,[54, 11, 33],⟨areaIndex (1,8,9),true,(29/100)⟩⟩,
   .regular ⟨.polynomial 22,[49, 7, 35],⟨areaIndex (2,4,9),true,(78909/250000)⟩⟩, .regular ⟨.polynomial 23,[40, 36, 7],⟨areaIndex (4,5,9),true,(37849/125000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(37849/125000)⟩, ⟨areaIndex (2,4,9),true,(78909/250000)⟩, ⟨areaIndex (1,8,9),true,(29/100)⟩,
   ⟨areaIndex (1,8,9),false,(680927/1000000)⟩, ⟨areaIndex (0,8,9),false,(666759/1000000)⟩, ⟨areaIndex (4,7,9),false,(321789/500000)⟩,
   ⟨areaIndex (0,3,9),true,(144063/500000)⟩, ⟨areaIndex (0,7,8),true,(46611/500000)⟩, ⟨areaIndex (5,8,9),true,(14599/125000)⟩,
   ⟨areaIndex (2,8,9),true,(32409/250000)⟩, ⟨areaIndex (0,4,7),true,(143559/1000000)⟩, ⟨areaIndex (1,4,7),true,(15259/125000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.support 24 ⟨areaIndex (3,4,7), areaIndex (3,4,5), areaIndex (3,5,7), (1023/1000)⟩ [46, 24] ⟨areaIndex (3,5,7),true,(119717/1000000)⟩, .regular ⟨.polynomial 25,[48],⟨areaIndex (2,3,5),false,(721/1000)⟩⟩,
   .regular ⟨.polynomial 26,[55],⟨areaIndex (2,3,4),false,(721/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[35, 51, 10, 78, 9, 57, 45],⟨areaIndex (3,7,9),true,(57659/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,4,5, false⟩,[33, 0, 71, 78, 76, 51, 4],⟨areaIndex (4,5,7),true,(69881/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[9, 41, 72, 12, 87, 70, 69],⟨areaIndex (1,2,7),true,(118943/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[33, 52, 17, 68, 70, 60, 7],⟨areaIndex (2,7,9),true,(14519/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[34, 52, 24, 68, 71, 61, 8],⟨areaIndex (2,8,9),true,(20307/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,5, true⟩,[34, 45, 10, 25, 87, 80, 28],⟨areaIndex (0,5,8),true,(49113/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,0,4, true⟩,[12, 45, 23, 66, 89, 27, 79],⟨areaIndex (0,4,7),true,(188287/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,0,5, true⟩,[13, 46, 24, 67, 89, 1, 30],⟨areaIndex (0,5,7),true,(99101/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[9, 10, 60, 66, 93, 92, 90],⟨areaIndex (0,1,7),true,(116991/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(116991/1000000)⟩, ⟨areaIndex (0,5,7),true,(99101/1000000)⟩, ⟨areaIndex (0,4,7),true,(188287/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(49113/500000)⟩, ⟨areaIndex (2,8,9),true,(20307/125000)⟩, ⟨areaIndex (2,7,9),true,(14519/125000)⟩,
   ⟨areaIndex (1,2,7),true,(118943/1000000)⟩, ⟨areaIndex (4,5,7),true,(69881/500000)⟩, ⟨areaIndex (3,7,9),true,(57659/500000)⟩,
   ⟨areaIndex (2,3,4),false,(721/1000)⟩, ⟨areaIndex (2,3,5),false,(721/1000)⟩, ⟨areaIndex (3,5,7),true,(119717/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,4), 8,0,2, true⟩,[37, 49, 4, 63, 45, 43],⟨areaIndex (0,2,8),false,(22193/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,0,9, true⟩,[38, 50, 5, 64, 28, 41],⟨areaIndex (0,8,9),false,(20303/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,1,3, true⟩,[39, 51, 6, 65, 33, 41, 27],⟨areaIndex (1,3,8),false,(648457/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,1,9, true⟩,[40, 52, 7, 66, 79, 41],⟨areaIndex (1,8,9),false,(132303/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[40, 57, 59, 61, 90, 6, 5],⟨areaIndex (0,7,8),true,(13643/125000)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,0,5, true⟩,[22, 53, 54, 56, 89, 6, 37],⟨areaIndex (0,5,8),true,(24873/250000)⟩⟩,
   .regular ⟨.polynomial 27,[1, 57],⟨areaIndex (0,4,9),true,(354497/500000)⟩⟩, .regular ⟨.polynomial 28,[7, 93, 81],⟨areaIndex (0,1,3),true,(302991/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[94, 87, 16],⟨areaIndex (0,3,9),true,(150659/500000)⟩⟩, .regular ⟨.polynomial 0,[49, 11, 88],⟨areaIndex (4,7,9),false,(11977/20000)⟩⟩,
   .regular ⟨.polynomial 30,[16, 33, 74],⟨areaIndex (1,2,4),true,(66803/200000)⟩⟩, .regular ⟨.polynomial 31,[17, 80, 71],⟨areaIndex (1,2,8),true,(304943/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(304943/1000000)⟩, ⟨areaIndex (1,2,4),true,(66803/200000)⟩, ⟨areaIndex (4,7,9),false,(11977/20000)⟩,
   ⟨areaIndex (0,3,9),true,(150659/500000)⟩, ⟨areaIndex (0,1,3),true,(302991/1000000)⟩, ⟨areaIndex (0,4,9),true,(354497/500000)⟩,
   ⟨areaIndex (0,5,8),true,(24873/250000)⟩, ⟨areaIndex (0,7,8),true,(13643/125000)⟩, ⟨areaIndex (1,8,9),false,(132303/200000)⟩,
   ⟨areaIndex (1,3,8),false,(648457/1000000)⟩, ⟨areaIndex (0,8,9),false,(20303/31250)⟩, ⟨areaIndex (0,2,8),false,(22193/31250)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 32,[76, 73, 19],⟨areaIndex (2,4,5),true,(162881/500000)⟩⟩, .regular ⟨.polynomial 33,[76, 17, 62],⟨areaIndex (2,4,9),true,(43557/125000)⟩⟩,
   .regular ⟨.polynomial 3,[105, 7, 103, 98, 61],⟨areaIndex (0,5,9),true,(16791/125000)⟩⟩, .regular ⟨.polynomial 4,[4, 40, 91, 90, 53],⟨areaIndex (1,2,3),true,(21707/200000)⟩⟩,
   .regular ⟨.polynomial 34,[0, 72, 91, 82, 25],⟨areaIndex (1,3,9),true,(25879/250000)⟩⟩, .regular ⟨.polynomial 35,[19, 66, 10, 68, 7],⟨areaIndex (0,4,8),true,(27869/200000)⟩⟩,
   .regular ⟨.polynomial 36,[7, 75, 93, 81, 27],⟨areaIndex (1,4,8),true,(132601/1000000)⟩⟩, .regular ⟨.polynomial 37,[8, 98, 5, 19, 95, 21, 57],⟨areaIndex (0,2,7),true,(99899/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[71, 109, 89, 13, 1, 99, 18],⟨areaIndex (1,4,7),true,(67159/500000)⟩⟩, .regular ⟨.polynomial 38,[96, 26, 77, 27, 4, 85, 59],⟨areaIndex (2,3,7),true,(11327/100000)⟩⟩,
   .regular ⟨.polynomial 39,[11, 76, 8, 95, 98, 79, 60],⟨areaIndex (2,3,8),true,(30623/200000)⟩⟩, .regular ⟨.polynomial 15,[79, 17, 16, 78, 14, 76, 65],⟨areaIndex (5,8,9),true,(121591/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(121591/1000000)⟩, ⟨areaIndex (2,3,8),true,(30623/200000)⟩, ⟨areaIndex (2,3,7),true,(11327/100000)⟩,
   ⟨areaIndex (1,4,7),true,(67159/500000)⟩, ⟨areaIndex (0,2,7),true,(99899/1000000)⟩, ⟨areaIndex (1,4,8),true,(132601/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(27869/200000)⟩, ⟨areaIndex (1,3,9),true,(25879/250000)⟩, ⟨areaIndex (1,2,3),true,(21707/200000)⟩,
   ⟨areaIndex (0,5,9),true,(16791/125000)⟩, ⟨areaIndex (2,4,9),true,(43557/125000)⟩, ⟨areaIndex (2,4,5),true,(162881/500000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 19,[6, 64, 73],⟨areaIndex (0,8,9),false,(40487/62500)⟩⟩, .regular ⟨.polynomial 23,[78, 74, 1],⟨areaIndex (4,5,9),true,(307591/1000000)⟩⟩,
   .support 40 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [14, 23] ⟨areaIndex (1,2,3),true,(55823/500000)⟩, .regular ⟨.polynomial 26,[14],⟨areaIndex (2,3,4),false,(337119/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[27, 88, 23, 8, 19, 94, 82],⟨areaIndex (3,7,9),true,(120279/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,4,5, false⟩,[70, 0, 108, 115, 113, 88, 3],⟨areaIndex (4,5,7),true,(140329/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[5, 78, 109, 25, 124, 18, 106],⟨areaIndex (1,2,7),true,(123427/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[70, 89, 10, 105, 107, 97, 17],⟨areaIndex (2,7,9),true,(23913/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[71, 89, 13, 105, 108, 98, 18],⟨areaIndex (2,8,9),true,(34539/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,0,4, true⟩,[29, 81, 59, 102, 125, 15, 26],⟨areaIndex (0,4,7),true,(979/5000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,0,5, true⟩,[30, 82, 60, 103, 125, 28, 19],⟨areaIndex (0,5,7),true,(9983/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[7, 92, 98, 12, 8, 74],⟨areaIndex (1,3,8),false,(632197/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,3,8),false,(632197/1000000)⟩, ⟨areaIndex (0,5,7),true,(9983/100000)⟩, ⟨areaIndex (0,4,7),true,(979/5000)⟩,
   ⟨areaIndex (2,8,9),true,(34539/200000)⟩, ⟨areaIndex (2,7,9),true,(23913/200000)⟩, ⟨areaIndex (1,2,7),true,(123427/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(140329/1000000)⟩, ⟨areaIndex (3,7,9),true,(120279/1000000)⟩, ⟨areaIndex (2,3,4),false,(337119/500000)⟩,
   ⟨areaIndex (1,2,3),true,(55823/500000)⟩, ⟨areaIndex (4,5,9),true,(307591/1000000)⟩, ⟨areaIndex (0,8,9),false,(40487/62500)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[46, 47, 97, 14, 130, 28, 127],⟨areaIndex (0,1,7),true,(60043/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[73, 90, 92, 94, 123, 3, 2],⟨areaIndex (0,7,8),true,(110457/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,7,9), 8,0,4, true⟩,[28, 86, 87, 89, 4, 31],⟨areaIndex (0,4,8),true,(4391/31250)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,0,5, true⟩,[29, 87, 88, 90, 123, 4, 24],⟨areaIndex (0,5,8),true,(50239/500000)⟩⟩,
   .regular ⟨.polynomial 27,[2, 91],⟨areaIndex (0,4,9),true,(710307/1000000)⟩⟩, .regular ⟨.polynomial 28,[4, 127, 115],⟨areaIndex (0,1,3),true,(153043/500000)⟩⟩,
   .regular ⟨.polynomial 29,[128, 121, 13],⟨areaIndex (0,3,9),true,(306279/1000000)⟩⟩, .regular ⟨.polynomial 0,[83, 9, 122],⟨areaIndex (4,7,9),false,(591337/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[84, 5, 93],⟨areaIndex (0,8,9),false,(5173/8000)⟩⟩, .regular ⟨.polynomial 30,[14, 24, 109],⟨areaIndex (1,2,4),true,(70149/200000)⟩⟩,
   .regular ⟨.polynomial 31,[15, 115, 106],⟨areaIndex (1,2,8),true,(309427/1000000)⟩⟩, .regular ⟨.polynomial 32,[111, 108, 17],⟨areaIndex (2,4,5),true,(326329/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(326329/1000000)⟩, ⟨areaIndex (1,2,8),true,(309427/1000000)⟩, ⟨areaIndex (1,2,4),true,(70149/200000)⟩,
   ⟨areaIndex (0,8,9),false,(5173/8000)⟩, ⟨areaIndex (4,7,9),false,(591337/1000000)⟩, ⟨areaIndex (0,3,9),true,(306279/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(153043/500000)⟩, ⟨areaIndex (0,4,9),true,(710307/1000000)⟩, ⟨areaIndex (0,5,8),true,(50239/500000)⟩,
   ⟨areaIndex (0,4,8),true,(4391/31250)⟩, ⟨areaIndex (0,7,8),true,(110457/1000000)⟩, ⟨areaIndex (0,1,7),true,(60043/500000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 33,[111, 15, 97],⟨areaIndex (2,4,9),true,(71739/200000)⟩⟩, .regular ⟨.polynomial 3,[140, 8, 138, 133, 96],⟨areaIndex (0,5,9),true,(67273/500000)⟩⟩,
   .regular ⟨.polynomial 4,[4, 33, 126, 125, 88],⟨areaIndex (1,2,3),true,(1762/15625)⟩⟩, .regular ⟨.polynomial 34,[0, 107, 126, 117, 23],⟨areaIndex (1,3,9),true,(1391/12500)⟩⟩,
   .regular ⟨.polynomial 35,[18, 101, 11, 103, 8],⟨areaIndex (0,4,8),true,(17813/125000)⟩⟩, .regular ⟨.polynomial 36,[7, 110, 128, 116, 25],⟨areaIndex (1,4,8),true,(28821/200000)⟩⟩,
   .regular ⟨.polynomial 37,[8, 133, 5, 17, 130, 20, 92],⟨areaIndex (0,2,7),true,(105001/1000000)⟩⟩, .regular ⟨.polynomial 12,[106, 144, 124, 14, 1, 134, 10],⟨areaIndex (1,4,7),true,(136799/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[131, 24, 112, 25, 4, 120, 94],⟨areaIndex (2,3,7),true,(14649/125000)⟩⟩, .regular ⟨.polynomial 39,[11, 111, 8, 130, 133, 114, 95],⟨areaIndex (2,3,8),true,(158049/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[5, 98, 107],⟨areaIndex (0,8,9),false,(644633/1000000)⟩⟩, .regular ⟨.polynomial 20,[5, 97, 108],⟨areaIndex (1,8,9),false,(1643/2500)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,8,9),false,(1643/2500)⟩, ⟨areaIndex (0,8,9),false,(644633/1000000)⟩, ⟨areaIndex (2,3,8),true,(158049/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(14649/125000)⟩, ⟨areaIndex (1,4,7),true,(136799/1000000)⟩, ⟨areaIndex (0,2,7),true,(105001/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(28821/200000)⟩, ⟨areaIndex (0,4,8),true,(17813/125000)⟩, ⟨areaIndex (1,3,9),true,(1391/12500)⟩,
   ⟨areaIndex (1,2,3),true,(1762/15625)⟩, ⟨areaIndex (0,5,9),true,(67273/500000)⟩, ⟨areaIndex (2,4,9),true,(71739/200000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.support 40 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [13, 24] ⟨areaIndex (1,2,3),true,(59103/500000)⟩, .regular ⟨.polynomial 26,[13],⟨areaIndex (2,3,4),false,(673671/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[108, 5, 148, 7, 146, 14, 121],⟨areaIndex (4,5,7),true,(140803/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[62, 123, 25, 8, 20, 129, 117],⟨areaIndex (3,7,9),true,(120929/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[5, 112, 143, 26, 158, 17, 140],⟨areaIndex (1,2,7),true,(124223/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[104, 123, 9, 139, 141, 131, 16],⟨areaIndex (2,7,9),true,(120629/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[105, 123, 12, 139, 142, 132, 17],⟨areaIndex (2,8,9),true,(175889/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,2, true⟩,[105, 116, 81, 13, 161, 112, 110],⟨areaIndex (0,2,8),false,(353849/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,9, true⟩,[106, 117, 82, 14, 157, 108],⟨areaIndex (0,8,9),false,(79591/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,0,4, true⟩,[9, 117, 95, 138, 161, 16, 28],⟨areaIndex (0,4,7),true,(98539/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,0,5, true⟩,[10, 118, 96, 139, 161, 30, 20],⟨areaIndex (0,5,7),true,(50031/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[9, 128, 134, 13, 10, 110],⟨areaIndex (1,3,8),false,(63107/100000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,3,8),false,(63107/100000)⟩, ⟨areaIndex (0,5,7),true,(50031/500000)⟩, ⟨areaIndex (0,4,7),true,(98539/500000)⟩,
   ⟨areaIndex (0,8,9),false,(79591/125000)⟩, ⟨areaIndex (0,2,8),false,(353849/500000)⟩, ⟨areaIndex (2,8,9),true,(175889/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(120629/1000000)⟩, ⟨areaIndex (1,2,7),true,(124223/1000000)⟩, ⟨areaIndex (3,7,9),true,(120929/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(140803/1000000)⟩, ⟨areaIndex (2,3,4),false,(673671/1000000)⟩, ⟨areaIndex (1,2,3),true,(59103/500000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[82, 83, 133, 15, 166, 30, 163],⟨areaIndex (0,1,7),true,(24097/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[109, 126, 128, 130, 159, 3, 2],⟨areaIndex (0,7,8),true,(110697/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,7,9), 8,0,5, true⟩,[30, 122, 123, 125, 158, 3, 24],⟨areaIndex (0,5,8),true,(25161/250000)⟩⟩, .regular ⟨.polynomial 27,[1, 126],⟨areaIndex (0,4,9),true,(710547/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[3, 162, 150],⟨areaIndex (0,1,3),true,(61297/200000)⟩⟩, .regular ⟨.polynomial 29,[163, 156, 13],⟨areaIndex (0,3,9),true,(306929/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[118, 8, 157],⟨areaIndex (4,7,9),false,(590059/1000000)⟩⟩, .regular ⟨.polynomial 30,[14, 23, 143],⟨areaIndex (1,2,4),true,(177011/500000)⟩⟩,
   .regular ⟨.polynomial 31,[15, 149, 140],⟨areaIndex (1,2,8),true,(310223/1000000)⟩⟩, .regular ⟨.polynomial 32,[145, 142, 18],⟨areaIndex (2,4,5),true,(326803/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[145, 15, 131],⟨areaIndex (2,4,9),true,(361889/1000000)⟩⟩, .regular ⟨.polynomial 3,[174, 7, 172, 167, 130],⟨areaIndex (0,5,9),true,(67293/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(67293/500000)⟩, ⟨areaIndex (2,4,9),true,(361889/1000000)⟩, ⟨areaIndex (2,4,5),true,(326803/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(310223/1000000)⟩, ⟨areaIndex (1,2,4),true,(177011/500000)⟩, ⟨areaIndex (4,7,9),false,(590059/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(306929/1000000)⟩, ⟨areaIndex (0,1,3),true,(61297/200000)⟩, ⟨areaIndex (0,4,9),true,(710547/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(25161/250000)⟩, ⟨areaIndex (0,7,8),true,(110697/1000000)⟩, ⟨areaIndex (0,1,7),true,(24097/200000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 34,[23, 140, 159, 150, 22],⟨areaIndex (1,3,9),true,(28031/250000)⟩⟩, .regular ⟨.polynomial 35,[15, 134, 9, 136, 6],⟨areaIndex (0,4,8),true,(35763/250000)⟩⟩,
   .regular ⟨.polynomial 36,[6, 143, 161, 149, 24],⟨areaIndex (1,4,8),true,(72339/500000)⟩⟩, .regular ⟨.polynomial 37,[7, 166, 4, 14, 163, 17, 125],⟨areaIndex (0,2,7),true,(21213/200000)⟩⟩,
   .regular ⟨.polynomial 12,[139, 177, 157, 12, 1, 167, 19],⟨areaIndex (1,4,7),true,(34761/250000)⟩⟩, .regular ⟨.polynomial 38,[164, 23, 145, 24, 4, 153, 127],⟨areaIndex (2,3,7),true,(29547/250000)⟩⟩,
   .regular ⟨.polynomial 39,[10, 144, 7, 163, 166, 147, 128],⟨areaIndex (2,3,8),true,(79693/500000)⟩⟩, .regular ⟨.polynomial 20,[4, 129, 140],⟨areaIndex (1,8,9),false,(656627/1000000)⟩⟩,
   .support 40 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [11, 20] ⟨areaIndex (1,2,3),true,(29713/250000)⟩, .regular ⟨.polynomial 26,[11],⟨areaIndex (2,3,4),false,(673197/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[140, 4, 180, 6, 178, 12, 153],⟨areaIndex (4,5,7),true,(35271/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[27, 155, 21, 7, 17, 161, 149],⟨areaIndex (3,7,9),true,(15139/125000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(15139/125000)⟩, ⟨areaIndex (4,5,7),true,(35271/250000)⟩, ⟨areaIndex (2,3,4),false,(673197/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(29713/250000)⟩, ⟨areaIndex (1,8,9),false,(656627/1000000)⟩, ⟨areaIndex (2,3,8),true,(79693/500000)⟩,
   ⟨areaIndex (2,3,7),true,(29547/250000)⟩, ⟨areaIndex (1,4,7),true,(34761/250000)⟩, ⟨areaIndex (0,2,7),true,(21213/200000)⟩,
   ⟨areaIndex (1,4,8),true,(72339/500000)⟩, ⟨areaIndex (0,4,8),true,(35763/250000)⟩, ⟨areaIndex (1,3,9),true,(28031/250000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[27, 144, 175, 22, 190, 15, 172],⟨areaIndex (1,2,7),true,(124727/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[136, 155, 8, 171, 173, 163, 14],⟨areaIndex (2,7,9),true,(60481/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[137, 155, 11, 171, 174, 164, 15],⟨areaIndex (2,8,9),true,(88443/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,2, true⟩,[137, 148, 113, 12, 193, 144, 142],⟨areaIndex (0,2,8),false,(141507/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,9, true⟩,[138, 149, 114, 13, 189, 140],⟨areaIndex (0,8,9),false,(159041/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,0,4, true⟩,[9, 149, 127, 170, 193, 15, 25],⟨areaIndex (0,4,7),true,(98639/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,0,5, true⟩,[10, 150, 128, 171, 193, 27, 18],⟨areaIndex (0,5,7),true,(1001/10000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[9, 160, 166, 12, 10, 142],⟨areaIndex (1,3,8),false,(157699/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[114, 115, 165, 14, 198, 27, 195],⟨areaIndex (0,1,7),true,(15067/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[141, 158, 160, 162, 191, 3, 2],⟨areaIndex (0,7,8),true,(22147/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,7,9), 8,0,5, true⟩,[27, 154, 155, 157, 190, 3, 22],⟨areaIndex (0,5,8),true,(100673/1000000)⟩⟩, .regular ⟨.polynomial 27,[1, 158],⟨areaIndex (0,4,9),true,(142117/200000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(142117/200000)⟩, ⟨areaIndex (0,5,8),true,(100673/1000000)⟩, ⟨areaIndex (0,7,8),true,(22147/200000)⟩,
   ⟨areaIndex (0,1,7),true,(15067/125000)⟩, ⟨areaIndex (1,3,8),false,(157699/250000)⟩, ⟨areaIndex (0,5,7),true,(1001/10000)⟩,
   ⟨areaIndex (0,4,7),true,(98639/500000)⟩, ⟨areaIndex (0,8,9),false,(159041/250000)⟩, ⟨areaIndex (0,2,8),false,(141507/200000)⟩,
   ⟨areaIndex (2,8,9),true,(88443/500000)⟩, ⟨areaIndex (2,7,9),true,(60481/500000)⟩, ⟨areaIndex (1,2,7),true,(124727/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 28,[3, 194, 182],⟨areaIndex (0,1,3),true,(38317/125000)⟩⟩, .regular ⟨.polynomial 29,[195, 188, 13],⟨areaIndex (0,3,9),true,(38389/125000)⟩⟩,
   .regular ⟨.polynomial 0,[150, 8, 189],⟨areaIndex (4,7,9),false,(589859/1000000)⟩⟩, .regular ⟨.polynomial 30,[14, 22, 175],⟨areaIndex (1,2,4),true,(356771/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[15, 181, 172],⟨areaIndex (1,2,8),true,(310727/1000000)⟩⟩, .regular ⟨.polynomial 32,[177, 174, 18],⟨areaIndex (2,4,5),true,(81771/250000)⟩⟩,
   .regular ⟨.polynomial 33,[177, 15, 163],⟨areaIndex (2,4,9),true,(181443/500000)⟩⟩, .regular ⟨.polynomial 3,[206, 7, 204, 199, 162],⟨areaIndex (0,5,9),true,(134593/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[23, 172, 191, 182, 22],⟨areaIndex (1,3,9),true,(28073/250000)⟩⟩, .regular ⟨.polynomial 35,[15, 166, 9, 168, 6],⟨areaIndex (0,4,8),true,(71569/500000)⟩⟩,
   .regular ⟨.polynomial 36,[6, 175, 193, 181, 24],⟨areaIndex (1,4,8),true,(3629/25000)⟩⟩, .regular ⟨.polynomial 37,[7, 198, 4, 14, 195, 17, 157],⟨areaIndex (0,2,7),true,(53263/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(53263/500000)⟩, ⟨areaIndex (1,4,8),true,(3629/25000)⟩, ⟨areaIndex (0,4,8),true,(71569/500000)⟩,
   ⟨areaIndex (1,3,9),true,(28073/250000)⟩, ⟨areaIndex (0,5,9),true,(134593/1000000)⟩, ⟨areaIndex (2,4,9),true,(181443/500000)⟩,
   ⟨areaIndex (2,4,5),true,(81771/250000)⟩, ⟨areaIndex (1,2,8),true,(310727/1000000)⟩, ⟨areaIndex (1,2,4),true,(356771/1000000)⟩,
   ⟨areaIndex (4,7,9),false,(589859/1000000)⟩, ⟨areaIndex (0,3,9),true,(38389/125000)⟩, ⟨areaIndex (0,1,3),true,(38317/125000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 12,[171, 209, 189, 12, 1, 199, 19],⟨areaIndex (1,4,7),true,(139243/1000000)⟩⟩, .regular ⟨.polynomial 38,[196, 23, 177, 24, 4, 185, 159],⟨areaIndex (2,3,7),true,(118517/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[10, 176, 7, 195, 198, 179, 160],⟨areaIndex (2,3,8),true,(159983/1000000)⟩⟩, .regular ⟨.polynomial 20,[4, 161, 172],⟨areaIndex (1,8,9),false,(131229/200000)⟩⟩,
   .support 40 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [11, 20] ⟨areaIndex (1,2,3),true,(14891/125000)⟩, .regular ⟨.polynomial 26,[11],⟨areaIndex (2,3,4),false,(168229/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[172, 4, 212, 6, 210, 12, 185],⟨areaIndex (4,5,7),true,(70607/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[27, 187, 21, 7, 17, 193, 181],⟨areaIndex (3,7,9),true,(121143/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[27, 176, 207, 22, 222, 15, 204],⟨areaIndex (1,2,7),true,(124829/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[168, 187, 8, 203, 205, 195, 14],⟨areaIndex (2,7,9),true,(24213/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[169, 187, 11, 203, 206, 196, 15],⟨areaIndex (2,8,9),true,(177197/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,2, true⟩,[169, 180, 145, 12, 225, 176, 174],⟨areaIndex (0,2,8),false,(353699/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,2,8),false,(353699/500000)⟩, ⟨areaIndex (2,8,9),true,(177197/1000000)⟩, ⟨areaIndex (2,7,9),true,(24213/200000)⟩,
   ⟨areaIndex (1,2,7),true,(124829/1000000)⟩, ⟨areaIndex (3,7,9),true,(121143/1000000)⟩, ⟨areaIndex (4,5,7),true,(70607/500000)⟩,
   ⟨areaIndex (2,3,4),false,(168229/250000)⟩, ⟨areaIndex (1,2,3),true,(14891/125000)⟩, ⟨areaIndex (1,8,9),false,(131229/200000)⟩,
   ⟨areaIndex (2,3,8),true,(159983/1000000)⟩, ⟨areaIndex (2,3,7),true,(118517/1000000)⟩, ⟨areaIndex (1,4,7),true,(139243/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,4), 8,0,9, true⟩,[170, 181, 146, 13, 221, 172],⟨areaIndex (0,8,9),false,(635689/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,0,4, true⟩,[9, 181, 159, 202, 225, 15, 25],⟨areaIndex (0,4,7),true,(39473/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,0,5, true⟩,[10, 182, 160, 203, 225, 27, 18],⟨areaIndex (0,5,7),true,(100111/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[9, 192, 198, 12, 10, 174],⟨areaIndex (1,3,8),false,(78831/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[146, 147, 197, 14, 230, 27, 227],⟨areaIndex (0,1,7),true,(120543/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[173, 190, 192, 194, 223, 3, 2],⟨areaIndex (0,7,8),true,(110751/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,7,9), 8,0,5, true⟩,[27, 186, 187, 189, 222, 3, 22],⟨areaIndex (0,5,8),true,(50339/500000)⟩⟩, .regular ⟨.polynomial 27,[1, 190],⟨areaIndex (0,4,9),true,(710601/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[3, 226, 214],⟨areaIndex (0,1,3),true,(306543/1000000)⟩⟩, .regular ⟨.polynomial 29,[227, 220, 13],⟨areaIndex (0,3,9),true,(307143/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[182, 8, 221],⟨areaIndex (4,7,9),false,(147443/250000)⟩⟩, .regular ⟨.polynomial 30,[14, 22, 207],⟨areaIndex (1,2,4),true,(22317/62500)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(22317/62500)⟩, ⟨areaIndex (4,7,9),false,(147443/250000)⟩, ⟨areaIndex (0,3,9),true,(307143/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(306543/1000000)⟩, ⟨areaIndex (0,4,9),true,(710601/1000000)⟩, ⟨areaIndex (0,5,8),true,(50339/500000)⟩,
   ⟨areaIndex (0,7,8),true,(110751/1000000)⟩, ⟨areaIndex (0,1,7),true,(120543/1000000)⟩, ⟨areaIndex (1,3,8),false,(78831/125000)⟩,
   ⟨areaIndex (0,5,7),true,(100111/1000000)⟩, ⟨areaIndex (0,4,7),true,(39473/200000)⟩, ⟨areaIndex (0,8,9),false,(635689/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 31,[15, 213, 204],⟨areaIndex (1,2,8),true,(310829/1000000)⟩⟩, .regular ⟨.polynomial 32,[209, 206, 18],⟨areaIndex (2,4,5),true,(163607/500000)⟩⟩,
   .regular ⟨.polynomial 33,[209, 15, 195],⟨areaIndex (2,4,9),true,(363197/1000000)⟩⟩, .regular ⟨.polynomial 3,[238, 7, 236, 231, 194],⟨areaIndex (0,5,9),true,(26919/200000)⟩⟩,
   .regular ⟨.polynomial 34,[23, 204, 223, 214, 22],⟨areaIndex (1,3,9),true,(112377/1000000)⟩⟩, .regular ⟨.polynomial 35,[15, 198, 9, 200, 6],⟨areaIndex (0,4,8),true,(5727/40000)⟩⟩,
   .regular ⟨.polynomial 36,[6, 207, 225, 213, 24],⟨areaIndex (1,4,8),true,(72631/500000)⟩⟩, .regular ⟨.polynomial 37,[7, 230, 4, 14, 227, 17, 189],⟨areaIndex (0,2,7),true,(106611/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[203, 241, 221, 12, 1, 231, 19],⟨areaIndex (1,4,7),true,(27873/200000)⟩⟩, .regular ⟨.polynomial 38,[228, 23, 209, 24, 4, 217, 191],⟨areaIndex (2,3,7),true,(14827/125000)⟩⟩,
   .regular ⟨.polynomial 39,[10, 208, 7, 227, 230, 211, 192],⟨areaIndex (2,3,8),true,(160111/1000000)⟩⟩, .regular ⟨.polynomial 20,[4, 193, 204],⟨areaIndex (1,8,9),false,(656043/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,8,9),false,(656043/1000000)⟩, ⟨areaIndex (2,3,8),true,(160111/1000000)⟩, ⟨areaIndex (2,3,7),true,(14827/125000)⟩,
   ⟨areaIndex (1,4,7),true,(27873/200000)⟩, ⟨areaIndex (0,2,7),true,(106611/1000000)⟩, ⟨areaIndex (1,4,8),true,(72631/500000)⟩,
   ⟨areaIndex (0,4,8),true,(5727/40000)⟩, ⟨areaIndex (1,3,9),true,(112377/1000000)⟩, ⟨areaIndex (0,5,9),true,(26919/200000)⟩,
   ⟨areaIndex (2,4,9),true,(363197/1000000)⟩, ⟨areaIndex (2,4,5),true,(163607/500000)⟩, ⟨areaIndex (1,2,8),true,(310829/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.support 40 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [11, 20] ⟨areaIndex (1,2,3),true,(29803/250000)⟩, .regular ⟨.polynomial 26,[11],⟨areaIndex (2,3,4),false,(336393/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[204, 4, 244, 6, 242, 12, 217],⟨areaIndex (4,5,7),true,(70623/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[27, 219, 21, 7, 17, 225, 213],⟨areaIndex (3,7,9),true,(1893/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[27, 208, 239, 22, 254, 15, 236],⟨areaIndex (1,2,7),true,(124867/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[200, 219, 8, 235, 237, 227, 14],⟨areaIndex (2,7,9),true,(60549/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[201, 219, 11, 235, 238, 228, 15],⟨areaIndex (2,8,9),true,(88647/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,2, true⟩,[201, 212, 177, 12, 257, 208, 206],⟨areaIndex (0,2,8),false,(70737/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,9, true⟩,[202, 213, 178, 13, 253, 204],⟨areaIndex (0,8,9),false,(635589/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,0,4, true⟩,[9, 213, 191, 234, 257, 15, 25],⟨areaIndex (0,4,7),true,(197387/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,0,5, true⟩,[10, 214, 192, 235, 257, 27, 18],⟨areaIndex (0,5,7),true,(100113/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[9, 224, 230, 12, 10, 206],⟨areaIndex (1,3,8),false,(126117/200000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,3,8),false,(126117/200000)⟩, ⟨areaIndex (0,5,7),true,(100113/1000000)⟩, ⟨areaIndex (0,4,7),true,(197387/1000000)⟩,
   ⟨areaIndex (0,8,9),false,(635589/1000000)⟩, ⟨areaIndex (0,2,8),false,(70737/100000)⟩, ⟨areaIndex (2,8,9),true,(88647/500000)⟩,
   ⟨areaIndex (2,7,9),true,(60549/500000)⟩, ⟨areaIndex (1,2,7),true,(124867/1000000)⟩, ⟨areaIndex (3,7,9),true,(1893/15625)⟩,
   ⟨areaIndex (4,5,7),true,(70623/500000)⟩, ⟨areaIndex (2,3,4),false,(336393/500000)⟩, ⟨areaIndex (1,2,3),true,(29803/250000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[178, 179, 229, 14, 262, 27, 259],⟨areaIndex (0,1,7),true,(3767/31250)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[205, 222, 224, 226, 255, 3, 2],⟨areaIndex (0,7,8),true,(55377/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,7,9), 8,0,5, true⟩,[27, 218, 219, 221, 254, 3, 22],⟨areaIndex (0,5,8),true,(2517/25000)⟩⟩, .regular ⟨.polynomial 27,[1, 222],⟨areaIndex (0,4,9),true,(177651/250000)⟩⟩,
   .regular ⟨.polynomial 29,[258, 251, 12],⟨areaIndex (0,3,9),true,(19197/62500)⟩⟩, .regular ⟨.polynomial 0,[213, 7, 252],⟨areaIndex (4,7,9),false,(2359/4000)⟩⟩,
   .regular ⟨.polynomial 30,[13, 21, 238],⟨areaIndex (1,2,4),true,(22327/62500)⟩⟩, .regular ⟨.polynomial 31,[14, 244, 235],⟨areaIndex (1,2,8),true,(310867/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[240, 237, 17],⟨areaIndex (2,4,5),true,(163623/500000)⟩⟩, .regular ⟨.polynomial 33,[240, 14, 226],⟨areaIndex (2,4,9),true,(181647/500000)⟩⟩,
   .regular ⟨.polynomial 3,[269, 6, 267, 262, 225],⟨areaIndex (0,5,9),true,(33649/250000)⟩⟩, .regular ⟨.polynomial 34,[22, 235, 254, 245, 21],⟨areaIndex (1,3,9),true,(112411/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(112411/1000000)⟩, ⟨areaIndex (0,5,9),true,(33649/250000)⟩, ⟨areaIndex (2,4,9),true,(181647/500000)⟩,
   ⟨areaIndex (2,4,5),true,(163623/500000)⟩, ⟨areaIndex (1,2,8),true,(310867/1000000)⟩, ⟨areaIndex (1,2,4),true,(22327/62500)⟩,
   ⟨areaIndex (4,7,9),false,(2359/4000)⟩, ⟨areaIndex (0,3,9),true,(19197/62500)⟩, ⟨areaIndex (0,4,9),true,(177651/250000)⟩,
   ⟨areaIndex (0,5,8),true,(2517/25000)⟩, ⟨areaIndex (0,7,8),true,(55377/500000)⟩, ⟨areaIndex (0,1,7),true,(3767/31250)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 35,[14, 229, 8, 231, 6],⟨areaIndex (0,4,8),true,(8949/62500)⟩⟩, .regular ⟨.polynomial 36,[6, 238, 256, 244, 23],⟨areaIndex (1,4,8),true,(145313/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[7, 261, 4, 13, 258, 16, 220],⟨areaIndex (0,2,7),true,(26661/250000)⟩⟩, .regular ⟨.polynomial 12,[234, 272, 252, 11, 1, 262, 18],⟨areaIndex (1,4,7),true,(27879/200000)⟩⟩,
   .regular ⟨.polynomial 38,[259, 22, 240, 23, 4, 248, 222],⟨areaIndex (2,3,7),true,(118649/1000000)⟩⟩, .regular ⟨.polynomial 20,[3, 223, 234],⟨areaIndex (1,8,9),false,(81999/125000)⟩⟩,
   .support 40 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [10, 18] ⟨areaIndex (1,2,3),true,(59623/500000)⟩, .regular ⟨.polynomial 26,[10],⟨areaIndex (2,3,4),false,(336377/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[234, 3, 274, 5, 272, 11, 247],⟨areaIndex (4,5,7),true,(141257/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[25, 249, 19, 6, 16, 255, 243],⟨areaIndex (3,7,9),true,(24231/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[25, 238, 269, 20, 284, 14, 266],⟨areaIndex (1,2,7),true,(62439/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[230, 249, 7, 265, 267, 257, 13],⟨areaIndex (2,7,9),true,(30277/250000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(30277/250000)⟩, ⟨areaIndex (1,2,7),true,(62439/500000)⟩, ⟨areaIndex (3,7,9),true,(24231/200000)⟩,
   ⟨areaIndex (4,5,7),true,(141257/1000000)⟩, ⟨areaIndex (2,3,4),false,(336377/500000)⟩, ⟨areaIndex (1,2,3),true,(59623/500000)⟩,
   ⟨areaIndex (1,8,9),false,(81999/125000)⟩, ⟨areaIndex (2,3,7),true,(118649/1000000)⟩, ⟨areaIndex (1,4,7),true,(27879/200000)⟩,
   ⟨areaIndex (0,2,7),true,(26661/250000)⟩, ⟨areaIndex (1,4,8),true,(145313/1000000)⟩, ⟨areaIndex (0,4,8),true,(8949/62500)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[231, 249, 10, 265, 268, 258, 14],⟨areaIndex (2,8,9),true,(44331/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,2, true⟩,[231, 242, 207, 11, 287, 238, 236],⟨areaIndex (0,2,8),false,(141471/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,9, true⟩,[232, 243, 208, 12, 283, 234],⟨areaIndex (0,8,9),false,(635539/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,0,4, true⟩,[9, 243, 221, 264, 287, 14, 23],⟨areaIndex (0,4,7),true,(49349/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,0,5, true⟩,[10, 244, 222, 265, 287, 25, 17],⟨areaIndex (0,5,7),true,(50057/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[233, 250, 252, 254, 283, 1, 0],⟨areaIndex (0,7,8),true,(27689/250000)⟩⟩,
   .regular ⟨.polynomial 27,[0, 249],⟨areaIndex (0,4,9),true,(355303/500000)⟩⟩, .regular ⟨.polynomial 29,[285, 278, 9],⟨areaIndex (0,3,9),true,(61431/200000)⟩⟩,
   .regular ⟨.polynomial 30,[9, 16, 264],⟨areaIndex (1,2,4),true,(357273/1000000)⟩⟩, .regular ⟨.polynomial 31,[10, 270, 261],⟨areaIndex (1,2,8),true,(155439/500000)⟩⟩,
   .regular ⟨.polynomial 32,[266, 263, 13],⟨areaIndex (2,4,5),true,(327257/1000000)⟩⟩, .regular ⟨.polynomial 33,[266, 10, 252],⟨areaIndex (2,4,9),true,(90831/250000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(90831/250000)⟩, ⟨areaIndex (2,4,5),true,(327257/1000000)⟩, ⟨areaIndex (1,2,8),true,(155439/500000)⟩,
   ⟨areaIndex (1,2,4),true,(357273/1000000)⟩, ⟨areaIndex (0,3,9),true,(61431/200000)⟩, ⟨areaIndex (0,4,9),true,(355303/500000)⟩,
   ⟨areaIndex (0,7,8),true,(27689/250000)⟩, ⟨areaIndex (0,5,7),true,(50057/500000)⟩, ⟨areaIndex (0,4,7),true,(49349/250000)⟩,
   ⟨areaIndex (0,8,9),false,(635539/1000000)⟩, ⟨areaIndex (0,2,8),false,(141471/200000)⟩, ⟨areaIndex (2,8,9),true,(44331/250000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 34,[17, 260, 279, 270, 16],⟨areaIndex (1,3,9),true,(112421/1000000)⟩⟩, .regular ⟨.polynomial 36,[4, 262, 280, 268, 17],⟨areaIndex (1,4,8),true,(5813/40000)⟩⟩,
   .regular ⟨.polynomial 37,[5, 285, 2, 37, 282, 10, 244],⟨areaIndex (0,2,7),true,(106653/1000000)⟩⟩, .regular ⟨.polynomial 12,[258, 296, 276, 8, 1, 286, 12],⟨areaIndex (1,4,7),true,(8713/62500)⟩⟩,
   .regular ⟨.polynomial 38,[283, 16, 264, 17, 3, 272, 246],⟨areaIndex (2,3,7),true,(118659/1000000)⟩⟩, .regular ⟨.polynomial 26,[6],⟨areaIndex (2,3,4),false,(672743/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[256, 1, 296, 3, 294, 7, 269],⟨areaIndex (4,5,7),true,(7063/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[17, 271, 13, 4, 11, 277, 265],⟨areaIndex (3,7,9),true,(30289/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[17, 260, 291, 14, 306, 10, 288],⟨areaIndex (1,2,7),true,(62441/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[252, 270, 7, 286, 289, 279, 9],⟨areaIndex (2,8,9),true,(88667/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,9, true⟩,[252, 263, 228, 8, 303, 254],⟨areaIndex (0,8,9),false,(635527/1000000)⟩⟩, .regular ⟨.polynomial 29,[301, 294, 3],⟨areaIndex (0,3,9),true,(76789/250000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(76789/250000)⟩, ⟨areaIndex (0,8,9),false,(635527/1000000)⟩, ⟨areaIndex (2,8,9),true,(88667/500000)⟩,
   ⟨areaIndex (1,2,7),true,(62441/500000)⟩, ⟨areaIndex (3,7,9),true,(30289/250000)⟩, ⟨areaIndex (4,5,7),true,(7063/50000)⟩,
   ⟨areaIndex (2,3,4),false,(672743/1000000)⟩, ⟨areaIndex (2,3,7),true,(118659/1000000)⟩, ⟨areaIndex (1,4,7),true,(8713/62500)⟩,
   ⟨areaIndex (0,2,7),true,(106653/1000000)⟩, ⟨areaIndex (1,4,8),true,(5813/40000)⟩, ⟨areaIndex (1,3,9),true,(112421/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 30,[3, 8, 280],⟨areaIndex (1,2,4),true,(35729/100000)⟩⟩, .regular ⟨.polynomial 31,[4, 286, 277],⟨areaIndex (1,2,8),true,(155441/500000)⟩⟩,
   .regular ⟨.polynomial 32,[282, 279, 7],⟨areaIndex (2,4,5),true,(16363/50000)⟩⟩, .regular ⟨.polynomial 33,[282, 5, 268],⟨areaIndex (2,4,9),true,(181667/500000)⟩⟩,
   .regular ⟨.polynomial 36,[3, 277, 295, 283, 10],⟨areaIndex (1,4,8),true,(14533/100000)⟩⟩, .regular ⟨.polynomial 12,[272, 310, 290, 22, 0, 300, 6],⟨areaIndex (1,4,7),true,(139411/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[5, 276, 2, 295, 298, 279, 260],⟨areaIndex (2,3,8),true,(160177/1000000)⟩⟩, .regular ⟨.polynomial 41,[10, 1, 287],⟨areaIndex (1,2,4),true,(357293/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[5],⟨areaIndex (2,3,4),false,(33637/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[10, 273, 304, 27, 319, 7, 301],⟨areaIndex (1,2,7),true,(124883/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,9, true⟩,[264, 275, 240, 5, 315, 266],⟨areaIndex (0,8,9),false,(317761/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,4, true⟩,[2, 284, 290, 4, 3, 302],⟨areaIndex (1,4,8),true,(145331/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(145331/1000000)⟩, ⟨areaIndex (0,8,9),false,(317761/500000)⟩, ⟨areaIndex (1,2,7),true,(124883/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(33637/50000)⟩, ⟨areaIndex (1,2,4),true,(357293/1000000)⟩, ⟨areaIndex (2,3,8),true,(160177/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(139411/1000000)⟩, ⟨areaIndex (1,4,8),true,(14533/100000)⟩, ⟨areaIndex (2,4,9),true,(181667/500000)⟩,
   ⟨areaIndex (2,4,5),true,(16363/50000)⟩, ⟨areaIndex (1,2,8),true,(155441/500000)⟩, ⟨areaIndex (1,2,4),true,(35729/100000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 12,[279, 317, 297, 29, 0, 307, 1],⟨areaIndex (1,4,7),true,(34853/250000)⟩⟩, .regular ⟨.polynomial 41,[3, 0, 293],⟨areaIndex (1,2,4),true,(71459/200000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(71459/200000)⟩, ⟨areaIndex (1,4,7),true,(34853/250000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(76789/250000)⟩, ⟨areaIndex (0,4,9),true,(355303/500000)⟩, ⟨areaIndex (1,2,4),true,(71459/200000)⟩,
   ⟨areaIndex (1,4,7),true,(34853/250000)⟩, ⟨areaIndex (1,4,8),true,(145331/1000000)⟩]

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
  have hsub : exported.all (state22.contains) = true := by decide +kernel
  intro e he
  exact hb23 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpppmmmpStage1
