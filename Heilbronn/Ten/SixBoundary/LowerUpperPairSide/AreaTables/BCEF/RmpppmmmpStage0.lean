module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_EF/rmpppmmmp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpppmmmpStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(837971/1000000)), ((21139/200000),(57397/100000)), ((206651/500000),(881577/1000000)), ((83193/200000),(907/1000)), ((21139/200000),(293619/500000)), ((83193/200000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((11329/50000),(7533/10000)), ((119863/1000000),(667273/1000000)), ((30113/125000),(907/1000)), ((35959/100000),(907/1000)), ((593371/1000000),(1)), ((119863/1000000),(374243/500000))]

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
  [⟨areaIndex (3,4,5),false,(116807/200000)⟩, ⟨areaIndex (2,4,9),false,(408468766501/500000000000)⟩, ⟨areaIndex (1,4,9),false,(178861/200000)⟩,
   ⟨areaIndex (1,3,4),false,(178861/200000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩,
   ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,3,4),false,(84884049911/100000000000)⟩, ⟨areaIndex (0,2,9),false,(347/500)⟩,
   ⟨areaIndex (0,2,8),false,(820894075733/1000000000000)⟩, ⟨areaIndex (0,2,4),false,(846296644443/1000000000000)⟩, ⟨areaIndex (0,1,4),false,(146272049807/250000000000)⟩,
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
   ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(279/1000)⟩, ⟨areaIndex (0,1,9),true,(93/1000)⟩,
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
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (408468766501/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (387941/500000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[2, 11]), ((-1),[0, 2]), ((1),[0, 10])] (820894075733/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (146272049807/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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

def relation4 : Relation := .plucker ⟨1,0,2,4,9⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨1,2,3,4,9⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨4,0,2,8,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨4,1,2,8,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨7,0,3,4,9⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨9,0,1,4,7⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 0 7 3 4 5 9

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 0 9 1 4 7 8

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 1 8 0 4 7 9

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 3 5 2 4 8 9

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 4 9 1 2 3 8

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
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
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
  [.regular ⟨.polynomial 0,[5, 43, 14],⟨areaIndex (0,4,7),false,(508137/1000000)⟩⟩, .regular ⟨.polynomial 1,[6, 48, 14],⟨areaIndex (0,8,9),false,(694137/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[4, 37, 15],⟨areaIndex (1,8,9),false,(141661/200000)⟩⟩, .regular ⟨.polynomial 3,[58, 49, 56, 51, 14],⟨areaIndex (0,5,9),true,(125093/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[62, 38, 60, 44, 8],⟨areaIndex (0,1,9),true,(47927/500000)⟩⟩, .regular ⟨.polynomial 5,[47, 41, 45, 44, 7],⟨areaIndex (1,2,3),true,(101183/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[58, 19, 52, 33, 7],⟨areaIndex (0,4,8),true,(55383/500000)⟩⟩, .regular ⟨.polynomial 7,[49, 20, 41, 34, 8],⟨areaIndex (1,4,8),true,(55383/500000)⟩⟩,
   .regular ⟨.polynomial 8,[58, 22, 51, 30, 7],⟨areaIndex (3,7,9),true,(51063/500000)⟩⟩, .regular ⟨.polynomial 9,[4, 23, 52, 43, 14],⟨areaIndex (1,7,9),true,(103717/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[33, 53, 26, 60, 30, 55, 9],⟨areaIndex (3,5,9),true,(119147/1000000)⟩⟩, .regular ⟨.polynomial 11,[26, 6, 44, 57, 3, 54, 9],⟨areaIndex (1,4,7),true,(15083/125000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(15083/125000)⟩, ⟨areaIndex (3,5,9),true,(119147/1000000)⟩, ⟨areaIndex (1,7,9),true,(103717/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(51063/500000)⟩, ⟨areaIndex (1,4,8),true,(55383/500000)⟩, ⟨areaIndex (0,4,8),true,(55383/500000)⟩,
   ⟨areaIndex (1,2,3),true,(101183/1000000)⟩, ⟨areaIndex (0,1,9),true,(47927/500000)⟩, ⟨areaIndex (0,5,9),true,(125093/1000000)⟩,
   ⟨areaIndex (1,8,9),false,(141661/200000)⟩, ⟨areaIndex (0,8,9),false,(694137/1000000)⟩, ⟨areaIndex (0,4,7),false,(508137/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[26, 66, 55, 4, 58, 45, 9],⟨areaIndex (0,4,7),true,(142297/1000000)⟩⟩, .regular ⟨.polynomial 13,[40, 2, 26, 45, 39, 32, 13],⟨areaIndex (2,8,9),true,(32409/250000)⟩⟩,
   .regular ⟨.polynomial 14,[8, 27, 51, 40, 55, 34, 16],⟨areaIndex (2,3,8),true,(7911/62500)⟩⟩, .regular ⟨.polynomial 15,[35, 59, 61, 34, 64, 32, 22],⟨areaIndex (5,8,9),true,(14599/125000)⟩⟩,
   .regular ⟨.polynomial 16,[72, 28, 62, 49, 11, 31, 18],⟨areaIndex (0,7,8),true,(93129/1000000)⟩⟩, .regular ⟨.polynomial 17,[67, 60, 8],⟨areaIndex (0,3,9),true,(144063/500000)⟩⟩,
   .regular ⟨.polynomial 18,[5, 23, 61],⟨areaIndex (4,7,9),false,(16121/25000)⟩⟩, .regular ⟨.polynomial 19,[12, 24, 32],⟨areaIndex (0,8,9),false,(676371/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[12, 22, 33],⟨areaIndex (1,8,9),false,(690539/1000000)⟩⟩, .regular ⟨.polynomial 21,[54, 11, 33],⟨areaIndex (1,8,9),true,(289717/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[49, 8, 35],⟨areaIndex (2,4,9),true,(78909/250000)⟩⟩, .regular ⟨.polynomial 23,[40, 36, 7],⟨areaIndex (4,5,9),true,(37849/125000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(37849/125000)⟩, ⟨areaIndex (2,4,9),true,(78909/250000)⟩, ⟨areaIndex (1,8,9),true,(289717/1000000)⟩,
   ⟨areaIndex (1,8,9),false,(690539/1000000)⟩, ⟨areaIndex (0,8,9),false,(676371/1000000)⟩, ⟨areaIndex (4,7,9),false,(16121/25000)⟩,
   ⟨areaIndex (0,3,9),true,(144063/500000)⟩, ⟨areaIndex (0,7,8),true,(93129/1000000)⟩, ⟨areaIndex (5,8,9),true,(14599/125000)⟩,
   ⟨areaIndex (2,3,8),true,(7911/62500)⟩, ⟨areaIndex (2,8,9),true,(32409/250000)⟩, ⟨areaIndex (0,4,7),true,(142297/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.support 24 ⟨areaIndex (3,4,7), areaIndex (3,4,5), areaIndex (3,5,7), (1023/1000)⟩ [46, 24] ⟨areaIndex (3,5,7),true,(119717/1000000)⟩, .regular ⟨.polynomial 25,[48],⟨areaIndex (2,3,5),false,(721/1000)⟩⟩,
   .regular ⟨.polynomial 26,[55],⟨areaIndex (2,3,4),false,(721/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[36, 51, 10, 78, 9, 57, 45],⟨areaIndex (3,7,9),true,(57553/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,4,5, false⟩,[34, 0, 71, 78, 76, 51, 4],⟨areaIndex (4,5,7),true,(69881/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[9, 41, 72, 12, 87, 70, 69],⟨areaIndex (1,2,7),true,(59287/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[33, 52, 18, 68, 70, 60, 7],⟨areaIndex (2,7,9),true,(14519/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[34, 52, 23, 68, 71, 61, 8],⟨areaIndex (2,8,9),true,(20307/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,2, true⟩,[34, 45, 10, 24, 90, 42, 40],⟨areaIndex (0,2,8),false,(145951/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,5, true⟩,[35, 46, 11, 25, 88, 81, 29],⟨areaIndex (0,5,8),true,(48487/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,0,4, true⟩,[13, 46, 24, 67, 90, 27, 80],⟨areaIndex (0,4,7),true,(23211/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,0,5, true⟩,[14, 47, 25, 68, 90, 1, 31],⟨areaIndex (0,5,7),true,(97919/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(97919/1000000)⟩, ⟨areaIndex (0,4,7),true,(23211/125000)⟩, ⟨areaIndex (0,5,8),true,(48487/500000)⟩,
   ⟨areaIndex (0,2,8),false,(145951/200000)⟩, ⟨areaIndex (2,8,9),true,(20307/125000)⟩, ⟨areaIndex (2,7,9),true,(14519/125000)⟩,
   ⟨areaIndex (1,2,7),true,(59287/500000)⟩, ⟨areaIndex (4,5,7),true,(69881/500000)⟩, ⟨areaIndex (3,7,9),true,(57553/500000)⟩,
   ⟨areaIndex (2,3,4),false,(721/1000)⟩, ⟨areaIndex (2,3,5),false,(721/1000)⟩, ⟨areaIndex (3,5,7),true,(119717/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[9, 57, 63, 21, 30, 39],⟨areaIndex (1,3,8),false,(325273/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[11, 12, 62, 68, 95, 94, 92],⟨areaIndex (0,1,7),true,(116991/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[38, 55, 57, 59, 88, 3, 2],⟨areaIndex (0,7,8),true,(54271/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,0,4, true⟩,[20, 51, 52, 54, 4, 85],⟨areaIndex (0,4,8),true,(12687/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,7,9), 8,0,5, true⟩,[21, 52, 53, 55, 88, 4, 36],⟨areaIndex (0,5,8),true,(98337/1000000)⟩⟩, .regular ⟨.polynomial 27,[2, 56],⟨areaIndex (0,4,9),true,(88549/125000)⟩⟩,
   .regular ⟨.polynomial 28,[4, 92, 80],⟨areaIndex (0,1,3),true,(302991/1000000)⟩⟩, .regular ⟨.polynomial 29,[93, 86, 15],⟨areaIndex (0,3,9),true,(150553/500000)⟩⟩,
   .regular ⟨.polynomial 0,[49, 9, 87],⟨areaIndex (4,7,9),false,(601449/1000000)⟩⟩, .regular ⟨.polynomial 1,[50, 5, 58],⟨areaIndex (0,8,9),false,(660267/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[16, 34, 74],⟨areaIndex (1,2,4),true,(166119/500000)⟩⟩, .regular ⟨.polynomial 31,[17, 80, 71],⟨areaIndex (1,2,8),true,(152287/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(152287/500000)⟩, ⟨areaIndex (1,2,4),true,(166119/500000)⟩, ⟨areaIndex (0,8,9),false,(660267/1000000)⟩,
   ⟨areaIndex (4,7,9),false,(601449/1000000)⟩, ⟨areaIndex (0,3,9),true,(150553/500000)⟩, ⟨areaIndex (0,1,3),true,(302991/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(88549/125000)⟩, ⟨areaIndex (0,5,8),true,(98337/1000000)⟩, ⟨areaIndex (0,4,8),true,(12687/100000)⟩,
   ⟨areaIndex (0,7,8),true,(54271/500000)⟩, ⟨areaIndex (0,1,7),true,(116991/1000000)⟩, ⟨areaIndex (1,3,8),false,(325273/500000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 32,[76, 73, 19],⟨areaIndex (2,4,5),true,(162881/500000)⟩⟩, .regular ⟨.polynomial 33,[76, 17, 62],⟨areaIndex (2,4,9),true,(43557/125000)⟩⟩,
   .regular ⟨.polynomial 3,[105, 8, 45, 98, 61],⟨areaIndex (0,5,9),true,(25567/200000)⟩⟩, .regular ⟨.polynomial 5,[4, 87, 91, 90, 53],⟨areaIndex (1,2,3),true,(106719/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[0, 72, 91, 82, 25],⟨areaIndex (1,3,9),true,(51641/500000)⟩⟩, .regular ⟨.polynomial 35,[18, 66, 11, 68, 8],⟨areaIndex (0,4,8),true,(17281/125000)⟩⟩,
   .regular ⟨.polynomial 36,[7, 75, 93, 81, 27],⟨areaIndex (1,4,8),true,(132371/1000000)⟩⟩, .regular ⟨.polynomial 37,[8, 98, 5, 17, 95, 20, 57],⟨areaIndex (0,2,7),true,(24861/250000)⟩⟩,
   .regular ⟨.polynomial 11,[71, 51, 89, 14, 1, 99, 10],⟨areaIndex (1,4,7),true,(32981/250000)⟩⟩, .regular ⟨.polynomial 38,[96, 26, 77, 27, 4, 85, 59],⟨areaIndex (2,3,7),true,(113207/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[11, 76, 8, 95, 98, 79, 60],⟨areaIndex (2,3,8),true,(15293/100000)⟩⟩, .regular ⟨.polynomial 15,[79, 18, 17, 78, 15, 76, 66],⟨areaIndex (5,8,9),true,(971/8000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(971/8000)⟩, ⟨areaIndex (2,3,8),true,(15293/100000)⟩, ⟨areaIndex (2,3,7),true,(113207/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(32981/250000)⟩, ⟨areaIndex (0,2,7),true,(24861/250000)⟩, ⟨areaIndex (1,4,8),true,(132371/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(17281/125000)⟩, ⟨areaIndex (1,3,9),true,(51641/500000)⟩, ⟨areaIndex (1,2,3),true,(106719/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(25567/200000)⟩, ⟨areaIndex (2,4,9),true,(43557/125000)⟩, ⟨areaIndex (2,4,5),true,(162881/500000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 19,[6, 65, 73],⟨areaIndex (0,8,9),false,(648889/1000000)⟩⟩, .regular ⟨.polynomial 20,[6, 63, 74],⟨areaIndex (1,8,9),false,(334467/500000)⟩⟩,
   .regular ⟨.polynomial 23,[79, 75, 2],⟨areaIndex (4,5,9),true,(2459/8000)⟩⟩, .support 40 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [15, 26] ⟨areaIndex (1,2,3),true,(110889/1000000)⟩,
   .regular ⟨.polynomial 26,[15],⟨areaIndex (2,3,4),false,(337119/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[32, 89, 26, 9, 21, 95, 83],⟨areaIndex (3,7,9),true,(119521/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,4,5, false⟩,[72, 0, 109, 116, 114, 89, 3],⟨areaIndex (4,5,7),true,(8769/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[6, 79, 110, 28, 125, 19, 107],⟨areaIndex (1,2,7),true,(123323/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[71, 90, 11, 106, 108, 98, 18],⟨areaIndex (2,7,9),true,(23913/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[72, 90, 14, 106, 109, 99, 19],⟨areaIndex (2,8,9),true,(34539/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,2, true⟩,[72, 83, 48, 15, 128, 80, 78],⟨areaIndex (0,2,8),false,(181519/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,0,4, true⟩,[9, 83, 61, 104, 127, 17, 29],⟨areaIndex (0,4,7),true,(194533/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(194533/1000000)⟩, ⟨areaIndex (0,2,8),false,(181519/250000)⟩, ⟨areaIndex (2,8,9),true,(34539/200000)⟩,
   ⟨areaIndex (2,7,9),true,(23913/200000)⟩, ⟨areaIndex (1,2,7),true,(123323/1000000)⟩, ⟨areaIndex (4,5,7),true,(8769/62500)⟩,
   ⟨areaIndex (3,7,9),true,(119521/1000000)⟩, ⟨areaIndex (2,3,4),false,(337119/500000)⟩, ⟨areaIndex (1,2,3),true,(110889/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(2459/8000)⟩, ⟨areaIndex (1,8,9),false,(334467/500000)⟩, ⟨areaIndex (0,8,9),false,(648889/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,8), 7,0,5, true⟩,[10, 84, 62, 105, 127, 31, 21],⟨areaIndex (0,5,7),true,(9867/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[8, 94, 100, 14, 9, 76],⟨areaIndex (1,3,8),false,(632301/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[48, 49, 99, 16, 132, 31, 129],⟨areaIndex (0,1,7),true,(60043/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[75, 92, 94, 96, 125, 3, 2],⟨areaIndex (0,7,8),true,(11007/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,7,9), 8,0,4, true⟩,[31, 88, 89, 91, 4, 34],⟨areaIndex (0,4,8),true,(4363/31250)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,0,5, true⟩,[32, 89, 90, 92, 125, 4, 26],⟨areaIndex (0,5,8),true,(99263/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[2, 93],⟨areaIndex (0,4,9),true,(4437/6250)⟩⟩, .regular ⟨.polynomial 28,[4, 129, 117],⟨areaIndex (0,1,3),true,(153043/500000)⟩⟩,
   .regular ⟨.polynomial 29,[130, 123, 14],⟨areaIndex (0,3,9),true,(305521/1000000)⟩⟩, .regular ⟨.polynomial 0,[86, 9, 124],⟨areaIndex (4,7,9),false,(148151/250000)⟩⟩,
   .regular ⟨.polynomial 1,[87, 5, 95],⟨areaIndex (0,8,9),false,(647521/1000000)⟩⟩, .regular ⟨.polynomial 30,[15, 26, 111],⟨areaIndex (1,2,4),true,(348247/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(348247/1000000)⟩, ⟨areaIndex (0,8,9),false,(647521/1000000)⟩, ⟨areaIndex (4,7,9),false,(148151/250000)⟩,
   ⟨areaIndex (0,3,9),true,(305521/1000000)⟩, ⟨areaIndex (0,1,3),true,(153043/500000)⟩, ⟨areaIndex (0,4,9),true,(4437/6250)⟩,
   ⟨areaIndex (0,5,8),true,(99263/1000000)⟩, ⟨areaIndex (0,4,8),true,(4363/31250)⟩, ⟨areaIndex (0,7,8),true,(11007/100000)⟩,
   ⟨areaIndex (0,1,7),true,(60043/500000)⟩, ⟨areaIndex (1,3,8),false,(632301/1000000)⟩, ⟨areaIndex (0,5,7),true,(9867/100000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 31,[16, 117, 108],⟨areaIndex (1,2,8),true,(309323/1000000)⟩⟩, .regular ⟨.polynomial 32,[113, 110, 18],⟨areaIndex (2,4,5),true,(10197/31250)⟩⟩,
   .regular ⟨.polynomial 33,[113, 16, 99],⟨areaIndex (2,4,9),true,(71739/200000)⟩⟩, .regular ⟨.polynomial 3,[142, 8, 82, 135, 98],⟨areaIndex (0,5,9),true,(64039/500000)⟩⟩,
   .regular ⟨.polynomial 5,[4, 35, 128, 127, 90],⟨areaIndex (1,2,3),true,(28097/250000)⟩⟩, .regular ⟨.polynomial 34,[0, 109, 128, 119, 24],⟨areaIndex (1,3,9),true,(111227/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[18, 103, 11, 105, 8],⟨areaIndex (0,4,8),true,(141939/1000000)⟩⟩, .regular ⟨.polynomial 36,[7, 112, 130, 118, 26],⟨areaIndex (1,4,8),true,(1797/12500)⟩⟩,
   .regular ⟨.polynomial 37,[8, 135, 5, 17, 132, 20, 94],⟨areaIndex (0,2,7),true,(104609/1000000)⟩⟩, .regular ⟨.polynomial 11,[108, 88, 126, 14, 1, 136, 10],⟨areaIndex (1,4,7),true,(17047/125000)⟩⟩,
   .regular ⟨.polynomial 38,[133, 25, 114, 26, 4, 122, 96],⟨areaIndex (2,3,7),true,(14647/125000)⟩⟩, .regular ⟨.polynomial 39,[11, 113, 8, 132, 135, 116, 97],⟨areaIndex (2,3,8),true,(157789/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(157789/1000000)⟩, ⟨areaIndex (2,3,7),true,(14647/125000)⟩, ⟨areaIndex (1,4,7),true,(17047/125000)⟩,
   ⟨areaIndex (0,2,7),true,(104609/1000000)⟩, ⟨areaIndex (1,4,8),true,(1797/12500)⟩, ⟨areaIndex (0,4,8),true,(141939/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(111227/1000000)⟩, ⟨areaIndex (1,2,3),true,(28097/250000)⟩, ⟨areaIndex (0,5,9),true,(64039/500000)⟩,
   ⟨areaIndex (2,4,9),true,(71739/200000)⟩, ⟨areaIndex (2,4,5),true,(10197/31250)⟩, ⟨areaIndex (1,2,8),true,(309323/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 15,[116, 18, 17, 115, 15, 113, 103],⟨areaIndex (5,8,9),true,(7633/62500)⟩⟩, .regular ⟨.polynomial 19,[6, 102, 110],⟨areaIndex (0,8,9),false,(322599/500000)⟩⟩,
   .regular ⟨.polynomial 20,[6, 100, 111],⟨areaIndex (1,8,9),false,(131509/200000)⟩⟩, .regular ⟨.polynomial 23,[116, 112, 2],⟨areaIndex (4,5,9),true,(9629/31250)⟩⟩,
   .support 40 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [15, 26] ⟨areaIndex (1,2,3),true,(23627/200000)⟩, .regular ⟨.polynomial 26,[15],⟨areaIndex (2,3,4),false,(21053/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[31, 126, 26, 9, 21, 132, 120],⟨areaIndex (3,7,9),true,(6011/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,4,5, false⟩,[109, 0, 146, 153, 151, 126, 3],⟨areaIndex (4,5,7),true,(140393/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[6, 116, 147, 28, 162, 19, 144],⟨areaIndex (1,2,7),true,(124181/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[108, 127, 11, 143, 145, 135, 18],⟨areaIndex (2,7,9),true,(120629/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[109, 127, 14, 143, 146, 136, 19],⟨areaIndex (2,8,9),true,(175889/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,2, true⟩,[109, 120, 85, 15, 165, 117, 115],⟨areaIndex (0,2,8),false,(724137/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,2,8),false,(724137/1000000)⟩, ⟨areaIndex (2,8,9),true,(175889/1000000)⟩, ⟨areaIndex (2,7,9),true,(120629/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(124181/1000000)⟩, ⟨areaIndex (4,5,7),true,(140393/1000000)⟩, ⟨areaIndex (3,7,9),true,(6011/50000)⟩,
   ⟨areaIndex (2,3,4),false,(21053/31250)⟩, ⟨areaIndex (1,2,3),true,(23627/200000)⟩, ⟨areaIndex (4,5,9),true,(9629/31250)⟩,
   ⟨areaIndex (1,8,9),false,(131509/200000)⟩, ⟨areaIndex (0,8,9),false,(322599/500000)⟩, ⟨areaIndex (5,8,9),true,(7633/62500)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,4), 8,0,9, true⟩,[110, 121, 86, 16, 103, 113],⟨areaIndex (0,8,9),false,(15929/25000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,0,4, true⟩,[10, 121, 99, 142, 165, 18, 30],⟨areaIndex (0,4,7),true,(19687/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,0,5, true⟩,[11, 122, 100, 143, 165, 32, 22],⟨areaIndex (0,5,7),true,(98949/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[9, 132, 138, 15, 10, 114],⟨areaIndex (1,3,8),false,(63109/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[86, 87, 137, 17, 170, 32, 167],⟨areaIndex (0,1,7),true,(24097/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[113, 130, 132, 134, 163, 3, 2],⟨areaIndex (0,7,8),true,(110487/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,7,9), 8,0,5, true⟩,[32, 126, 127, 129, 162, 3, 26],⟨areaIndex (0,5,8),true,(49719/500000)⟩⟩, .regular ⟨.polynomial 27,[1, 130],⟨areaIndex (0,4,9),true,(710337/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[3, 166, 154],⟨areaIndex (0,1,3),true,(61297/200000)⟩⟩, .regular ⟨.polynomial 29,[167, 160, 14],⟨areaIndex (0,3,9),true,(15311/50000)⟩⟩,
   .regular ⟨.polynomial 0,[123, 8, 161],⟨areaIndex (4,7,9),false,(590267/1000000)⟩⟩, .regular ⟨.polynomial 30,[14, 25, 147],⟨areaIndex (1,2,4),true,(353557/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(353557/1000000)⟩, ⟨areaIndex (4,7,9),false,(590267/1000000)⟩, ⟨areaIndex (0,3,9),true,(15311/50000)⟩,
   ⟨areaIndex (0,1,3),true,(61297/200000)⟩, ⟨areaIndex (0,4,9),true,(710337/1000000)⟩, ⟨areaIndex (0,5,8),true,(49719/500000)⟩,
   ⟨areaIndex (0,7,8),true,(110487/1000000)⟩, ⟨areaIndex (0,1,7),true,(24097/200000)⟩, ⟨areaIndex (1,3,8),false,(63109/100000)⟩,
   ⟨areaIndex (0,5,7),true,(98949/1000000)⟩, ⟨areaIndex (0,4,7),true,(19687/100000)⟩, ⟨areaIndex (0,8,9),false,(15929/25000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 31,[15, 153, 144],⟨areaIndex (1,2,8),true,(310181/1000000)⟩⟩, .regular ⟨.polynomial 32,[149, 146, 17],⟨areaIndex (2,4,5),true,(326393/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[149, 15, 135],⟨areaIndex (2,4,9),true,(361889/1000000)⟩⟩, .regular ⟨.polynomial 3,[178, 7, 118, 171, 134],⟨areaIndex (0,5,9),true,(8009/62500)⟩⟩,
   .regular ⟨.polynomial 34,[23, 144, 163, 154, 22],⟨areaIndex (1,3,9),true,(11211/100000)⟩⟩, .regular ⟨.polynomial 35,[15, 138, 9, 140, 6],⟨areaIndex (0,4,8),true,(28587/200000)⟩⟩,
   .regular ⟨.polynomial 36,[6, 147, 165, 153, 24],⟨areaIndex (1,4,8),true,(144609/1000000)⟩⟩, .regular ⟨.polynomial 37,[7, 170, 4, 14, 167, 17, 129],⟨areaIndex (0,2,7),true,(21199/200000)⟩⟩,
   .regular ⟨.polynomial 11,[143, 123, 161, 12, 1, 171, 19],⟨areaIndex (1,4,7),true,(69389/500000)⟩⟩, .regular ⟨.polynomial 38,[168, 23, 149, 24, 4, 157, 131],⟨areaIndex (2,3,7),true,(59091/500000)⟩⟩,
   .regular ⟨.polynomial 39,[10, 148, 7, 167, 170, 151, 132],⟨areaIndex (2,3,8),true,(79669/500000)⟩⟩, .regular ⟨.polynomial 15,[151, 16, 15, 150, 13, 148, 138],⟨areaIndex (5,8,9),true,(122269/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(122269/1000000)⟩, ⟨areaIndex (2,3,8),true,(79669/500000)⟩, ⟨areaIndex (2,3,7),true,(59091/500000)⟩,
   ⟨areaIndex (1,4,7),true,(69389/500000)⟩, ⟨areaIndex (0,2,7),true,(21199/200000)⟩, ⟨areaIndex (1,4,8),true,(144609/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(28587/200000)⟩, ⟨areaIndex (1,3,9),true,(11211/100000)⟩, ⟨areaIndex (0,5,9),true,(8009/62500)⟩,
   ⟨areaIndex (2,4,9),true,(361889/1000000)⟩, ⟨areaIndex (2,4,5),true,(326393/1000000)⟩, ⟨areaIndex (1,2,8),true,(310181/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 20,[5, 134, 145],⟨areaIndex (1,8,9),false,(82087/125000)⟩⟩, .regular ⟨.polynomial 23,[150, 146, 1],⟨areaIndex (4,5,9),true,(308269/1000000)⟩⟩,
   .support 40 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [13, 22] ⟨areaIndex (1,2,3),true,(118829/1000000)⟩, .regular ⟨.polynomial 26,[13],⟨areaIndex (2,3,4),false,(673607/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[28, 160, 22, 8, 18, 166, 154],⟨areaIndex (3,7,9),true,(120383/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,4,5, false⟩,[143, 0, 180, 187, 185, 160, 3],⟨areaIndex (4,5,7),true,(140409/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[29, 150, 181, 24, 196, 17, 178],⟨areaIndex (1,2,7),true,(124699/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[142, 161, 10, 177, 179, 169, 16],⟨areaIndex (2,7,9),true,(60481/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[143, 161, 13, 177, 180, 170, 17],⟨areaIndex (2,8,9),true,(88443/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,2, true⟩,[143, 154, 119, 14, 199, 151, 149],⟨areaIndex (0,2,8),false,(90499/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,9, true⟩,[144, 155, 120, 15, 137, 147],⟨areaIndex (0,8,9),false,(25453/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,0,4, true⟩,[10, 155, 133, 176, 199, 17, 27],⟨areaIndex (0,4,7),true,(49301/250000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(49301/250000)⟩, ⟨areaIndex (0,8,9),false,(25453/40000)⟩, ⟨areaIndex (0,2,8),false,(90499/125000)⟩,
   ⟨areaIndex (2,8,9),true,(88443/500000)⟩, ⟨areaIndex (2,7,9),true,(60481/500000)⟩, ⟨areaIndex (1,2,7),true,(124699/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(140409/1000000)⟩, ⟨areaIndex (3,7,9),true,(120383/1000000)⟩, ⟨areaIndex (2,3,4),false,(673607/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(118829/1000000)⟩, ⟨areaIndex (4,5,9),true,(308269/1000000)⟩, ⟨areaIndex (1,8,9),false,(82087/125000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,8), 7,0,5, true⟩,[11, 156, 134, 177, 199, 29, 20],⟨areaIndex (0,5,7),true,(98993/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[9, 166, 172, 14, 10, 148],⟨areaIndex (1,3,8),false,(630959/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[120, 121, 171, 16, 204, 29, 201],⟨areaIndex (0,1,7),true,(15067/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[147, 164, 166, 168, 197, 3, 2],⟨areaIndex (0,7,8),true,(110547/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,7,9), 8,0,5, true⟩,[29, 160, 161, 163, 196, 3, 24],⟨areaIndex (0,5,8),true,(99481/1000000)⟩⟩, .regular ⟨.polynomial 27,[1, 164],⟨areaIndex (0,4,9),true,(710397/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[3, 200, 188],⟨areaIndex (0,1,3),true,(38317/125000)⟩⟩, .regular ⟨.polynomial 29,[201, 194, 14],⟨areaIndex (0,3,9),true,(306383/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[157, 8, 195],⟨areaIndex (4,7,9),false,(589933/1000000)⟩⟩, .regular ⟨.polynomial 30,[14, 24, 181],⟨areaIndex (1,2,4),true,(356477/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[15, 187, 178],⟨areaIndex (1,2,8),true,(310699/1000000)⟩⟩, .regular ⟨.polynomial 32,[183, 180, 17],⟨areaIndex (2,4,5),true,(326409/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(326409/1000000)⟩, ⟨areaIndex (1,2,8),true,(310699/1000000)⟩, ⟨areaIndex (1,2,4),true,(356477/1000000)⟩,
   ⟨areaIndex (4,7,9),false,(589933/1000000)⟩, ⟨areaIndex (0,3,9),true,(306383/1000000)⟩, ⟨areaIndex (0,1,3),true,(38317/125000)⟩,
   ⟨areaIndex (0,4,9),true,(710397/1000000)⟩, ⟨areaIndex (0,5,8),true,(99481/1000000)⟩, ⟨areaIndex (0,7,8),true,(110547/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(15067/125000)⟩, ⟨areaIndex (1,3,8),false,(630959/1000000)⟩, ⟨areaIndex (0,5,7),true,(98993/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 33,[183, 15, 169],⟨areaIndex (2,4,9),true,(181443/500000)⟩⟩, .regular ⟨.polynomial 3,[212, 7, 152, 205, 168],⟨areaIndex (0,5,9),true,(128153/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[23, 178, 197, 188, 22],⟨areaIndex (1,3,9),true,(112221/1000000)⟩⟩, .regular ⟨.polynomial 35,[15, 172, 9, 174, 6],⟨areaIndex (0,4,8),true,(71539/500000)⟩⟩,
   .regular ⟨.polynomial 36,[6, 181, 199, 187, 24],⟨areaIndex (1,4,8),true,(145031/1000000)⟩⟩, .regular ⟨.polynomial 37,[7, 204, 4, 14, 201, 17, 163],⟨areaIndex (0,2,7),true,(13311/125000)⟩⟩,
   .regular ⟨.polynomial 11,[177, 157, 195, 12, 1, 205, 19],⟨areaIndex (1,4,7),true,(139031/1000000)⟩⟩, .regular ⟨.polynomial 38,[202, 23, 183, 24, 4, 191, 165],⟨areaIndex (2,3,7),true,(59253/500000)⟩⟩,
   .regular ⟨.polynomial 15,[184, 15, 14, 183, 12, 181, 171],⟨areaIndex (5,8,9),true,(61149/500000)⟩⟩, .regular ⟨.polynomial 20,[4, 167, 178],⟨areaIndex (1,8,9),false,(328137/500000)⟩⟩,
   .regular ⟨.polynomial 23,[183, 179, 1],⟨areaIndex (4,5,9),true,(154149/500000)⟩⟩, .support 40 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [12, 21] ⟨areaIndex (1,2,3),true,(29767/250000)⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(29767/250000)⟩, ⟨areaIndex (4,5,9),true,(154149/500000)⟩, ⟨areaIndex (1,8,9),false,(328137/500000)⟩,
   ⟨areaIndex (5,8,9),true,(61149/500000)⟩, ⟨areaIndex (2,3,7),true,(59253/500000)⟩, ⟨areaIndex (1,4,7),true,(139031/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(13311/125000)⟩, ⟨areaIndex (1,4,8),true,(145031/1000000)⟩, ⟨areaIndex (0,4,8),true,(71539/500000)⟩,
   ⟨areaIndex (1,3,9),true,(112221/1000000)⟩, ⟨areaIndex (0,5,9),true,(128153/1000000)⟩, ⟨areaIndex (2,4,9),true,(181443/500000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 26,[12],⟨areaIndex (2,3,4),false,(673591/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[27, 193, 21, 7, 17, 199, 187],⟨areaIndex (3,7,9),true,(120409/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,4,5, false⟩,[176, 0, 213, 220, 218, 193, 3],⟨areaIndex (4,5,7),true,(140413/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[28, 183, 214, 23, 229, 16, 211],⟨areaIndex (1,2,7),true,(124817/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[175, 194, 9, 210, 212, 202, 15],⟨areaIndex (2,7,9),true,(24213/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[176, 194, 12, 210, 213, 203, 16],⟨areaIndex (2,8,9),true,(177197/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,2, true⟩,[176, 187, 152, 13, 232, 184, 182],⟨areaIndex (0,2,8),false,(9049/12500)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,9, true⟩,[177, 188, 153, 14, 170, 180],⟨areaIndex (0,8,9),false,(63591/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,0,4, true⟩,[10, 188, 166, 209, 232, 16, 26],⟨areaIndex (0,4,7),true,(98647/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,0,5, true⟩,[11, 189, 167, 210, 232, 28, 19],⟨areaIndex (0,5,7),true,(19801/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[152, 153, 203, 14, 236, 27, 233],⟨areaIndex (0,1,7),true,(120543/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[179, 196, 198, 200, 229, 2, 1],⟨areaIndex (0,7,8),true,(110563/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(110563/1000000)⟩, ⟨areaIndex (0,1,7),true,(120543/1000000)⟩, ⟨areaIndex (0,5,7),true,(19801/200000)⟩,
   ⟨areaIndex (0,4,7),true,(98647/500000)⟩, ⟨areaIndex (0,8,9),false,(63591/100000)⟩, ⟨areaIndex (0,2,8),false,(9049/12500)⟩,
   ⟨areaIndex (2,8,9),true,(177197/1000000)⟩, ⟨areaIndex (2,7,9),true,(24213/200000)⟩, ⟨areaIndex (1,2,7),true,(124817/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(140413/1000000)⟩, ⟨areaIndex (3,7,9),true,(120409/1000000)⟩, ⟨areaIndex (2,3,4),false,(673591/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(4,7,9), 8,0,5, true⟩,[27, 192, 193, 195, 228, 2, 22],⟨areaIndex (0,5,8),true,(3109/31250)⟩⟩, .regular ⟨.polynomial 27,[1, 196],⟨areaIndex (0,4,9),true,(710413/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[3, 232, 220],⟨areaIndex (0,1,3),true,(306543/1000000)⟩⟩, .regular ⟨.polynomial 29,[233, 226, 13],⟨areaIndex (0,3,9),true,(306409/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[189, 7, 227],⟨areaIndex (4,7,9),false,(589843/1000000)⟩⟩, .regular ⟨.polynomial 30,[13, 22, 213],⟨areaIndex (1,2,4),true,(22303/62500)⟩⟩,
   .regular ⟨.polynomial 31,[14, 219, 210],⟨areaIndex (1,2,8),true,(310817/1000000)⟩⟩, .regular ⟨.polynomial 32,[215, 212, 16],⟨areaIndex (2,4,5),true,(326413/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[215, 14, 201],⟨areaIndex (2,4,9),true,(363197/1000000)⟩⟩, .regular ⟨.polynomial 3,[244, 7, 184, 237, 200],⟨areaIndex (0,5,9),true,(32039/250000)⟩⟩,
   .regular ⟨.polynomial 34,[22, 210, 229, 220, 21],⟨areaIndex (1,3,9),true,(112257/1000000)⟩⟩, .regular ⟨.polynomial 35,[14, 204, 9, 206, 6],⟨areaIndex (0,4,8),true,(143117/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(143117/1000000)⟩, ⟨areaIndex (1,3,9),true,(112257/1000000)⟩, ⟨areaIndex (0,5,9),true,(32039/250000)⟩,
   ⟨areaIndex (2,4,9),true,(363197/1000000)⟩, ⟨areaIndex (2,4,5),true,(326413/1000000)⟩, ⟨areaIndex (1,2,8),true,(310817/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(22303/62500)⟩, ⟨areaIndex (4,7,9),false,(589843/1000000)⟩, ⟨areaIndex (0,3,9),true,(306409/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(306543/1000000)⟩, ⟨areaIndex (0,4,9),true,(710413/1000000)⟩, ⟨areaIndex (0,5,8),true,(3109/31250)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 36,[6, 213, 231, 219, 23],⟨areaIndex (1,4,8),true,(72543/500000)⟩⟩, .regular ⟨.polynomial 37,[7, 236, 4, 14, 233, 16, 195],⟨areaIndex (0,2,7),true,(106581/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[209, 189, 227, 12, 1, 237, 18],⟨areaIndex (1,4,7),true,(34783/250000)⟩⟩, .regular ⟨.polynomial 38,[234, 22, 215, 23, 4, 223, 197],⟨areaIndex (2,3,7),true,(59301/500000)⟩⟩,
   .regular ⟨.polynomial 20,[3, 198, 209],⟨areaIndex (1,8,9),false,(656219/1000000)⟩⟩, .regular ⟨.polynomial 26,[9],⟨areaIndex (2,3,4),false,(673587/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[23, 222, 18, 4, 14, 228, 216],⟨areaIndex (3,7,9),true,(3763/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[23, 211, 242, 19, 257, 12, 239],⟨areaIndex (1,2,7),true,(24971/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[203, 221, 7, 237, 240, 230, 11],⟨areaIndex (2,8,9),true,(88647/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,2, true⟩,[203, 214, 179, 8, 259, 211, 209],⟨areaIndex (0,2,8),false,(723911/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,9, true⟩,[204, 215, 180, 9, 197, 207],⟨areaIndex (0,8,9),false,(127171/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,0,4, true⟩,[6, 215, 193, 236, 259, 11, 21],⟨areaIndex (0,4,7),true,(19731/100000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(19731/100000)⟩, ⟨areaIndex (0,8,9),false,(127171/200000)⟩, ⟨areaIndex (0,2,8),false,(723911/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(88647/500000)⟩, ⟨areaIndex (1,2,7),true,(24971/200000)⟩, ⟨areaIndex (3,7,9),true,(3763/31250)⟩,
   ⟨areaIndex (2,3,4),false,(673587/1000000)⟩, ⟨areaIndex (1,8,9),false,(656219/1000000)⟩, ⟨areaIndex (2,3,7),true,(59301/500000)⟩,
   ⟨areaIndex (1,4,7),true,(34783/250000)⟩, ⟨areaIndex (0,2,7),true,(106581/1000000)⟩, ⟨areaIndex (1,4,8),true,(72543/500000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,8), 7,0,5, true⟩,[7, 216, 194, 237, 259, 23, 14],⟨areaIndex (0,5,7),true,(99007/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[179, 180, 230, 9, 263, 22, 260],⟨areaIndex (0,1,7),true,(3767/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[206, 223, 225, 227, 256, 2, 1],⟨areaIndex (0,7,8),true,(55283/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,0,5, true⟩,[22, 219, 220, 222, 255, 2, 17],⟨areaIndex (0,5,8),true,(9949/100000)⟩⟩,
   .regular ⟨.polynomial 27,[1, 223],⟨areaIndex (0,4,9),true,(44401/62500)⟩⟩, .regular ⟨.polynomial 29,[259, 252, 10],⟨areaIndex (0,3,9),true,(19151/62500)⟩⟩,
   .regular ⟨.polynomial 0,[215, 6, 253],⟨areaIndex (4,7,9),false,(589827/1000000)⟩⟩, .regular ⟨.polynomial 30,[11, 16, 239],⟨areaIndex (1,2,4),true,(356987/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[12, 245, 236],⟨areaIndex (1,2,8),true,(62171/200000)⟩⟩, .regular ⟨.polynomial 33,[240, 12, 226],⟨areaIndex (2,4,9),true,(181647/500000)⟩⟩,
   .regular ⟨.polynomial 35,[10, 227, 5, 229, 3],⟨areaIndex (0,4,8),true,(35781/250000)⟩⟩, .regular ⟨.polynomial 36,[3, 236, 254, 242, 17],⟨areaIndex (1,4,8),true,(72553/500000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(72553/500000)⟩, ⟨areaIndex (0,4,8),true,(35781/250000)⟩, ⟨areaIndex (2,4,9),true,(181647/500000)⟩,
   ⟨areaIndex (1,2,8),true,(62171/200000)⟩, ⟨areaIndex (1,2,4),true,(356987/1000000)⟩, ⟨areaIndex (4,7,9),false,(589827/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(19151/62500)⟩, ⟨areaIndex (0,4,9),true,(44401/62500)⟩, ⟨areaIndex (0,5,8),true,(9949/100000)⟩,
   ⟨areaIndex (0,7,8),true,(55283/500000)⟩, ⟨areaIndex (0,1,7),true,(3767/31250)⟩, ⟨areaIndex (0,5,7),true,(99007/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 37,[4, 259, 2, 10, 256, 12, 218],⟨areaIndex (0,2,7),true,(10661/100000)⟩⟩, .regular ⟨.polynomial 11,[232, 212, 250, 8, 1, 260, 14],⟨areaIndex (1,4,7),true,(34787/250000)⟩⟩,
   .regular ⟨.polynomial 15,[238, 10, 9, 237, 8, 235, 225],⟨areaIndex (5,8,9),true,(24461/200000)⟩⟩, .regular ⟨.polynomial 20,[3, 221, 232],⟨areaIndex (1,8,9),false,(656199/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[237, 233, 1],⟨areaIndex (4,5,9),true,(61661/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[19, 245, 14, 4, 11, 251, 239],⟨areaIndex (3,7,9),true,(120417/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,4,5, false⟩,[228, 0, 265, 272, 270, 245, 1],⟨areaIndex (4,5,7),true,(70207/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[20, 235, 266, 16, 281, 10, 263],⟨areaIndex (1,2,7),true,(124863/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[227, 245, 8, 261, 264, 254, 10],⟨areaIndex (2,8,9),true,(44331/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,9, true⟩,[227, 238, 203, 9, 220, 230],⟨areaIndex (0,8,9),false,(158959/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,0,4, true⟩,[6, 238, 216, 259, 282, 11, 17],⟨areaIndex (0,4,7),true,(39463/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,0,5, true⟩,[7, 239, 217, 260, 282, 19, 37],⟨areaIndex (0,5,7),true,(1547/15625)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(1547/15625)⟩, ⟨areaIndex (0,4,7),true,(39463/200000)⟩, ⟨areaIndex (0,8,9),false,(158959/250000)⟩,
   ⟨areaIndex (2,8,9),true,(44331/250000)⟩, ⟨areaIndex (1,2,7),true,(124863/1000000)⟩, ⟨areaIndex (4,5,7),true,(70207/500000)⟩,
   ⟨areaIndex (3,7,9),true,(120417/1000000)⟩, ⟨areaIndex (4,5,9),true,(61661/200000)⟩, ⟨areaIndex (1,8,9),false,(656199/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(24461/200000)⟩, ⟨areaIndex (1,4,7),true,(34787/250000)⟩, ⟨areaIndex (0,2,7),true,(10661/100000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[228, 245, 247, 249, 278, 1, 0],⟨areaIndex (0,7,8),true,(110567/1000000)⟩⟩, .regular ⟨.polynomial 27,[0, 244],⟨areaIndex (0,4,9),true,(710417/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[280, 273, 8],⟨areaIndex (0,3,9),true,(306417/1000000)⟩⟩, .regular ⟨.polynomial 30,[7, 13, 259],⟨areaIndex (1,2,4),true,(357011/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[8, 265, 256],⟨areaIndex (1,2,8),true,(310863/1000000)⟩⟩, .regular ⟨.polynomial 32,[261, 258, 10],⟨areaIndex (2,4,5),true,(163207/500000)⟩⟩,
   .regular ⟨.polynomial 33,[261, 9, 247],⟨areaIndex (2,4,9),true,(90831/250000)⟩⟩, .regular ⟨.polynomial 36,[3, 256, 274, 262, 37],⟨areaIndex (1,4,8),true,(145109/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[251, 231, 269, 6, 0, 279, 10],⟨areaIndex (1,4,7),true,(8697/62500)⟩⟩, .regular ⟨.polynomial 39,[5, 255, 2, 274, 277, 258, 239],⟨areaIndex (2,3,8),true,(10009/62500)⟩⟩,
   .regular ⟨.polynomial 41,[14, 1, 266],⟨areaIndex (1,2,4),true,(71403/200000)⟩⟩, .regular ⟨.polynomial 26,[5],⟨areaIndex (2,3,4),false,(336793/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(336793/500000)⟩, ⟨areaIndex (1,2,4),true,(71403/200000)⟩, ⟨areaIndex (2,3,8),true,(10009/62500)⟩,
   ⟨areaIndex (1,4,7),true,(8697/62500)⟩, ⟨areaIndex (1,4,8),true,(145109/1000000)⟩, ⟨areaIndex (2,4,9),true,(90831/250000)⟩,
   ⟨areaIndex (2,4,5),true,(163207/500000)⟩, ⟨areaIndex (1,2,8),true,(310863/1000000)⟩, ⟨areaIndex (1,2,4),true,(357011/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(306417/1000000)⟩, ⟨areaIndex (0,4,9),true,(710417/1000000)⟩, ⟨areaIndex (0,7,8),true,(110567/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[14, 252, 283, 11, 298, 7, 280],⟨areaIndex (1,2,7),true,(24973/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,9, true⟩,[243, 254, 219, 5, 236, 246],⟨areaIndex (0,8,9),false,(635833/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,4, true⟩,[2, 263, 269, 4, 3, 281],⟨areaIndex (1,4,8),true,(14511/100000)⟩⟩, .regular ⟨.polynomial 31,[2, 276, 267],⟨areaIndex (1,2,8),true,(62173/200000)⟩⟩,
   .regular ⟨.polynomial 11,[259, 239, 277, 14, 1, 287, 2],⟨areaIndex (1,4,7),true,(139153/1000000)⟩⟩, .regular ⟨.polynomial 41,[4, 0, 273],⟨areaIndex (1,2,4),true,(178509/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,9, true⟩,[248, 259, 224, 3, 241, 251],⟨areaIndex (0,8,9),false,(79479/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[0, 259, 290, 18, 305, 3, 287],⟨areaIndex (1,2,7),true,(62433/500000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(62433/500000)⟩, ⟨areaIndex (0,8,9),false,(79479/125000)⟩, ⟨areaIndex (1,2,4),true,(178509/500000)⟩,
   ⟨areaIndex (1,4,7),true,(139153/1000000)⟩, ⟨areaIndex (1,2,8),true,(62173/200000)⟩, ⟨areaIndex (1,4,8),true,(14511/100000)⟩,
   ⟨areaIndex (0,8,9),false,(635833/1000000)⟩, ⟨areaIndex (1,2,7),true,(24973/200000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(306417/1000000)⟩, ⟨areaIndex (0,4,9),true,(710417/1000000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),true,(178509/500000)⟩, ⟨areaIndex (1,2,7),true,(62433/500000)⟩, ⟨areaIndex (1,2,8),true,(62173/200000)⟩,
   ⟨areaIndex (1,4,7),true,(139153/1000000)⟩, ⟨areaIndex (1,4,8),true,(14511/100000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩]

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
  have hsub : exported.all (state20.contains) = true := by decide +kernel
  intro e he
  exact hb21 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpppmmmpStage0
