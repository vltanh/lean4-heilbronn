module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_EF/rmpppmpmp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpppmpmpStage0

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
   Bracket.fact (2,4,7) true, Bracket.fact (2,4,8) false, Bracket.fact (3,5,8) true,
   Bracket.fact (0,7,9) false, Bracket.fact (4,8,9) true, Bracket.fact (1,7,9) false,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (0,2,8) true,
   Bracket.fact (0,2,7) true, Bracket.fact (3,5,7) true, Bracket.fact (4,7,9) true,
   Bracket.fact (0,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,4,9),false,(408468766501/500000000000)⟩, ⟨areaIndex (2,3,5),false,(480781457/500000000)⟩, ⟨areaIndex (1,4,9),false,(178861/200000)⟩,
   ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,3,4),false,(178861/200000)⟩, ⟨areaIndex (1,2,8),false,(351862487/500000000)⟩,
   ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩,
   ⟨areaIndex (0,2,9),false,(347/500)⟩, ⟨areaIndex (0,2,8),false,(820894075733/1000000000000)⟩, ⟨areaIndex (0,2,4),false,(846296644443/1000000000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(279/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(279/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(279/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,9),true,(279/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,4,9),true,(347/500)⟩, ⟨areaIndex (1,4,5),true,(21139/200000)⟩,
   ⟨areaIndex (1,3,9),true,(93/1000)⟩, ⟨areaIndex (1,3,8),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,3,4),true,(347/500)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,8),true,(279/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(279/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(21139/200000)⟩, ⟨areaIndex (0,1,3),true,(279/1000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (408468766501/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (480781457/500000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,2,8) true false
      [((1),[2, 11]), ((-1),[1, 11])] (351862487/500000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (21139/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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

def relation2 : Relation := .fan (1,3,5) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨1,0,2,4,9⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨1,2,3,4,9⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨3,1,2,5,8⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨4,0,2,8,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨4,1,2,8,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨7,0,3,4,9⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨9,0,1,4,7⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 0 9 1 4 7 8

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 2 7 1 3 5 8

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 2 9 1 3 4 8

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 3 5 1 2 4 8

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 7 8 0 1 4 9

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (0,3,7,9)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (0,4,8,9)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (1,3,4,8)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (1,4,8,9)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (1,7,8,9)

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .affine (2,3,4,8)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (2,4,8,9)

def clause21 : Clause := [(relation21.index facts true).getD []]

def terms22 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms23 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation24 : Relation := .fan (0,1,3) 7

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .fan (0,3,5) 8

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .fan (0,3,9) 7

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .fan (1,2,4) 7

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .fan (1,2,8) 7

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .fan (2,4,5) 7

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .fan (2,4,9) 8

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .plucker ⟨1,3,4,7,8⟩

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .plucker ⟨4,0,7,8,9⟩

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .plucker ⟨4,1,3,7,8⟩

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .six 0 7 1 2 4 9

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .six 2 4 1 3 5 8

def clause35 : Clause := [(relation35.index facts true).getD []]

def terms36 : SignedPoly := [((1),[(1,2,8),(1,3,8)]), ((-1023/1000),[(1,2,8)]), ((1023/1000),[(1,2,3)])]

def clause36 : Clause := [(terms36.index facts).getD []]

theorem clause36_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause36).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms36 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 2) (c := 9) (d := 3) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms36,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation37 : Relation := .fan (2,3,4) 8

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .six 1 7 2 3 5 8

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .six 2 4 1 5 7 8

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .affine (2,5,7,8)

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .affine (3,5,7,8)

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .fan (1,4,9) 8

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .affine (1,2,4,7)

def clause44 : Clause := [(relation44.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   clause22_holds S hs,
   clause23_holds S hs,
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   clause36_holds S hs,
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[8, 45, 14],⟨areaIndex (0,4,7),false,(508137/1000000)⟩⟩, .regular ⟨.polynomial 1,[9, 48, 14],⟨areaIndex (0,8,9),false,(694137/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[5, 39, 21],⟨areaIndex (1,5,8),false,(618171/1000000)⟩⟩, .regular ⟨.polynomial 3,[60, 37, 58, 44, 9],⟨areaIndex (0,1,9),true,(47927/500000)⟩⟩,
   .regular ⟨.polynomial 4,[48, 40, 45, 44, 6],⟨areaIndex (1,2,3),true,(101183/1000000)⟩⟩, .regular ⟨.polynomial 5,[0, 24, 42, 37, 8],⟨areaIndex (2,3,8),true,(205051/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[59, 19, 52, 34, 6],⟨areaIndex (0,4,8),true,(55383/500000)⟩⟩, .regular ⟨.polynomial 7,[51, 20, 41, 35, 7],⟨areaIndex (1,4,8),true,(55383/500000)⟩⟩,
   .regular ⟨.polynomial 8,[58, 22, 53, 30, 7],⟨areaIndex (3,7,9),true,(51063/500000)⟩⟩, .regular ⟨.polynomial 9,[5, 23, 54, 43, 17],⟨areaIndex (1,7,9),true,(103717/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[25, 6, 43, 56, 2, 55, 8],⟨areaIndex (1,4,7),true,(15083/125000)⟩⟩, .regular ⟨.polynomial 11,[50, 35, 30, 54, 48, 37, 8],⟨areaIndex (2,3,7),true,(160373/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(160373/1000000)⟩, ⟨areaIndex (1,4,7),true,(15083/125000)⟩, ⟨areaIndex (1,7,9),true,(103717/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(51063/500000)⟩, ⟨areaIndex (1,4,8),true,(55383/500000)⟩, ⟨areaIndex (0,4,8),true,(55383/500000)⟩,
   ⟨areaIndex (2,3,8),true,(205051/1000000)⟩, ⟨areaIndex (1,2,3),true,(101183/1000000)⟩, ⟨areaIndex (0,1,9),true,(47927/500000)⟩,
   ⟨areaIndex (1,5,8),false,(618171/1000000)⟩, ⟨areaIndex (0,8,9),false,(694137/1000000)⟩, ⟨areaIndex (0,4,7),false,(508137/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[33, 53, 4, 43, 49, 39, 16],⟨areaIndex (2,8,9),true,(10823/100000)⟩⟩, .regular ⟨.polynomial 13,[57, 32, 41, 52, 55, 36, 14],⟨areaIndex (1,4,8),true,(12109/100000)⟩⟩,
   .regular ⟨.polynomial 14,[69, 26, 60, 47, 10, 29, 16],⟨areaIndex (0,7,8),true,(93129/1000000)⟩⟩, .regular ⟨.polynomial 15,[65, 60, 6],⟨areaIndex (0,3,9),true,(144063/500000)⟩⟩,
   .regular ⟨.polynomial 16,[9, 24, 29],⟨areaIndex (0,8,9),false,(676371/1000000)⟩⟩, .regular ⟨.polynomial 17,[21, 3, 38],⟨areaIndex (1,3,8),false,(136043/200000)⟩⟩,
   .regular ⟨.polynomial 18,[4, 20, 31],⟨areaIndex (1,8,9),false,(136043/200000)⟩⟩, .regular ⟨.polynomial 19,[52, 9, 31],⟨areaIndex (1,8,9),true,(289717/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[14, 48, 41],⟨areaIndex (2,3,4),true,(391051/1000000)⟩⟩, .regular ⟨.polynomial 21,[49, 8, 34],⟨areaIndex (2,4,9),true,(29423/100000)⟩⟩,
   .regular ⟨.polynomial 22,[45],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 22,[55],⟨areaIndex (3,4,5),false,(153/500)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (2,4,9),true,(29423/100000)⟩,
   ⟨areaIndex (2,3,4),true,(391051/1000000)⟩, ⟨areaIndex (1,8,9),true,(289717/1000000)⟩, ⟨areaIndex (1,8,9),false,(136043/200000)⟩,
   ⟨areaIndex (1,3,8),false,(136043/200000)⟩, ⟨areaIndex (0,8,9),false,(676371/1000000)⟩, ⟨areaIndex (0,3,9),true,(144063/500000)⟩,
   ⟨areaIndex (0,7,8),true,(93129/1000000)⟩, ⟨areaIndex (1,4,8),true,(12109/100000)⟩, ⟨areaIndex (2,8,9),true,(10823/100000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[3],⟨areaIndex (2,4,5),false,(608949/1000000)⟩⟩, .regular ⟨.polynomial 23,[55],⟨areaIndex (2,3,4),false,(721/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[36, 50, 11, 78, 10, 57, 43],⟨areaIndex (3,7,9),true,(57553/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[10, 39, 72, 12, 84, 69, 68],⟨areaIndex (1,2,7),true,(59287/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[33, 52, 61, 0, 63, 58, 44],⟨areaIndex (4,5,7),true,(59629/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[33, 50, 15, 66, 83, 80, 77],⟨areaIndex (0,5,8),true,(14773/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[34, 51, 16, 67, 71, 61, 8],⟨areaIndex (2,8,9),true,(77889/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[13, 49, 64, 69, 85, 82, 1],⟨areaIndex (0,5,7),true,(121873/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,2, true⟩,[34, 45, 12, 18, 89, 43, 41],⟨areaIndex (0,2,8),false,(727997/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,0,4, true⟩,[14, 45, 23, 66, 88, 26, 79],⟨areaIndex (0,4,7),true,(93451/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[8, 55, 62, 28, 41, 40],⟨areaIndex (1,2,8),false,(332621/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[12, 55, 61, 23, 92, 91, 89],⟨areaIndex (0,1,7),true,(112071/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(112071/1000000)⟩, ⟨areaIndex (1,2,8),false,(332621/500000)⟩, ⟨areaIndex (0,4,7),true,(93451/500000)⟩,
   ⟨areaIndex (0,2,8),false,(727997/1000000)⟩, ⟨areaIndex (0,5,7),true,(121873/1000000)⟩, ⟨areaIndex (2,8,9),true,(77889/500000)⟩,
   ⟨areaIndex (0,5,8),true,(14773/125000)⟩, ⟨areaIndex (4,5,7),true,(59629/500000)⟩, ⟨areaIndex (1,2,7),true,(59287/500000)⟩,
   ⟨areaIndex (3,7,9),true,(57553/500000)⟩, ⟨areaIndex (2,3,4),false,(721/1000)⟩, ⟨areaIndex (2,4,5),false,(608949/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[13, 55, 61, 30, 31, 39],⟨areaIndex (1,3,8),false,(143421/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[12, 8, 63, 66, 16, 69],⟨areaIndex (2,3,7),true,(165711/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[13, 9, 64, 67, 12, 14],⟨areaIndex (3,4,7),false,(136877/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[0, 54, 57, 60, 90, 87, 7],⟨areaIndex (0,5,8),true,(64749/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,4, true⟩,[1, 55, 58, 61, 80, 29],⟨areaIndex (1,4,8),true,(138379/1000000)⟩⟩, .regular ⟨.polynomial 24,[5, 91, 79],⟨areaIndex (0,1,3),true,(298071/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[91, 2, 61],⟨areaIndex (0,3,5),true,(157749/500000)⟩⟩, .regular ⟨.polynomial 26,[93, 88, 16],⟨areaIndex (0,3,9),true,(150553/500000)⟩⟩,
   .regular ⟨.polynomial 0,[52, 10, 89],⟨areaIndex (4,7,9),false,(120047/200000)⟩⟩, .regular ⟨.polynomial 27,[17, 34, 74],⟨areaIndex (1,2,4),true,(166119/500000)⟩⟩,
   .regular ⟨.polynomial 28,[18, 79, 70],⟨areaIndex (1,2,8),true,(152287/500000)⟩⟩, .regular ⟨.polynomial 29,[76, 73, 18],⟨areaIndex (2,4,5),true,(152629/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(152629/500000)⟩, ⟨areaIndex (1,2,8),true,(152287/500000)⟩, ⟨areaIndex (1,2,4),true,(166119/500000)⟩,
   ⟨areaIndex (4,7,9),false,(120047/200000)⟩, ⟨areaIndex (0,3,9),true,(150553/500000)⟩, ⟨areaIndex (0,3,5),true,(157749/500000)⟩,
   ⟨areaIndex (0,1,3),true,(298071/1000000)⟩, ⟨areaIndex (1,4,8),true,(138379/1000000)⟩, ⟨areaIndex (0,5,8),true,(64749/500000)⟩,
   ⟨areaIndex (3,4,7),false,(136877/250000)⟩, ⟨areaIndex (2,3,7),true,(165711/1000000)⟩, ⟨areaIndex (1,3,8),false,(143421/250000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 30,[76, 17, 61],⟨areaIndex (2,4,9),true,(170889/500000)⟩⟩, .regular ⟨.polynomial 4,[3, 85, 90, 89, 51],⟨areaIndex (1,2,3),true,(106719/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[90, 83, 88, 9, 13],⟨areaIndex (1,4,7),true,(134937/1000000)⟩⟩, .regular ⟨.polynomial 5,[1, 70, 88, 83, 54],⟨areaIndex (2,3,8),true,(205571/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[18, 65, 98, 67, 7],⟨areaIndex (0,4,8),true,(68243/500000)⟩⟩, .regular ⟨.polynomial 33,[93, 68, 2, 74, 14],⟨areaIndex (1,4,8),true,(140803/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[8, 99, 5, 18, 95, 20, 56],⟨areaIndex (0,2,7),true,(6051/62500)⟩⟩, .regular ⟨.polynomial 35,[94, 83, 74, 9, 92, 7, 29],⟨areaIndex (1,5,8),true,(50099/200000)⟩⟩,
   .regular ⟨.polynomial 16,[3, 64, 69],⟨areaIndex (0,8,9),false,(650651/1000000)⟩⟩, .regular ⟨.polynomial 18,[3, 59, 70],⟨areaIndex (1,8,9),false,(330251/500000)⟩⟩,
   .regular ⟨.polynomial 20,[6, 86, 79],⟨areaIndex (2,3,4),true,(391571/1000000)⟩⟩, .support 36 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [12, 22] ⟨areaIndex (1,2,3),true,(133773/1000000)⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(133773/1000000)⟩, ⟨areaIndex (2,3,4),true,(391571/1000000)⟩, ⟨areaIndex (1,8,9),false,(330251/500000)⟩,
   ⟨areaIndex (0,8,9),false,(650651/1000000)⟩, ⟨areaIndex (1,5,8),true,(50099/200000)⟩, ⟨areaIndex (0,2,7),true,(6051/62500)⟩,
   ⟨areaIndex (1,4,8),true,(140803/1000000)⟩, ⟨areaIndex (0,4,8),true,(68243/500000)⟩, ⟨areaIndex (2,3,8),true,(205571/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(134937/1000000)⟩, ⟨areaIndex (1,2,3),true,(106719/1000000)⟩, ⟨areaIndex (2,4,9),true,(170889/500000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 23,[1],⟨areaIndex (2,4,5),false,(608429/1000000)⟩⟩, .regular ⟨.polynomial 23,[13],⟨areaIndex (2,3,4),false,(347371/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[29, 86, 47, 7, 18, 93, 79],⟨areaIndex (3,7,9),true,(23917/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[6, 75, 108, 48, 120, 16, 104],⟨areaIndex (1,2,7),true,(123241/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[29, 88, 97, 0, 99, 16, 80],⟨areaIndex (4,5,7),true,(3889/31250)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[69, 86, 11, 102, 106, 96, 16],⟨areaIndex (2,8,9),true,(42653/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[69, 85, 10, 103, 6, 98],⟨areaIndex (2,3,8),true,(13007/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[30, 85, 100, 105, 121, 24, 27],⟨areaIndex (0,5,7),true,(26997/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,1,4, true⟩,[31, 86, 101, 106, 108, 14],⟨areaIndex (1,4,7),true,(13533/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,2, true⟩,[71, 82, 49, 15, 126, 80, 78],⟨areaIndex (0,2,8),false,(4529/6250)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,9, true⟩,[72, 83, 50, 16, 66, 78],⟨areaIndex (0,8,9),false,(640071/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,0,4, true⟩,[13, 83, 61, 104, 126, 18, 117],⟨areaIndex (0,4,7),true,(48341/250000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(48341/250000)⟩, ⟨areaIndex (0,8,9),false,(640071/1000000)⟩, ⟨areaIndex (0,2,8),false,(4529/6250)⟩,
   ⟨areaIndex (1,4,7),true,(13533/100000)⟩, ⟨areaIndex (0,5,7),true,(26997/200000)⟩, ⟨areaIndex (2,3,8),true,(13007/62500)⟩,
   ⟨areaIndex (2,8,9),true,(42653/250000)⟩, ⟨areaIndex (4,5,7),true,(3889/31250)⟩, ⟨areaIndex (1,2,7),true,(123241/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(23917/200000)⟩, ⟨areaIndex (2,3,4),false,(347371/500000)⟩, ⟨areaIndex (2,4,5),false,(608429/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[10, 93, 100, 5, 79, 78],⟨areaIndex (1,2,8),false,(33053/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[50, 93, 99, 35, 130, 31, 127],⟨areaIndex (0,1,7),true,(114027/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[51, 93, 99, 7, 14, 77],⟨areaIndex (1,3,8),false,(570343/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[14, 10, 101, 104, 13, 51],⟨areaIndex (3,4,7),false,(529129/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[0, 91, 94, 97, 33, 124, 8],⟨areaIndex (0,5,8),true,(27897/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,4, true⟩,[1, 92, 95, 98, 117, 8],⟨areaIndex (1,4,8),true,(145763/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[4, 128, 116],⟨areaIndex (0,1,3),true,(300027/1000000)⟩⟩, .regular ⟨.polynomial 25,[128, 2, 98],⟨areaIndex (0,3,5),true,(65097/200000)⟩⟩,
   .regular ⟨.polynomial 26,[130, 125, 17],⟨areaIndex (0,3,9),true,(61117/200000)⟩⟩, .regular ⟨.polynomial 0,[89, 9, 126],⟨areaIndex (4,7,9),false,(593773/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[18, 13, 111],⟨areaIndex (1,2,4),true,(351571/1000000)⟩⟩, .regular ⟨.polynomial 28,[19, 116, 107],⟨areaIndex (1,2,8),true,(309241/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(309241/1000000)⟩, ⟨areaIndex (1,2,4),true,(351571/1000000)⟩, ⟨areaIndex (4,7,9),false,(593773/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(61117/200000)⟩, ⟨areaIndex (0,3,5),true,(65097/200000)⟩, ⟨areaIndex (0,1,3),true,(300027/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(145763/1000000)⟩, ⟨areaIndex (0,5,8),true,(27897/200000)⟩, ⟨areaIndex (3,4,7),false,(529129/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(570343/1000000)⟩, ⟨areaIndex (0,1,7),true,(114027/1000000)⟩, ⟨areaIndex (1,2,8),false,(33053/50000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 37,[17, 112, 105],⟨areaIndex (2,3,4),true,(6158/15625)⟩⟩, .regular ⟨.polynomial 29,[114, 111, 20],⟨areaIndex (2,4,5),true,(19403/62500)⟩⟩,
   .regular ⟨.polynomial 30,[114, 20, 99],⟨areaIndex (2,4,9),true,(89153/250000)⟩⟩, .regular ⟨.polynomial 31,[127, 120, 125, 9, 12],⟨areaIndex (1,4,7),true,(136931/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[3, 114, 120, 117, 27],⟨areaIndex (2,3,7),true,(2079/12500)⟩⟩, .regular ⟨.polynomial 32,[17, 102, 135, 104, 7],⟨areaIndex (0,4,8),true,(138983/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[130, 105, 2, 111, 14],⟨areaIndex (1,4,8),true,(36511/250000)⟩⟩, .regular ⟨.polynomial 34,[8, 136, 4, 17, 132, 19, 93],⟨areaIndex (0,2,7),true,(102137/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[131, 120, 111, 9, 129, 6, 30],⟨areaIndex (1,5,8),true,(52927/200000)⟩⟩, .regular ⟨.polynomial 18,[2, 95, 106],⟨areaIndex (1,8,9),false,(655261/1000000)⟩⟩,
   .support 36 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [10, 19] ⟨areaIndex (1,2,3),true,(2138/15625)⟩, .regular ⟨.polynomial 23,[10],⟨areaIndex (2,4,5),false,(9467/15625)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(9467/15625)⟩, ⟨areaIndex (1,2,3),true,(2138/15625)⟩, ⟨areaIndex (1,8,9),false,(655261/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(52927/200000)⟩, ⟨areaIndex (0,2,7),true,(102137/1000000)⟩, ⟨areaIndex (1,4,8),true,(36511/250000)⟩,
   ⟨areaIndex (0,4,8),true,(138983/1000000)⟩, ⟨areaIndex (2,3,7),true,(2079/12500)⟩, ⟨areaIndex (1,4,7),true,(136931/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(89153/250000)⟩, ⟨areaIndex (2,4,5),true,(19403/62500)⟩, ⟨areaIndex (2,3,4),true,(6158/15625)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 23,[10],⟨areaIndex (2,3,4),false,(43097/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[27, 121, 82, 5, 16, 128, 114],⟨areaIndex (3,7,9),true,(120283/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[27, 110, 143, 83, 155, 14, 139],⟨areaIndex (1,2,7),true,(124419/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[26, 123, 132, 0, 134, 13, 115],⟨areaIndex (4,5,7),true,(125377/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[104, 121, 9, 137, 141, 131, 13],⟨areaIndex (2,8,9),true,(4381/25000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[104, 120, 8, 138, 6, 133],⟨areaIndex (2,3,8),true,(208399/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[27, 120, 135, 140, 156, 22, 25],⟨areaIndex (0,5,7),true,(17311/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,1,4, true⟩,[28, 121, 136, 141, 143, 12],⟨areaIndex (1,4,7),true,(136977/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,2, true⟩,[106, 117, 84, 13, 161, 115, 113],⟨areaIndex (0,2,8),false,(180937/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,9, true⟩,[107, 118, 85, 14, 101, 113],⟨areaIndex (0,8,9),false,(634913/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,0,4, true⟩,[12, 118, 96, 139, 161, 16, 152],⟨areaIndex (0,4,7),true,(9723/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[10, 128, 135, 5, 114, 113],⟨areaIndex (1,2,8),false,(165049/250000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,2,8),false,(165049/250000)⟩, ⟨areaIndex (0,4,7),true,(9723/50000)⟩, ⟨areaIndex (0,8,9),false,(634913/1000000)⟩,
   ⟨areaIndex (0,2,8),false,(180937/250000)⟩, ⟨areaIndex (1,4,7),true,(136977/1000000)⟩, ⟨areaIndex (0,5,7),true,(17311/125000)⟩,
   ⟨areaIndex (2,3,8),true,(208399/1000000)⟩, ⟨areaIndex (2,8,9),true,(4381/25000)⟩, ⟨areaIndex (4,5,7),true,(125377/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(124419/1000000)⟩, ⟨areaIndex (3,7,9),true,(120283/1000000)⟩, ⟨areaIndex (2,3,4),false,(43097/62500)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[11, 129, 136, 6, 11],⟨areaIndex (2,3,8),false,(7868/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[86, 129, 135, 20, 166, 30, 163],⟨areaIndex (0,1,7),true,(114227/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[87, 129, 135, 8, 15, 113],⟨areaIndex (1,3,8),false,(570029/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[15, 11, 137, 140, 14, 87],⟨areaIndex (3,4,7),false,(262419/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[0, 127, 130, 133, 32, 160, 9],⟨areaIndex (0,5,8),true,(8891/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,4, true⟩,[1, 128, 131, 134, 153, 9],⟨areaIndex (1,4,8),true,(147247/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[4, 164, 152],⟨areaIndex (0,1,3),true,(300227/1000000)⟩⟩, .regular ⟨.polynomial 25,[164, 2, 134],⟨areaIndex (0,3,5),true,(5129/15625)⟩⟩,
   .regular ⟨.polynomial 26,[166, 161, 18],⟨areaIndex (0,3,9),true,(306283/1000000)⟩⟩, .regular ⟨.polynomial 0,[125, 10, 162],⟨areaIndex (4,7,9),false,(592677/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[19, 14, 147],⟨areaIndex (1,2,4),true,(88599/250000)⟩⟩, .regular ⟨.polynomial 28,[20, 152, 143],⟨areaIndex (1,2,8),true,(310419/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(310419/1000000)⟩, ⟨areaIndex (1,2,4),true,(88599/250000)⟩, ⟨areaIndex (4,7,9),false,(592677/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(306283/1000000)⟩, ⟨areaIndex (0,3,5),true,(5129/15625)⟩, ⟨areaIndex (0,1,3),true,(300227/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(147247/1000000)⟩, ⟨areaIndex (0,5,8),true,(8891/62500)⟩, ⟨areaIndex (3,4,7),false,(262419/500000)⟩,
   ⟨areaIndex (1,3,8),false,(570029/1000000)⟩, ⟨areaIndex (0,1,7),true,(114227/1000000)⟩, ⟨areaIndex (2,3,8),false,(7868/15625)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 37,[18, 148, 141],⟨areaIndex (2,3,4),true,(394399/1000000)⟩⟩, .regular ⟨.polynomial 29,[150, 147, 21],⟨areaIndex (2,4,5),true,(311377/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[150, 21, 135],⟨areaIndex (2,4,9),true,(9031/25000)⟩⟩, .regular ⟨.polynomial 31,[163, 156, 161, 9, 12],⟨areaIndex (1,4,7),true,(137249/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[3, 150, 156, 153, 28],⟨areaIndex (2,3,7),true,(83531/500000)⟩⟩, .regular ⟨.polynomial 32,[18, 138, 171, 140, 7],⟨areaIndex (0,4,8),true,(34853/250000)⟩⟩,
   .regular ⟨.polynomial 33,[166, 141, 2, 147, 14],⟨areaIndex (1,4,8),true,(29459/200000)⟩⟩, .regular ⟨.polynomial 34,[8, 172, 4, 17, 168, 20, 129],⟨areaIndex (0,2,7),true,(6451/62500)⟩⟩,
   .regular ⟨.polynomial 10,[143, 124, 161, 174, 1, 173, 22],⟨areaIndex (1,4,7),true,(13727/100000)⟩⟩, .regular ⟨.polynomial 39,[161, 162, 148, 30, 154, 167, 20],⟨areaIndex (1,5,7),true,(5067/25000)⟩⟩,
   .regular ⟨.polynomial 35,[169, 158, 149, 11, 167, 8, 33],⟨areaIndex (1,5,8),true,(267383/1000000)⟩⟩, .regular ⟨.polynomial 40,[1, 159, 164, 9, 0, 160, 137],⟨areaIndex (5,7,8),true,(46833/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(46833/500000)⟩, ⟨areaIndex (1,5,8),true,(267383/1000000)⟩, ⟨areaIndex (1,5,7),true,(5067/25000)⟩,
   ⟨areaIndex (1,4,7),true,(13727/100000)⟩, ⟨areaIndex (0,2,7),true,(6451/62500)⟩, ⟨areaIndex (1,4,8),true,(29459/200000)⟩,
   ⟨areaIndex (0,4,8),true,(34853/250000)⟩, ⟨areaIndex (2,3,7),true,(83531/500000)⟩, ⟨areaIndex (1,4,7),true,(137249/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(9031/25000)⟩, ⟨areaIndex (2,4,5),true,(311377/1000000)⟩, ⟨areaIndex (2,3,4),true,(394399/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 18,[5, 134, 145],⟨areaIndex (1,8,9),false,(65401/100000)⟩⟩, .regular ⟨.polynomial 41,[159, 157, 1],⟨areaIndex (2,5,8),true,(139833/500000)⟩⟩,
   .regular ⟨.polynomial 42,[153, 152, 2],⟨areaIndex (3,5,7),true,(139833/500000)⟩⟩, .support 36 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [15, 24] ⟨areaIndex (1,2,3),true,(137449/1000000)⟩,
   .regular ⟨.polynomial 23,[15],⟨areaIndex (2,4,5),false,(605601/1000000)⟩⟩, .regular ⟨.polynomial 23,[15],⟨areaIndex (2,3,4),false,(688623/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[33, 162, 123, 10, 21, 169, 155],⟨areaIndex (3,7,9),true,(60203/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[33, 151, 184, 124, 196, 19, 180],⟨areaIndex (1,2,7),true,(62423/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[32, 164, 173, 0, 175, 18, 156],⟨areaIndex (4,5,7),true,(2511/20000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[145, 162, 14, 178, 182, 172, 18],⟨areaIndex (2,8,9),true,(176683/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[145, 161, 11, 179, 6, 174],⟨areaIndex (2,3,8),true,(208457/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[32, 161, 176, 181, 197, 27, 30],⟨areaIndex (0,5,7),true,(69709/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(69709/500000)⟩, ⟨areaIndex (2,3,8),true,(208457/1000000)⟩, ⟨areaIndex (2,8,9),true,(176683/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(2511/20000)⟩, ⟨areaIndex (1,2,7),true,(62423/500000)⟩, ⟨areaIndex (3,7,9),true,(60203/500000)⟩,
   ⟨areaIndex (2,3,4),false,(688623/1000000)⟩, ⟨areaIndex (2,4,5),false,(605601/1000000)⟩, ⟨areaIndex (1,2,3),true,(137449/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(139833/500000)⟩, ⟨areaIndex (2,5,8),true,(139833/500000)⟩, ⟨areaIndex (1,8,9),false,(65401/100000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,4), 8,0,2, true⟩,[146, 157, 124, 17, 201, 155, 153],⟨areaIndex (0,2,8),false,(144707/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,9, true⟩,[147, 158, 125, 18, 141, 153],⟨areaIndex (0,8,9),false,(633681/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,0,4, true⟩,[13, 158, 136, 179, 201, 20, 192],⟨areaIndex (0,4,7),true,(97349/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[9, 168, 175, 4, 154, 153],⟨areaIndex (1,2,8),false,(16501/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[10, 169, 176, 5, 10],⟨areaIndex (2,3,8),false,(502623/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[126, 14, 175, 24, 206, 34, 203],⟨areaIndex (0,1,7),true,(14281/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[127, 169, 16, 7, 14, 153],⟨areaIndex (1,3,8),false,(569239/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[14, 10, 177, 180, 13, 127],⟨areaIndex (3,4,7),false,(131029/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[0, 167, 170, 173, 36, 200, 8],⟨areaIndex (0,5,8),true,(7149/50000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,4, true⟩,[1, 168, 171, 174, 193, 24],⟨areaIndex (1,4,8),true,(147501/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[4, 204, 192],⟨areaIndex (0,1,3),true,(37531/125000)⟩⟩, .regular ⟨.polynomial 25,[204, 2, 174],⟨areaIndex (0,3,5),true,(16449/50000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(16449/50000)⟩, ⟨areaIndex (0,1,3),true,(37531/125000)⟩, ⟨areaIndex (1,4,8),true,(147501/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(7149/50000)⟩, ⟨areaIndex (3,4,7),false,(131029/250000)⟩, ⟨areaIndex (1,3,8),false,(569239/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(14281/125000)⟩, ⟨areaIndex (2,3,8),false,(502623/1000000)⟩, ⟨areaIndex (1,2,8),false,(16501/25000)⟩,
   ⟨areaIndex (0,4,7),true,(97349/500000)⟩, ⟨areaIndex (0,8,9),false,(633681/1000000)⟩, ⟨areaIndex (0,2,8),false,(144707/200000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 26,[206, 201, 17],⟨areaIndex (0,3,9),true,(153203/500000)⟩⟩, .regular ⟨.polynomial 0,[165, 10, 202],⟨areaIndex (4,7,9),false,(592439/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[18, 29, 187],⟨areaIndex (1,2,4),true,(88779/250000)⟩⟩, .regular ⟨.polynomial 28,[19, 192, 183],⟨areaIndex (1,2,8),true,(155423/500000)⟩⟩,
   .regular ⟨.polynomial 37,[17, 188, 181],⟨areaIndex (2,3,4),true,(394457/1000000)⟩⟩, .regular ⟨.polynomial 29,[190, 187, 20],⟨areaIndex (2,4,5),true,(6231/20000)⟩⟩,
   .regular ⟨.polynomial 30,[190, 20, 175],⟨areaIndex (2,4,9),true,(362683/1000000)⟩⟩, .regular ⟨.polynomial 31,[203, 196, 201, 9, 12],⟨areaIndex (1,4,7),true,(137481/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[3, 190, 196, 193, 27],⟨areaIndex (2,3,7),true,(3343/20000)⟩⟩, .regular ⟨.polynomial 32,[18, 178, 211, 180, 7],⟨areaIndex (0,4,8),true,(69753/500000)⟩⟩,
   .regular ⟨.polynomial 33,[206, 181, 2, 187, 14],⟨areaIndex (1,4,8),true,(147539/1000000)⟩⟩, .regular ⟨.polynomial 34,[8, 212, 4, 17, 208, 20, 169],⟨areaIndex (0,2,7),true,(25877/250000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(25877/250000)⟩, ⟨areaIndex (1,4,8),true,(147539/1000000)⟩, ⟨areaIndex (0,4,8),true,(69753/500000)⟩,
   ⟨areaIndex (2,3,7),true,(3343/20000)⟩, ⟨areaIndex (1,4,7),true,(137481/1000000)⟩, ⟨areaIndex (2,4,9),true,(362683/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(6231/20000)⟩, ⟨areaIndex (2,3,4),true,(394457/1000000)⟩, ⟨areaIndex (1,2,8),true,(155423/500000)⟩,
   ⟨areaIndex (1,2,4),true,(88779/250000)⟩, ⟨areaIndex (4,7,9),false,(592439/1000000)⟩, ⟨areaIndex (0,3,9),true,(153203/500000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 10,[183, 164, 201, 214, 1, 213, 22],⟨areaIndex (1,4,7),true,(137573/1000000)⟩⟩, .regular ⟨.polynomial 39,[201, 202, 188, 29, 35, 207, 20],⟨areaIndex (1,5,7),true,(25407/125000)⟩⟩,
   .regular ⟨.polynomial 35,[209, 198, 189, 11, 207, 8, 32],⟨areaIndex (1,5,8),true,(267911/1000000)⟩⟩, .regular ⟨.polynomial 40,[1, 199, 204, 9, 0, 200, 177],⟨areaIndex (5,7,8),true,(93819/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[5, 174, 185],⟨areaIndex (1,8,9),false,(326883/500000)⟩⟩, .regular ⟨.polynomial 41,[199, 197, 1],⟨areaIndex (2,5,8),true,(279819/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[193, 192, 2],⟨areaIndex (3,5,7),true,(279819/1000000)⟩⟩, .support 36 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [15, 24] ⟨areaIndex (1,2,3),true,(68939/500000)⟩,
   .regular ⟨.polynomial 23,[15],⟨areaIndex (2,4,5),false,(605543/1000000)⟩⟩, .regular ⟨.polynomial 23,[15],⟨areaIndex (2,3,4),false,(13769/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[33, 202, 163, 10, 21, 209, 195],⟨areaIndex (3,7,9),true,(12043/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[33, 191, 224, 164, 236, 19, 220],⟨areaIndex (1,2,7),true,(124971/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(124971/1000000)⟩, ⟨areaIndex (3,7,9),true,(12043/100000)⟩, ⟨areaIndex (2,3,4),false,(13769/20000)⟩,
   ⟨areaIndex (2,4,5),false,(605543/1000000)⟩, ⟨areaIndex (1,2,3),true,(68939/500000)⟩, ⟨areaIndex (3,5,7),true,(279819/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(279819/1000000)⟩, ⟨areaIndex (1,8,9),false,(326883/500000)⟩, ⟨areaIndex (5,7,8),true,(93819/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(267911/1000000)⟩, ⟨areaIndex (1,5,7),true,(25407/125000)⟩, ⟨areaIndex (1,4,7),true,(137573/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[32, 204, 213, 0, 215, 18, 196],⟨areaIndex (4,5,7),true,(62791/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[185, 202, 14, 218, 222, 212, 18],⟨areaIndex (2,8,9),true,(88567/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[185, 201, 11, 219, 6, 214],⟨areaIndex (2,3,8),true,(104249/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[32, 201, 216, 221, 237, 27, 30],⟨areaIndex (0,5,7),true,(139719/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,2, true⟩,[186, 197, 164, 17, 241, 195, 193],⟨areaIndex (0,2,8),false,(723493/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,9, true⟩,[187, 198, 165, 18, 181, 193],⟨areaIndex (0,8,9),false,(633441/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,0,4, true⟩,[13, 198, 176, 219, 241, 20, 232],⟨areaIndex (0,4,7),true,(97373/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[9, 208, 215, 4, 194, 193],⟨areaIndex (1,2,8),false,(660011/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[10, 209, 216, 5, 10],⟨areaIndex (2,3,8),false,(10049/20000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[166, 14, 215, 24, 246, 34, 243],⟨areaIndex (0,1,7),true,(457/4000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[167, 209, 16, 7, 14, 193],⟨areaIndex (1,3,8),false,(142257/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[14, 10, 217, 220, 13, 167],⟨areaIndex (3,4,7),false,(26199/50000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(26199/50000)⟩, ⟨areaIndex (1,3,8),false,(142257/250000)⟩, ⟨areaIndex (0,1,7),true,(457/4000)⟩,
   ⟨areaIndex (2,3,8),false,(10049/20000)⟩, ⟨areaIndex (1,2,8),false,(660011/1000000)⟩, ⟨areaIndex (0,4,7),true,(97373/500000)⟩,
   ⟨areaIndex (0,8,9),false,(633441/1000000)⟩, ⟨areaIndex (0,2,8),false,(723493/1000000)⟩, ⟨areaIndex (0,5,7),true,(139719/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(104249/500000)⟩, ⟨areaIndex (2,8,9),true,(88567/500000)⟩, ⟨areaIndex (4,5,7),true,(62791/500000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[0, 207, 210, 213, 36, 240, 8],⟨areaIndex (0,5,8),true,(5727/40000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,4, true⟩,[1, 208, 211, 214, 233, 24],⟨areaIndex (1,4,8),true,(147593/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[243, 1, 213],⟨areaIndex (0,3,5),true,(13167/40000)⟩⟩, .regular ⟨.polynomial 26,[245, 240, 16],⟨areaIndex (0,3,9),true,(30643/100000)⟩⟩,
   .regular ⟨.polynomial 0,[204, 9, 241],⟨areaIndex (4,7,9),false,(592391/1000000)⟩⟩, .regular ⟨.polynomial 27,[17, 28, 226],⟨areaIndex (1,2,4),true,(44443/125000)⟩⟩,
   .regular ⟨.polynomial 28,[18, 231, 222],⟨areaIndex (1,2,8),true,(310971/1000000)⟩⟩, .regular ⟨.polynomial 43,[201, 5, 212],⟨areaIndex (1,8,9),false,(40857/62500)⟩⟩,
   .regular ⟨.polynomial 37,[17, 228, 221],⟨areaIndex (2,3,4),true,(197249/500000)⟩⟩, .regular ⟨.polynomial 29,[230, 227, 20],⟨areaIndex (2,4,5),true,(155791/500000)⟩⟩,
   .regular ⟨.polynomial 30,[230, 20, 215],⟨areaIndex (2,4,9),true,(181567/500000)⟩⟩, .regular ⟨.polynomial 32,[16, 216, 249, 218, 6],⟨areaIndex (0,4,8),true,(5581/40000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(5581/40000)⟩, ⟨areaIndex (2,4,9),true,(181567/500000)⟩, ⟨areaIndex (2,4,5),true,(155791/500000)⟩,
   ⟨areaIndex (2,3,4),true,(197249/500000)⟩, ⟨areaIndex (1,8,9),false,(40857/62500)⟩, ⟨areaIndex (1,2,8),true,(310971/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(44443/125000)⟩, ⟨areaIndex (4,7,9),false,(592391/1000000)⟩, ⟨areaIndex (0,3,9),true,(30643/100000)⟩,
   ⟨areaIndex (0,3,5),true,(13167/40000)⟩, ⟨areaIndex (1,4,8),true,(147593/1000000)⟩, ⟨areaIndex (0,5,8),true,(5727/40000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 34,[6, 249, 1, 14, 245, 17, 206],⟨areaIndex (0,2,7),true,(1619/15625)⟩⟩, .regular ⟨.polynomial 10,[220, 201, 238, 251, 11, 250, 19],⟨areaIndex (1,4,7),true,(137633/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[238, 239, 225, 26, 32, 244, 17],⟨areaIndex (1,5,7),true,(101689/500000)⟩⟩, .regular ⟨.polynomial 35,[246, 235, 226, 9, 244, 5, 29],⟨areaIndex (1,5,8),true,(268049/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[1, 236, 241, 6, 0, 237, 214],⟨areaIndex (5,7,8),true,(46927/500000)⟩⟩, .regular ⟨.polynomial 41,[235, 233, 0],⟨areaIndex (2,5,8),true,(139927/500000)⟩⟩,
   .support 36 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [11, 19] ⟨areaIndex (1,2,3),true,(68999/500000)⟩, .regular ⟨.polynomial 23,[10],⟨areaIndex (2,4,5),false,(302751/500000)⟩⟩,
   .regular ⟨.polynomial 23,[10],⟨areaIndex (2,3,4),false,(344209/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[28, 237, 198, 8, 17, 244, 230],⟨areaIndex (3,7,9),true,(60217/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[28, 226, 259, 199, 271, 15, 255],⟨areaIndex (1,2,7),true,(125001/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[27, 239, 248, 0, 250, 13, 231],⟨areaIndex (4,5,7),true,(31397/250000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(31397/250000)⟩, ⟨areaIndex (1,2,7),true,(125001/1000000)⟩, ⟨areaIndex (3,7,9),true,(60217/500000)⟩,
   ⟨areaIndex (2,3,4),false,(344209/500000)⟩, ⟨areaIndex (2,4,5),false,(302751/500000)⟩, ⟨areaIndex (1,2,3),true,(68999/500000)⟩,
   ⟨areaIndex (2,5,8),true,(139927/500000)⟩, ⟨areaIndex (5,7,8),true,(46927/500000)⟩, ⟨areaIndex (1,5,8),true,(268049/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(101689/500000)⟩, ⟨areaIndex (1,4,7),true,(137633/1000000)⟩, ⟨areaIndex (0,2,7),true,(1619/15625)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[220, 237, 22, 253, 257, 247, 13],⟨areaIndex (2,8,9),true,(88637/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[220, 236, 9, 254, 6, 249],⟨areaIndex (2,3,8),true,(208509/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[27, 236, 251, 256, 272, 23, 25],⟨areaIndex (0,5,7),true,(699/5000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,2, true⟩,[221, 232, 199, 25, 276, 230, 228],⟨areaIndex (0,2,8),false,(180871/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,9, true⟩,[222, 233, 200, 26, 216, 228],⟨areaIndex (0,8,9),false,(158347/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,0,4, true⟩,[21, 233, 211, 254, 276, 17, 267],⟨areaIndex (0,4,7),true,(194757/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[9, 243, 250, 4, 229, 228],⟨areaIndex (1,2,8),false,(132001/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[10, 244, 251, 5, 10],⟨areaIndex (2,3,8),false,(251209/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[201, 243, 14, 6, 13, 227],⟨areaIndex (1,3,8),false,(568977/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[13, 9, 251, 254, 12, 201],⟨areaIndex (3,4,7),false,(523947/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[0, 241, 244, 247, 31, 274, 7],⟨areaIndex (0,5,8),true,(143227/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,4, true⟩,[1, 242, 245, 248, 267, 21],⟨areaIndex (1,4,8),true,(147613/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(147613/1000000)⟩, ⟨areaIndex (0,5,8),true,(143227/1000000)⟩, ⟨areaIndex (3,4,7),false,(523947/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(568977/1000000)⟩, ⟨areaIndex (2,3,8),false,(251209/500000)⟩, ⟨areaIndex (1,2,8),false,(132001/200000)⟩,
   ⟨areaIndex (0,4,7),true,(194757/1000000)⟩, ⟨areaIndex (0,8,9),false,(158347/250000)⟩, ⟨areaIndex (0,2,8),false,(180871/250000)⟩,
   ⟨areaIndex (0,5,7),true,(699/5000)⟩, ⟨areaIndex (2,3,8),true,(208509/1000000)⟩, ⟨areaIndex (2,8,9),true,(88637/500000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 25,[277, 1, 247],⟨areaIndex (0,3,5),true,(329227/1000000)⟩⟩, .regular ⟨.polynomial 26,[279, 274, 15],⟨areaIndex (0,3,9),true,(153217/500000)⟩⟩,
   .regular ⟨.polynomial 0,[238, 8, 275],⟨areaIndex (4,7,9),false,(29619/50000)⟩⟩, .regular ⟨.polynomial 27,[16, 25, 260],⟨areaIndex (1,2,4),true,(177817/500000)⟩⟩,
   .regular ⟨.polynomial 28,[17, 265, 256],⟨areaIndex (1,2,8),true,(311001/1000000)⟩⟩, .regular ⟨.polynomial 43,[235, 5, 246],⟨areaIndex (1,8,9),false,(163423/250000)⟩⟩,
   .regular ⟨.polynomial 37,[16, 262, 255],⟨areaIndex (2,3,4),true,(394509/1000000)⟩⟩, .regular ⟨.polynomial 29,[264, 261, 19],⟨areaIndex (2,4,5),true,(77897/250000)⟩⟩,
   .regular ⟨.polynomial 30,[264, 19, 249],⟨areaIndex (2,4,9),true,(181637/500000)⟩⟩, .regular ⟨.polynomial 32,[15, 250, 283, 252, 6],⟨areaIndex (0,4,8),true,(139529/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[6, 283, 1, 48, 279, 16, 240],⟨areaIndex (0,2,7),true,(20729/200000)⟩⟩, .regular ⟨.polynomial 10,[254, 235, 272, 285, 11, 284, 18],⟨areaIndex (1,4,7),true,(137647/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(137647/1000000)⟩, ⟨areaIndex (0,2,7),true,(20729/200000)⟩, ⟨areaIndex (0,4,8),true,(139529/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(181637/500000)⟩, ⟨areaIndex (2,4,5),true,(77897/250000)⟩, ⟨areaIndex (2,3,4),true,(394509/1000000)⟩,
   ⟨areaIndex (1,8,9),false,(163423/250000)⟩, ⟨areaIndex (1,2,8),true,(311001/1000000)⟩, ⟨areaIndex (1,2,4),true,(177817/500000)⟩,
   ⟨areaIndex (4,7,9),false,(29619/50000)⟩, ⟨areaIndex (0,3,9),true,(153217/500000)⟩, ⟨areaIndex (0,3,5),true,(329227/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 39,[272, 273, 259, 25, 30, 278, 16],⟨areaIndex (1,5,7),true,(203403/1000000)⟩⟩, .regular ⟨.polynomial 35,[280, 269, 260, 9, 278, 5, 28],⟨areaIndex (1,5,8),true,(67019/250000)⟩⟩,
   .regular ⟨.polynomial 40,[1, 270, 275, 6, 0, 271, 248],⟨areaIndex (5,7,8),true,(93861/1000000)⟩⟩, .regular ⟨.polynomial 41,[269, 267, 0],⟨areaIndex (2,5,8),true,(279861/1000000)⟩⟩,
   .support 36 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [11, 19] ⟨areaIndex (1,2,3),true,(69013/500000)⟩, .regular ⟨.polynomial 23,[10],⟨areaIndex (2,4,5),false,(605491/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[10],⟨areaIndex (2,3,4),false,(172103/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[27, 271, 232, 8, 17, 278, 264],⟨areaIndex (3,7,9),true,(24087/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[27, 260, 293, 233, 305, 15, 289],⟨areaIndex (1,2,7),true,(7813/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[26, 273, 282, 0, 284, 13, 265],⟨areaIndex (4,5,7),true,(125589/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[254, 271, 22, 287, 291, 281, 13],⟨areaIndex (2,8,9),true,(88659/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[254, 270, 9, 288, 6, 283],⟨areaIndex (2,3,8),true,(3258/15625)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(3258/15625)⟩, ⟨areaIndex (2,8,9),true,(88659/500000)⟩, ⟨areaIndex (4,5,7),true,(125589/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(7813/62500)⟩, ⟨areaIndex (3,7,9),true,(24087/200000)⟩, ⟨areaIndex (2,3,4),false,(172103/250000)⟩,
   ⟨areaIndex (2,4,5),false,(605491/1000000)⟩, ⟨areaIndex (1,2,3),true,(69013/500000)⟩, ⟨areaIndex (2,5,8),true,(279861/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(93861/1000000)⟩, ⟨areaIndex (1,5,8),true,(67019/250000)⟩, ⟨areaIndex (1,5,7),true,(203403/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[27, 270, 285, 290, 306, 23, 25],⟨areaIndex (0,5,7),true,(139821/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,2, true⟩,[255, 266, 233, 25, 310, 264, 262],⟨areaIndex (0,2,8),false,(18087/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,9, true⟩,[256, 267, 234, 26, 250, 262],⟨areaIndex (0,8,9),false,(79171/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,0,4, true⟩,[21, 267, 245, 288, 310, 17, 301],⟨areaIndex (0,4,7),true,(4869/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[9, 277, 284, 4, 9],⟨areaIndex (2,3,8),false,(125603/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[234, 276, 13, 5, 12, 260],⟨areaIndex (1,3,8),false,(568967/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[12, 8, 284, 287, 11, 234],⟨areaIndex (3,4,7),false,(26197/50000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[0, 274, 277, 280, 30, 307, 6],⟨areaIndex (0,5,8),true,(143241/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,4, true⟩,[1, 275, 278, 281, 300, 20],⟨areaIndex (1,4,8),true,(73809/500000)⟩⟩, .regular ⟨.polynomial 25,[310, 1, 280],⟨areaIndex (0,3,5),true,(329241/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[312, 307, 14],⟨areaIndex (0,3,9),true,(61287/200000)⟩⟩, .regular ⟨.polynomial 27,[14, 23, 292],⟨areaIndex (1,2,4),true,(71131/200000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(71131/200000)⟩, ⟨areaIndex (0,3,9),true,(61287/200000)⟩, ⟨areaIndex (0,3,5),true,(329241/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(73809/500000)⟩, ⟨areaIndex (0,5,8),true,(143241/1000000)⟩, ⟨areaIndex (3,4,7),false,(26197/50000)⟩,
   ⟨areaIndex (1,3,8),false,(568967/1000000)⟩, ⟨areaIndex (2,3,8),false,(125603/250000)⟩, ⟨areaIndex (0,4,7),true,(4869/25000)⟩,
   ⟨areaIndex (0,8,9),false,(79171/125000)⟩, ⟨areaIndex (0,2,8),false,(18087/25000)⟩, ⟨areaIndex (0,5,7),true,(139821/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 28,[15, 297, 288],⟨areaIndex (1,2,8),true,(9719/31250)⟩⟩, .regular ⟨.polynomial 37,[13, 293, 286],⟨areaIndex (2,3,4),true,(24657/62500)⟩⟩,
   .regular ⟨.polynomial 29,[295, 292, 16],⟨areaIndex (2,4,5),true,(311589/1000000)⟩⟩, .regular ⟨.polynomial 30,[295, 16, 280],⟨areaIndex (2,4,9),true,(181659/500000)⟩⟩,
   .regular ⟨.polynomial 34,[4, 313, 0, 78, 309, 12, 270],⟨areaIndex (0,2,7),true,(103653/1000000)⟩⟩, .regular ⟨.polynomial 10,[284, 265, 302, 315, 8, 314, 14],⟨areaIndex (1,4,7),true,(34413/250000)⟩⟩,
   .regular ⟨.polynomial 39,[302, 303, 289, 21, 26, 308, 13],⟨areaIndex (1,5,7),true,(12713/62500)⟩⟩, .regular ⟨.polynomial 35,[310, 299, 290, 7, 308, 4, 24],⟨areaIndex (1,5,8),true,(134041/500000)⟩⟩,
   .regular ⟨.polynomial 40,[1, 300, 305, 5, 0, 301, 278],⟨areaIndex (5,7,8),true,(46931/500000)⟩⟩, .regular ⟨.polynomial 41,[299, 297, 0],⟨areaIndex (2,5,8),true,(139931/500000)⟩⟩,
   .support 36 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [9, 16] ⟨areaIndex (1,2,3),true,(138033/1000000)⟩, .regular ⟨.polynomial 23,[9],⟨areaIndex (2,4,5),false,(37843/62500)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(37843/62500)⟩, ⟨areaIndex (1,2,3),true,(138033/1000000)⟩, ⟨areaIndex (2,5,8),true,(139931/500000)⟩,
   ⟨areaIndex (5,7,8),true,(46931/500000)⟩, ⟨areaIndex (1,5,8),true,(134041/500000)⟩, ⟨areaIndex (1,5,7),true,(12713/62500)⟩,
   ⟨areaIndex (1,4,7),true,(34413/250000)⟩, ⟨areaIndex (0,2,7),true,(103653/1000000)⟩, ⟨areaIndex (2,4,9),true,(181659/500000)⟩,
   ⟨areaIndex (2,4,5),true,(311589/1000000)⟩, ⟨areaIndex (2,3,4),true,(24657/62500)⟩, ⟨areaIndex (1,2,8),true,(9719/31250)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 23,[9],⟨areaIndex (2,3,4),false,(688411/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[23, 301, 262, 8, 14, 308, 294],⟨areaIndex (3,7,9),true,(30109/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[23, 290, 323, 263, 335, 13, 319],⟨areaIndex (1,2,7),true,(125011/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[21, 297, 312, 317, 333, 17, 19],⟨areaIndex (0,5,7),true,(69913/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,9, true⟩,[282, 293, 260, 19, 276, 288],⟨areaIndex (0,8,9),false,(633363/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[258, 300, 7, 29, 6, 284],⟨areaIndex (1,3,8),false,(113793/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[6, 32, 308, 311, 5, 258],⟨areaIndex (3,4,7),false,(261969/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[0, 298, 301, 304, 21, 331, 3],⟨areaIndex (0,5,8),true,(35811/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,4, true⟩,[1, 299, 302, 305, 324, 14],⟨areaIndex (1,4,8),true,(147619/1000000)⟩⟩, .regular ⟨.polynomial 25,[334, 1, 304],⟨areaIndex (0,3,5),true,(82311/250000)⟩⟩,
   .regular ⟨.polynomial 26,[336, 331, 8],⟨areaIndex (0,3,9),true,(76609/250000)⟩⟩, .regular ⟨.polynomial 28,[8, 320, 311],⟨areaIndex (1,2,8),true,(311011/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(311011/1000000)⟩, ⟨areaIndex (0,3,9),true,(76609/250000)⟩, ⟨areaIndex (0,3,5),true,(82311/250000)⟩,
   ⟨areaIndex (1,4,8),true,(147619/1000000)⟩, ⟨areaIndex (0,5,8),true,(35811/250000)⟩, ⟨areaIndex (3,4,7),false,(261969/500000)⟩,
   ⟨areaIndex (1,3,8),false,(113793/200000)⟩, ⟨areaIndex (0,8,9),false,(633363/1000000)⟩, ⟨areaIndex (0,5,7),true,(69913/500000)⟩,
   ⟨areaIndex (1,2,7),true,(125011/1000000)⟩, ⟨areaIndex (3,7,9),true,(30109/250000)⟩, ⟨areaIndex (2,3,4),false,(688411/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 10,[303, 284, 321, 334, 3, 333, 7],⟨areaIndex (1,4,7),true,(68827/500000)⟩⟩, .regular ⟨.polynomial 44,[10, 0, 318],⟨areaIndex (1,2,4),true,(71133/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[8, 308, 323, 328, 344, 4, 6],⟨areaIndex (0,5,7),true,(139827/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[8, 306, 309, 312, 5, 339, 0],⟨areaIndex (0,5,8),true,(28649/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,4, true⟩,[9, 307, 310, 313, 332, 3],⟨areaIndex (1,4,8),true,(7381/50000)⟩⟩, .regular ⟨.polynomial 25,[342, 1, 312],⟨areaIndex (0,3,5),true,(65849/200000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(65849/200000)⟩, ⟨areaIndex (1,4,8),true,(7381/50000)⟩, ⟨areaIndex (0,5,8),true,(28649/200000)⟩,
   ⟨areaIndex (0,5,7),true,(139827/1000000)⟩, ⟨areaIndex (1,2,4),true,(71133/200000)⟩, ⟨areaIndex (1,4,7),true,(68827/500000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(65849/200000)⟩, ⟨areaIndex (0,3,9),true,(76609/250000)⟩, ⟨areaIndex (0,4,9),true,(347/500)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(71133/200000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩,
   ⟨areaIndex (1,2,7),true,(125011/1000000)⟩, ⟨areaIndex (1,2,8),true,(311011/1000000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩,
   ⟨areaIndex (1,4,7),true,(68827/500000)⟩, ⟨areaIndex (1,4,8),true,(7381/50000)⟩, ⟨areaIndex (1,4,9),true,(347/500)⟩,
   ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩]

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
  have hsub : exported.all (state24.contains) = true := by decide +kernel
  intro e he
  exact hb25 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpppmpmpStage0
