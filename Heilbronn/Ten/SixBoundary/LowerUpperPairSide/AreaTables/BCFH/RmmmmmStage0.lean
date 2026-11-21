module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_FH/rmmmmm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmmmmmStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(837971/1000000)), ((21139/200000),(57397/100000)), ((53829/125000),(881577/1000000)), ((83193/200000),(907/1000)), ((53829/125000),(881577/1000000)), ((83193/200000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((21133/200000),(192827/250000)), ((119863/1000000),(667273/1000000)), ((21133/200000),(192827/250000)), ((35959/100000),(907/1000)), ((71/100),(1)), ((119863/1000000),(743661/1000000))]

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
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true,
   Bracket.fact (2,4,7) true, Bracket.fact (2,4,8) true, Bracket.fact (1,5,7) false,
   Bracket.fact (1,5,8) false, Bracket.fact (4,7,9) true, Bracket.fact (4,8,9) true,
   Bracket.fact (0,2,7) true, Bracket.fact (0,2,8) true, Bracket.fact (0,3,7) false,
   Bracket.fact (0,3,8) false, Bracket.fact (1,3,7) false, Bracket.fact (0,7,9) false,
   Bracket.fact (1,4,8) false, Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false,
   Bracket.fact (3,5,7) true, Bracket.fact (0,4,8) false, Bracket.fact (1,8,9) false,
   Bracket.fact (1,3,8) true, Bracket.fact (1,7,9) false, Bracket.fact (3,5,8) true,
   Bracket.fact (0,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (1,4,9),false,(855357076369/1000000000000)⟩, ⟨areaIndex (1,4,5),false,(881577/1000000)⟩,
   ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩,
   ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩,
   ⟨areaIndex (0,2,3),false,(898825378733/1000000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(118423/1000000)⟩, ⟨areaIndex (1,8,9),true,(279/1000)⟩,
   ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,4,9),true,(347/500)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(279/1000)⟩, ⟨areaIndex (1,4,5),true,(48171483841/200000000000)⟩,
   ⟨areaIndex (1,3,8),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(83193/200000)⟩,
   ⟨areaIndex (1,3,4),true,(279/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(347/500)⟩,
   ⟨areaIndex (0,8,9),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,9),true,(347/500)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,4),true,(101174621267/1000000000000)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(347/500)⟩,
   ⟨areaIndex (0,2,3),true,(347/500)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(144642923631/1000000000000)⟩, ⟨areaIndex (0,1,3),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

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
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (855357076369/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (898825378733/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (118423/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (48171483841/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (83193/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (101174621267/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (144642923631/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,3,9) 7

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .fan (0,3,9) 8

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .fan (0,4,9) 7

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .fan (1,2,4) 8

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨0,1,2,3,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨0,3,4,8,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨1,2,4,7,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨2,0,1,3,9⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨2,1,3,4,9⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨2,1,4,7,8⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨4,0,2,7,8⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨4,1,2,5,8⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨4,1,2,7,9⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .plucker ⟨8,0,1,3,9⟩

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 0 3 2 4 7 8

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 0 3 4 7 8 9

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 0 9 1 2 4 7

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 0 9 2 3 4 8

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 0 9 2 3 7 8

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 0 9 2 4 7 8

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 1 3 2 5 7 8

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 1 4 0 2 7 9

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .six 2 4 0 1 7 9

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .six 2 4 0 3 5 8

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .six 2 8 1 4 7 9

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .six 7 8 1 2 4 9

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .six 7 8 2 3 4 5

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .affine (0,1,3,8)

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (0,2,4,8)

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (0,2,7,8)

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .affine (0,3,7,8)

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .affine (0,4,7,8)

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .affine (0,4,7,9)

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .affine (0,7,8,9)

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .affine (1,2,3,7)

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .affine (1,2,4,8)

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .affine (1,2,7,8)

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .affine (2,5,7,8)

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .affine (4,5,7,8)

def clause38 : Clause := [(relation38.index facts true).getD []]

def terms39 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause39 : Clause := [(terms39.index facts).getD []]

theorem clause39_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause39).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms39 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms39,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms40 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause40 : Clause := [(terms40.index facts).getD []]

theorem clause40_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause40).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms40 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms40,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms41 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,3)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause41 : Clause := [(terms41.index facts).getD []]

theorem clause41_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause41).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms41 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 0 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms41,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms42 : SignedPoly := [((-10137/20000),[]), ((-1),[(0,3,9)]), ((1),[(3,7,8)]), ((1),[(7,8,9)])]

def clause42 : Clause := [(terms42.index facts).getD []]

theorem clause42_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause42).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms42 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 0 9 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms42,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms43 : SignedPoly := [((-10137/20000),[]), ((-1),[(0,4,9)]), ((1),[(4,7,8)]), ((1),[(7,8,9)])]

def clause43 : Clause := [(terms43.index facts).getD []]

theorem clause43_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause43).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms43 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 0 9 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms43,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms44 : SignedPoly := [((-10137/20000),[]), ((-1),[(1,4,9)]), ((1),[(4,7,8)]), ((1),[(7,8,9)])]

def clause44 : Clause := [(terms44.index facts).getD []]

theorem clause44_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause44).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms44 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 1 9 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms44,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation45 : Relation := .fan (0,1,3) 8

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .fan (0,4,7) 8

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .fan (1,2,3) 7

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .fan (4,5,7) 8

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .plucker ⟨5,0,1,2,4⟩

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .plucker ⟨7,0,2,4,8⟩

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .plucker ⟨7,1,2,4,8⟩

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .plucker ⟨7,2,4,5,8⟩

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .plucker ⟨9,0,1,2,3⟩

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .six 3 8 0 2 4 5

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .six 7 8 1 2 3 4

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .affine (0,2,4,7)

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .affine (1,2,4,7)

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .affine (1,4,7,8)

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .fan (1,2,4) 7

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .fan (1,2,8) 7

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .plucker ⟨2,1,5,7,8⟩

def clause61 : Clause := [(relation61.index facts false).getD []]

def relation62 : Relation := .plucker ⟨4,1,2,7,8⟩

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .plucker ⟨7,2,3,4,8⟩

def clause63 : Clause := [(relation63.index facts false).getD []]

def relation64 : Relation := .affine (1,2,5,8)

def clause64 : Clause := [(relation64.index facts false).getD []]

def relation65 : Relation := .fan (1,4,7) 8

def clause65 : Clause := [(relation65.index facts false).getD []]

def relation66 : Relation := .plucker ⟨1,2,4,7,8⟩

def clause66 : Clause := [(relation66.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   clause39_holds S hs,
   clause40_holds S hs,
   clause41_holds S hs,
   clause42_holds S hs,
   clause43_holds S hs,
   clause44_holds S hs,
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[7, 43, 14],⟨areaIndex (0,3,7),false,(601137/1000000)⟩⟩, .regular ⟨.polynomial 1,[8, 50, 14],⟨areaIndex (0,8,9),false,(601137/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[9, 51, 44],⟨areaIndex (3,8,9),false,(415137/1000000)⟩⟩, .regular ⟨.polynomial 2,[9, 46, 14],⟨areaIndex (0,4,7),false,(694137/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[8, 37, 28],⟨areaIndex (1,2,8),false,(294941/500000)⟩⟩, .regular ⟨.polynomial 4,[64, 53, 63, 57, 14],⟨areaIndex (0,1,9),true,(50337/500000)⟩⟩,
   .regular ⟨.polynomial 5,[57, 48, 55, 52, 13],⟨areaIndex (0,4,8),true,(117857/1000000)⟩⟩, .regular ⟨.polynomial 6,[48, 37, 47, 41, 8],⟨areaIndex (1,2,7),true,(10579/100000)⟩⟩,
   .regular ⟨.polynomial 7,[67, 34, 62, 48, 13],⟨areaIndex (0,2,9),true,(52731/500000)⟩⟩, .regular ⟨.polynomial 8,[50, 35, 49, 37, 14],⟨areaIndex (2,4,9),true,(108869/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[51, 31, 2, 34, 5],⟨areaIndex (2,4,7),true,(126093/1000000)⟩⟩, .regular ⟨.polynomial 10,[64, 23, 4, 0, 7],⟨areaIndex (2,4,8),true,(11439/100000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(11439/100000)⟩, ⟨areaIndex (2,4,7),true,(126093/1000000)⟩, ⟨areaIndex (2,4,9),true,(108869/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(52731/500000)⟩, ⟨areaIndex (1,2,7),true,(10579/100000)⟩, ⟨areaIndex (0,4,8),true,(117857/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(50337/500000)⟩, ⟨areaIndex (1,2,8),false,(294941/500000)⟩, ⟨areaIndex (0,4,7),false,(694137/1000000)⟩,
   ⟨areaIndex (3,8,9),false,(415137/1000000)⟩, ⟨areaIndex (0,8,9),false,(601137/1000000)⟩, ⟨areaIndex (0,3,7),false,(601137/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[47, 0, 45, 37, 16],⟨areaIndex (4,5,8),true,(23739/200000)⟩⟩, .regular ⟨.polynomial 12,[47, 3, 45, 2, 17],⟨areaIndex (4,7,9),true,(75967/500000)⟩⟩,
   .regular ⟨.polynomial 13,[63, 43, 56, 50, 11],⟨areaIndex (0,1,8),true,(31251/250000)⟩⟩, .regular ⟨.polynomial 14,[4, 64, 27, 69, 36, 66, 14],⟨areaIndex (2,4,8),true,(71263/500000)⟩⟩,
   .regular ⟨.polynomial 15,[28, 64, 26, 67, 2, 65, 15],⟨areaIndex (4,8,9),true,(36631/250000)⟩⟩, .regular ⟨.polynomial 16,[58, 60, 6, 11, 51, 8, 23],⟨areaIndex (1,2,7),true,(24237/200000)⟩⟩,
   .regular ⟨.polynomial 17,[46, 60, 35, 9, 2, 66, 24],⟨areaIndex (2,3,8),true,(161067/1000000)⟩⟩, .regular ⟨.polynomial 18,[34, 10, 40, 67, 0, 62, 17],⟨areaIndex (2,3,7),true,(743/5000)⟩⟩,
   .regular ⟨.polynomial 19,[32, 11, 41, 66, 4, 63, 18],⟨areaIndex (2,4,7),true,(145731/1000000)⟩⟩, .regular ⟨.polynomial 20,[44, 57, 42, 59, 43, 58, 26],⟨areaIndex (5,7,8),true,(105591/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[42, 79, 65, 63, 13, 56, 23],⟨areaIndex (0,2,7),true,(62791/500000)⟩⟩, .regular ⟨.polynomial 22,[78, 13, 66, 64, 17, 2, 31],⟨areaIndex (1,7,9),true,(101339/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(101339/1000000)⟩, ⟨areaIndex (0,2,7),true,(62791/500000)⟩, ⟨areaIndex (5,7,8),true,(105591/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(145731/1000000)⟩, ⟨areaIndex (2,3,7),true,(743/5000)⟩, ⟨areaIndex (2,3,8),true,(161067/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(24237/200000)⟩, ⟨areaIndex (4,8,9),true,(36631/250000)⟩, ⟨areaIndex (2,4,8),true,(71263/500000)⟩,
   ⟨areaIndex (0,1,8),true,(31251/250000)⟩, ⟨areaIndex (4,7,9),true,(75967/500000)⟩, ⟨areaIndex (4,5,8),true,(23739/200000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[74, 8, 69, 52, 73, 49, 32],⟨areaIndex (3,5,8),true,(5037/50000)⟩⟩, .regular ⟨.polynomial 24,[59, 44, 1, 9, 57, 46, 20],⟨areaIndex (4,7,9),true,(177887/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[16, 57, 58, 47, 66, 38, 30],⟨areaIndex (7,8,9),true,(53691/500000)⟩⟩, .regular ⟨.polynomial 26,[55, 5, 45, 48, 54, 39, 27],⟨areaIndex (3,7,8),true,(48603/500000)⟩⟩,
   .regular ⟨.polynomial 27,[13, 77, 64],⟨areaIndex (0,1,3),true,(77751/250000)⟩⟩, .regular ⟨.polynomial 28,[37, 22, 13],⟨areaIndex (0,2,8),false,(310597/500000)⟩⟩,
   .regular ⟨.polynomial 29,[7, 74, 51],⟨areaIndex (0,2,8),true,(155791/500000)⟩⟩, .regular ⟨.polynomial 30,[80, 75, 3],⟨areaIndex (0,3,7),true,(141603/500000)⟩⟩,
   .regular ⟨.polynomial 31,[25, 76, 44],⟨areaIndex (0,4,7),true,(303857/1000000)⟩⟩, .regular ⟨.polynomial 32,[39, 76, 7],⟨areaIndex (0,4,7),false,(2437/4000)⟩⟩,
   .regular ⟨.polynomial 33,[78, 77, 7],⟨areaIndex (0,8,9),true,(146691/500000)⟩⟩, .regular ⟨.polynomial 34,[17, 72, 15],⟨areaIndex (1,2,3),true,(72557/200000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(72557/200000)⟩, ⟨areaIndex (0,8,9),true,(146691/500000)⟩, ⟨areaIndex (0,4,7),false,(2437/4000)⟩,
   ⟨areaIndex (0,4,7),true,(303857/1000000)⟩, ⟨areaIndex (0,3,7),true,(141603/500000)⟩, ⟨areaIndex (0,2,8),true,(155791/500000)⟩,
   ⟨areaIndex (0,2,8),false,(310597/500000)⟩, ⟨areaIndex (0,1,3),true,(77751/250000)⟩, ⟨areaIndex (3,7,8),true,(48603/500000)⟩,
   ⟨areaIndex (7,8,9),true,(53691/500000)⟩, ⟨areaIndex (4,7,9),true,(177887/1000000)⟩, ⟨areaIndex (3,5,8),true,(5037/50000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 35,[40, 69, 20],⟨areaIndex (1,2,8),false,(135089/250000)⟩⟩, .regular ⟨.polynomial 36,[19, 68, 58],⟨areaIndex (1,2,8),true,(61437/200000)⟩⟩,
   .regular ⟨.polynomial 37,[61, 59, 16],⟨areaIndex (2,5,8),true,(291591/1000000)⟩⟩, .regular ⟨.polynomial 38,[26, 51, 17],⟨areaIndex (4,5,7),true,(158643/500000)⟩⟩,
   .regular ⟨.polynomial 39,[4],⟨areaIndex (1,2,5),true,(72557/200000)⟩⟩, .regular ⟨.polynomial 40,[59],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[51, 23, 91, 11, 89, 67, 60],⟨areaIndex (4,5,8),true,(9699/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,3,9, true⟩,[51, 27, 36, 12, 91, 69, 59],⟨areaIndex (3,8,9),true,(47541/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[14, 65, 88, 21, 92, 70, 0],⟨areaIndex (3,7,9),true,(202619/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,4,9, true⟩,[15, 66, 89, 22, 91, 35, 28],⟨areaIndex (4,7,9),true,(102041/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,0,3, false⟩,[53, 1, 89, 14, 53],⟨areaIndex (0,3,7),false,(245759/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,0,4, true⟩,[54, 3, 12, 96, 98, 93],⟨areaIndex (0,4,8),true,(23941/200000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(23941/200000)⟩, ⟨areaIndex (0,3,7),false,(245759/500000)⟩, ⟨areaIndex (4,7,9),true,(102041/500000)⟩,
   ⟨areaIndex (3,7,9),true,(202619/1000000)⟩, ⟨areaIndex (3,8,9),true,(47541/250000)⟩, ⟨areaIndex (4,5,8),true,(9699/62500)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(72557/200000)⟩, ⟨areaIndex (4,5,7),true,(158643/500000)⟩,
   ⟨areaIndex (2,5,8),true,(291591/1000000)⟩, ⟨areaIndex (1,2,8),true,(61437/200000)⟩, ⟨areaIndex (1,2,8),false,(135089/250000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,4), 8,2,3, false⟩,[14, 60, 92, 0, 102, 76, 28],⟨areaIndex (2,3,8),true,(53053/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[15, 61, 93, 1, 97, 65, 4],⟨areaIndex (3,8,9),true,(103139/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[56, 4, 93, 17, 109, 91, 90],⟨areaIndex (1,2,7),true,(19563/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,1,4, false⟩,[55, 30, 85, 0, 55],⟨areaIndex (1,4,7),false,(473647/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,2,4, true⟩,[56, 31, 86, 1, 56],⟨areaIndex (2,4,7),false,(170189/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,2,5, false⟩,[57, 37, 86, 15, 12, 53],⟨areaIndex (2,5,8),false,(21893/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,2,4, false⟩,[17, 75, 85, 3, 95, 38],⟨areaIndex (2,4,7),true,(160723/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,2,5, false⟩,[18, 76, 86, 4, 14, 1],⟨areaIndex (2,5,7),false,(37061/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,2,4, false⟩,[4, 68, 87, 89, 97, 1],⟨areaIndex (2,4,8),true,(167823/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,2,5, false⟩,[5, 69, 88, 90, 16, 57, 1],⟨areaIndex (2,5,8),false,(522367/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[16, 33, 19, 9, 117, 29, 114],⟨areaIndex (0,1,8),true,(81543/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[59, 19, 82, 4, 59],⟨areaIndex (4,5,7),false,(313927/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(313927/500000)⟩, ⟨areaIndex (0,1,8),true,(81543/500000)⟩, ⟨areaIndex (2,5,8),false,(522367/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(167823/1000000)⟩, ⟨areaIndex (2,5,7),false,(37061/125000)⟩, ⟨areaIndex (2,4,7),true,(160723/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(21893/40000)⟩, ⟨areaIndex (2,4,7),false,(170189/500000)⟩, ⟨areaIndex (1,4,7),false,(473647/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(19563/125000)⟩, ⟨areaIndex (3,8,9),true,(103139/500000)⟩, ⟨areaIndex (2,3,8),true,(53053/250000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[2, 38, 81, 83, 87, 11],⟨areaIndex (2,3,7),true,(80669/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[1, 39, 73, 18, 89, 88, 0],⟨areaIndex (2,3,8),true,(107143/500000)⟩⟩,
   .regular ⟨.polynomial 41,[83, 34],⟨areaIndex (0,2,3),true,(21783/31250)⟩⟩, .regular ⟨.polynomial 42,[35, 36],⟨areaIndex (0,3,9),true,(355719/500000)⟩⟩,
   .regular ⟨.polynomial 43,[76, 37],⟨areaIndex (0,4,9),true,(22101/31250)⟩⟩, .regular ⟨.polynomial 44,[77, 38],⟨areaIndex (1,4,9),true,(22101/31250)⟩⟩,
   .regular ⟨.polynomial 45,[7, 115, 102],⟨areaIndex (0,1,3),true,(174543/500000)⟩⟩, .regular ⟨.polynomial 1,[74, 116, 17],⟨areaIndex (0,8,9),false,(487859/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[20, 112, 80],⟨areaIndex (0,4,7),true,(61141/200000)⟩⟩, .regular ⟨.polynomial 47,[18, 106, 8],⟨areaIndex (1,2,3),true,(205421/500000)⟩⟩,
   .regular ⟨.polynomial 3,[74, 103, 13],⟨areaIndex (1,2,8),false,(515059/1000000)⟩⟩, .regular ⟨.polynomial 48,[28, 83, 49],⟨areaIndex (4,5,7),true,(14151/40000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(14151/40000)⟩, ⟨areaIndex (1,2,8),false,(515059/1000000)⟩, ⟨areaIndex (1,2,3),true,(205421/500000)⟩,
   ⟨areaIndex (0,4,7),true,(61141/200000)⟩, ⟨areaIndex (0,8,9),false,(487859/1000000)⟩, ⟨areaIndex (0,1,3),true,(174543/500000)⟩,
   ⟨areaIndex (1,4,9),true,(22101/31250)⟩, ⟨areaIndex (0,4,9),true,(22101/31250)⟩, ⟨areaIndex (0,3,9),true,(355719/500000)⟩,
   ⟨areaIndex (0,2,3),true,(21783/31250)⟩, ⟨areaIndex (2,3,8),true,(107143/500000)⟩, ⟨areaIndex (2,3,7),true,(80669/500000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 4,[131, 8, 5, 63, 81],⟨areaIndex (0,1,9),true,(11457/100000)⟩⟩, .regular ⟨.polynomial 5,[124, 38, 122, 8, 80],⟨areaIndex (0,4,8),true,(121269/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[115, 95, 23, 17, 3],⟨areaIndex (2,4,7),true,(11019/62500)⟩⟩, .regular ⟨.polynomial 49,[131, 100, 122, 34, 77],⟨areaIndex (0,2,5),true,(111483/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[53, 88, 7, 97, 23],⟨areaIndex (0,7,8),true,(58919/500000)⟩⟩, .regular ⟨.polynomial 51,[26, 89, 111, 98, 24],⟨areaIndex (1,7,8),true,(11899/100000)⟩⟩,
   .regular ⟨.polynomial 52,[101, 90, 99, 6, 25],⟨areaIndex (5,7,8),true,(12207/100000)⟩⟩, .regular ⟨.polynomial 53,[6, 105, 15, 119, 82],⟨areaIndex (0,2,9),true,(54563/500000)⟩⟩,
   .regular ⟨.polynomial 14,[5, 129, 92, 17, 101, 131, 33],⟨areaIndex (2,4,8),true,(184391/1000000)⟩⟩, .regular ⟨.polynomial 18,[53, 1, 102, 17, 19, 124, 13],⟨areaIndex (2,3,7),true,(198213/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[94, 2, 103, 17, 1, 125, 14],⟨areaIndex (2,4,7),true,(190771/1000000)⟩⟩, .regular ⟨.polynomial 21,[103, 140, 126, 124, 3, 117, 84],⟨areaIndex (0,2,7),true,(126777/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(126777/1000000)⟩, ⟨areaIndex (2,4,7),true,(190771/1000000)⟩, ⟨areaIndex (2,3,7),true,(198213/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(184391/1000000)⟩, ⟨areaIndex (0,2,9),true,(54563/500000)⟩, ⟨areaIndex (5,7,8),true,(12207/100000)⟩,
   ⟨areaIndex (1,7,8),true,(11899/100000)⟩, ⟨areaIndex (0,7,8),true,(58919/500000)⟩, ⟨areaIndex (0,2,5),true,(111483/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(11019/62500)⟩, ⟨areaIndex (0,4,8),true,(121269/1000000)⟩, ⟨areaIndex (0,1,9),true,(11457/100000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 54,[109, 133, 131, 22, 8, 101, 92],⟨areaIndex (3,5,8),true,(53789/500000)⟩⟩, .regular ⟨.polynomial 55,[15, 97, 113, 7, 124, 106, 89],⟨areaIndex (3,7,8),true,(6303/62500)⟩⟩,
   .regular ⟨.polynomial 25,[76, 8, 20, 107, 126, 98, 90],⟨areaIndex (7,8,9),true,(56307/500000)⟩⟩, .regular ⟨.polynomial 56,[95, 3, 4],⟨areaIndex (0,4,7),false,(564029/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[4, 11, 109],⟨areaIndex (0,2,8),true,(67523/200000)⟩⟩, .regular ⟨.polynomial 31,[15, 12, 101],⟨areaIndex (0,4,7),true,(332107/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[13, 133, 3],⟨areaIndex (0,8,9),true,(80863/250000)⟩⟩, .regular ⟨.polynomial 34,[40, 128, 9],⟨areaIndex (1,2,3),true,(447717/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[96, 41, 9],⟨areaIndex (1,4,7),false,(428607/1000000)⟩⟩, .regular ⟨.polynomial 35,[97, 126, 12],⟨areaIndex (1,2,8),false,(498491/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[43, 16, 115],⟨areaIndex (1,2,8),true,(184247/500000)⟩⟩, .regular ⟨.polynomial 58,[128, 17, 107],⟨areaIndex (1,4,7),true,(30499/100000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(30499/100000)⟩, ⟨areaIndex (1,2,8),true,(184247/500000)⟩, ⟨areaIndex (1,2,8),false,(498491/1000000)⟩,
   ⟨areaIndex (1,4,7),false,(428607/1000000)⟩, ⟨areaIndex (1,2,3),true,(447717/1000000)⟩, ⟨areaIndex (0,8,9),true,(80863/250000)⟩,
   ⟨areaIndex (0,4,7),true,(332107/1000000)⟩, ⟨areaIndex (0,2,8),true,(67523/200000)⟩, ⟨areaIndex (0,4,7),false,(564029/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(56307/500000)⟩, ⟨areaIndex (3,7,8),true,(6303/62500)⟩, ⟨areaIndex (3,5,8),true,(53789/500000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 37,[119, 117, 17],⟨areaIndex (2,5,8),true,(30807/100000)⟩⟩, .regular ⟨.polynomial 38,[54, 109, 18],⟨areaIndex (4,5,7),true,(185127/500000)⟩⟩,
   .regular ⟨.polynomial 39,[6],⟨areaIndex (1,2,5),true,(447717/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[107, 16, 9, 15, 35, 125, 115],⟨areaIndex (3,7,9),true,(56707/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,3,9, true⟩,[108, 19, 26, 11, 36, 126, 116],⟨areaIndex (3,8,9),true,(13897/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,0,4, true⟩,[108, 0, 10, 150, 152, 36],⟨areaIndex (0,4,8),true,(62567/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,2,3, false⟩,[14, 114, 25, 0, 39, 130, 20],⟨areaIndex (2,3,8),true,(57883/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[15, 115, 26, 1, 39, 119, 3],⟨areaIndex (3,8,9),true,(224661/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,2,5, false⟩,[108, 23, 137, 9, 5, 104],⟨areaIndex (2,5,8),false,(459997/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,2,5, false⟩,[11, 126, 27, 54, 6, 0],⟨areaIndex (2,5,7),false,(3617/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,3,4, false⟩,[12, 127, 28, 55, 145, 134, 123],⟨areaIndex (3,4,7),true,(133769/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,2,4, false⟩,[14, 119, 29, 140, 148, 24],⟨areaIndex (2,4,8),true,(191979/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(191979/1000000)⟩, ⟨areaIndex (3,4,7),true,(133769/1000000)⟩, ⟨areaIndex (2,5,7),false,(3617/20000)⟩,
   ⟨areaIndex (2,5,8),false,(459997/1000000)⟩, ⟨areaIndex (3,8,9),true,(224661/1000000)⟩, ⟨areaIndex (2,3,8),true,(57883/250000)⟩,
   ⟨areaIndex (0,4,8),true,(62567/500000)⟩, ⟨areaIndex (3,8,9),true,(13897/62500)⟩, ⟨areaIndex (3,7,9),true,(56707/250000)⟩,
   ⟨areaIndex (1,2,5),true,(447717/1000000)⟩, ⟨areaIndex (4,5,7),true,(185127/500000)⟩, ⟨areaIndex (2,5,8),true,(30807/100000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(1,7,4), 8,2,5, false⟩,[15, 120, 30, 141, 9, 108, 2],⟨areaIndex (2,5,8),false,(4411/10000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[67, 24, 12, 6, 168, 42, 165],⟨areaIndex (0,1,8),true,(179981/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[1, 31, 131, 133, 11, 15],⟨areaIndex (1,2,7),true,(172087/1000000)⟩⟩, .regular ⟨.polynomial 42,[25, 24],⟨areaIndex (0,3,9),true,(90039/125000)⟩⟩,
   .regular ⟨.polynomial 43,[124, 25],⟨areaIndex (0,4,9),true,(44529/62500)⟩⟩, .regular ⟨.polynomial 45,[3, 162, 149],⟨areaIndex (0,1,3),true,(365981/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[121, 163, 10],⟨areaIndex (0,8,9),false,(117369/250000)⟩⟩, .regular ⟨.polynomial 59,[119, 4, 32],⟨areaIndex (1,4,7),false,(12907/31250)⟩⟩,
   .regular ⟨.polynomial 59,[120, 5, 20],⟨areaIndex (2,4,7),false,(59761/200000)⟩⟩, .regular ⟨.polynomial 3,[121, 150, 9],⟨areaIndex (1,2,8),false,(490903/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[7, 40, 139],⟨areaIndex (1,2,8),true,(384077/1000000)⟩⟩, .regular ⟨.polynomial 4,[178, 7, 5, 39, 128],⟨areaIndex (0,1,9),true,(118963/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(118963/1000000)⟩, ⟨areaIndex (1,2,8),true,(384077/1000000)⟩, ⟨areaIndex (1,2,8),false,(490903/1000000)⟩,
   ⟨areaIndex (2,4,7),false,(59761/200000)⟩, ⟨areaIndex (1,4,7),false,(12907/31250)⟩, ⟨areaIndex (0,8,9),false,(117369/250000)⟩,
   ⟨areaIndex (0,1,3),true,(365981/1000000)⟩, ⟨areaIndex (0,4,9),true,(44529/62500)⟩, ⟨areaIndex (0,3,9),true,(90039/125000)⟩,
   ⟨areaIndex (1,2,7),true,(172087/1000000)⟩, ⟨areaIndex (0,1,8),true,(179981/1000000)⟩, ⟨areaIndex (2,5,8),false,(4411/10000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 9,[161, 141, 9, 12, 2],⟨areaIndex (2,4,7),true,(99387/500000)⟩⟩, .regular ⟨.polynomial 61,[22, 142, 2, 144, 12],⟨areaIndex (1,2,7),true,(43843/250000)⟩⟩,
   .regular ⟨.polynomial 62,[163, 134, 155, 1, 6],⟨areaIndex (2,4,8),true,(3141/15625)⟩⟩, .regular ⟨.polynomial 51,[1, 135, 27, 144, 6],⟨areaIndex (1,7,8),true,(149507/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[42, 136, 145, 17, 7],⟨areaIndex (3,7,8),true,(51663/500000)⟩⟩, .regular ⟨.polynomial 52,[148, 137, 146, 27, 8],⟨areaIndex (5,7,8),true,(144183/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[6, 152, 14, 166, 129],⟨areaIndex (0,2,9),true,(110879/1000000)⟩⟩, .regular ⟨.polynomial 18,[2, 0, 148, 15, 24, 170, 12],⟨areaIndex (2,3,7),true,(53239/250000)⟩⟩,
   .regular ⟨.polynomial 19,[140, 1, 149, 15, 5, 171, 13],⟨areaIndex (2,4,7),true,(5073/25000)⟩⟩, .regular ⟨.polynomial 34,[7, 166, 1],⟨areaIndex (1,2,3),true,(30083/62500)⟩⟩,
   .regular ⟨.polynomial 57,[134, 8, 1],⟨areaIndex (1,4,7),false,(39759/100000)⟩⟩, .regular ⟨.polynomial 35,[135, 164, 8],⟨areaIndex (1,2,8),false,(240929/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,2,8),false,(240929/500000)⟩, ⟨areaIndex (1,4,7),false,(39759/100000)⟩, ⟨areaIndex (1,2,3),true,(30083/62500)⟩,
   ⟨areaIndex (2,4,7),true,(5073/25000)⟩, ⟨areaIndex (2,3,7),true,(53239/250000)⟩, ⟨areaIndex (0,2,9),true,(110879/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(144183/1000000)⟩, ⟨areaIndex (3,7,8),true,(51663/500000)⟩, ⟨areaIndex (1,7,8),true,(149507/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(3141/15625)⟩, ⟨areaIndex (1,2,7),true,(43843/250000)⟩, ⟨areaIndex (2,4,7),true,(99387/500000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 64,[33, 0, 35],⟨areaIndex (1,5,8),true,(273929/1000000)⟩⟩, .regular ⟨.polynomial 36,[11, 9, 154],⟨areaIndex (1,2,8),true,(417879/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[167, 10, 146],⟨areaIndex (1,4,7),true,(335507/1000000)⟩⟩, .regular ⟨.polynomial 37,[158, 156, 9],⟨areaIndex (2,5,8),true,(330183/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[6],⟨areaIndex (1,2,5),true,(30083/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,2,5, false⟩,[141, 14, 170, 3, 0, 137],⟨areaIndex (2,5,8),false,(52849/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,2,4, false⟩,[6, 159, 14, 16, 179, 15],⟨areaIndex (2,4,7),true,(103553/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,2,5, false⟩,[7, 160, 15, 17, 2, 1],⟨areaIndex (2,5,7),false,(58557/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,5,8, true⟩,[8, 161, 16, 18, 7, 4],⟨areaIndex (5,7,8),true,(31063/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,2,4, false⟩,[10, 153, 17, 174, 182, 2],⟨areaIndex (2,4,8),true,(210777/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,2,5, false⟩,[11, 154, 18, 175, 5, 142, 2],⟨areaIndex (2,5,8),false,(191983/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[0, 2, 164, 166, 6, 9],⟨areaIndex (1,2,7),true,(43559/200000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(43559/200000)⟩, ⟨areaIndex (2,5,8),false,(191983/500000)⟩, ⟨areaIndex (2,4,8),true,(210777/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(31063/200000)⟩, ⟨areaIndex (2,5,7),false,(58557/500000)⟩, ⟨areaIndex (2,4,7),true,(103553/500000)⟩,
   ⟨areaIndex (2,5,8),false,(52849/125000)⟩, ⟨areaIndex (1,2,5),true,(30083/62500)⟩, ⟨areaIndex (2,5,8),true,(330183/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(335507/1000000)⟩, ⟨areaIndex (1,2,8),true,(417879/1000000)⟩, ⟨areaIndex (1,5,8),true,(273929/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[1, 3, 165, 167, 169, 2],⟨areaIndex (2,4,7),true,(43829/200000)⟩⟩, .regular ⟨.polynomial 59,[149, 10, 0],⟨areaIndex (1,2,7),false,(22123/100000)⟩⟩,
   .regular ⟨.polynomial 59,[150, 2, 1],⟨areaIndex (1,4,7),false,(169471/500000)⟩⟩, .regular ⟨.polynomial 60,[3, 23, 168],⟨areaIndex (1,2,8),true,(230151/500000)⟩⟩,
   .regular ⟨.polynomial 65,[1, 24, 160],⟨areaIndex (1,4,8),false,(19287/200000)⟩⟩, .regular ⟨.polynomial 65,[2, 182, 161],⟨areaIndex (1,7,8),false,(76471/500000)⟩⟩,
   .regular ⟨.polynomial 66,[154, 0, 4, 1, 15],⟨areaIndex (1,2,8),false,(417277/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,2,8),false,(417277/1000000)⟩, ⟨areaIndex (1,7,8),false,(76471/500000)⟩, ⟨areaIndex (1,4,8),false,(19287/200000)⟩,
   ⟨areaIndex (1,2,8),true,(230151/500000)⟩, ⟨areaIndex (1,4,7),false,(169471/500000)⟩, ⟨areaIndex (1,2,7),false,(22123/100000)⟩,
   ⟨areaIndex (2,4,7),true,(43829/200000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

theorem excluded (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : False := by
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
  exact false_of_endpoints (l := 3) (u := 0)
    (index := areaIndex (1,2,8)) (low := (230151/500000))
    (high := (417277/1000000)) hb13
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmmmmmStage0
