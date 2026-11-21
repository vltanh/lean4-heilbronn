module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage SE_FH/rmpmppm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEFH.RmpmppmStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(834591/1000000)), ((21139/200000),(562241/1000000)), ((219313/500000),(881577/1000000)), ((83193/200000),(907/1000)), ((219313/500000),(881577/1000000)), ((83193/200000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((96183/500000),(788577/1000000)), ((267689/1000000),(199673/250000)), ((21133/200000),(299051/500000)), ((190259/500000),(907/1000)), ((71/100),(1)), ((119863/1000000),(291229/1000000))]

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
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true,
   Bracket.fact (5,7,9) false, Bracket.fact (5,8,9) false, Bracket.fact (0,2,7) true,
   Bracket.fact (0,7,9) false, Bracket.fact (1,7,9) false, Bracket.fact (1,5,7) false,
   Bracket.fact (0,2,8) true, Bracket.fact (0,8,9) false, Bracket.fact (1,8,9) false,
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true,
   Bracket.fact (0,4,8) false, Bracket.fact (1,3,7) true, Bracket.fact (2,4,7) true,
   Bracket.fact (3,5,8) false, Bracket.fact (0,4,7) false, Bracket.fact (1,3,8) true,
   Bracket.fact (3,5,7) true, Bracket.fact (4,7,9) true, Bracket.fact (4,8,9) true,
   Bracket.fact (2,4,8) true]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(422535856427/500000000000)⟩, ⟨areaIndex (3,4,5),false,(116807/200000)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩,
   ⟨areaIndex (1,3,4),false,(151163471317/200000000000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩,
   ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,2,9),false,(149064574847/250000000000)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩,
   ⟨areaIndex (0,2,3),false,(898425108993/1000000000000)⟩, ⟨areaIndex (0,1,4),false,(103594493947/125000000000)⟩, ⟨areaIndex (0,1,3),false,(875302308569/1000000000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,8,9),true,(279/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(347/500)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (3,8,9),true,(279/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(279/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,9),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(83193/200000)⟩, ⟨areaIndex (2,3,4),true,(118423/1000000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (1,3,8),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(83193/200000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,5),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩,
   ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,7),true,(279/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(93/1000)⟩, ⟨areaIndex (0,2,8),true,(93/1000)⟩,
   ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(347/500)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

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
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (151163471317/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (149064574847/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (898425108993/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (103594493947/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (875302308569/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (83193/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (118423/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (83193/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,2,4) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (4,5,9) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨2,0,1,4,9⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨2,1,4,5,9⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨4,0,2,7,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨4,0,5,8,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨5,2,3,4,8⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨5,3,4,8,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨8,3,4,5,9⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨9,0,2,3,4⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 0 9 3 4 5 8

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 2 4 0 3 5 7

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 2 4 0 7 8 9

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 2 4 5 7 8 9

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 3 5 0 2 4 8

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 3 5 0 4 8 9

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 3 8 0 4 5 9

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 7 8 0 4 5 9

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 7 8 2 4 5 9

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 8 9 0 2 4 7

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 8 9 2 4 5 7

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .affine (0,2,3,7)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (0,2,4,8)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (0,3,4,8)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (0,3,7,9)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (0,4,7,8)

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .affine (2,4,7,8)

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .affine (3,4,5,8)

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (3,5,7,9)

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .affine (4,5,7,8)

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .affine (4,7,8,9)

def clause30 : Clause := [(relation30.index facts true).getD []]

def terms31 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause31 : Clause := [(terms31.index facts).getD []]

theorem clause31_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause31).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms31 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms31,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms32 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms33 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,4)]), ((-1),[(0,7,8)]), ((-1),[(2,7,8)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 0 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms34 : SignedPoly := [((-10137/20000),[]), ((-1),[(0,4,9)]), ((-1),[(0,7,8)]), ((-1),[(7,8,9)])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms34 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 0 9 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms34,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms35 : SignedPoly := [((-10137/20000),[]), ((1),[(2,4,5)]), ((-1),[(2,7,8)]), ((-1),[(5,7,8)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 5 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms36 : SignedPoly := [((-10137/20000),[]), ((1),[(4,5,9)]), ((-1),[(5,7,8)]), ((-1),[(7,8,9)])]

def clause36 : Clause := [(terms36.index facts).getD []]

theorem clause36_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause36).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms36 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 5 9 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms36,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation37 : Relation := .fan (0,1,3) 7

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .fan (0,2,4) 7

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .fan (0,4,7) 8

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .fan (3,4,5) 8

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .fan (3,5,9) 7

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .fan (3,8,9) 7

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .fan (4,8,9) 7

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .plucker ⟨2,0,3,4,5⟩

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .plucker ⟨2,0,3,4,9⟩

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .plucker ⟨3,1,2,8,9⟩

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .plucker ⟨4,2,3,5,9⟩

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .plucker ⟨5,0,2,3,8⟩

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .six 2 7 3 4 5 9

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .six 3 5 2 4 7 8

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .six 4 9 0 2 3 5

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .six 7 8 0 2 4 9

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .fan (0,3,9) 7

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .fan (2,3,8) 7

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .plucker ⟨4,0,2,3,9⟩

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .plucker ⟨5,0,3,8,9⟩

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .six 0 4 2 5 7 8

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .six 2 7 0 3 4 9

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .six 3 5 2 4 7 9

def clause61 : Clause := [(relation61.index facts false).getD []]

def relation62 : Relation := .six 3 7 0 1 2 9

def clause62 : Clause := [(relation62.index facts false).getD []]

def relation63 : Relation := .six 7 8 1 2 3 5

def clause63 : Clause := [(relation63.index facts false).getD []]

def relation64 : Relation := .affine (1,3,7,8)

def clause64 : Clause := [(relation64.index facts false).getD []]

def relation65 : Relation := .affine (2,3,5,7)

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .plucker ⟨0,1,4,5,9⟩

def clause66 : Clause := [(relation66.index facts false).getD []]

def relation67 : Relation := .plucker ⟨4,0,2,5,8⟩

def clause67 : Clause := [(relation67.index facts true).getD []]

def relation68 : Relation := .six 3 5 1 2 7 8

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .six 4 9 0 3 5 8

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .fan (0,3,4) 8

def clause70 : Clause := [(relation70.index facts true).getD []]

def relation71 : Relation := .plucker ⟨8,0,4,5,9⟩

def clause71 : Clause := [(relation71.index facts true).getD []]

def relation72 : Relation := .six 2 4 0 3 5 8

def clause72 : Clause := [(relation72.index facts false).getD []]

def relation73 : Relation := .affine (2,3,7,8)

def clause73 : Clause := [(relation73.index facts false).getD []]

def relation74 : Relation := .plucker ⟨2,1,3,8,9⟩

def clause74 : Clause := [(relation74.index facts true).getD []]

def relation75 : Relation := .plucker ⟨8,0,3,5,9⟩

def clause75 : Clause := [(relation75.index facts true).getD []]

def relation76 : Relation := .affine (0,3,4,7)

def clause76 : Clause := [(relation76.index facts false).getD []]

def relation77 : Relation := .affine (0,4,7,9)

def clause77 : Clause := [(relation77.index facts true).getD []]

def relation78 : Relation := .affine (4,5,7,9)

def clause78 : Clause := [(relation78.index facts false).getD []]

def terms79 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause79 : Clause := [(terms79.index facts).getD []]

theorem clause79_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause79).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms79 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms79,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation80 : Relation := .fan (0,2,3) 7

def clause80 : Clause := [(relation80.index facts true).getD []]

def relation81 : Relation := .fan (0,4,9) 8

def clause81 : Clause := [(relation81.index facts false).getD []]

def relation82 : Relation := .fan (2,3,5) 7

def clause82 : Clause := [(relation82.index facts true).getD []]

def relation83 : Relation := .fan (4,5,7) 8

def clause83 : Clause := [(relation83.index facts true).getD []]

def relation84 : Relation := .six 2 7 3 4 8 9

def clause84 : Clause := [(relation84.index facts true).getD []]

def relation85 : Relation := .six 4 9 0 3 5 7

def clause85 : Clause := [(relation85.index facts true).getD []]

def relation86 : Relation := .six 7 9 0 2 3 8

def clause86 : Clause := [(relation86.index facts true).getD []]

def relation87 : Relation := .six 7 9 3 4 5 8

def clause87 : Clause := [(relation87.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   clause31_holds S hs,
   clause32_holds S hs,
   clause33_holds S hs,
   clause34_holds S hs,
   clause35_holds S hs,
   clause36_holds S hs,
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 false (by decide) (by decide +kernel),
   clause79_holds S hs,
   UpperPairSidePair.equation_clause hs relation80 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation86 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation87 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[8, 53, 47],⟨areaIndex (2,4,8),false,(695577/1000000)⟩⟩, .regular ⟨.polynomial 1,[1, 19, 14],⟨areaIndex (4,8,9),false,(10298/15625)⟩⟩,
   .regular ⟨.polynomial 1,[2, 20, 17],⟨areaIndex (5,8,9),false,(29567/62500)⟩⟩, .regular ⟨.polynomial 2,[62, 30, 58, 42, 7],⟨areaIndex (0,2,9),true,(23583/250000)⟩⟩,
   .regular ⟨.polynomial 3,[44, 31, 43, 34, 8],⟨areaIndex (2,5,9),true,(23583/250000)⟩⟩, .regular ⟨.polynomial 4,[53, 32, 51, 34, 13],⟨areaIndex (4,7,9),true,(25661/250000)⟩⟩,
   .regular ⟨.polynomial 5,[55, 21, 53, 23, 11],⟨areaIndex (4,5,8),true,(25703/250000)⟩⟩, .regular ⟨.polynomial 6,[40, 0, 37, 31, 8],⟨areaIndex (2,5,8),true,(36747/200000)⟩⟩,
   .regular ⟨.polynomial 7,[32, 25, 31, 1, 9],⟨areaIndex (5,8,9),true,(19953/125000)⟩⟩, .regular ⟨.polynomial 8,[33, 24, 29, 2, 6],⟨areaIndex (3,4,8),true,(57741/500000)⟩⟩,
   .regular ⟨.polynomial 9,[6, 35, 56, 41, 16],⟨areaIndex (2,4,9),true,(93141/1000000)⟩⟩, .regular ⟨.polynomial 10,[4, 61, 35, 57, 1, 54, 12],⟨areaIndex (0,8,9),true,(178013/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(178013/1000000)⟩, ⟨areaIndex (2,4,9),true,(93141/1000000)⟩, ⟨areaIndex (3,4,8),true,(57741/500000)⟩,
   ⟨areaIndex (5,8,9),true,(19953/125000)⟩, ⟨areaIndex (2,5,8),true,(36747/200000)⟩, ⟨areaIndex (4,5,8),true,(25703/250000)⟩,
   ⟨areaIndex (4,7,9),true,(25661/250000)⟩, ⟨areaIndex (2,5,9),true,(23583/250000)⟩, ⟨areaIndex (0,2,9),true,(23583/250000)⟩,
   ⟨areaIndex (5,8,9),false,(29567/62500)⟩, ⟨areaIndex (4,8,9),false,(10298/15625)⟩, ⟨areaIndex (2,4,8),false,(695577/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[64, 41, 57, 46, 63, 42, 20],⟨areaIndex (3,5,7),true,(19103/200000)⟩⟩, .regular ⟨.polynomial 12,[55, 2, 25, 68, 1, 42, 12],⟨areaIndex (0,7,9),true,(64521/500000)⟩⟩,
   .regular ⟨.polynomial 13,[28, 3, 26, 44, 5, 43, 13],⟨areaIndex (5,7,9),true,(15823/125000)⟩⟩, .regular ⟨.polynomial 14,[70, 39, 43, 67, 62, 48, 16],⟨areaIndex (0,2,8),true,(110587/500000)⟩⟩,
   .regular ⟨.polynomial 15,[63, 39, 31, 68, 62, 40, 17],⟨areaIndex (0,8,9),true,(49841/250000)⟩⟩, .regular ⟨.polynomial 16,[66, 37, 60, 7, 63, 41, 17],⟨areaIndex (0,3,8),true,(119787/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[67, 30, 61, 34, 64, 32, 18],⟨areaIndex (0,7,8),true,(96843/1000000)⟩⟩, .regular ⟨.polynomial 18,[49, 31, 14, 35, 8, 33, 19],⟨areaIndex (2,7,8),true,(19401/200000)⟩⟩,
   .regular ⟨.polynomial 19,[75, 32, 49, 3, 68, 46, 18],⟨areaIndex (0,2,7),true,(165429/1000000)⟩⟩, .regular ⟨.polynomial 20,[51, 33, 40, 47, 50, 12, 19],⟨areaIndex (2,5,7),true,(159821/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[1, 73, 54],⟨areaIndex (0,2,3),true,(351429/1000000)⟩⟩, .regular ⟨.polynomial 22,[31, 7, 70],⟨areaIndex (2,4,8),false,(567403/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(567403/1000000)⟩, ⟨areaIndex (0,2,3),true,(351429/1000000)⟩, ⟨areaIndex (2,5,7),true,(159821/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(165429/1000000)⟩, ⟨areaIndex (2,7,8),true,(19401/200000)⟩, ⟨areaIndex (0,7,8),true,(96843/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(119787/1000000)⟩, ⟨areaIndex (0,8,9),true,(49841/250000)⟩, ⟨areaIndex (0,2,8),true,(110587/500000)⟩,
   ⟨areaIndex (5,7,9),true,(15823/125000)⟩, ⟨areaIndex (0,7,9),true,(64521/500000)⟩, ⟨areaIndex (3,5,7),true,(19103/200000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[6, 71, 14],⟨areaIndex (0,3,4),true,(328269/1000000)⟩⟩, .regular ⟨.polynomial 24,[76, 11, 46],⟨areaIndex (0,3,9),true,(157521/500000)⟩⟩,
   .regular ⟨.polynomial 25,[73, 7, 42],⟨areaIndex (0,4,7),true,(282843/1000000)⟩⟩, .regular ⟨.polynomial 26,[56, 7, 43],⟨areaIndex (2,4,8),true,(56601/200000)⟩⟩,
   .regular ⟨.polynomial 27,[18, 52, 21],⟨areaIndex (3,4,5),true,(155647/500000)⟩⟩, .regular ⟨.polynomial 28,[16, 50, 14],⟨areaIndex (3,5,9),true,(315099/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[23, 46, 44],⟨areaIndex (4,5,7),true,(72203/250000)⟩⟩, .regular ⟨.polynomial 30,[47, 25, 43],⟨areaIndex (4,8,9),true,(72161/250000)⟩⟩,
   .regular ⟨.polynomial 31,[3],⟨areaIndex (2,3,5),false,(344353/500000)⟩⟩, .regular ⟨.polynomial 32,[63],⟨areaIndex (2,3,4),false,(153/500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[45, 71, 85, 90, 30, 73, 65],⟨areaIndex (2,7,9),true,(93141/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[44, 67, 86, 14, 79, 27, 59],⟨areaIndex (5,7,8),true,(12799/125000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(12799/125000)⟩, ⟨areaIndex (2,7,9),true,(93141/1000000)⟩, ⟨areaIndex (2,3,4),false,(153/500)⟩,
   ⟨areaIndex (2,3,5),false,(344353/500000)⟩, ⟨areaIndex (4,8,9),true,(72161/250000)⟩, ⟨areaIndex (4,5,7),true,(72203/250000)⟩,
   ⟨areaIndex (3,5,9),true,(315099/1000000)⟩, ⟨areaIndex (3,4,5),true,(155647/500000)⟩, ⟨areaIndex (2,4,8),true,(56601/200000)⟩,
   ⟨areaIndex (0,4,7),true,(282843/1000000)⟩, ⟨areaIndex (0,3,9),true,(157521/500000)⟩, ⟨areaIndex (0,3,4),true,(328269/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,4), 8,2,5, false⟩,[44, 8, 83, 20, 90, 38],⟨areaIndex (2,5,8),false,(237859/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,3,4, false⟩,[45, 9, 84, 21, 12, 71],⟨areaIndex (3,4,8),true,(58937/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,5,9, true⟩,[46, 10, 85, 22, 81, 33, 38],⟨areaIndex (5,8,9),false,(444831/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,4,5, false⟩,[44, 7, 22, 86, 88, 56],⟨areaIndex (4,5,8),true,(103831/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[7, 27, 18, 72, 99, 98, 97],⟨areaIndex (0,1,7),true,(136163/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,9, true⟩,[43, 10, 19, 70, 30, 58],⟨areaIndex (4,7,9),true,(4149/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[18, 58, 22, 71, 73, 67, 62],⟨areaIndex (3,7,9),true,(61743/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[44, 3, 67, 5, 20, 98, 97],⟨areaIndex (0,2,8),true,(46929/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[45, 4, 68, 6, 95, 17, 89],⟨areaIndex (0,7,8),true,(12323/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,9, false⟩,[46, 5, 69, 7, 19, 91, 88],⟨areaIndex (0,8,9),true,(14261/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[47, 6, 70, 8, 12, 13],⟨areaIndex (2,3,8),false,(252663/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, true⟩,[48, 7, 71, 9, 80, 77],⟨areaIndex (2,5,8),true,(184461/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(184461/1000000)⟩, ⟨areaIndex (2,3,8),false,(252663/500000)⟩, ⟨areaIndex (0,8,9),true,(14261/62500)⟩,
   ⟨areaIndex (0,7,8),true,(12323/100000)⟩, ⟨areaIndex (0,2,8),true,(46929/200000)⟩, ⟨areaIndex (3,7,9),true,(61743/500000)⟩,
   ⟨areaIndex (4,7,9),true,(4149/40000)⟩, ⟨areaIndex (0,1,7),true,(136163/1000000)⟩, ⟨areaIndex (4,5,8),true,(103831/1000000)⟩,
   ⟨areaIndex (5,8,9),false,(444831/1000000)⟩, ⟨areaIndex (3,4,8),true,(58937/500000)⟩, ⟨areaIndex (2,5,8),false,(237859/500000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,4,9, false⟩,[49, 8, 72, 10, 73, 48],⟨areaIndex (4,8,9),false,(543733/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,5,9, false⟩,[50, 9, 73, 11, 19, 66],⟨areaIndex (5,8,9),true,(166529/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,0,2, false⟩,[1, 62, 8, 66, 105, 6, 46],⟨areaIndex (0,2,7),true,(44733/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,2,5, true⟩,[2, 63, 9, 67, 81, 3, 46],⟨areaIndex (2,5,7),true,(53523/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,5,9, false⟩,[3, 64, 10, 68, 69, 2],⟨areaIndex (5,7,9),true,(150469/1000000)⟩⟩, .regular ⟨.polynomial 33,[8, 33],⟨areaIndex (0,2,4),true,(145417/200000)⟩⟩,
   .regular ⟨.polynomial 34,[9, 66],⟨areaIndex (0,4,9),true,(18077/25000)⟩⟩, .regular ⟨.polynomial 35,[35, 19],⟨areaIndex (2,4,5),true,(706247/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[20, 68],⟨areaIndex (4,5,9),true,(351121/500000)⟩⟩, .regular ⟨.polynomial 37,[16, 108, 94],⟨areaIndex (0,1,3),true,(322163/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[66, 7, 87],⟨areaIndex (0,4,7),false,(35307/62500)⟩⟩, .regular ⟨.polynomial 0,[67, 15, 106],⟨areaIndex (2,4,8),false,(138483/250000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(138483/250000)⟩, ⟨areaIndex (0,4,7),false,(35307/62500)⟩, ⟨areaIndex (0,1,3),true,(322163/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(351121/500000)⟩, ⟨areaIndex (2,4,5),true,(706247/1000000)⟩, ⟨areaIndex (0,4,9),true,(18077/25000)⟩,
   ⟨areaIndex (0,2,4),true,(145417/200000)⟩, ⟨areaIndex (5,7,9),true,(150469/1000000)⟩, ⟨areaIndex (2,5,7),true,(53523/250000)⟩,
   ⟨areaIndex (0,2,7),true,(44733/200000)⟩, ⟨areaIndex (5,8,9),true,(166529/1000000)⟩, ⟨areaIndex (4,8,9),false,(543733/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 39,[107, 15, 76],⟨areaIndex (0,4,7),true,(30923/100000)⟩⟩, .regular ⟨.polynomial 40,[23, 85, 21],⟨areaIndex (3,4,5),true,(62941/200000)⟩⟩,
   .regular ⟨.polynomial 41,[49, 19, 9],⟨areaIndex (3,5,9),true,(36947/100000)⟩⟩, .regular ⟨.polynomial 42,[85, 20, 75],⟨areaIndex (3,8,9),true,(154743/500000)⟩⟩,
   .regular ⟨.polynomial 43,[80, 22, 76],⟨areaIndex (4,8,9),true,(11589/40000)⟩⟩, .regular ⟨.polynomial 2,[124, 54, 11, 104, 69],⟨areaIndex (0,2,9),true,(19663/200000)⟩⟩,
   .regular ⟨.polynomial 44,[74, 33, 120, 100, 10],⟨areaIndex (0,2,3),false,(105511/125000)⟩⟩, .regular ⟨.polynomial 45,[13, 98, 1, 101, 0],⟨areaIndex (2,4,9),true,(46951/500000)⟩⟩,
   .regular ⟨.polynomial 3,[108, 0, 107, 12, 72],⟨areaIndex (2,5,9),true,(23977/250000)⟩⟩, .regular ⟨.polynomial 46,[103, 0, 100, 13, 36],⟨areaIndex (2,4,9),true,(5593/50000)⟩⟩,
   .regular ⟨.polynomial 47,[111, 6, 106, 101, 23],⟨areaIndex (1,3,9),true,(6769/62500)⟩⟩, .regular ⟨.polynomial 4,[10, 1, 16, 100, 79],⟨areaIndex (4,7,9),true,(28879/250000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(28879/250000)⟩, ⟨areaIndex (1,3,9),true,(6769/62500)⟩, ⟨areaIndex (2,4,9),true,(5593/50000)⟩,
   ⟨areaIndex (2,5,9),true,(23977/250000)⟩, ⟨areaIndex (2,4,9),true,(46951/500000)⟩, ⟨areaIndex (0,2,3),false,(105511/125000)⟩,
   ⟨areaIndex (0,2,9),true,(19663/200000)⟩, ⟨areaIndex (4,8,9),true,(11589/40000)⟩, ⟨areaIndex (3,8,9),true,(154743/500000)⟩,
   ⟨areaIndex (3,5,9),true,(36947/100000)⟩, ⟨areaIndex (3,4,5),true,(62941/200000)⟩, ⟨areaIndex (0,4,7),true,(30923/100000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 5,[121, 7, 119, 15, 77],⟨areaIndex (4,5,8),true,(6551/62500)⟩⟩, .regular ⟨.polynomial 48,[17, 98, 3, 11, 73],⟨areaIndex (2,3,4),true,(119379/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[128, 98, 118, 107, 37],⟨areaIndex (0,3,5),true,(99499/1000000)⟩⟩, .regular ⟨.polynomial 6,[108, 2, 19, 99, 76],⟨areaIndex (2,5,8),true,(187113/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[100, 19, 13, 3, 77],⟨areaIndex (5,8,9),true,(178131/1000000)⟩⟩, .regular ⟨.polynomial 8,[101, 12, 13, 4, 38],⟨areaIndex (3,4,8),true,(16687/125000)⟩⟩,
   .regular ⟨.polynomial 11,[3, 107, 123, 4, 129, 22, 86],⟨areaIndex (3,5,7),true,(97593/1000000)⟩⟩, .regular ⟨.polynomial 12,[34, 9, 91, 25, 33, 108, 19],⟨areaIndex (0,7,9),true,(11579/62500)⟩⟩,
   .regular ⟨.polynomial 13,[44, 10, 92, 24, 3, 109, 20],⟨areaIndex (5,7,9),true,(33831/200000)⟩⟩, .regular ⟨.polynomial 50,[19, 46, 18, 110, 106, 29, 81],⟨areaIndex (2,3,7),true,(49453/500000)⟩⟩,
   .regular ⟨.polynomial 51,[111, 106, 62, 20, 54, 3, 49],⟨areaIndex (4,7,8),true,(24247/250000)⟩⟩, .regular ⟨.polynomial 16,[132, 19, 126, 5, 28, 107, 83],⟨areaIndex (0,3,8),true,(32081/250000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(32081/250000)⟩, ⟨areaIndex (4,7,8),true,(24247/250000)⟩, ⟨areaIndex (2,3,7),true,(49453/500000)⟩,
   ⟨areaIndex (5,7,9),true,(33831/200000)⟩, ⟨areaIndex (0,7,9),true,(11579/62500)⟩, ⟨areaIndex (3,5,7),true,(97593/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(16687/125000)⟩, ⟨areaIndex (5,8,9),true,(178131/1000000)⟩, ⟨areaIndex (2,5,8),true,(187113/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(99499/1000000)⟩, ⟨areaIndex (2,3,4),true,(119379/1000000)⟩, ⟨areaIndex (4,5,8),true,(6551/62500)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 52,[51, 89, 9, 14, 138, 109, 27],⟨areaIndex (0,2,3),false,(835007/1000000)⟩⟩, .regular ⟨.polynomial 53,[31, 97, 15, 40, 19, 2, 90],⟨areaIndex (2,7,8),true,(103323/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[35, 137, 4],⟨areaIndex (0,2,3),true,(415571/1000000)⟩⟩, .regular ⟨.polynomial 23,[3, 134, 9],⟨areaIndex (0,3,4),true,(17741/50000)⟩⟩,
   .regular ⟨.polynomial 24,[139, 8, 45],⟨areaIndex (0,3,9),true,(1607/4000)⟩⟩, .regular ⟨.polynomial 25,[136, 44, 6],⟨areaIndex (0,4,7),true,(156609/500000)⟩⟩,
   .regular ⟨.polynomial 26,[119, 4, 7],⟨areaIndex (2,4,8),true,(293311/1000000)⟩⟩, .regular ⟨.polynomial 27,[13, 115, 18],⟨areaIndex (3,4,5),true,(20707/62500)⟩⟩,
   .regular ⟨.polynomial 30,[9, 20, 104],⟨areaIndex (4,8,9),true,(9547/31250)⟩⟩, .regular ⟨.polynomial 31,[1],⟨areaIndex (2,3,5),false,(41793/62500)⟩⟩,
   .regular ⟨.polynomial 32,[38],⟨areaIndex (2,3,4),false,(293753/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[106, 132, 146, 54, 29, 134, 126],⟨areaIndex (2,7,9),true,(23391/250000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(23391/250000)⟩, ⟨areaIndex (2,3,4),false,(293753/1000000)⟩, ⟨areaIndex (2,3,5),false,(41793/62500)⟩,
   ⟨areaIndex (4,8,9),true,(9547/31250)⟩, ⟨areaIndex (3,4,5),true,(20707/62500)⟩, ⟨areaIndex (2,4,8),true,(293311/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(156609/500000)⟩, ⟨areaIndex (0,3,9),true,(1607/4000)⟩, ⟨areaIndex (0,3,4),true,(17741/50000)⟩,
   ⟨areaIndex (0,2,3),true,(415571/1000000)⟩, ⟨areaIndex (2,7,8),true,(103323/1000000)⟩, ⟨areaIndex (0,2,3),false,(835007/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[11, 14, 147, 45, 140, 20, 120],⟨areaIndex (5,7,8),true,(103481/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,4,9, true⟩,[105, 126, 7, 46, 42, 27],⟨areaIndex (4,7,9),true,(58011/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,2,9, false⟩,[39, 15, 53, 145, 32, 28, 2],⟨areaIndex (2,8,9),true,(9837/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,3, true⟩,[104, 6, 53, 146, 110, 102, 28],⟨areaIndex (1,3,8),false,(740393/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,2,4, true⟩,[105, 7, 54, 147, 108, 30],⟨areaIndex (2,4,8),false,(68507/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,4,5, false⟩,[106, 8, 55, 148, 150, 44],⟨areaIndex (4,5,8),true,(106483/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,5,9, true⟩,[107, 9, 56, 149, 145, 102],⟨areaIndex (5,8,9),false,(107541/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[3, 125, 138, 140, 142, 134, 4],⟨areaIndex (2,7,9),true,(46837/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[10, 25, 52, 22, 163, 46, 161],⟨areaIndex (0,1,7),true,(16637/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[58, 127, 19, 23, 159, 30, 149],⟨areaIndex (0,5,7),true,(11791/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[5, 23, 20, 135, 137, 131, 42],⟨areaIndex (3,7,9),true,(25947/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[108, 5, 131, 29, 20, 53, 161],⟨areaIndex (0,2,8),true,(252781/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(252781/1000000)⟩, ⟨areaIndex (3,7,9),true,(25947/200000)⟩, ⟨areaIndex (0,5,7),true,(11791/125000)⟩,
   ⟨areaIndex (0,1,7),true,(16637/100000)⟩, ⟨areaIndex (2,7,9),true,(46837/500000)⟩, ⟨areaIndex (5,8,9),false,(107541/250000)⟩,
   ⟨areaIndex (4,5,8),true,(106483/1000000)⟩, ⟨areaIndex (2,4,8),false,(68507/125000)⟩, ⟨areaIndex (1,3,8),false,(740393/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(9837/100000)⟩, ⟨areaIndex (4,7,9),true,(58011/500000)⟩, ⟨areaIndex (5,7,8),true,(103481/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[109, 6, 132, 30, 159, 18, 2],⟨areaIndex (0,7,8),true,(12837/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,9, false⟩,[110, 7, 133, 31, 20, 54, 152],⟨areaIndex (0,8,9),true,(31203/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[111, 8, 134, 32, 15, 16],⟨areaIndex (2,3,8),false,(121767/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, true⟩,[112, 9, 135, 33, 144, 55],⟨areaIndex (2,5,8),true,(1883/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,4,9, false⟩,[113, 10, 136, 34, 137, 112],⟨areaIndex (4,8,9),false,(539473/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,0,2, false⟩,[0, 125, 15, 30, 59, 5, 47],⟨areaIndex (0,2,7),true,(239929/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,2,5, true⟩,[1, 126, 16, 31, 58, 2, 45],⟨areaIndex (2,5,7),true,(110497/500000)⟩⟩, .regular ⟨.polynomial 33,[6, 29],⟨areaIndex (0,2,4),true,(738543/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[7, 128],⟨areaIndex (0,4,9),true,(36411/50000)⟩⟩, .regular ⟨.polynomial 35,[31, 20],⟨areaIndex (2,4,5),true,(356827/500000)⟩⟩,
   .regular ⟨.polynomial 36,[21, 130],⟨areaIndex (4,5,9),true,(703331/1000000)⟩⟩, .regular ⟨.polynomial 37,[14, 170, 156],⟨areaIndex (0,1,3),true,(35237/100000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(35237/100000)⟩, ⟨areaIndex (4,5,9),true,(703331/1000000)⟩, ⟨areaIndex (2,4,5),true,(356827/500000)⟩,
   ⟨areaIndex (0,4,9),true,(36411/50000)⟩, ⟨areaIndex (0,2,4),true,(738543/1000000)⟩, ⟨areaIndex (2,5,7),true,(110497/500000)⟩,
   ⟨areaIndex (0,2,7),true,(239929/1000000)⟩, ⟨areaIndex (4,8,9),false,(539473/1000000)⟩, ⟨areaIndex (2,5,8),true,(1883/10000)⟩,
   ⟨areaIndex (2,3,8),false,(121767/250000)⟩, ⟨areaIndex (0,8,9),true,(31203/125000)⟩, ⟨areaIndex (0,7,8),true,(12837/100000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 38,[128, 6, 149],⟨areaIndex (0,4,7),false,(68581/125000)⟩⟩, .regular ⟨.polynomial 0,[129, 13, 168],⟨areaIndex (2,4,8),false,(133949/250000)⟩⟩,
   .regular ⟨.polynomial 54,[173, 42, 15],⟨areaIndex (0,3,9),true,(407999/1000000)⟩⟩, .regular ⟨.polynomial 55,[12, 37, 145],⟨areaIndex (2,3,7),false,(58149/200000)⟩⟩,
   .regular ⟨.polynomial 40,[46, 148, 22],⟨areaIndex (3,4,5),true,(332979/1000000)⟩⟩, .regular ⟨.polynomial 41,[46, 18, 44],⟨areaIndex (3,5,9),true,(396483/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[148, 19, 138],⟨areaIndex (3,8,9),true,(63147/200000)⟩⟩, .regular ⟨.polynomial 43,[44, 29, 139],⟨areaIndex (4,8,9),true,(30601/100000)⟩⟩,
   .regular ⟨.polynomial 56,[187, 177, 185, 12, 138],⟨areaIndex (0,2,5),true,(1458/15625)⟩⟩, .regular ⟨.polynomial 2,[188, 59, 13, 168, 133],⟨areaIndex (0,2,9),true,(25483/250000)⟩⟩,
   .regular ⟨.polynomial 2,[189, 60, 14, 169, 137],⟨areaIndex (1,2,4),true,(132639/1000000)⟩⟩, .regular ⟨.polynomial 3,[171, 61, 170, 13, 135],⟨areaIndex (2,5,9),true,(98949/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(98949/1000000)⟩, ⟨areaIndex (1,2,4),true,(132639/1000000)⟩, ⟨areaIndex (0,2,9),true,(25483/250000)⟩,
   ⟨areaIndex (0,2,5),true,(1458/15625)⟩, ⟨areaIndex (4,8,9),true,(30601/100000)⟩, ⟨areaIndex (3,8,9),true,(63147/200000)⟩,
   ⟨areaIndex (3,5,9),true,(396483/1000000)⟩, ⟨areaIndex (3,4,5),true,(332979/1000000)⟩, ⟨areaIndex (2,3,7),false,(58149/200000)⟩,
   ⟨areaIndex (0,3,9),true,(407999/1000000)⟩, ⟨areaIndex (2,4,8),false,(133949/250000)⟩, ⟨areaIndex (0,4,7),false,(68581/125000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 46,[58, 0, 163, 14, 38],⟨areaIndex (2,4,9),true,(58459/500000)⟩⟩, .regular ⟨.polynomial 47,[174, 6, 169, 164, 22],⟨areaIndex (1,3,9),true,(113557/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[18, 159, 46, 1, 139],⟨areaIndex (2,3,4),true,(31293/250000)⟩⟩, .regular ⟨.polynomial 5,[184, 7, 182, 16, 140],⟨areaIndex (4,5,8),true,(26663/250000)⟩⟩,
   .regular ⟨.polynomial 58,[180, 10, 179, 160, 33],⟨areaIndex (0,3,5),true,(3307/31250)⟩⟩, .regular ⟨.polynomial 7,[161, 18, 11, 1, 138],⟨areaIndex (5,8,9),true,(184399/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[162, 10, 11, 2, 35],⟨areaIndex (3,4,8),true,(144439/1000000)⟩⟩, .regular ⟨.polynomial 59,[24, 186, 42, 23, 53, 188, 18],⟨areaIndex (2,5,8),true,(194271/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[3, 169, 34, 5, 191, 22, 148],⟨areaIndex (3,5,7),true,(49921/500000)⟩⟩, .regular ⟨.polynomial 12,[32, 8, 153, 25, 31, 170, 19],⟨areaIndex (0,7,9),true,(199531/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[45, 9, 154, 24, 4, 171, 20],⟨areaIndex (5,7,9),true,(178459/1000000)⟩⟩, .regular ⟨.polynomial 60,[55, 39, 168, 29, 20, 172, 148],⟨areaIndex (2,3,7),true,(106227/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(106227/1000000)⟩, ⟨areaIndex (5,7,9),true,(178459/1000000)⟩, ⟨areaIndex (0,7,9),true,(199531/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(49921/500000)⟩, ⟨areaIndex (2,5,8),true,(194271/1000000)⟩, ⟨areaIndex (3,4,8),true,(144439/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(184399/1000000)⟩, ⟨areaIndex (0,3,5),true,(3307/31250)⟩, ⟨areaIndex (4,5,8),true,(26663/250000)⟩,
   ⟨areaIndex (2,3,4),true,(31293/250000)⟩, ⟨areaIndex (1,3,9),true,(113557/1000000)⟩, ⟨areaIndex (2,4,9),true,(58459/500000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 51,[173, 168, 58, 19, 53, 3, 50],⟨areaIndex (4,7,8),true,(108179/1000000)⟩⟩, .regular ⟨.polynomial 61,[174, 19, 41, 20, 12, 4, 51],⟨areaIndex (4,7,9),true,(23849/200000)⟩⟩,
   .regular ⟨.polynomial 62,[205, 39, 185, 197, 16, 183, 22],⟨areaIndex (0,1,9),true,(2077/20000)⟩⟩, .regular ⟨.polynomial 16,[196, 20, 190, 8, 30, 171, 147],⟨areaIndex (0,3,8),true,(65391/500000)⟩⟩,
   .regular ⟨.polynomial 52,[54, 153, 11, 15, 19, 173, 29],⟨areaIndex (0,2,3),false,(100857/125000)⟩⟩, .regular ⟨.polynomial 53,[33, 161, 16, 40, 19, 4, 154],⟨areaIndex (2,7,8),true,(107619/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[191, 53, 188, 0, 190, 172, 56],⟨areaIndex (1,7,8),true,(94271/1000000)⟩⟩, .regular ⟨.polynomial 21,[37, 202, 7],⟨areaIndex (0,2,3),true,(109789/250000)⟩⟩,
   .regular ⟨.polynomial 23,[4, 199, 13],⟨areaIndex (0,3,4),true,(368221/1000000)⟩⟩, .regular ⟨.polynomial 24,[204, 11, 46],⟨areaIndex (0,3,9),true,(211133/500000)⟩⟩,
   .regular ⟨.polynomial 25,[201, 45, 9],⟨areaIndex (0,4,7),true,(329549/1000000)⟩⟩, .regular ⟨.polynomial 64,[192, 4, 177],⟨areaIndex (1,3,8),true,(280271/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(280271/1000000)⟩, ⟨areaIndex (0,4,7),true,(329549/1000000)⟩, ⟨areaIndex (0,3,9),true,(211133/500000)⟩,
   ⟨areaIndex (0,3,4),true,(368221/1000000)⟩, ⟨areaIndex (0,2,3),true,(109789/250000)⟩, ⟨areaIndex (1,7,8),true,(94271/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(107619/1000000)⟩, ⟨areaIndex (0,2,3),false,(100857/125000)⟩, ⟨areaIndex (0,3,8),true,(65391/500000)⟩,
   ⟨areaIndex (0,1,9),true,(2077/20000)⟩, ⟨areaIndex (4,7,9),true,(23849/200000)⟩, ⟨areaIndex (4,7,8),true,(108179/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 65,[12, 41, 15],⟨areaIndex (2,3,5),true,(427063/1000000)⟩⟩, .regular ⟨.polynomial 26,[186, 7, 12],⟨areaIndex (2,4,8),true,(154399/500000)⟩⟩,
   .regular ⟨.polynomial 27,[19, 182, 22],⟨areaIndex (3,4,5),true,(344091/1000000)⟩⟩, .regular ⟨.polynomial 30,[14, 13, 171],⟨areaIndex (4,8,9),true,(40053/125000)⟩⟩,
   .regular ⟨.polynomial 31,[1],⟨areaIndex (2,3,5),false,(655909/1000000)⟩⟩, .regular ⟨.polynomial 31,[4],⟨areaIndex (3,4,5),false,(572937/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[44],⟨areaIndex (2,3,4),false,(143173/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[174, 200, 214, 58, 33, 202, 194],⟨areaIndex (2,7,9),true,(93949/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[15, 20, 215, 50, 208, 24, 188],⟨areaIndex (5,7,8),true,(3271/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,4,9, true⟩,[173, 194, 10, 51, 48, 32],⟨areaIndex (4,7,9),true,(120527/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,2,9, false⟩,[45, 21, 57, 213, 36, 33, 2],⟨areaIndex (2,8,9),true,(100897/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[172, 7, 57, 214, 226, 36, 206],⟨areaIndex (1,2,8),true,(52121/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(52121/500000)⟩, ⟨areaIndex (2,8,9),true,(100897/1000000)⟩, ⟨areaIndex (4,7,9),true,(120527/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(3271/31250)⟩, ⟨areaIndex (2,7,9),true,(93949/1000000)⟩, ⟨areaIndex (2,3,4),false,(143173/500000)⟩,
   ⟨areaIndex (3,4,5),false,(572937/1000000)⟩, ⟨areaIndex (2,3,5),false,(655909/1000000)⟩, ⟨areaIndex (4,8,9),true,(40053/125000)⟩,
   ⟨areaIndex (3,4,5),true,(344091/1000000)⟩, ⟨areaIndex (2,4,8),true,(154399/500000)⟩, ⟨areaIndex (2,3,5),true,(427063/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,4), 8,1,3, true⟩,[173, 8, 58, 215, 179, 171, 34],⟨areaIndex (1,3,8),false,(368463/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,2,4, true⟩,[174, 9, 59, 216, 177, 36],⟨areaIndex (2,4,8),false,(526039/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,4,5, false⟩,[175, 10, 60, 217, 219, 51],⟨areaIndex (4,5,8),true,(4327/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,5,9, true⟩,[176, 11, 61, 218, 214, 171],⟨areaIndex (5,8,9),false,(207131/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[3, 194, 21, 209, 211, 203, 5],⟨areaIndex (2,7,9),true,(23499/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[12, 32, 58, 29, 232, 53, 230],⟨areaIndex (0,1,7),true,(45097/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[63, 196, 24, 30, 45, 37, 218],⟨areaIndex (0,5,7),true,(95893/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[5, 30, 25, 204, 206, 200, 48],⟨areaIndex (3,7,9),true,(132377/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[14, 5, 200, 37, 24, 60, 47],⟨areaIndex (0,2,8),true,(16459/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[15, 6, 201, 38, 228, 22, 2],⟨areaIndex (0,7,8),true,(66063/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,9, false⟩,[16, 7, 202, 39, 24, 61, 221],⟨areaIndex (0,8,9),true,(258277/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[17, 8, 203, 40, 16, 18],⟨areaIndex (2,3,8),false,(472081/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(472081/1000000)⟩, ⟨areaIndex (0,8,9),true,(258277/1000000)⟩, ⟨areaIndex (0,7,8),true,(66063/500000)⟩,
   ⟨areaIndex (0,2,8),true,(16459/62500)⟩, ⟨areaIndex (3,7,9),true,(132377/1000000)⟩, ⟨areaIndex (0,5,7),true,(95893/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(45097/250000)⟩, ⟨areaIndex (2,7,9),true,(23499/250000)⟩, ⟨areaIndex (5,8,9),false,(207131/500000)⟩,
   ⟨areaIndex (4,5,8),true,(4327/40000)⟩, ⟨areaIndex (2,4,8),false,(526039/1000000)⟩, ⟨areaIndex (1,3,8),false,(368463/500000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,2,5, true⟩,[18, 9, 204, 41, 23, 62],⟨areaIndex (2,5,8),true,(98237/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,4,9, false⟩,[19, 10, 205, 42, 206, 181],⟨areaIndex (4,8,9),false,(16587/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,0,2, false⟩,[0, 194, 16, 37, 66, 5, 52],⟨areaIndex (0,2,7),true,(125063/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,1,2, false⟩,[1, 195, 17, 38, 52, 15, 222],⟨areaIndex (1,2,7),true,(51249/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,2,5, true⟩,[2, 196, 18, 39, 66, 3, 52],⟨areaIndex (2,5,7),true,(114399/500000)⟩⟩, .regular ⟨.polynomial 33,[7, 35],⟨areaIndex (0,2,4),true,(149319/200000)⟩⟩,
   .regular ⟨.polynomial 34,[8, 198],⟨areaIndex (0,4,9),true,(91497/125000)⟩⟩, .regular ⟨.polynomial 35,[37, 22],⟨areaIndex (2,4,5),true,(719141/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[23, 200],⟨areaIndex (4,5,9),true,(352261/500000)⟩⟩, .regular ⟨.polynomial 37,[15, 240, 226],⟨areaIndex (0,1,3),true,(91597/250000)⟩⟩,
   .regular ⟨.polynomial 38,[198, 7, 219],⟨areaIndex (0,4,7),false,(538451/1000000)⟩⟩, .regular ⟨.polynomial 0,[199, 14, 238],⟨areaIndex (2,4,8),false,(525233/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(525233/1000000)⟩, ⟨areaIndex (0,4,7),false,(538451/1000000)⟩, ⟨areaIndex (0,1,3),true,(91597/250000)⟩,
   ⟨areaIndex (4,5,9),true,(352261/500000)⟩, ⟨areaIndex (2,4,5),true,(719141/1000000)⟩, ⟨areaIndex (0,4,9),true,(91497/125000)⟩,
   ⟨areaIndex (0,2,4),true,(149319/200000)⟩, ⟨areaIndex (2,5,7),true,(114399/500000)⟩, ⟨areaIndex (1,2,7),true,(51249/500000)⟩,
   ⟨areaIndex (0,2,7),true,(125063/500000)⟩, ⟨areaIndex (4,8,9),false,(16587/31250)⟩, ⟨areaIndex (2,5,8),true,(98237/500000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 54,[243, 50, 16],⟨areaIndex (0,3,9),true,(106227/250000)⟩⟩, .regular ⟨.polynomial 55,[13, 43, 215],⟨areaIndex (2,3,7),false,(135731/500000)⟩⟩,
   .regular ⟨.polynomial 40,[55, 218, 23],⟨areaIndex (3,4,5),true,(172807/500000)⟩⟩, .regular ⟨.polynomial 41,[54, 19, 52],⟨areaIndex (3,5,9),true,(205339/500000)⟩⟩,
   .regular ⟨.polynomial 42,[218, 20, 208],⟨areaIndex (3,8,9),true,(318377/1000000)⟩⟩, .regular ⟨.polynomial 43,[52, 31, 209],⟨areaIndex (4,8,9),true,(160853/500000)⟩⟩,
   .regular ⟨.polynomial 56,[257, 247, 255, 12, 208],⟨areaIndex (0,2,5),true,(11777/125000)⟩⟩, .regular ⟨.polynomial 66,[256, 12, 52, 248, 209],⟨areaIndex (0,5,9),true,(93793/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[259, 67, 14, 239, 204],⟨areaIndex (0,2,9),true,(103503/1000000)⟩⟩, .regular ⟨.polynomial 2,[260, 68, 15, 240, 208],⟨areaIndex (1,2,4),true,(33671/250000)⟩⟩,
   .regular ⟨.polynomial 3,[242, 69, 241, 14, 206],⟨areaIndex (2,5,9),true,(100213/1000000)⟩⟩, .regular ⟨.polynomial 46,[68, 0, 234, 15, 42],⟨areaIndex (2,4,9),true,(121089/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(121089/1000000)⟩, ⟨areaIndex (2,5,9),true,(100213/1000000)⟩, ⟨areaIndex (1,2,4),true,(33671/250000)⟩,
   ⟨areaIndex (0,2,9),true,(103503/1000000)⟩, ⟨areaIndex (0,5,9),true,(93793/1000000)⟩, ⟨areaIndex (0,2,5),true,(11777/125000)⟩,
   ⟨areaIndex (4,8,9),true,(160853/500000)⟩, ⟨areaIndex (3,8,9),true,(318377/1000000)⟩, ⟨areaIndex (3,5,9),true,(205339/500000)⟩,
   ⟨areaIndex (3,4,5),true,(172807/500000)⟩, ⟨areaIndex (2,3,7),false,(135731/500000)⟩, ⟨areaIndex (0,3,9),true,(106227/250000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 47,[245, 7, 48, 235, 24],⟨areaIndex (1,3,9),true,(117933/1000000)⟩⟩, .regular ⟨.polynomial 57,[19, 230, 52, 1, 210],⟨areaIndex (2,3,4),true,(32387/250000)⟩⟩,
   .regular ⟨.polynomial 67,[255, 48, 253, 18, 214],⟨areaIndex (4,5,8),true,(2711/25000)⟩⟩, .regular ⟨.polynomial 58,[251, 11, 7, 231, 35],⟨areaIndex (0,3,5),true,(113251/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[232, 19, 12, 1, 46],⟨areaIndex (5,8,9),true,(24011/125000)⟩⟩, .regular ⟨.polynomial 8,[233, 11, 12, 2, 37],⟨areaIndex (3,4,8),true,(77781/500000)⟩⟩,
   .regular ⟨.polynomial 59,[25, 257, 45, 24, 60, 259, 19],⟨areaIndex (2,5,8),true,(203239/1000000)⟩⟩, .regular ⟨.polynomial 11,[3, 240, 36, 5, 262, 23, 219],⟨areaIndex (3,5,7),true,(50951/500000)⟩⟩,
   .regular ⟨.polynomial 12,[34, 8, 224, 26, 33, 241, 20],⟨areaIndex (0,7,9),true,(208387/1000000)⟩⟩, .regular ⟨.polynomial 13,[48, 9, 225, 25, 4, 242, 21],⟨areaIndex (5,7,9),true,(185477/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[61, 41, 239, 31, 21, 243, 219],⟨areaIndex (2,3,7),true,(27663/250000)⟩⟩, .regular ⟨.polynomial 68,[31, 239, 65, 253, 47, 3, 54],⟨areaIndex (1,7,8),true,(98977/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(98977/1000000)⟩, ⟨areaIndex (2,3,7),true,(27663/250000)⟩, ⟨areaIndex (5,7,9),true,(185477/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(208387/1000000)⟩, ⟨areaIndex (3,5,7),true,(50951/500000)⟩, ⟨areaIndex (2,5,8),true,(203239/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(77781/500000)⟩, ⟨areaIndex (5,8,9),true,(24011/125000)⟩, ⟨areaIndex (0,3,5),true,(113251/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(2711/25000)⟩, ⟨areaIndex (2,3,4),true,(32387/250000)⟩, ⟨areaIndex (1,3,9),true,(117933/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 51,[245, 240, 66, 21, 58, 4, 55],⟨areaIndex (4,7,8),true,(29467/250000)⟩⟩, .regular ⟨.polynomial 61,[246, 21, 44, 22, 13, 5, 56],⟨areaIndex (4,7,9),true,(12657/100000)⟩⟩,
   .regular ⟨.polynomial 62,[277, 42, 257, 269, 17, 255, 24],⟨areaIndex (0,1,9),true,(11267/100000)⟩⟩, .regular ⟨.polynomial 52,[58, 224, 11, 15, 20, 244, 30],⟨areaIndex (0,2,3),false,(157501/200000)⟩⟩,
   .regular ⟨.polynomial 69,[12, 22, 244, 33, 264, 245, 220],⟨areaIndex (0,3,8),true,(133901/1000000)⟩⟩, .regular ⟨.polynomial 53,[35, 233, 17, 43, 20, 4, 226],⟨areaIndex (2,7,8),true,(6933/62500)⟩⟩,
   .regular ⟨.polynomial 21,[39, 273, 7],⟨areaIndex (0,2,3),true,(226889/500000)⟩⟩, .regular ⟨.polynomial 23,[2, 270, 13],⟨areaIndex (0,3,4),true,(382463/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[275, 11, 48],⟨areaIndex (0,3,9),true,(108441/250000)⟩⟩, .regular ⟨.polynomial 25,[272, 47, 8],⟨areaIndex (0,4,7),true,(171497/500000)⟩⟩,
   .regular ⟨.polynomial 64,[263, 10, 248],⟨areaIndex (1,3,8),true,(284977/1000000)⟩⟩, .regular ⟨.polynomial 65,[12, 42, 15],⟨areaIndex (2,3,5),true,(55169/125000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(55169/125000)⟩, ⟨areaIndex (1,3,8),true,(284977/1000000)⟩, ⟨areaIndex (0,4,7),true,(171497/500000)⟩,
   ⟨areaIndex (0,3,9),true,(108441/250000)⟩, ⟨areaIndex (0,3,4),true,(382463/1000000)⟩, ⟨areaIndex (0,2,3),true,(226889/500000)⟩,
   ⟨areaIndex (2,7,8),true,(6933/62500)⟩, ⟨areaIndex (0,3,8),true,(133901/1000000)⟩, ⟨areaIndex (0,2,3),false,(157501/200000)⟩,
   ⟨areaIndex (0,1,9),true,(11267/100000)⟩, ⟨areaIndex (4,7,9),true,(12657/100000)⟩, ⟨areaIndex (4,7,8),true,(29467/250000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 26,[257, 6, 11],⟨areaIndex (2,4,8),true,(80449/250000)⟩⟩, .regular ⟨.polynomial 27,[19, 253, 22],⟨areaIndex (3,4,5),true,(178501/500000)⟩⟩,
   .regular ⟨.polynomial 30,[13, 12, 242],⟨areaIndex (4,8,9),true,(168719/500000)⟩⟩, .regular ⟨.polynomial 31,[1],⟨areaIndex (2,3,5),false,(321499/500000)⟩⟩,
   .regular ⟨.polynomial 31,[4],⟨areaIndex (3,4,5),false,(69831/125000)⟩⟩, .regular ⟨.polynomial 32,[27],⟨areaIndex (2,4,5),false,(217613/250000)⟩⟩,
   .regular ⟨.polynomial 32,[46],⟨areaIndex (2,3,4),false,(280859/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[246, 272, 286, 61, 34, 274, 266],⟨areaIndex (2,7,9),true,(18823/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[16, 21, 287, 53, 280, 25, 260],⟨areaIndex (5,7,8),true,(53009/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,0,2, true⟩,[245, 266, 11, 54, 245],⟨areaIndex (0,2,7),false,(445583/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,2,9, false⟩,[47, 21, 60, 285, 37, 34, 2],⟨areaIndex (2,8,9),true,(25697/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,0,9, true⟩,[244, 8, 60, 286, 244],⟨areaIndex (0,8,9),false,(449699/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,8,9),false,(449699/1000000)⟩, ⟨areaIndex (2,8,9),true,(25697/250000)⟩, ⟨areaIndex (0,2,7),false,(445583/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(53009/500000)⟩, ⟨areaIndex (2,7,9),true,(18823/200000)⟩, ⟨areaIndex (2,3,4),false,(280859/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(217613/250000)⟩, ⟨areaIndex (3,4,5),false,(69831/125000)⟩, ⟨areaIndex (2,3,5),false,(321499/500000)⟩,
   ⟨areaIndex (4,8,9),true,(168719/500000)⟩, ⟨areaIndex (3,4,5),true,(178501/500000)⟩, ⟨areaIndex (2,4,8),true,(80449/250000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[245, 9, 61, 287, 299, 38, 279],⟨areaIndex (1,2,8),true,(6577/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,3, true⟩,[246, 10, 62, 288, 252, 244, 36],⟨areaIndex (1,3,8),false,(735289/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,2,4, true⟩,[247, 11, 63, 289, 250, 38],⟨areaIndex (2,4,8),false,(516931/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,3,4, false⟩,[248, 12, 64, 290, 19, 268],⟨areaIndex (3,4,8),true,(7823/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,4,5, false⟩,[249, 13, 65, 291, 293, 55],⟨areaIndex (4,5,8),true,(110099/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,5,9, true⟩,[250, 14, 66, 292, 45, 245],⟨areaIndex (5,8,9),false,(24739/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[4, 268, 30, 283, 285, 277, 7],⟨areaIndex (2,7,9),true,(94237/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[15, 35, 62, 32, 306, 57, 304],⟨areaIndex (0,1,7),true,(190279/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[68, 270, 26, 33, 49, 40, 292],⟨areaIndex (0,5,7),true,(48999/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[6, 32, 27, 278, 280, 274, 52],⟨areaIndex (3,7,9),true,(133547/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[17, 5, 274, 6, 27, 64, 51],⟨areaIndex (0,2,8),true,(136841/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[18, 6, 275, 7, 302, 25, 2],⟨areaIndex (0,7,8),true,(136017/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(136017/1000000)⟩, ⟨areaIndex (0,2,8),true,(136841/500000)⟩, ⟨areaIndex (3,7,9),true,(133547/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(48999/500000)⟩, ⟨areaIndex (0,1,7),true,(190279/1000000)⟩, ⟨areaIndex (2,7,9),true,(94237/1000000)⟩,
   ⟨areaIndex (5,8,9),false,(24739/62500)⟩, ⟨areaIndex (4,5,8),true,(110099/1000000)⟩, ⟨areaIndex (3,4,8),true,(7823/50000)⟩,
   ⟨areaIndex (2,4,8),false,(516931/1000000)⟩, ⟨areaIndex (1,3,8),false,(735289/1000000)⟩, ⟨areaIndex (1,2,8),true,(6577/62500)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,0,9, false⟩,[19, 7, 276, 8, 27, 65, 52],⟨areaIndex (0,8,9),true,(53407/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[20, 8, 277, 9, 18, 21],⟨areaIndex (2,3,8),false,(455989/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, true⟩,[21, 9, 278, 10, 26, 66],⟨areaIndex (2,5,8),true,(206699/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,4,9, false⟩,[22, 10, 279, 11, 280, 255],⟨areaIndex (4,8,9),false,(259757/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,0,2, false⟩,[0, 268, 38, 39, 70, 5, 55],⟨areaIndex (0,2,7),true,(130043/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,1,2, false⟩,[1, 269, 39, 40, 55, 16, 296],⟨areaIndex (1,2,7),true,(51721/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,2,5, true⟩,[2, 270, 40, 41, 70, 3, 55],⟨areaIndex (2,5,7),true,(29619/125000)⟩⟩, .regular ⟨.polynomial 33,[7, 37],⟨areaIndex (0,2,4),true,(150759/200000)⟩⟩,
   .regular ⟨.polynomial 34,[8, 272],⟨areaIndex (0,4,9),true,(735867/1000000)⟩⟩, .regular ⟨.polynomial 35,[39, 24],⟨areaIndex (2,4,5),true,(180949/250000)⟩⟩,
   .regular ⟨.polynomial 36,[25, 274],⟨areaIndex (4,5,9),true,(176467/250000)⟩⟩, .regular ⟨.polynomial 38,[271, 6, 292],⟨areaIndex (0,4,7),false,(528491/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,4,7),false,(528491/1000000)⟩, ⟨areaIndex (4,5,9),true,(176467/250000)⟩, ⟨areaIndex (2,4,5),true,(180949/250000)⟩,
   ⟨areaIndex (0,4,9),true,(735867/1000000)⟩, ⟨areaIndex (0,2,4),true,(150759/200000)⟩, ⟨areaIndex (2,5,7),true,(29619/125000)⟩,
   ⟨areaIndex (1,2,7),true,(51721/500000)⟩, ⟨areaIndex (0,2,7),true,(130043/500000)⟩, ⟨areaIndex (4,8,9),false,(259757/500000)⟩,
   ⟨areaIndex (2,5,8),true,(206699/1000000)⟩, ⟨areaIndex (2,3,8),false,(455989/1000000)⟩, ⟨areaIndex (0,8,9),true,(53407/200000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 0,[272, 13, 311],⟨areaIndex (2,4,8),false,(102979/200000)⟩⟩, .regular ⟨.polynomial 70,[44, 312, 21],⟨areaIndex (0,3,4),true,(383361/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[317, 53, 16],⟨areaIndex (0,3,9),true,(217467/500000)⟩⟩, .regular ⟨.polynomial 39,[314, 15, 50],⟨areaIndex (0,4,7),true,(69377/200000)⟩⟩,
   .regular ⟨.polynomial 55,[14, 46, 290],⟨areaIndex (2,3,7),false,(252061/1000000)⟩⟩, .regular ⟨.polynomial 40,[25, 293, 24],⟨areaIndex (3,4,5),true,(359559/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[58, 20, 56],⟨areaIndex (3,5,9),true,(210463/500000)⟩⟩, .regular ⟨.polynomial 42,[293, 21, 283],⟨areaIndex (3,8,9),true,(319547/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[331, 321, 329, 12, 282],⟨areaIndex (0,2,5),true,(5939/62500)⟩⟩, .regular ⟨.polynomial 66,[330, 12, 54, 322, 283],⟨areaIndex (0,5,9),true,(95219/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[333, 70, 14, 313, 278],⟨areaIndex (0,2,9),true,(52433/500000)⟩⟩, .regular ⟨.polynomial 2,[334, 71, 15, 314, 282],⟨areaIndex (1,2,4),true,(136457/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(136457/1000000)⟩, ⟨areaIndex (0,2,9),true,(52433/500000)⟩, ⟨areaIndex (0,5,9),true,(95219/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(5939/62500)⟩, ⟨areaIndex (3,8,9),true,(319547/1000000)⟩, ⟨areaIndex (3,5,9),true,(210463/500000)⟩,
   ⟨areaIndex (3,4,5),true,(359559/1000000)⟩, ⟨areaIndex (2,3,7),false,(252061/1000000)⟩, ⟨areaIndex (0,4,7),true,(69377/200000)⟩,
   ⟨areaIndex (0,3,9),true,(217467/500000)⟩, ⟨areaIndex (0,3,4),true,(383361/1000000)⟩, ⟨areaIndex (2,4,8),false,(102979/200000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 44,[284, 44, 3, 70, 14],⟨areaIndex (0,2,3),false,(383079/500000)⟩⟩, .regular ⟨.polynomial 3,[317, 73, 316, 15, 281],⟨areaIndex (2,5,9),true,(10127/100000)⟩⟩,
   .regular ⟨.polynomial 46,[72, 0, 309, 16, 46],⟨areaIndex (2,4,9),true,(125089/1000000)⟩⟩, .regular ⟨.polynomial 47,[320, 7, 52, 310, 25],⟨areaIndex (1,3,9),true,(61647/500000)⟩⟩,
   .regular ⟨.polynomial 57,[20, 305, 14, 1, 285],⟨areaIndex (2,3,4),true,(26827/200000)⟩⟩, .regular ⟨.polynomial 67,[330, 52, 328, 19, 289],⟨areaIndex (4,5,8),true,(55151/500000)⟩⟩,
   .regular ⟨.polynomial 58,[326, 11, 8, 306, 36],⟨areaIndex (0,3,5),true,(121269/1000000)⟩⟩, .regular ⟨.polynomial 7,[307, 20, 12, 1, 50],⟨areaIndex (5,8,9),true,(200617/1000000)⟩⟩,
   .regular ⟨.polynomial 71,[331, 0, 328, 53, 44],⟨areaIndex (4,5,8),true,(13909/125000)⟩⟩, .regular ⟨.polynomial 8,[309, 54, 13, 0, 39],⟨areaIndex (3,4,8),true,(169111/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[27, 333, 49, 26, 64, 335, 22],⟨areaIndex (2,5,8),true,(13277/62500)⟩⟩, .regular ⟨.polynomial 11,[4, 316, 38, 6, 338, 25, 295],⟨areaIndex (3,5,7),true,(52029/500000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(52029/500000)⟩, ⟨areaIndex (2,5,8),true,(13277/62500)⟩, ⟨areaIndex (3,4,8),true,(169111/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(13909/125000)⟩, ⟨areaIndex (5,8,9),true,(200617/1000000)⟩, ⟨areaIndex (0,3,5),true,(121269/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(55151/500000)⟩, ⟨areaIndex (2,3,4),true,(26827/200000)⟩, ⟨areaIndex (1,3,9),true,(61647/500000)⟩,
   ⟨areaIndex (2,4,9),true,(125089/1000000)⟩, ⟨areaIndex (2,5,9),true,(10127/100000)⟩, ⟨areaIndex (0,2,3),false,(383079/500000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 72,[5, 59, 312, 28, 332, 7, 54],⟨areaIndex (0,3,8),true,(139699/1000000)⟩⟩, .regular ⟨.polynomial 12,[37, 10, 301, 29, 36, 318, 24],⟨areaIndex (0,7,9),true,(8697/40000)⟩⟩,
   .regular ⟨.polynomial 13,[53, 11, 302, 28, 6, 319, 25],⟨areaIndex (5,7,9),true,(96361/500000)⟩⟩, .regular ⟨.polynomial 60,[25, 44, 316, 34, 24, 320, 296],⟨areaIndex (2,3,7),true,(57243/500000)⟩⟩,
   .regular ⟨.polynomial 68,[34, 316, 70, 330, 51, 4, 60],⟨areaIndex (1,7,8),true,(12969/125000)⟩⟩, .regular ⟨.polynomial 51,[322, 317, 71, 23, 64, 5, 61],⟨areaIndex (4,7,8),true,(63779/500000)⟩⟩,
   .regular ⟨.polynomial 61,[323, 23, 47, 24, 15, 6, 62],⟨areaIndex (4,7,9),true,(6691/50000)⟩⟩, .regular ⟨.polynomial 62,[354, 45, 334, 346, 20, 332, 26],⟨areaIndex (0,1,9),true,(122277/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[36, 308, 17, 44, 21, 2, 301],⟨areaIndex (2,7,8),true,(114179/1000000)⟩⟩, .regular ⟨.polynomial 19,[59, 41, 37, 309, 326, 44, 29],⟨areaIndex (2,8,9),false,(78729/200000)⟩⟩,
   .regular ⟨.polynomial 21,[41, 349, 6],⟨areaIndex (0,2,3),true,(116893/250000)⟩⟩, .regular ⟨.polynomial 23,[10, 346, 13],⟨areaIndex (0,3,4),true,(40181/100000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(40181/100000)⟩, ⟨areaIndex (0,2,3),true,(116893/250000)⟩, ⟨areaIndex (2,8,9),false,(78729/200000)⟩,
   ⟨areaIndex (2,7,8),true,(114179/1000000)⟩, ⟨areaIndex (0,1,9),true,(122277/1000000)⟩, ⟨areaIndex (4,7,9),true,(6691/50000)⟩,
   ⟨areaIndex (4,7,8),true,(63779/500000)⟩, ⟨areaIndex (1,7,8),true,(12969/125000)⟩, ⟨areaIndex (2,3,7),true,(57243/500000)⟩,
   ⟨areaIndex (5,7,9),true,(96361/500000)⟩, ⟨areaIndex (0,7,9),true,(8697/40000)⟩, ⟨areaIndex (0,3,8),true,(139699/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 24,[351, 10, 50],⟨areaIndex (0,3,9),true,(110993/250000)⟩⟩, .regular ⟨.polynomial 25,[348, 49, 7],⟨areaIndex (0,4,7),true,(14263/40000)⟩⟩,
   .regular ⟨.polynomial 65,[10, 43, 14],⟨areaIndex (2,3,5),true,(56937/125000)⟩⟩, .regular ⟨.polynomial 73,[11, 6, 325],⟨areaIndex (2,3,8),true,(64333/200000)⟩⟩,
   .regular ⟨.polynomial 26,[333, 7, 10],⟨areaIndex (2,4,8),true,(334737/1000000)⟩⟩, .regular ⟨.polynomial 27,[19, 329, 20],⟨areaIndex (3,4,5),true,(373383/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[73, 330, 21],⟨areaIndex (3,4,8),false,(44297/125000)⟩⟩, .regular ⟨.polynomial 30,[13, 12, 319],⟨areaIndex (4,8,9),true,(177189/500000)⟩⟩,
   .regular ⟨.polynomial 31,[2],⟨areaIndex (2,3,5),false,(626617/1000000)⟩⟩, .regular ⟨.polynomial 31,[6],⟨areaIndex (3,4,5),false,(68063/125000)⟩⟩,
   .regular ⟨.polynomial 32,[48],⟨areaIndex (2,3,4),false,(69051/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[322, 348, 362, 63, 36, 350, 342],⟨areaIndex (2,7,9),true,(4713/50000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(4713/50000)⟩, ⟨areaIndex (2,3,4),false,(69051/250000)⟩, ⟨areaIndex (3,4,5),false,(68063/125000)⟩,
   ⟨areaIndex (2,3,5),false,(626617/1000000)⟩, ⟨areaIndex (4,8,9),true,(177189/500000)⟩, ⟨areaIndex (3,4,8),false,(44297/125000)⟩,
   ⟨areaIndex (3,4,5),true,(373383/1000000)⟩, ⟨areaIndex (2,4,8),true,(334737/1000000)⟩, ⟨areaIndex (2,3,8),true,(64333/200000)⟩,
   ⟨areaIndex (2,3,5),true,(56937/125000)⟩, ⟨areaIndex (0,4,7),true,(14263/40000)⟩, ⟨areaIndex (0,3,9),true,(110993/250000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[35, 20, 363, 55, 356, 25, 336],⟨areaIndex (5,7,8),true,(107497/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,2,9, false⟩,[49, 19, 61, 360, 38, 34, 1],⟨areaIndex (2,8,9),true,(52377/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,0,9, true⟩,[319, 6, 61, 361, 319],⟨areaIndex (0,8,9),false,(432759/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[320, 7, 62, 362, 374, 39, 354],⟨areaIndex (1,2,8),true,(13273/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,1,3, true⟩,[321, 8, 63, 363, 327, 319, 36],⟨areaIndex (1,3,8),false,(366767/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,2,4, true⟩,[322, 9, 64, 364, 325, 38],⟨areaIndex (2,4,8),false,(63467/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,3,4, false⟩,[323, 10, 65, 365, 18, 343],⟨areaIndex (3,4,8),true,(171611/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,4,5, false⟩,[324, 11, 66, 366, 368, 56],⟨areaIndex (4,5,8),true,(112031/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,5,9, true⟩,[325, 12, 67, 367, 46, 320],⟨areaIndex (5,8,9),false,(377179/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[4, 343, 28, 358, 360, 352, 7],⟨areaIndex (2,7,9),true,(9449/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[68, 344, 25, 30, 49, 39, 366],⟨areaIndex (0,5,7),true,(100491/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,3,4, true⟩,[69, 345, 26, 31, 12, 16],⟨areaIndex (3,4,7),false,(124849/500000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(124849/500000)⟩, ⟨areaIndex (0,5,7),true,(100491/1000000)⟩, ⟨areaIndex (2,7,9),true,(9449/100000)⟩,
   ⟨areaIndex (5,8,9),false,(377179/1000000)⟩, ⟨areaIndex (4,5,8),true,(112031/1000000)⟩, ⟨areaIndex (3,4,8),true,(171611/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(63467/125000)⟩, ⟨areaIndex (1,3,8),false,(366767/500000)⟩, ⟨areaIndex (1,2,8),true,(13273/125000)⟩,
   ⟨areaIndex (0,8,9),false,(432759/1000000)⟩, ⟨areaIndex (2,8,9),true,(52377/500000)⟩, ⟨areaIndex (5,7,8),true,(107497/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[6, 30, 27, 353, 355, 349, 52],⟨areaIndex (3,7,9),true,(26899/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[15, 5, 349, 6, 26, 65, 52],⟨areaIndex (0,2,8),true,(284191/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[16, 6, 350, 7, 377, 24, 3],⟨areaIndex (0,7,8),true,(70189/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,9, false⟩,[17, 7, 351, 8, 26, 66, 53],⟨areaIndex (0,8,9),true,(55279/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[18, 8, 352, 9, 17, 19],⟨areaIndex (2,3,8),false,(218921/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, true⟩,[19, 9, 353, 10, 26, 67],⟨areaIndex (2,5,8),true,(10867/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,3,4, true⟩,[20, 10, 354, 11, 20],⟨areaIndex (3,4,8),false,(339473/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,4,9, false⟩,[21, 11, 355, 12, 356, 331],⟨areaIndex (4,8,9),false,(507729/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,0,2, false⟩,[0, 344, 37, 38, 72, 6, 57],⟨areaIndex (0,2,7),true,(270993/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,2,5, true⟩,[1, 345, 38, 39, 71, 3, 55],⟨areaIndex (2,5,7),true,(245889/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[7, 37],⟨areaIndex (0,2,4),true,(761407/1000000)⟩⟩, .regular ⟨.polynomial 34,[8, 347],⟨areaIndex (0,4,9),true,(185057/250000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(185057/250000)⟩, ⟨areaIndex (0,2,4),true,(761407/1000000)⟩, ⟨areaIndex (2,5,7),true,(245889/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(270993/1000000)⟩, ⟨areaIndex (4,8,9),false,(507729/1000000)⟩, ⟨areaIndex (3,4,8),false,(339473/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(10867/50000)⟩, ⟨areaIndex (2,3,8),false,(218921/500000)⟩, ⟨areaIndex (0,8,9),true,(55279/200000)⟩,
   ⟨areaIndex (0,7,8),true,(70189/500000)⟩, ⟨areaIndex (0,2,8),true,(284191/1000000)⟩, ⟨areaIndex (3,7,9),true,(26899/200000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 35,[39, 23],⟨areaIndex (2,4,5),true,(364263/500000)⟩⟩, .regular ⟨.polynomial 36,[24, 349],⟨areaIndex (4,5,9),true,(707347/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[346, 5, 367],⟨areaIndex (0,4,7),false,(32349/62500)⟩⟩, .regular ⟨.polynomial 0,[347, 13, 386],⟨areaIndex (2,4,8),false,(252193/500000)⟩⟩,
   .regular ⟨.polynomial 70,[51, 387, 21],⟨areaIndex (0,3,4),true,(40431/100000)⟩⟩, .regular ⟨.polynomial 54,[392, 51, 16],⟨areaIndex (0,3,9),true,(11123/25000)⟩⟩,
   .regular ⟨.polynomial 55,[13, 45, 364],⟨areaIndex (2,3,7),false,(230663/1000000)⟩⟩, .regular ⟨.polynomial 40,[24, 367, 23],⟨areaIndex (3,4,5),true,(188321/500000)⟩⟩,
   .regular ⟨.polynomial 41,[56, 19, 53],⟨areaIndex (3,5,9),true,(17251/40000)⟩⟩, .regular ⟨.polynomial 42,[367, 20, 357],⟨areaIndex (3,8,9),true,(64099/200000)⟩⟩,
   .regular ⟨.polynomial 56,[405, 395, 403, 11, 356],⟨areaIndex (0,2,5),true,(47939/500000)⟩⟩, .regular ⟨.polynomial 66,[404, 11, 51, 396, 357],⟨areaIndex (0,5,9),true,(96787/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(96787/1000000)⟩, ⟨areaIndex (0,2,5),true,(47939/500000)⟩, ⟨areaIndex (3,8,9),true,(64099/200000)⟩,
   ⟨areaIndex (3,5,9),true,(17251/40000)⟩, ⟨areaIndex (3,4,5),true,(188321/500000)⟩, ⟨areaIndex (2,3,7),false,(230663/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(11123/25000)⟩, ⟨areaIndex (0,3,4),true,(40431/100000)⟩, ⟨areaIndex (2,4,8),false,(252193/500000)⟩,
   ⟨areaIndex (0,4,7),false,(32349/62500)⟩, ⟨areaIndex (4,5,9),true,(707347/1000000)⟩, ⟨areaIndex (2,4,5),true,(364263/500000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 2,[407, 69, 13, 387, 352],⟨areaIndex (0,2,9),true,(53129/500000)⟩⟩, .regular ⟨.polynomial 44,[357, 40, 2, 68, 12],⟨areaIndex (0,2,3),false,(370303/500000)⟩⟩,
   .regular ⟨.polynomial 74,[34, 381, 389, 46, 52],⟨areaIndex (1,2,3),true,(2527/25000)⟩⟩, .regular ⟨.polynomial 3,[391, 72, 390, 14, 355],⟨areaIndex (2,5,9),true,(102317/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[71, 0, 383, 15, 43],⟨areaIndex (2,4,9),true,(130027/1000000)⟩⟩, .regular ⟨.polynomial 57,[18, 378, 12, 0, 358],⟨areaIndex (2,3,4),true,(28037/200000)⟩⟩,
   .regular ⟨.polynomial 5,[403, 46, 401, 16, 359],⟨areaIndex (4,5,8),true,(112187/1000000)⟩⟩, .regular ⟨.polynomial 58,[399, 10, 7, 379, 34],⟨areaIndex (0,3,5),true,(65101/500000)⟩⟩,
   .regular ⟨.polynomial 7,[380, 18, 11, 1, 46],⟨areaIndex (5,8,9),true,(209671/1000000)⟩⟩, .regular ⟨.polynomial 75,[401, 11, 29, 381, 36],⟨areaIndex (0,3,8),true,(147173/1000000)⟩⟩,
   .regular ⟨.polynomial 71,[405, 1, 402, 50, 43],⟨areaIndex (4,5,8),true,(60607/500000)⟩⟩, .regular ⟨.polynomial 8,[383, 51, 13, 0, 38],⟨areaIndex (3,4,8),true,(1523/8000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(1523/8000)⟩, ⟨areaIndex (4,5,8),true,(60607/500000)⟩, ⟨areaIndex (0,3,8),true,(147173/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(209671/1000000)⟩, ⟨areaIndex (0,3,5),true,(65101/500000)⟩, ⟨areaIndex (4,5,8),true,(112187/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(28037/200000)⟩, ⟨areaIndex (2,4,9),true,(130027/1000000)⟩, ⟨areaIndex (2,5,9),true,(102317/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(2527/25000)⟩, ⟨areaIndex (0,2,3),false,(370303/500000)⟩, ⟨areaIndex (0,2,9),true,(53129/500000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 8,[384, 52, 14, 1, 29],⟨areaIndex (5,8,9),true,(661/3125)⟩⟩, .regular ⟨.polynomial 59,[27, 408, 48, 26, 64, 410, 22],⟨areaIndex (2,5,8),true,(222833/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[6, 391, 39, 8, 413, 25, 370],⟨areaIndex (3,5,7),true,(106569/1000000)⟩⟩, .regular ⟨.polynomial 12,[36, 10, 375, 28, 35, 392, 23],⟨areaIndex (0,7,9),true,(227541/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[51, 11, 376, 27, 3, 393, 24],⟨areaIndex (5,7,9),true,(2513/12500)⟩⟩, .regular ⟨.polynomial 60,[24, 43, 390, 32, 23, 394, 370],⟨areaIndex (2,3,7),true,(119053/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[413, 21, 58, 10, 30, 390, 56],⟨areaIndex (0,8,9),true,(71207/250000)⟩⟩, .regular ⟨.polynomial 51,[396, 391, 70, 23, 62, 4, 58],⟨areaIndex (4,7,8),true,(139361/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[397, 23, 46, 24, 15, 5, 59],⟨areaIndex (4,7,9),true,(142917/1000000)⟩⟩, .regular ⟨.polynomial 62,[428, 44, 408, 420, 20, 406, 26],⟨areaIndex (0,1,9),true,(33641/250000)⟩⟩,
   .regular ⟨.polynomial 53,[35, 382, 17, 43, 21, 2, 375],⟨areaIndex (2,7,8),true,(118017/1000000)⟩⟩, .regular ⟨.polynomial 63,[20, 58, 409, 0, 411, 393, 62],⟨areaIndex (1,7,8),true,(21897/200000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(21897/200000)⟩, ⟨areaIndex (2,7,8),true,(118017/1000000)⟩, ⟨areaIndex (0,1,9),true,(33641/250000)⟩,
   ⟨areaIndex (4,7,9),true,(142917/1000000)⟩, ⟨areaIndex (4,7,8),true,(139361/1000000)⟩, ⟨areaIndex (0,8,9),true,(71207/250000)⟩,
   ⟨areaIndex (2,3,7),true,(119053/1000000)⟩, ⟨areaIndex (5,7,9),true,(2513/12500)⟩, ⟨areaIndex (0,7,9),true,(227541/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(106569/1000000)⟩, ⟨areaIndex (2,5,8),true,(222833/1000000)⟩, ⟨areaIndex (5,8,9),true,(661/3125)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 21,[39, 423, 6],⟨areaIndex (0,2,3),true,(241523/500000)⟩⟩, .regular ⟨.polynomial 76,[424, 34, 49],⟨areaIndex (0,3,4),false,(337141/500000)⟩⟩,
   .regular ⟨.polynomial 23,[16, 421, 14],⟨areaIndex (0,3,4),true,(107637/250000)⟩⟩, .regular ⟨.polynomial 24,[426, 11, 50],⟨areaIndex (0,3,9),true,(113759/250000)⟩⟩,
   .regular ⟨.polynomial 25,[423, 49, 8],⟨areaIndex (0,4,7),true,(372739/1000000)⟩⟩, .regular ⟨.polynomial 77,[382, 13, 8],⟨areaIndex (0,4,7),false,(509679/1000000)⟩⟩,
   .regular ⟨.polynomial 77,[1, 14, 9],⟨areaIndex (0,4,9),true,(743197/1000000)⟩⟩, .regular ⟨.polynomial 65,[13, 45, 16],⟨areaIndex (2,3,5),true,(471511/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[409, 9, 12],⟨areaIndex (2,4,8),true,(175189/500000)⟩⟩, .regular ⟨.polynomial 27,[21, 405, 22],⟨areaIndex (3,4,5),true,(404589/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[19, 57, 17],⟨areaIndex (3,5,9),true,(55263/125000)⟩⟩, .regular ⟨.polynomial 29,[24, 15, 70],⟨areaIndex (4,5,7),true,(46009/125000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(46009/125000)⟩, ⟨areaIndex (3,5,9),true,(55263/125000)⟩, ⟨areaIndex (3,4,5),true,(404589/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(175189/500000)⟩, ⟨areaIndex (2,3,5),true,(471511/1000000)⟩, ⟨areaIndex (0,4,9),true,(743197/1000000)⟩,
   ⟨areaIndex (0,4,7),false,(509679/1000000)⟩, ⟨areaIndex (0,4,7),true,(372739/1000000)⟩, ⟨areaIndex (0,3,9),true,(113759/250000)⟩,
   ⟨areaIndex (0,3,4),true,(107637/250000)⟩, ⟨areaIndex (0,3,4),false,(337141/500000)⟩, ⟨areaIndex (0,2,3),true,(241523/500000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 78,[0, 15, 19],⟨areaIndex (4,5,9),true,(712029/1000000)⟩⟩, .regular ⟨.polynomial 30,[17, 16, 397],⟨areaIndex (4,8,9),true,(187639/500000)⟩⟩,
   .regular ⟨.polynomial 79,[35],⟨areaIndex (1,2,5),true,(2527/25000)⟩⟩, .regular ⟨.polynomial 31,[5],⟨areaIndex (2,3,5),false,(595411/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[8],⟨areaIndex (3,4,5),false,(528489/1000000)⟩⟩, .regular ⟨.polynomial 32,[52],⟨areaIndex (2,3,4),false,(135737/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[40, 24, 441, 57, 434, 28, 414],⟨areaIndex (5,7,8),true,(109303/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,3, true⟩,[17, 31, 438, 33, 402, 394],⟨areaIndex (1,3,8),false,(364249/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,2,9, false⟩,[14, 24, 65, 439, 43, 39, 70],⟨areaIndex (2,8,9),true,(21499/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,0,9, true⟩,[398, 7, 26, 440, 398],⟨areaIndex (0,8,9),false,(411859/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,2,4, true⟩,[399, 8, 27, 441, 402, 41],⟨areaIndex (2,4,8),false,(30587/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,3,4, false⟩,[400, 9, 28, 442, 20, 420],⟨areaIndex (3,4,8),true,(96703/500000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(96703/500000)⟩, ⟨areaIndex (2,4,8),false,(30587/62500)⟩, ⟨areaIndex (0,8,9),false,(411859/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(21499/200000)⟩, ⟨areaIndex (1,3,8),false,(364249/500000)⟩, ⟨areaIndex (5,7,8),true,(109303/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(135737/500000)⟩, ⟨areaIndex (3,4,5),false,(528489/1000000)⟩, ⟨areaIndex (2,3,5),false,(595411/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(2527/25000)⟩, ⟨areaIndex (4,8,9),true,(187639/500000)⟩, ⟨areaIndex (4,5,9),true,(712029/1000000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[4, 418, 24, 433, 435, 427, 3],⟨areaIndex (2,7,9),true,(1897/20000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[68, 419, 26, 31, 50, 41, 441],⟨areaIndex (0,5,7),true,(51819/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[3, 30, 27, 427, 429, 423, 52],⟨areaIndex (3,7,9),true,(136231/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[10, 40, 423, 3, 26, 64, 52],⟨areaIndex (0,2,8),true,(150897/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[11, 41, 424, 4, 451, 23, 2],⟨areaIndex (0,7,8),true,(146119/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,9, false⟩,[12, 42, 425, 5, 25, 22, 53],⟨areaIndex (0,8,9),true,(58541/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[13, 43, 426, 6, 12, 14],⟨areaIndex (2,3,8),false,(100461/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, true⟩,[14, 44, 427, 7, 23, 66],⟨areaIndex (2,5,8),true,(118173/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,3,4, true⟩,[15, 45, 428, 8, 15],⟨areaIndex (3,4,8),false,(12571/40000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,4,9, false⟩,[16, 46, 429, 9, 430, 405],⟨areaIndex (4,8,9),false,(240603/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,5,9, false⟩,[17, 47, 430, 10, 23, 21],⟨areaIndex (5,8,9),true,(113349/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,5,9, true⟩,[407, 0, 21, 48, 407],⟨areaIndex (5,8,9),false,(17429/50000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (5,8,9),false,(17429/50000)⟩, ⟨areaIndex (5,8,9),true,(113349/500000)⟩, ⟨areaIndex (4,8,9),false,(240603/500000)⟩,
   ⟨areaIndex (3,4,8),false,(12571/40000)⟩, ⟨areaIndex (2,5,8),true,(118173/500000)⟩, ⟨areaIndex (2,3,8),false,(100461/250000)⟩,
   ⟨areaIndex (0,8,9),true,(58541/200000)⟩, ⟨areaIndex (0,7,8),true,(146119/1000000)⟩, ⟨areaIndex (0,2,8),true,(150897/500000)⟩,
   ⟨areaIndex (3,7,9),true,(136231/1000000)⟩, ⟨areaIndex (0,5,7),true,(51819/500000)⟩, ⟨areaIndex (2,7,9),true,(1897/20000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.barycentric ⟨(4,8,9), 7,0,2, false⟩,[2, 420, 39, 40, 73, 8, 59],⟨areaIndex (0,2,7),true,(72737/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,2,5, true⟩,[3, 421, 40, 41, 72, 5, 57],⟨areaIndex (2,5,7),true,(263147/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,5,9, false⟩,[4, 422, 41, 42, 25, 3],⟨areaIndex (5,7,9),true,(102469/500000)⟩⟩, .regular ⟨.polynomial 33,[10, 40],⟨areaIndex (0,2,4),true,(385493/500000)⟩⟩,
   .regular ⟨.polynomial 35,[41, 21],⟨areaIndex (2,4,5),true,(73417/100000)⟩⟩, .regular ⟨.polynomial 80,[4, 464, 47],⟨areaIndex (0,2,3),true,(503001/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[56, 461, 18],⟨areaIndex (0,3,4),true,(433579/1000000)⟩⟩, .regular ⟨.polynomial 81,[462, 13, 29],⟨areaIndex (0,4,9),true,(760983/1000000)⟩⟩,
   .regular ⟨.polynomial 82,[50, 6, 53],⟨areaIndex (2,3,5),true,(488769/1000000)⟩⟩, .regular ⟨.polynomial 40,[21, 441, 58],⟨areaIndex (3,4,5),true,(20381/50000)⟩⟩,
   .regular ⟨.polynomial 41,[55, 19, 7],⟨areaIndex (3,5,9),true,(223869/500000)⟩⟩, .regular ⟨.polynomial 42,[441, 20, 431],⟨areaIndex (3,8,9),true,(322231/1000000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(322231/1000000)⟩, ⟨areaIndex (3,5,9),true,(223869/500000)⟩, ⟨areaIndex (3,4,5),true,(20381/50000)⟩,
   ⟨areaIndex (2,3,5),true,(488769/1000000)⟩, ⟨areaIndex (0,4,9),true,(760983/1000000)⟩, ⟨areaIndex (0,3,4),true,(433579/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(503001/1000000)⟩, ⟨areaIndex (2,4,5),true,(73417/100000)⟩, ⟨areaIndex (0,2,4),true,(385493/500000)⟩,
   ⟨areaIndex (5,7,9),true,(102469/500000)⟩, ⟨areaIndex (2,5,7),true,(263147/1000000)⟩, ⟨areaIndex (0,2,7),true,(72737/250000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 83,[61, 52, 29],⟨areaIndex (4,5,7),true,(184939/500000)⟩⟩, .regular ⟨.polynomial 1,[62, 35, 14],⟨areaIndex (4,5,9),true,(72319/100000)⟩⟩,
   .regular ⟨.polynomial 66,[479, 6, 52, 471, 432],⟨areaIndex (0,5,9),true,(20099/200000)⟩⟩, .regular ⟨.polynomial 3,[36, 70, 462, 10, 427],⟨areaIndex (2,5,9),true,(104939/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[70, 0, 455, 11, 36],⟨areaIndex (2,4,9),true,(6969/50000)⟩⟩, .regular ⟨.polynomial 57,[13, 450, 10, 0, 430],⟨areaIndex (2,3,4),true,(9383/62500)⟩⟩,
   .regular ⟨.polynomial 58,[470, 7, 3, 450, 18],⟨areaIndex (0,3,5),true,(73133/500000)⟩⟩, .regular ⟨.polynomial 7,[451, 5, 8, 68, 38],⟨areaIndex (5,8,9),true,(45991/200000)⟩⟩,
   .regular ⟨.polynomial 75,[472, 8, 26, 452, 20],⟨areaIndex (0,3,8),true,(82031/500000)⟩⟩, .regular ⟨.polynomial 71,[476, 1, 473, 43, 35],⟨areaIndex (4,5,8),true,(17083/125000)⟩⟩,
   .regular ⟨.polynomial 8,[454, 44, 10, 0, 22],⟨areaIndex (3,4,8),true,(28307/125000)⟩⟩, .regular ⟨.polynomial 8,[455, 45, 11, 1, 26],⟨areaIndex (5,8,9),true,(10047/40000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(10047/40000)⟩, ⟨areaIndex (3,4,8),true,(28307/125000)⟩, ⟨areaIndex (4,5,8),true,(17083/125000)⟩,
   ⟨areaIndex (0,3,8),true,(82031/500000)⟩, ⟨areaIndex (5,8,9),true,(45991/200000)⟩, ⟨areaIndex (0,3,5),true,(73133/500000)⟩,
   ⟨areaIndex (2,3,4),true,(9383/62500)⟩, ⟨areaIndex (2,4,9),true,(6969/50000)⟩, ⟨areaIndex (2,5,9),true,(104939/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(20099/200000)⟩, ⟨areaIndex (4,5,9),true,(72319/100000)⟩, ⟨areaIndex (4,5,7),true,(184939/500000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 11,[5, 461, 34, 6, 483, 19, 440],⟨areaIndex (3,5,7),true,(1727/15625)⟩⟩, .regular ⟨.polynomial 84,[2, 36, 13, 462, 458, 62, 27],⟨areaIndex (2,3,7),true,(3243/25000)⟩⟩,
   .regular ⟨.polynomial 14,[22, 458, 53, 7, 481, 17, 45],⟨areaIndex (0,2,8),true,(159327/500000)⟩⟩, .regular ⟨.polynomial 51,[464, 459, 64, 17, 54, 2, 47],⟨areaIndex (4,7,8),true,(80181/500000)⟩⟩,
   .regular ⟨.polynomial 61,[465, 17, 39, 18, 11, 3, 48],⟨areaIndex (4,7,9),true,(80371/500000)⟩⟩, .regular ⟨.polynomial 85,[10, 0, 39, 462, 488, 15, 442],⟨areaIndex (3,5,7),true,(713/6250)⟩⟩,
   .regular ⟨.polynomial 86,[24, 450, 9, 41, 3, 39, 35],⟨areaIndex (0,7,9),true,(65791/250000)⟩⟩, .regular ⟨.polynomial 87,[21, 451, 9, 40, 463, 2, 34],⟨areaIndex (5,7,9),true,(227429/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[27, 452, 19, 47, 469, 8, 34],⟨areaIndex (2,5,7),true,(273057/1000000)⟩⟩, .regular ⟨.polynomial 25,[488, 40, 5],⟨areaIndex (0,4,7),true,(399481/1000000)⟩⟩,
   .regular ⟨.polynomial 77,[447, 3, 5],⟨areaIndex (0,4,7),false,(456231/1000000)⟩⟩, .regular ⟨.polynomial 77,[1, 4, 6],⟨areaIndex (0,4,9),true,(823387/1000000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(823387/1000000)⟩, ⟨areaIndex (0,4,7),false,(456231/1000000)⟩, ⟨areaIndex (0,4,7),true,(399481/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(273057/1000000)⟩, ⟨areaIndex (5,7,9),true,(227429/1000000)⟩, ⟨areaIndex (0,7,9),true,(65791/250000)⟩,
   ⟨areaIndex (3,5,7),true,(713/6250)⟩, ⟨areaIndex (4,7,9),true,(80371/500000)⟩, ⟨areaIndex (4,7,8),true,(80181/500000)⟩,
   ⟨areaIndex (0,2,8),true,(159327/500000)⟩, ⟨areaIndex (2,3,7),true,(3243/25000)⟩, ⟨areaIndex (3,5,7),true,(1727/15625)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 65,[10, 3, 6],⟨areaIndex (2,3,5),true,(516857/1000000)⟩⟩, .regular ⟨.polynomial 28,[7, 46, 5],⟨areaIndex (3,5,9),true,(23887/50000)⟩⟩,
   .regular ⟨.polynomial 30,[10, 9, 458],⟨areaIndex (4,8,9),true,(51763/125000)⟩⟩, .regular ⟨.polynomial 31,[2],⟨areaIndex (3,4,5),false,(483143/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,0,9, false⟩,[5, 12, 47, 495, 4, 9],⟨areaIndex (0,8,9),true,(158677/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,3,5, false⟩,[454, 2, 0, 496, 22, 1, 3],⟨areaIndex (3,5,8),false,(3419/40000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (3,5,8),false,(3419/40000)⟩, ⟨areaIndex (0,8,9),true,(158677/500000)⟩, ⟨areaIndex (3,4,5),false,(483143/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(51763/125000)⟩, ⟨areaIndex (3,5,9),true,(23887/50000)⟩, ⟨areaIndex (2,3,5),true,(516857/1000000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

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
  exact false_of_endpoints (l := 474) (u := 0)
    (index := areaIndex (3,5,8)) (low := (93/1000))
    (high := (3419/40000)) hb38
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEFH.RmpmppmStage0
