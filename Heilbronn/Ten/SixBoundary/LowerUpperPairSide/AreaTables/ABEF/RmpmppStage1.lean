module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage AB_EF/rmpmpp-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmpmppStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((78649/500000),(78549/125000)), ((110359/1000000),(292141/1000000)), ((93/250),(881749/1000000)), ((209073/500000),(907/1000)), ((110359/1000000),(292141/1000000)), ((30759/50000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((292607/1000000),(758321/1000000)), ((624/3125),(658891/1000000)), ((106329/250000),(907/1000)), ((180583/500000),(862569/1000000)), ((558011/1000000),(1)), ((120561/1000000),(119149/157000))]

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
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (2,4,7) false,
   Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) true, Bracket.fact (0,2,8) true,
   Bracket.fact (1,4,7) false, Bracket.fact (1,4,8) false, Bracket.fact (1,5,7) false,
   Bracket.fact (1,5,8) false, Bracket.fact (0,2,7) true, Bracket.fact (4,7,9) true,
   Bracket.fact (5,7,9) true, Bracket.fact (3,5,7) true, Bracket.fact (0,8,9) false,
   Bracket.fact (2,4,8) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,4,9),false,(129770263509/157000000000)⟩, ⟨areaIndex (2,3,5),false,(241351/250000)⟩, ⟨areaIndex (2,3,4),false,(865308387/1000000000)⟩,
   ⟨areaIndex (1,3,5),false,(989736613/1000000000)⟩, ⟨areaIndex (1,3,4),false,(889641/1000000)⟩, ⟨areaIndex (0,3,5),false,(421351/500000)⟩,
   ⟨areaIndex (0,3,4),false,(50869692223/62500000000)⟩, ⟨areaIndex (0,2,9),false,(347/500)⟩, ⟨areaIndex (0,1,9),false,(1635061538239/2453125000000)⟩,
   ⟨areaIndex (0,1,5),false,(123093902491/500000000000)⟩, ⟨areaIndex (0,1,4),false,(292141/1000000)⟩, ⟨areaIndex (0,1,3),false,(44361551233/62500000000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(279/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(110359/1000000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(93/1000)⟩,
   ⟨areaIndex (2,3,4),true,(347/500)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,5),true,(110359/1000000)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩, ⟨areaIndex (1,3,8),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,3,4),true,(707859/1000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,8),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,9),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩,
   ⟨areaIndex (0,3,4),true,(18138448767/62500000000)⟩, ⟨areaIndex (0,2,9),true,(279/1000)⟩, ⟨areaIndex (0,2,8),true,(279/1000)⟩,
   ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(25948361091/125000000000)⟩, ⟨areaIndex (0,1,8),true,(279/1000)⟩,
   ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(110359/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (129770263509/157000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (865308387/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (989736613/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (889641/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (421351/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (50869692223/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (0,2,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.acs_ceiling
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (1635061538239/2453125000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,5) true false
      [((1),[1, 5]), ((-1),[0, 1])] (123093902491/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (292141/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (44361551233/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (110359/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (110359/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (707859/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (18138448767/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (25948361091/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (110359/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (1,3,4) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (2,3,4) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨1,0,2,3,4⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨3,0,1,4,8⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨4,1,2,3,7⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .six 1 8 2 3 4 7

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .six 2 4 0 3 5 8

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .six 2 4 0 3 7 9

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 2 4 1 3 7 8

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 3 5 0 2 4 8

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 7 8 0 1 4 5

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 7 8 1 2 3 4

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 7 9 0 1 3 4

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (0,1,3,7)

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (0,2,3,7)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (0,3,4,8)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (0,3,5,8)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (1,4,7,8)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (2,4,7,8)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (2,4,7,9)

def clause20 : Clause := [(relation20.index facts true).getD []]

def terms21 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause21 : Clause := [(terms21.index facts).getD []]

theorem clause21_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause21).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms21 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms21,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms22 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((1),[(1,7,8)]), ((1),[(3,7,8)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 1 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms23 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,4)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms24 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation25 : Relation := .fan (0,1,8) 7

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .fan (0,1,9) 7

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .fan (0,2,3) 7

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .fan (0,2,9) 7

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .fan (0,3,5) 8

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .fan (1,5,8) 7

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .fan (3,4,7) 8

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .fan (3,5,7) 8

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .plucker ⟨3,2,4,7,8⟩

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .six 0 3 1 4 7 8

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .six 0 3 1 5 7 8

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .six 2 7 1 3 4 5

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .six 3 5 1 2 4 7

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .six 4 8 0 2 3 5

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .six 7 9 0 1 3 5

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .affine (1,5,7,9)

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .affine (2,5,7,8)

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .affine (3,4,7,8)

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .affine (3,5,7,8)

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .fan (0,1,3) 7

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .fan (2,4,9) 7

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .plucker ⟨3,0,2,8,9⟩

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .six 2 4 1 7 8 9

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .six 2 7 0 1 3 4

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .affine (0,1,3,4)

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .affine (0,1,7,9)

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .affine (0,2,7,9)

def clause52 : Clause := [(relation52.index facts false).getD []]

def terms53 : SignedPoly := [((-1),[(0,1,8),(1,4,8)]), ((-1023/1000),[(0,1,8)]), ((1023/1000),[(0,1,4)])]

def clause53 : Clause := [(terms53.index facts).getD []]

theorem clause53_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause53).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms53 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 0) (c := 5) (d := 4) (e := 8) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms53,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation54 : Relation := .affine (0,1,3,5)

def clause54 : Clause := [(relation54.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   clause21_holds S hs,
   clause22_holds S hs,
   clause23_holds S hs,
   clause24_holds S hs,
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   clause53_holds S hs,
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[4, 32, 18],⟨areaIndex (1,4,8),false,(703641/1000000)⟩⟩, .regular ⟨.polynomial 1,[3, 27, 19],⟨areaIndex (2,4,8),false,(679309/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[57, 36, 55, 40, 13],⟨areaIndex (1,2,4),true,(107207/1000000)⟩⟩, .regular ⟨.polynomial 3,[58, 36, 55, 41, 14],⟨areaIndex (1,2,5),true,(103117/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[58, 22, 47, 38, 10],⟨areaIndex (1,3,8),true,(112761/1000000)⟩⟩, .regular ⟨.polynomial 5,[2, 24, 39, 28, 7],⟨areaIndex (1,4,7),true,(27661/250000)⟩⟩,
   .regular ⟨.polynomial 6,[33, 35, 25, 42, 29, 1, 5],⟨areaIndex (2,3,7),true,(8969/62500)⟩⟩, .regular ⟨.polynomial 7,[51, 29, 24, 56, 50, 31, 9],⟨areaIndex (0,5,8),true,(124129/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[23, 57, 47, 35, 50, 31, 8],⟨areaIndex (0,3,7),true,(22381/200000)⟩⟩, .regular ⟨.polynomial 9,[25, 6, 38, 36, 4, 32, 7],⟨areaIndex (1,3,7),true,(1001/8000)⟩⟩,
   .regular ⟨.polynomial 10,[59, 27, 32, 54, 57, 30, 11],⟨areaIndex (0,4,8),true,(7969/62500)⟩⟩, .regular ⟨.polynomial 11,[41, 51, 52, 40, 63, 23, 21],⟨areaIndex (5,7,8),true,(47171/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(47171/500000)⟩, ⟨areaIndex (0,4,8),true,(7969/62500)⟩, ⟨areaIndex (1,3,7),true,(1001/8000)⟩,
   ⟨areaIndex (0,3,7),true,(22381/200000)⟩, ⟨areaIndex (0,5,8),true,(124129/1000000)⟩, ⟨areaIndex (2,3,7),true,(8969/62500)⟩,
   ⟨areaIndex (1,4,7),true,(27661/250000)⟩, ⟨areaIndex (1,3,8),true,(112761/1000000)⟩, ⟨areaIndex (1,2,5),true,(103117/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(107207/1000000)⟩, ⟨areaIndex (2,4,8),false,(679309/1000000)⟩, ⟨areaIndex (1,4,8),false,(703641/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[50, 24, 39, 41, 9, 28, 16],⟨areaIndex (2,7,8),true,(93477/1000000)⟩⟩, .regular ⟨.polynomial 13,[47, 52, 58, 41, 66, 28, 24],⟨areaIndex (4,7,9),true,(145233/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[65, 5, 4],⟨areaIndex (0,1,3),true,(33003/100000)⟩⟩, .regular ⟨.polynomial 15,[63, 6, 8],⟨areaIndex (0,2,3),true,(348409/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[59, 5, 34],⟨areaIndex (0,3,4),true,(9797/31250)⟩⟩, .regular ⟨.polynomial 17,[60, 9, 34],⟨areaIndex (0,3,5),true,(310129/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[12, 47, 30],⟨areaIndex (1,4,8),true,(74161/250000)⟩⟩, .regular ⟨.polynomial 19,[42, 6, 31],⟨areaIndex (2,4,8),true,(279477/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[43, 41, 6],⟨areaIndex (2,4,9),true,(331233/1000000)⟩⟩, .regular ⟨.polynomial 21,[41],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[30, 50, 61, 73, 65, 17, 36],⟨areaIndex (3,7,8),true,(95757/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,3, false⟩,[29, 41, 12, 66, 8, 57],⟨areaIndex (1,3,8),true,(118591/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(118591/1000000)⟩, ⟨areaIndex (3,7,8),true,(95757/1000000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (2,4,9),true,(331233/1000000)⟩, ⟨areaIndex (2,4,8),true,(279477/1000000)⟩, ⟨areaIndex (1,4,8),true,(74161/250000)⟩,
   ⟨areaIndex (0,3,5),true,(310129/1000000)⟩, ⟨areaIndex (0,3,4),true,(9797/31250)⟩, ⟨areaIndex (0,2,3),true,(348409/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(33003/100000)⟩, ⟨areaIndex (4,7,9),true,(145233/1000000)⟩, ⟨areaIndex (2,7,8),true,(93477/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,2,3, false⟩,[30, 42, 13, 67, 8, 51],⟨areaIndex (2,3,8),true,(29777/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,9, false⟩,[31, 43, 14, 68, 71, 50, 4],⟨areaIndex (2,8,9),true,(141473/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,4, false⟩,[31, 43, 18, 69, 79, 30, 56],⟨areaIndex (1,4,8),false,(668923/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,4, false⟩,[32, 44, 19, 70, 76, 29, 51],⟨areaIndex (2,4,8),false,(639231/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,1, true⟩,[32, 46, 9, 4, 39, 38],⟨areaIndex (0,1,8),false,(289957/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[33, 47, 10, 5, 81, 11, 70],⟨areaIndex (0,5,8),true,(827/5000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,2,3, false⟩,[3, 42, 59, 24, 68, 57, 5],⟨areaIndex (2,3,7),true,(1447/8000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,2,9, false⟩,[4, 43, 60, 25, 66, 10, 5],⟨areaIndex (2,7,9),true,(134139/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[34, 51, 55, 1, 28, 65, 62],⟨areaIndex (1,5,7),true,(21017/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[35, 52, 56, 2, 35],⟨areaIndex (3,4,7),false,(295717/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,0,1, false⟩,[6, 46, 21, 57, 89, 87, 84],⟨areaIndex (0,1,7),true,(122599/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[1, 47, 12, 53, 69, 25],⟨areaIndex (1,3,8),true,(67141/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(67141/500000)⟩, ⟨areaIndex (0,1,7),true,(122599/1000000)⟩, ⟨areaIndex (3,4,7),false,(295717/500000)⟩,
   ⟨areaIndex (1,5,7),true,(21017/125000)⟩, ⟨areaIndex (2,7,9),true,(134139/1000000)⟩, ⟨areaIndex (2,3,7),true,(1447/8000)⟩,
   ⟨areaIndex (0,5,8),true,(827/5000)⟩, ⟨areaIndex (0,1,8),false,(289957/500000)⟩, ⟨areaIndex (2,4,8),false,(639231/1000000)⟩,
   ⟨areaIndex (1,4,8),false,(668923/1000000)⟩, ⟨areaIndex (2,8,9),true,(141473/1000000)⟩, ⟨areaIndex (2,3,8),true,(29777/250000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,7), 8,2,3, false⟩,[2, 48, 13, 54, 63, 5],⟨areaIndex (2,3,8),true,(35201/250000)⟩⟩, .regular ⟨.polynomial 22,[66, 14],⟨areaIndex (1,3,5),true,(695607/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[25, 15],⟨areaIndex (2,3,4),true,(174021/250000)⟩⟩, .regular ⟨.polynomial 24,[26, 16],⟨areaIndex (2,3,5),true,(174021/250000)⟩⟩,
   .regular ⟨.polynomial 25,[5, 80, 69],⟨areaIndex (0,1,8),true,(308599/1000000)⟩⟩, .regular ⟨.polynomial 26,[6, 80, 69],⟨areaIndex (0,1,9),true,(308599/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[90, 33, 11],⟨areaIndex (0,2,3),true,(19289/50000)⟩⟩, .regular ⟨.polynomial 28,[91, 82, 11],⟨areaIndex (0,2,9),true,(320139/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[87, 14, 61],⟨areaIndex (0,3,5),true,(1757/5000)⟩⟩, .regular ⟨.polynomial 0,[49, 9, 63],⟨areaIndex (1,4,8),false,(662359/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[13, 75, 34],⟨areaIndex (1,5,8),true,(177739/500000)⟩⟩, .regular ⟨.polynomial 1,[49, 10, 65],⟨areaIndex (2,4,8),false,(126301/200000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(126301/200000)⟩, ⟨areaIndex (1,5,8),true,(177739/500000)⟩, ⟨areaIndex (1,4,8),false,(662359/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(1757/5000)⟩, ⟨areaIndex (0,2,9),true,(320139/1000000)⟩, ⟨areaIndex (0,2,3),true,(19289/50000)⟩,
   ⟨areaIndex (0,1,9),true,(308599/1000000)⟩, ⟨areaIndex (0,1,8),true,(308599/1000000)⟩, ⟨areaIndex (2,3,5),true,(174021/250000)⟩,
   ⟨areaIndex (2,3,4),true,(174021/250000)⟩, ⟨areaIndex (1,3,5),true,(695607/1000000)⟩, ⟨areaIndex (2,3,8),true,(35201/250000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 31,[66, 25, 60],⟨areaIndex (3,4,7),true,(281757/1000000)⟩⟩, .regular ⟨.polynomial 32,[66, 26, 37],⟨areaIndex (3,5,7),true,(283099/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[105, 12, 102, 88, 61],⟨areaIndex (1,2,5),true,(103327/1000000)⟩⟩, .regular ⟨.polynomial 33,[12, 28, 20, 69, 17],⟨areaIndex (2,3,8),true,(70571/500000)⟩⟩,
   .regular ⟨.polynomial 5,[49, 3, 86, 75, 54],⟨areaIndex (1,4,7),true,(55493/500000)⟩⟩, .regular ⟨.polynomial 34,[105, 13, 8, 2, 56],⟨areaIndex (0,2,5),true,(25523/250000)⟩⟩,
   .regular ⟨.polynomial 35,[1, 97, 83, 37, 35, 45, 65],⟨areaIndex (4,7,8),true,(25597/250000)⟩⟩, .regular ⟨.polynomial 36,[22, 98, 84, 10, 8, 46, 66],⟨areaIndex (5,7,8),true,(124117/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[71, 105, 95, 17, 98, 79, 56],⟨areaIndex (0,3,7),true,(112139/1000000)⟩⟩, .regular ⟨.polynomial 9,[34, 54, 86, 18, 21, 80, 9],⟨areaIndex (1,3,7),true,(138541/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[78, 95, 88, 27, 20, 81, 62],⟨areaIndex (2,5,7),true,(839/8000)⟩⟩, .regular ⟨.polynomial 38,[56, 9, 82, 21, 96, 79, 37],⟨areaIndex (1,4,7),true,(57161/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(57161/500000)⟩, ⟨areaIndex (2,5,7),true,(839/8000)⟩, ⟨areaIndex (1,3,7),true,(138541/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(112139/1000000)⟩, ⟨areaIndex (5,7,8),true,(124117/1000000)⟩, ⟨areaIndex (4,7,8),true,(25597/250000)⟩,
   ⟨areaIndex (0,2,5),true,(25523/250000)⟩, ⟨areaIndex (1,4,7),true,(55493/500000)⟩, ⟨areaIndex (2,3,8),true,(70571/500000)⟩,
   ⟨areaIndex (1,2,5),true,(103327/1000000)⟩, ⟨areaIndex (3,5,7),true,(283099/1000000)⟩, ⟨areaIndex (3,4,7),true,(281757/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 39,[17, 73, 15, 40, 6, 78, 38],⟨areaIndex (0,4,8),true,(79151/500000)⟩⟩, .regular ⟨.polynomial 12,[99, 6, 22, 90, 58, 38, 65],⟨areaIndex (2,7,8),true,(2969/31250)⟩⟩,
   .regular ⟨.polynomial 13,[96, 101, 45, 90, 115, 77, 73],⟨areaIndex (4,7,9),true,(37071/250000)⟩⟩, .regular ⟨.polynomial 40,[25, 102, 18, 91, 115, 78, 74],⟨areaIndex (5,7,9),true,(14937/100000)⟩⟩,
   .regular ⟨.polynomial 16,[107, 3, 82],⟨areaIndex (0,3,4),true,(172151/500000)⟩⟩, .regular ⟨.polynomial 18,[5, 94, 10],⟨areaIndex (1,4,8),true,(30971/100000)⟩⟩,
   .regular ⟨.polynomial 41,[33, 94, 2],⟨areaIndex (1,5,9),true,(205253/500000)⟩⟩, .regular ⟨.polynomial 19,[90, 5, 12],⟨areaIndex (2,4,8),true,(72599/250000)⟩⟩,
   .regular ⟨.polynomial 20,[91, 36, 5],⟨areaIndex (2,4,9),true,(375423/1000000)⟩⟩, .regular ⟨.polynomial 42,[10, 7, 13],⟨areaIndex (2,5,8),true,(81/250)⟩⟩,
   .regular ⟨.polynomial 43,[88, 47, 15],⟨areaIndex (3,4,7),true,(58229/200000)⟩⟩, .regular ⟨.polynomial 44,[88, 48, 15],⟨areaIndex (3,5,7),true,(156437/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(156437/500000)⟩, ⟨areaIndex (3,4,7),true,(58229/200000)⟩, ⟨areaIndex (2,5,8),true,(81/250)⟩,
   ⟨areaIndex (2,4,9),true,(375423/1000000)⟩, ⟨areaIndex (2,4,8),true,(72599/250000)⟩, ⟨areaIndex (1,5,9),true,(205253/500000)⟩,
   ⟨areaIndex (1,4,8),true,(30971/100000)⟩, ⟨areaIndex (0,3,4),true,(172151/500000)⟩, ⟨areaIndex (5,7,9),true,(14937/100000)⟩,
   ⟨areaIndex (4,7,9),true,(37071/250000)⟩, ⟨areaIndex (2,7,8),true,(2969/31250)⟩, ⟨areaIndex (0,4,8),true,(79151/500000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,8), 7,1,4, false⟩,[43, 101, 112, 37, 125, 26],⟨areaIndex (1,4,7),false,(216109/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,2,9, false⟩,[44, 102, 113, 38, 29, 108, 47],⟨areaIndex (2,7,9),true,(139673/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[81, 0, 113, 122, 117, 22, 88],⟨areaIndex (3,7,8),true,(99451/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,9, false⟩,[81, 93, 14, 118, 31, 100, 6],⟨areaIndex (2,8,9),true,(151223/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[82, 94, 15, 119, 115, 91, 13],⟨areaIndex (7,8,9),true,(24829/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[82, 94, 47, 120, 35, 108, 10],⟨areaIndex (1,8,9),true,(151833/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,1, true⟩,[82, 96, 12, 42, 89, 88],⟨areaIndex (0,1,8),false,(143137/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[83, 97, 13, 43, 131, 34, 120],⟨areaIndex (0,5,8),true,(45739/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,2,3, false⟩,[34, 25, 109, 20, 118, 41, 28],⟨areaIndex (2,3,7),true,(92993/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,2,9, false⟩,[35, 26, 110, 21, 116, 12, 5],⟨areaIndex (2,7,9),true,(142703/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[84, 11, 105, 1, 31, 44, 112],⟨areaIndex (1,5,7),true,(84247/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[85, 12, 106, 2, 85],⟨areaIndex (3,4,7),false,(586323/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(586323/1000000)⟩, ⟨areaIndex (1,5,7),true,(84247/500000)⟩, ⟨areaIndex (2,7,9),true,(142703/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(92993/500000)⟩, ⟨areaIndex (0,5,8),true,(45739/250000)⟩, ⟨areaIndex (0,1,8),false,(143137/250000)⟩,
   ⟨areaIndex (1,8,9),true,(151833/1000000)⟩, ⟨areaIndex (7,8,9),true,(24829/250000)⟩, ⟨areaIndex (2,8,9),true,(151223/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(99451/1000000)⟩, ⟨areaIndex (2,7,9),true,(139673/1000000)⟩, ⟨areaIndex (1,4,7),false,(216109/500000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[86, 13, 107, 3, 62, 104],⟨areaIndex (3,5,7),false,(74323/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[87, 103, 17, 33, 87],⟨areaIndex (2,3,8),false,(481913/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,4, false⟩,[64, 14, 27, 5, 88, 110],⟨areaIndex (2,4,7),false,(1467/4000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, false⟩,[65, 104, 17, 35, 89, 111],⟨areaIndex (2,4,8),false,(156189/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,0,1, false⟩,[0, 33, 26, 111, 143, 141, 47],⟨areaIndex (0,1,7),true,(127733/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[5, 34, 14, 107, 123, 31],⟨areaIndex (1,3,8),true,(3551/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,4, false⟩,[5, 34, 15, 107, 94, 120, 17],⟨areaIndex (1,4,8),false,(325417/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,4, false⟩,[6, 35, 16, 108, 93, 115, 4],⟨areaIndex (2,4,8),false,(624137/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[121, 17],⟨areaIndex (1,3,5),true,(699301/1000000)⟩⟩, .regular ⟨.polynomial 23,[31, 18],⟨areaIndex (2,3,4),true,(701309/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[32, 19],⟨areaIndex (2,3,5),true,(701309/1000000)⟩⟩, .regular ⟨.polynomial 45,[6, 38, 37],⟨areaIndex (0,1,3),true,(378413/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(378413/1000000)⟩, ⟨areaIndex (2,3,5),true,(701309/1000000)⟩, ⟨areaIndex (2,3,4),true,(701309/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(699301/1000000)⟩, ⟨areaIndex (2,4,8),false,(624137/1000000)⟩, ⟨areaIndex (1,4,8),false,(325417/500000)⟩,
   ⟨areaIndex (1,3,8),true,(3551/25000)⟩, ⟨areaIndex (0,1,7),true,(127733/1000000)⟩, ⟨areaIndex (2,4,8),false,(156189/250000)⟩,
   ⟨areaIndex (2,4,7),false,(1467/4000)⟩, ⟨areaIndex (2,3,8),false,(481913/1000000)⟩, ⟨areaIndex (3,5,7),false,(74323/125000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 25,[7, 136, 125],⟨areaIndex (0,1,8),true,(313733/1000000)⟩⟩, .regular ⟨.polynomial 27,[145, 40, 16],⟨areaIndex (0,2,3),true,(3129/8000)⟩⟩,
   .regular ⟨.polynomial 29,[141, 18, 115],⟨areaIndex (0,3,5),true,(92239/250000)⟩⟩, .regular ⟨.polynomial 30,[16, 128, 43],⟨areaIndex (1,5,8),true,(385611/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[123, 18, 37],⟨areaIndex (2,4,9),true,(383987/1000000)⟩⟩, .regular ⟨.polynomial 32,[118, 26, 45],⟨areaIndex (3,5,7),true,(39571/125000)⟩⟩,
   .regular ⟨.polynomial 3,[157, 9, 154, 140, 113],⟨areaIndex (1,2,5),true,(103811/1000000)⟩⟩, .regular ⟨.polynomial 47,[5, 117, 146, 128, 17],⟨areaIndex (0,3,9),true,(46713/500000)⟩⟩,
   .regular ⟨.polynomial 33,[10, 29, 23, 122, 20],⟨areaIndex (2,3,8),true,(74227/500000)⟩⟩, .regular ⟨.polynomial 34,[157, 10, 6, 2, 108],⟨areaIndex (0,2,5),true,(26149/250000)⟩⟩,
   .regular ⟨.polynomial 35,[46, 149, 135, 41, 40, 49, 117],⟨areaIndex (4,7,8),true,(54511/500000)⟩⟩, .regular ⟨.polynomial 36,[24, 150, 136, 8, 7, 50, 118],⟨areaIndex (5,7,8),true,(65671/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(65671/500000)⟩, ⟨areaIndex (4,7,8),true,(54511/500000)⟩, ⟨areaIndex (0,2,5),true,(26149/250000)⟩,
   ⟨areaIndex (2,3,8),true,(74227/500000)⟩, ⟨areaIndex (0,3,9),true,(46713/500000)⟩, ⟨areaIndex (1,2,5),true,(103811/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(39571/125000)⟩, ⟨areaIndex (2,4,9),true,(383987/1000000)⟩, ⟨areaIndex (1,5,8),true,(385611/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(92239/250000)⟩, ⟨areaIndex (0,2,3),true,(3129/8000)⟩, ⟨areaIndex (0,1,8),true,(313733/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 8,[123, 157, 147, 14, 4, 131, 108],⟨areaIndex (0,3,7),true,(4511/40000)⟩⟩, .regular ⟨.polynomial 9,[34, 106, 138, 15, 19, 132, 17],⟨areaIndex (1,3,7),true,(71373/500000)⟩⟩,
   .regular ⟨.polynomial 48,[139, 9, 33, 107, 32, 133, 18],⟨areaIndex (1,7,9),true,(96899/1000000)⟩⟩, .regular ⟨.polynomial 49,[15, 134, 46, 148, 164, 30, 115],⟨areaIndex (0,2,7),true,(98621/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[132, 149, 142, 31, 19, 135, 116],⟨areaIndex (2,5,7),true,(21179/200000)⟩⟩, .regular ⟨.polynomial 38,[110, 11, 136, 20, 150, 133, 91],⟨areaIndex (1,4,7),true,(118657/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[16, 127, 15, 46, 8, 132, 92],⟨areaIndex (0,4,8),true,(84479/500000)⟩⟩, .regular ⟨.polynomial 12,[153, 8, 21, 144, 112, 40, 119],⟨areaIndex (2,7,8),true,(96693/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[150, 155, 51, 5, 169, 131, 127],⟨areaIndex (4,7,9),true,(154211/1000000)⟩⟩, .regular ⟨.polynomial 40,[24, 156, 18, 6, 169, 132, 128],⟨areaIndex (5,7,9),true,(154181/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[22, 128, 122],⟨areaIndex (0,3,4),false,(803369/1000000)⟩⟩, .regular ⟨.polynomial 51,[30, 158, 8],⟨areaIndex (0,1,9),true,(4963/15625)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(4963/15625)⟩, ⟨areaIndex (0,3,4),false,(803369/1000000)⟩, ⟨areaIndex (5,7,9),true,(154181/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(154211/1000000)⟩, ⟨areaIndex (2,7,8),true,(96693/1000000)⟩, ⟨areaIndex (0,4,8),true,(84479/500000)⟩,
   ⟨areaIndex (1,4,7),true,(118657/1000000)⟩, ⟨areaIndex (2,5,7),true,(21179/200000)⟩, ⟨areaIndex (0,2,7),true,(98621/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(96899/1000000)⟩, ⟨areaIndex (1,3,7),true,(71373/500000)⟩, ⟨areaIndex (0,3,7),true,(4511/40000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 52,[8, 159, 38],⟨areaIndex (0,2,9),true,(83581/250000)⟩⟩, .regular ⟨.polynomial 16,[164, 6, 139],⟨areaIndex (0,3,4),true,(177479/500000)⟩⟩,
   .regular ⟨.polynomial 18,[8, 151, 15],⟨areaIndex (1,4,8),true,(320679/1000000)⟩⟩, .regular ⟨.polynomial 41,[40, 12, 5],⟨areaIndex (1,5,9),true,(209787/500000)⟩⟩,
   .regular ⟨.polynomial 19,[147, 8, 17],⟨areaIndex (2,4,8),true,(59743/200000)⟩⟩, .regular ⟨.polynomial 20,[148, 43, 8],⟨areaIndex (2,4,9),true,(194957/500000)⟩⟩,
   .regular ⟨.polynomial 42,[13, 10, 18],⟨areaIndex (2,5,8),true,(33393/100000)⟩⟩, .regular ⟨.polynomial 43,[145, 52, 20],⟨areaIndex (3,4,7),true,(301473/1000000)⟩⟩,
   .support 53 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [31, 37] ⟨areaIndex (0,1,4),true,(22827/200000)⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,1,4, false⟩,[50, 158, 169, 40, 0, 38],⟨areaIndex (1,4,7),false,(420863/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,2,9, false⟩,[51, 159, 170, 41, 9, 165, 54],⟨areaIndex (2,7,9),true,(145187/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,3,9, true⟩,[52, 160, 171, 42, 27, 162, 145],⟨areaIndex (3,7,9),true,(93069/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(93069/1000000)⟩, ⟨areaIndex (2,7,9),true,(145187/1000000)⟩, ⟨areaIndex (1,4,7),false,(420863/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(22827/200000)⟩, ⟨areaIndex (3,4,7),true,(301473/1000000)⟩, ⟨areaIndex (2,5,8),true,(33393/100000)⟩,
   ⟨areaIndex (2,4,9),true,(194957/500000)⟩, ⟨areaIndex (2,4,8),true,(59743/200000)⟩, ⟨areaIndex (1,5,9),true,(209787/500000)⟩,
   ⟨areaIndex (1,4,8),true,(320679/1000000)⟩, ⟨areaIndex (0,3,4),true,(177479/500000)⟩, ⟨areaIndex (0,2,9),true,(83581/250000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[139, 1, 171, 20, 175, 27, 146],⟨areaIndex (3,7,8),true,(100431/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,9, false⟩,[14, 151, 18, 176, 12, 158, 7],⟨areaIndex (2,8,9),true,(155307/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[15, 152, 19, 177, 173, 2, 17],⟨areaIndex (7,8,9),true,(1001/10000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[140, 152, 55, 178, 15, 166, 11],⟨areaIndex (1,8,9),true,(15383/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,1, true⟩,[140, 154, 13, 46, 147, 146],⟨areaIndex (0,1,8),false,(284453/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[141, 155, 14, 47, 189, 38, 178],⟨areaIndex (0,5,8),true,(19247/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,2,3, false⟩,[47, 31, 167, 24, 176, 44, 33],⟨areaIndex (2,3,7),true,(190033/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,2,9, false⟩,[48, 32, 168, 25, 174, 13, 5],⟨areaIndex (2,7,9),true,(73393/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[142, 12, 163, 1, 37, 47, 170],⟨areaIndex (1,5,7),true,(169249/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[143, 13, 164, 2, 143],⟨areaIndex (3,4,7),false,(145569/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[144, 14, 165, 3, 120, 162],⟨areaIndex (3,5,7),false,(589907/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[145, 161, 18, 38, 145],⟨areaIndex (2,3,8),false,(236797/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(236797/500000)⟩, ⟨areaIndex (3,5,7),false,(589907/1000000)⟩, ⟨areaIndex (3,4,7),false,(145569/250000)⟩,
   ⟨areaIndex (1,5,7),true,(169249/1000000)⟩, ⟨areaIndex (2,7,9),true,(73393/500000)⟩, ⟨areaIndex (2,3,7),true,(190033/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(19247/100000)⟩, ⟨areaIndex (0,1,8),false,(284453/500000)⟩, ⟨areaIndex (1,8,9),true,(15383/100000)⟩,
   ⟨areaIndex (7,8,9),true,(1001/10000)⟩, ⟨areaIndex (2,8,9),true,(155307/1000000)⟩, ⟨areaIndex (3,7,8),true,(100431/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,2,4, false⟩,[122, 161, 17, 39, 146, 168],⟨areaIndex (2,4,8),false,(616891/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,0,1, false⟩,[0, 38, 29, 168, 200, 16, 48],⟨areaIndex (0,1,7),true,(129589/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[4, 39, 13, 164, 180, 36],⟨areaIndex (1,3,8),true,(14489/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,4, false⟩,[4, 39, 14, 164, 151, 177, 17],⟨areaIndex (1,4,8),false,(645489/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[177, 15],⟨areaIndex (1,3,5),true,(700281/1000000)⟩⟩, .regular ⟨.polynomial 23,[33, 16],⟨areaIndex (2,3,4),true,(351987/500000)⟩⟩,
   .regular ⟨.polynomial 24,[34, 17],⟨areaIndex (2,3,5),true,(351987/500000)⟩⟩, .regular ⟨.polynomial 45,[5, 42, 41],⟨areaIndex (0,1,3),true,(38511/100000)⟩⟩,
   .regular ⟨.polynomial 25,[6, 192, 181],⟨areaIndex (0,1,8),true,(315589/1000000)⟩⟩, .regular ⟨.polynomial 27,[41, 44, 14],⟨areaIndex (0,2,3),true,(401429/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[197, 16, 171],⟨areaIndex (0,3,5),true,(37847/100000)⟩⟩, .regular ⟨.polynomial 30,[14, 184, 47],⟨areaIndex (1,5,8),true,(393591/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(393591/1000000)⟩, ⟨areaIndex (0,3,5),true,(37847/100000)⟩, ⟨areaIndex (0,2,3),true,(401429/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(315589/1000000)⟩, ⟨areaIndex (0,1,3),true,(38511/100000)⟩, ⟨areaIndex (2,3,5),true,(351987/500000)⟩,
   ⟨areaIndex (2,3,4),true,(351987/500000)⟩, ⟨areaIndex (1,3,5),true,(700281/1000000)⟩, ⟨areaIndex (1,4,8),false,(645489/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(14489/100000)⟩, ⟨areaIndex (0,1,7),true,(129589/1000000)⟩, ⟨areaIndex (2,4,8),false,(616891/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 46,[179, 16, 39],⟨areaIndex (2,4,9),true,(393997/1000000)⟩⟩, .regular ⟨.polynomial 32,[174, 24, 49],⟨areaIndex (3,5,7),true,(324773/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[213, 192, 29, 196, 169],⟨areaIndex (1,2,4),true,(53851/500000)⟩⟩, .regular ⟨.polynomial 3,[214, 10, 211, 197, 170],⟨areaIndex (1,2,5),true,(5197/50000)⟩⟩,
   .regular ⟨.polynomial 47,[6, 174, 203, 185, 16],⟨areaIndex (0,3,9),true,(97091/1000000)⟩⟩, .regular ⟨.polynomial 33,[11, 28, 22, 179, 19],⟨areaIndex (2,3,8),true,(151773/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[214, 11, 7, 2, 165],⟨areaIndex (0,2,5),true,(52947/500000)⟩⟩, .regular ⟨.polynomial 35,[49, 206, 192, 41, 40, 54, 174],⟨areaIndex (4,7,8),true,(113007/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[23, 207, 193, 9, 8, 55, 175],⟨areaIndex (5,7,8),true,(134301/1000000)⟩⟩, .regular ⟨.polynomial 8,[33, 214, 204, 15, 4, 188, 165],⟨areaIndex (0,3,7),true,(22701/200000)⟩⟩,
   .regular ⟨.polynomial 9,[33, 7, 195, 16, 19, 189, 21],⟨areaIndex (1,3,7),true,(29101/200000)⟩⟩, .regular ⟨.polynomial 48,[196, 10, 32, 8, 31, 190, 22],⟨areaIndex (1,7,9),true,(3127/31250)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(3127/31250)⟩, ⟨areaIndex (1,3,7),true,(29101/200000)⟩, ⟨areaIndex (0,3,7),true,(22701/200000)⟩,
   ⟨areaIndex (5,7,8),true,(134301/1000000)⟩, ⟨areaIndex (4,7,8),true,(113007/1000000)⟩, ⟨areaIndex (0,2,5),true,(52947/500000)⟩,
   ⟨areaIndex (2,3,8),true,(151773/1000000)⟩, ⟨areaIndex (0,3,9),true,(97091/1000000)⟩, ⟨areaIndex (1,2,5),true,(5197/50000)⟩,
   ⟨areaIndex (1,2,4),true,(53851/500000)⟩, ⟨areaIndex (3,5,7),true,(324773/1000000)⟩, ⟨areaIndex (2,4,9),true,(393997/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 49,[16, 191, 46, 205, 39, 29, 172],⟨areaIndex (0,2,7),true,(6359/62500)⟩⟩, .regular ⟨.polynomial 37,[189, 206, 199, 30, 20, 192, 173],⟨areaIndex (2,5,7),true,(213/2000)⟩⟩,
   .regular ⟨.polynomial 38,[11, 12, 193, 21, 207, 190, 148],⟨areaIndex (1,4,7),true,(3747/31250)⟩⟩, .regular ⟨.polynomial 39,[17, 184, 16, 46, 8, 189, 149],⟨areaIndex (0,4,8),true,(35333/200000)⟩⟩,
   .regular ⟨.polynomial 12,[210, 8, 22, 201, 13, 39, 176],⟨areaIndex (2,7,8),true,(48781/500000)⟩⟩, .regular ⟨.polynomial 13,[207, 212, 51, 5, 44, 41, 184],⟨areaIndex (4,7,9),true,(78877/500000)⟩⟩,
   .regular ⟨.polynomial 40,[25, 213, 19, 6, 226, 42, 185],⟨areaIndex (5,7,9),true,(31461/200000)⟩⟩, .regular ⟨.polynomial 50,[23, 185, 179],⟨areaIndex (0,3,4),false,(12448/15625)⟩⟩,
   .regular ⟨.polynomial 51,[30, 215, 8],⟨areaIndex (0,1,9),true,(322653/1000000)⟩⟩, .regular ⟨.polynomial 52,[8, 216, 37],⟨areaIndex (0,2,9),true,(34153/100000)⟩⟩,
   .regular ⟨.polynomial 16,[221, 6, 196],⟨areaIndex (0,3,4),true,(72533/200000)⟩⟩, .regular ⟨.polynomial 18,[8, 208, 15],⟨areaIndex (1,4,8),true,(325911/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(325911/1000000)⟩, ⟨areaIndex (0,3,4),true,(72533/200000)⟩, ⟨areaIndex (0,2,9),true,(34153/100000)⟩,
   ⟨areaIndex (0,1,9),true,(322653/1000000)⟩, ⟨areaIndex (0,3,4),false,(12448/15625)⟩, ⟨areaIndex (5,7,9),true,(31461/200000)⟩,
   ⟨areaIndex (4,7,9),true,(78877/500000)⟩, ⟨areaIndex (2,7,8),true,(48781/500000)⟩, ⟨areaIndex (0,4,8),true,(35333/200000)⟩,
   ⟨areaIndex (1,4,7),true,(3747/31250)⟩, ⟨areaIndex (2,5,7),true,(213/2000)⟩, ⟨areaIndex (0,2,7),true,(6359/62500)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 41,[39, 12, 5],⟨areaIndex (1,5,9),true,(213309/500000)⟩⟩, .regular ⟨.polynomial 19,[204, 8, 17],⟨areaIndex (2,4,8),true,(303569/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[205, 42, 8],⟨areaIndex (2,4,9),true,(19877/50000)⟩⟩, .regular ⟨.polynomial 42,[13, 10, 18],⟨areaIndex (2,5,8),true,(338363/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[202, 51, 20],⟨areaIndex (3,4,7),true,(153219/500000)⟩⟩, .support 53 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [32, 37] ⟨areaIndex (0,1,4),true,(116459/1000000)⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,1,4, false⟩,[49, 215, 226, 40, 0, 38],⟨areaIndex (1,4,7),false,(415413/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,2,9, false⟩,[50, 216, 227, 41, 9, 222, 53],⟨areaIndex (2,7,9),true,(7391/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,3,9, true⟩,[51, 217, 228, 42, 27, 219, 202],⟨areaIndex (3,7,9),true,(23417/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[196, 1, 228, 20, 232, 27, 203],⟨areaIndex (3,7,8),true,(807/8000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,2,9, false⟩,[14, 208, 18, 233, 12, 215, 7],⟨areaIndex (2,8,9),true,(78781/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[15, 209, 19, 234, 230, 2, 17],⟨areaIndex (7,8,9),true,(100707/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(100707/1000000)⟩, ⟨areaIndex (2,8,9),true,(78781/500000)⟩, ⟨areaIndex (3,7,8),true,(807/8000)⟩,
   ⟨areaIndex (3,7,9),true,(23417/250000)⟩, ⟨areaIndex (2,7,9),true,(7391/50000)⟩, ⟨areaIndex (1,4,7),false,(415413/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(116459/1000000)⟩, ⟨areaIndex (3,4,7),true,(153219/500000)⟩, ⟨areaIndex (2,5,8),true,(338363/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(19877/50000)⟩, ⟨areaIndex (2,4,8),true,(303569/1000000)⟩, ⟨areaIndex (1,5,9),true,(213309/500000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[197, 209, 54, 235, 15, 223, 11],⟨areaIndex (1,8,9),true,(77581/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,1, true⟩,[197, 211, 13, 46, 204, 203],⟨areaIndex (0,1,8),false,(35473/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[198, 212, 14, 47, 246, 39, 235],⟨areaIndex (0,5,8),true,(197579/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,2,3, false⟩,[47, 31, 224, 24, 233, 45, 33],⟨areaIndex (2,3,7),true,(23993/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,2,9, false⟩,[48, 32, 225, 25, 231, 13, 5],⟨areaIndex (2,7,9),true,(148869/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[199, 12, 220, 1, 37, 48, 227],⟨areaIndex (1,5,7),true,(10591/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[200, 13, 221, 2, 200],⟨areaIndex (3,4,7),false,(116073/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[201, 14, 222, 3, 177, 219],⟨areaIndex (3,5,7),false,(293849/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[202, 218, 18, 38, 202],⟨areaIndex (2,3,8),false,(23437/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, false⟩,[179, 218, 17, 39, 203, 225],⟨areaIndex (2,4,8),false,(15333/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,0,1, false⟩,[0, 38, 29, 225, 257, 16, 49],⟨areaIndex (0,1,7),true,(130483/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[4, 39, 13, 221, 237, 36],⟨areaIndex (1,3,8),true,(146351/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(146351/1000000)⟩, ⟨areaIndex (0,1,7),true,(130483/1000000)⟩, ⟨areaIndex (2,4,8),false,(15333/25000)⟩,
   ⟨areaIndex (2,3,8),false,(23437/50000)⟩, ⟨areaIndex (3,5,7),false,(293849/500000)⟩, ⟨areaIndex (3,4,7),false,(116073/200000)⟩,
   ⟨areaIndex (1,5,7),true,(10591/62500)⟩, ⟨areaIndex (2,7,9),true,(148869/1000000)⟩, ⟨areaIndex (2,3,7),true,(23993/125000)⟩,
   ⟨areaIndex (0,5,8),true,(197579/1000000)⟩, ⟨areaIndex (0,1,8),false,(35473/62500)⟩, ⟨areaIndex (1,8,9),true,(77581/500000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,1,4, false⟩,[4, 39, 14, 221, 208, 234, 17],⟨areaIndex (1,4,8),false,(642953/1000000)⟩⟩, .regular ⟨.polynomial 22,[234, 15],⟨areaIndex (1,3,5),true,(28029/40000)⟩⟩,
   .regular ⟨.polynomial 23,[33, 16],⟨areaIndex (2,3,4),true,(705287/1000000)⟩⟩, .regular ⟨.polynomial 24,[34, 17],⟨areaIndex (2,3,5),true,(705287/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[5, 42, 41],⟨areaIndex (0,1,3),true,(389493/1000000)⟩⟩, .regular ⟨.polynomial 25,[6, 249, 238],⟨areaIndex (0,1,8),true,(316483/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[41, 44, 14],⟨areaIndex (0,2,3),true,(407193/1000000)⟩⟩, .regular ⟨.polynomial 29,[254, 16, 228],⟨areaIndex (0,3,5),true,(383579/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[14, 241, 47],⟨areaIndex (1,5,8),true,(396757/1000000)⟩⟩, .regular ⟨.polynomial 46,[236, 16, 39],⟨areaIndex (2,4,9),true,(399623/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[231, 24, 49],⟨areaIndex (3,5,7),true,(20511/62500)⟩⟩, .regular ⟨.polynomial 2,[270, 249, 29, 253, 226],⟨areaIndex (1,2,4),true,(54003/500000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(54003/500000)⟩, ⟨areaIndex (3,5,7),true,(20511/62500)⟩, ⟨areaIndex (2,4,9),true,(399623/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(396757/1000000)⟩, ⟨areaIndex (0,3,5),true,(383579/1000000)⟩, ⟨areaIndex (0,2,3),true,(407193/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(316483/1000000)⟩, ⟨areaIndex (0,1,3),true,(389493/1000000)⟩, ⟨areaIndex (2,3,5),true,(705287/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(705287/1000000)⟩, ⟨areaIndex (1,3,5),true,(28029/40000)⟩, ⟨areaIndex (1,4,8),false,(642953/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 3,[271, 10, 268, 254, 227],⟨areaIndex (1,2,5),true,(51999/500000)⟩⟩, .regular ⟨.polynomial 47,[6, 231, 260, 242, 16],⟨areaIndex (0,3,9),true,(2481/25000)⟩⟩,
   .regular ⟨.polynomial 33,[11, 28, 22, 236, 19],⟨areaIndex (2,3,8),true,(30669/200000)⟩⟩, .regular ⟨.polynomial 34,[271, 11, 7, 2, 222],⟨areaIndex (0,2,5),true,(6661/62500)⟩⟩,
   .regular ⟨.polynomial 35,[49, 263, 249, 41, 40, 54, 231],⟨areaIndex (4,7,8),true,(57673/500000)⟩⟩, .regular ⟨.polynomial 36,[23, 264, 250, 9, 8, 55, 232],⟨areaIndex (5,7,8),true,(135909/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[33, 271, 261, 15, 4, 245, 222],⟨areaIndex (0,3,7),true,(28511/250000)⟩⟩, .regular ⟨.polynomial 9,[33, 7, 252, 16, 19, 246, 21],⟨areaIndex (1,3,7),true,(146901/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[253, 10, 32, 8, 31, 247, 22],⟨areaIndex (1,7,9),true,(50929/500000)⟩⟩, .regular ⟨.polynomial 49,[16, 248, 46, 262, 39, 29, 229],⟨areaIndex (0,2,7),true,(51877/500000)⟩⟩,
   .regular ⟨.polynomial 37,[246, 263, 256, 30, 20, 249, 230],⟨areaIndex (2,5,7),true,(106783/1000000)⟩⟩, .regular ⟨.polynomial 38,[11, 12, 250, 21, 264, 247, 205],⟨areaIndex (1,4,7),true,(7529/62500)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(7529/62500)⟩, ⟨areaIndex (2,5,7),true,(106783/1000000)⟩, ⟨areaIndex (0,2,7),true,(51877/500000)⟩,
   ⟨areaIndex (1,7,9),true,(50929/500000)⟩, ⟨areaIndex (1,3,7),true,(146901/1000000)⟩, ⟨areaIndex (0,3,7),true,(28511/250000)⟩,
   ⟨areaIndex (5,7,8),true,(135909/1000000)⟩, ⟨areaIndex (4,7,8),true,(57673/500000)⟩, ⟨areaIndex (0,2,5),true,(6661/62500)⟩,
   ⟨areaIndex (2,3,8),true,(30669/200000)⟩, ⟨areaIndex (0,3,9),true,(2481/25000)⟩, ⟨areaIndex (1,2,5),true,(51999/500000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 39,[17, 241, 16, 46, 8, 246, 206],⟨areaIndex (0,4,8),true,(181061/1000000)⟩⟩, .regular ⟨.polynomial 12,[267, 8, 22, 258, 13, 39, 233],⟨areaIndex (2,7,8),true,(6127/62500)⟩⟩,
   .regular ⟨.polynomial 13,[264, 269, 51, 5, 44, 41, 241],⟨areaIndex (4,7,9),true,(1001/6250)⟩⟩, .regular ⟨.polynomial 40,[25, 270, 19, 6, 283, 42, 242],⟨areaIndex (5,7,9),true,(159131/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[23, 242, 236],⟨areaIndex (0,3,4),false,(792289/1000000)⟩⟩, .regular ⟨.polynomial 51,[30, 272, 8],⟨areaIndex (0,1,9),true,(325341/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[8, 273, 37],⟨areaIndex (0,2,9),true,(345623/1000000)⟩⟩, .regular ⟨.polynomial 16,[278, 6, 253],⟨areaIndex (0,3,4),true,(367061/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[8, 265, 15],⟨areaIndex (1,4,8),true,(32881/100000)⟩⟩, .regular ⟨.polynomial 41,[39, 12, 5],⟨areaIndex (1,5,9),true,(86089/200000)⟩⟩,
   .regular ⟨.polynomial 19,[261, 8, 17],⟨areaIndex (2,4,8),true,(153189/500000)⟩⟩, .regular ⟨.polynomial 20,[262, 42, 8],⟨areaIndex (2,4,9),true,(402029/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(402029/1000000)⟩, ⟨areaIndex (2,4,8),true,(153189/500000)⟩, ⟨areaIndex (1,5,9),true,(86089/200000)⟩,
   ⟨areaIndex (1,4,8),true,(32881/100000)⟩, ⟨areaIndex (0,3,4),true,(367061/1000000)⟩, ⟨areaIndex (0,2,9),true,(345623/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(325341/1000000)⟩, ⟨areaIndex (0,3,4),false,(792289/1000000)⟩, ⟨areaIndex (5,7,9),true,(159131/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(1001/6250)⟩, ⟨areaIndex (2,7,8),true,(6127/62500)⟩, ⟨areaIndex (0,4,8),true,(181061/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 42,[13, 10, 18],⟨areaIndex (2,5,8),true,(85181/250000)⟩⟩, .regular ⟨.polynomial 43,[259, 51, 20],⟨areaIndex (3,4,7),true,(309221/1000000)⟩⟩,
   .support 53 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [32, 37] ⟨areaIndex (0,1,4),true,(58787/500000)⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,1,4, false⟩,[49, 272, 283, 40, 0, 38],⟨areaIndex (1,4,7),false,(412983/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,2,9, false⟩,[50, 273, 284, 41, 9, 279, 53],⟨areaIndex (2,7,9),true,(37309/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,3,9, true⟩,[51, 274, 285, 42, 27, 276, 259],⟨areaIndex (3,7,9),true,(47011/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[253, 1, 285, 20, 289, 27, 260],⟨areaIndex (3,7,8),true,(50543/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,9, false⟩,[14, 265, 18, 290, 12, 272, 7],⟨areaIndex (2,8,9),true,(158927/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[15, 266, 19, 291, 287, 2, 17],⟨areaIndex (7,8,9),true,(25279/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[254, 266, 54, 292, 15, 280, 11],⟨areaIndex (1,8,9),true,(155881/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,1, true⟩,[254, 268, 13, 46, 261, 260],⟨areaIndex (0,1,8),false,(283441/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[255, 269, 14, 47, 303, 39, 292],⟨areaIndex (0,5,8),true,(200397/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(200397/1000000)⟩, ⟨areaIndex (0,1,8),false,(283441/500000)⟩, ⟨areaIndex (1,8,9),true,(155881/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(25279/250000)⟩, ⟨areaIndex (2,8,9),true,(158927/1000000)⟩, ⟨areaIndex (3,7,8),true,(50543/500000)⟩,
   ⟨areaIndex (3,7,9),true,(47011/500000)⟩, ⟨areaIndex (2,7,9),true,(37309/250000)⟩, ⟨areaIndex (1,4,7),false,(412983/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(58787/500000)⟩, ⟨areaIndex (3,4,7),true,(309221/1000000)⟩, ⟨areaIndex (2,5,8),true,(85181/250000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(1,8,4), 7,2,3, false⟩,[47, 31, 281, 24, 290, 45, 33],⟨areaIndex (2,3,7),true,(19287/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,2,9, false⟩,[48, 32, 282, 25, 288, 13, 5],⟨areaIndex (2,7,9),true,(150051/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[256, 12, 277, 1, 37, 48, 284],⟨areaIndex (1,5,7),true,(169549/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[257, 13, 278, 2, 257],⟨areaIndex (3,4,7),false,(579439/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[258, 14, 279, 3, 234, 276],⟨areaIndex (3,5,7),false,(146657/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[259, 275, 18, 38, 259],⟨areaIndex (2,3,8),false,(465931/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, false⟩,[236, 275, 17, 39, 260, 282],⟨areaIndex (2,4,8),false,(611629/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,0,1, false⟩,[0, 38, 29, 282, 314, 16, 49],⟨areaIndex (0,1,7),true,(130919/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[4, 39, 13, 278, 294, 36],⟨areaIndex (1,3,8),true,(147067/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,4, false⟩,[4, 39, 14, 278, 265, 291, 17],⟨areaIndex (1,4,8),false,(320879/500000)⟩⟩,
   .regular ⟨.polynomial 22,[291, 15],⟨areaIndex (1,3,5),true,(87617/125000)⟩⟩, .regular ⟨.polynomial 23,[33, 16],⟨areaIndex (2,3,4),true,(44123/62500)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(44123/62500)⟩, ⟨areaIndex (1,3,5),true,(87617/125000)⟩, ⟨areaIndex (1,4,8),false,(320879/500000)⟩,
   ⟨areaIndex (1,3,8),true,(147067/1000000)⟩, ⟨areaIndex (0,1,7),true,(130919/1000000)⟩, ⟨areaIndex (2,4,8),false,(611629/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(465931/1000000)⟩, ⟨areaIndex (3,5,7),false,(146657/250000)⟩, ⟨areaIndex (3,4,7),false,(579439/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(169549/1000000)⟩, ⟨areaIndex (2,7,9),true,(150051/1000000)⟩, ⟨areaIndex (2,3,7),true,(19287/100000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 24,[34, 17],⟨areaIndex (2,3,5),true,(44123/62500)⟩⟩, .regular ⟨.polynomial 45,[5, 42, 41],⟨areaIndex (0,1,3),true,(48983/125000)⟩⟩,
   .regular ⟨.polynomial 25,[6, 306, 295],⟨areaIndex (0,1,8),true,(316919/1000000)⟩⟩, .regular ⟨.polynomial 27,[41, 44, 14],⟨areaIndex (0,2,3),true,(102667/250000)⟩⟩,
   .regular ⟨.polynomial 29,[311, 16, 285],⟨areaIndex (0,3,5),true,(386397/1000000)⟩⟩, .regular ⟨.polynomial 30,[14, 298, 47],⟨areaIndex (1,5,8),true,(199229/500000)⟩⟩,
   .regular ⟨.polynomial 46,[293, 16, 39],⟨areaIndex (2,4,9),true,(403211/1000000)⟩⟩, .regular ⟨.polynomial 32,[288, 24, 49],⟨areaIndex (3,5,7),true,(65999/200000)⟩⟩,
   .regular ⟨.polynomial 2,[327, 306, 29, 310, 283],⟨areaIndex (1,2,4),true,(13519/125000)⟩⟩, .regular ⟨.polynomial 3,[328, 10, 325, 311, 284],⟨areaIndex (1,2,5),true,(4161/40000)⟩⟩,
   .regular ⟨.polynomial 47,[6, 288, 317, 299, 16],⟨areaIndex (0,3,9),true,(25133/250000)⟩⟩, .regular ⟨.polynomial 33,[11, 28, 22, 293, 19],⟨areaIndex (2,3,8),true,(30823/200000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(30823/200000)⟩, ⟨areaIndex (0,3,9),true,(25133/250000)⟩, ⟨areaIndex (1,2,5),true,(4161/40000)⟩,
   ⟨areaIndex (1,2,4),true,(13519/125000)⟩, ⟨areaIndex (3,5,7),true,(65999/200000)⟩, ⟨areaIndex (2,4,9),true,(403211/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(199229/500000)⟩, ⟨areaIndex (0,3,5),true,(386397/1000000)⟩, ⟨areaIndex (0,2,3),true,(102667/250000)⟩,
   ⟨areaIndex (0,1,8),true,(316919/1000000)⟩, ⟨areaIndex (0,1,3),true,(48983/125000)⟩, ⟨areaIndex (2,3,5),true,(44123/62500)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 34,[328, 11, 7, 2, 279],⟨areaIndex (0,2,5),true,(106947/1000000)⟩⟩, .regular ⟨.polynomial 35,[49, 320, 306, 41, 40, 54, 288],⟨areaIndex (4,7,8),true,(116709/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[23, 321, 307, 9, 8, 55, 289],⟨areaIndex (5,7,8),true,(27373/200000)⟩⟩, .regular ⟨.polynomial 8,[33, 328, 318, 15, 4, 302, 279],⟨areaIndex (0,3,7),true,(22871/200000)⟩⟩,
   .regular ⟨.polynomial 9,[33, 7, 309, 16, 19, 303, 21],⟨areaIndex (1,3,7),true,(147581/1000000)⟩⟩, .regular ⟨.polynomial 48,[310, 10, 32, 8, 31, 304, 22],⟨areaIndex (1,7,9),true,(102891/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[16, 305, 46, 319, 39, 29, 286],⟨areaIndex (0,2,7),true,(13103/125000)⟩⟩, .regular ⟨.polynomial 37,[303, 320, 313, 30, 20, 306, 287],⟨areaIndex (2,5,7),true,(2673/25000)⟩⟩,
   .regular ⟨.polynomial 38,[11, 12, 307, 21, 321, 304, 262],⟨areaIndex (1,4,7),true,(24151/200000)⟩⟩, .regular ⟨.polynomial 39,[17, 298, 16, 46, 8, 303, 263],⟨areaIndex (0,4,8),true,(45899/250000)⟩⟩,
   .regular ⟨.polynomial 12,[324, 8, 22, 315, 13, 39, 290],⟨areaIndex (2,7,8),true,(6143/62500)⟩⟩, .regular ⟨.polynomial 13,[321, 326, 51, 5, 44, 41, 298],⟨areaIndex (4,7,9),true,(161531/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(161531/1000000)⟩, ⟨areaIndex (2,7,8),true,(6143/62500)⟩, ⟨areaIndex (0,4,8),true,(45899/250000)⟩,
   ⟨areaIndex (1,4,7),true,(24151/200000)⟩, ⟨areaIndex (2,5,7),true,(2673/25000)⟩, ⟨areaIndex (0,2,7),true,(13103/125000)⟩,
   ⟨areaIndex (1,7,9),true,(102891/1000000)⟩, ⟨areaIndex (1,3,7),true,(147581/1000000)⟩, ⟨areaIndex (0,3,7),true,(22871/200000)⟩,
   ⟨areaIndex (5,7,8),true,(27373/200000)⟩, ⟨areaIndex (4,7,8),true,(116709/1000000)⟩, ⟨areaIndex (0,2,5),true,(106947/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 40,[25, 327, 19, 6, 340, 42, 299],⟨areaIndex (5,7,9),true,(40043/250000)⟩⟩, .regular ⟨.polynomial 50,[23, 299, 293],⟨areaIndex (0,3,4),false,(394959/500000)⟩⟩,
   .regular ⟨.polynomial 51,[30, 329, 8],⟨areaIndex (0,1,9),true,(32681/100000)⟩⟩, .regular ⟨.polynomial 52,[8, 330, 37],⟨areaIndex (0,2,9),true,(2783/8000)⟩⟩,
   .regular ⟨.polynomial 16,[335, 6, 310],⟨areaIndex (0,3,4),true,(92399/250000)⟩⟩, .regular ⟨.polynomial 18,[8, 322, 15],⟨areaIndex (1,4,8),true,(10327/31250)⟩⟩,
   .regular ⟨.polynomial 41,[39, 12, 5],⟨areaIndex (1,5,9),true,(108153/250000)⟩⟩, .regular ⟨.polynomial 19,[318, 8, 17],⟨areaIndex (2,4,8),true,(307997/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[319, 42, 8],⟨areaIndex (2,4,9),true,(202291/500000)⟩⟩, .regular ⟨.polynomial 42,[13, 10, 18],⟨areaIndex (2,5,8),true,(342073/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[316, 51, 20],⟨areaIndex (3,4,7),true,(62159/200000)⟩⟩, .support 53 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [32, 37] ⟨areaIndex (0,1,4),true,(59053/500000)⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(59053/500000)⟩, ⟨areaIndex (3,4,7),true,(62159/200000)⟩, ⟨areaIndex (2,5,8),true,(342073/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(202291/500000)⟩, ⟨areaIndex (2,4,8),true,(307997/1000000)⟩, ⟨areaIndex (1,5,9),true,(108153/250000)⟩,
   ⟨areaIndex (1,4,8),true,(10327/31250)⟩, ⟨areaIndex (0,3,4),true,(92399/250000)⟩, ⟨areaIndex (0,2,9),true,(2783/8000)⟩,
   ⟨areaIndex (0,1,9),true,(32681/100000)⟩, ⟨areaIndex (0,3,4),false,(394959/500000)⟩, ⟨areaIndex (5,7,9),true,(40043/250000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,8), 7,1,4, false⟩,[49, 329, 340, 40, 0, 38],⟨areaIndex (1,4,7),false,(82363/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,3,9, true⟩,[50, 330, 341, 41, 26, 332, 315],⟨areaIndex (3,7,9),true,(18847/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[309, 48, 341, 19, 345, 26, 316],⟨areaIndex (3,7,8),true,(101189/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,9, false⟩,[13, 321, 17, 346, 11, 328, 6],⟨areaIndex (2,8,9),true,(159691/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[14, 322, 18, 347, 343, 2, 16],⟨areaIndex (7,8,9),true,(20271/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[310, 322, 53, 348, 14, 336, 10],⟨areaIndex (1,8,9),true,(78141/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,1, true⟩,[310, 324, 12, 45, 317, 316],⟨areaIndex (0,1,8),false,(283273/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[311, 325, 13, 46, 359, 38, 348],⟨areaIndex (0,5,8),true,(3156/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,2,3, false⟩,[46, 30, 337, 23, 346, 44, 32],⟨areaIndex (2,3,7),true,(193327/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,2,9, false⟩,[47, 31, 338, 24, 344, 12, 5],⟨areaIndex (2,7,9),true,(150701/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[312, 11, 333, 1, 36, 47, 340],⟨areaIndex (1,5,7),true,(169593/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[313, 12, 334, 2, 313],⟨areaIndex (3,4,7),false,(289491/500000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(289491/500000)⟩, ⟨areaIndex (1,5,7),true,(169593/1000000)⟩, ⟨areaIndex (2,7,9),true,(150701/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(193327/1000000)⟩, ⟨areaIndex (0,5,8),true,(3156/15625)⟩, ⟨areaIndex (0,1,8),false,(283273/500000)⟩,
   ⟨areaIndex (1,8,9),true,(78141/500000)⟩, ⟨areaIndex (7,8,9),true,(20271/200000)⟩, ⟨areaIndex (2,8,9),true,(159691/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(101189/1000000)⟩, ⟨areaIndex (3,7,9),true,(18847/200000)⟩, ⟨areaIndex (1,4,7),false,(82363/200000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[314, 13, 335, 3, 290, 332],⟨areaIndex (3,5,7),false,(5861/10000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[315, 331, 17, 37, 315],⟨areaIndex (2,3,8),false,(58039/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, false⟩,[292, 331, 16, 38, 316, 338],⟨areaIndex (2,4,8),false,(610801/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,0,1, false⟩,[0, 37, 28, 338, 370, 15, 48],⟨areaIndex (0,1,7),true,(131133/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[4, 38, 13, 334, 350, 35],⟨areaIndex (1,3,8),true,(73709/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,4, false⟩,[4, 38, 14, 334, 321, 347, 16],⟨areaIndex (1,4,8),false,(320587/500000)⟩⟩,
   .regular ⟨.polynomial 22,[347, 15],⟨areaIndex (1,3,5),true,(701039/1000000)⟩⟩, .regular ⟨.polynomial 23,[32, 16],⟨areaIndex (2,3,4),true,(706327/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[33, 17],⟨areaIndex (2,3,5),true,(706327/1000000)⟩⟩, .regular ⟨.polynomial 45,[5, 41, 40],⟨areaIndex (0,1,3),true,(393069/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[6, 362, 351],⟨areaIndex (0,1,8),true,(317133/1000000)⟩⟩, .regular ⟨.polynomial 27,[40, 43, 14],⟨areaIndex (0,2,3),true,(206253/500000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(206253/500000)⟩, ⟨areaIndex (0,1,8),true,(317133/1000000)⟩, ⟨areaIndex (0,1,3),true,(393069/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(706327/1000000)⟩, ⟨areaIndex (2,3,4),true,(706327/1000000)⟩, ⟨areaIndex (1,3,5),true,(701039/1000000)⟩,
   ⟨areaIndex (1,4,8),false,(320587/500000)⟩, ⟨areaIndex (1,3,8),true,(73709/500000)⟩, ⟨areaIndex (0,1,7),true,(131133/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(610801/1000000)⟩, ⟨areaIndex (2,3,8),false,(58039/125000)⟩, ⟨areaIndex (3,5,7),false,(5861/10000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 29,[367, 16, 341],⟨areaIndex (0,3,5),true,(24249/62500)⟩⟩, .regular ⟨.polynomial 30,[14, 354, 46],⟨areaIndex (1,5,8),true,(199729/500000)⟩⟩,
   .regular ⟨.polynomial 46,[349, 16, 38],⟨areaIndex (2,4,9),true,(25327/62500)⟩⟩, .regular ⟨.polynomial 32,[344, 24, 48],⟨areaIndex (3,5,7),true,(165527/500000)⟩⟩,
   .regular ⟨.polynomial 2,[383, 362, 28, 366, 339],⟨areaIndex (1,2,4),true,(54111/500000)⟩⟩, .regular ⟨.polynomial 3,[384, 10, 381, 367, 340],⟨areaIndex (1,2,5),true,(104039/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[6, 344, 373, 355, 16],⟨areaIndex (0,3,9),true,(101251/1000000)⟩⟩, .regular ⟨.polynomial 33,[11, 28, 22, 349, 19],⟨areaIndex (2,3,8),true,(77249/500000)⟩⟩,
   .regular ⟨.polynomial 34,[384, 11, 7, 2, 335],⟨areaIndex (0,2,5),true,(107153/1000000)⟩⟩, .regular ⟨.polynomial 35,[48, 376, 362, 40, 39, 53, 344],⟨areaIndex (4,7,8),true,(11749/100000)⟩⟩,
   .regular ⟨.polynomial 36,[23, 377, 363, 9, 8, 54, 345],⟨areaIndex (5,7,8),true,(68707/500000)⟩⟩, .regular ⟨.polynomial 8,[33, 384, 374, 15, 4, 358, 335],⟨areaIndex (0,3,7),true,(11453/100000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(11453/100000)⟩, ⟨areaIndex (5,7,8),true,(68707/500000)⟩, ⟨areaIndex (4,7,8),true,(11749/100000)⟩,
   ⟨areaIndex (0,2,5),true,(107153/1000000)⟩, ⟨areaIndex (2,3,8),true,(77249/500000)⟩, ⟨areaIndex (0,3,9),true,(101251/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(104039/1000000)⟩, ⟨areaIndex (1,2,4),true,(54111/500000)⟩, ⟨areaIndex (3,5,7),true,(165527/500000)⟩,
   ⟨areaIndex (2,4,9),true,(25327/62500)⟩, ⟨areaIndex (1,5,8),true,(199729/500000)⟩, ⟨areaIndex (0,3,5),true,(24249/62500)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 9,[33, 7, 365, 16, 19, 359, 21],⟨areaIndex (1,3,7),true,(147919/1000000)⟩⟩, .regular ⟨.polynomial 48,[366, 10, 32, 8, 31, 360, 22],⟨areaIndex (1,7,9),true,(103453/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[16, 361, 45, 375, 38, 29, 342],⟨areaIndex (0,2,7),true,(105391/1000000)⟩⟩, .regular ⟨.polynomial 37,[359, 376, 369, 30, 20, 362, 343],⟨areaIndex (2,5,7),true,(26747/250000)⟩⟩,
   .regular ⟨.polynomial 38,[11, 12, 363, 21, 377, 360, 318],⟨areaIndex (1,4,7),true,(60459/500000)⟩⟩, .regular ⟨.polynomial 39,[17, 354, 16, 45, 8, 359, 319],⟨areaIndex (0,4,8),true,(92517/500000)⟩⟩,
   .regular ⟨.polynomial 12,[380, 8, 22, 371, 13, 39, 346],⟨areaIndex (2,7,8),true,(24607/250000)⟩⟩, .regular ⟨.polynomial 13,[377, 382, 50, 5, 43, 41, 354],⟨areaIndex (4,7,9),true,(162297/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[25, 383, 19, 6, 396, 42, 355],⟨areaIndex (5,7,9),true,(643/4000)⟩⟩, .regular ⟨.polynomial 50,[23, 355, 349],⟨areaIndex (0,3,4),false,(788713/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[30, 385, 8],⟨areaIndex (0,1,9),true,(163793/500000)⟩⟩, .regular ⟨.polynomial 52,[8, 386, 37],⟨areaIndex (0,2,9),true,(87273/250000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(87273/250000)⟩, ⟨areaIndex (0,1,9),true,(163793/500000)⟩, ⟨areaIndex (0,3,4),false,(788713/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(643/4000)⟩, ⟨areaIndex (4,7,9),true,(162297/1000000)⟩, ⟨areaIndex (2,7,8),true,(24607/250000)⟩,
   ⟨areaIndex (0,4,8),true,(92517/500000)⟩, ⟨areaIndex (1,4,7),true,(60459/500000)⟩, ⟨areaIndex (2,5,7),true,(26747/250000)⟩,
   ⟨areaIndex (0,2,7),true,(105391/1000000)⟩, ⟨areaIndex (1,7,9),true,(103453/1000000)⟩, ⟨areaIndex (1,3,7),true,(147919/1000000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 16,[391, 6, 366],⟨areaIndex (0,3,4),true,(185517/500000)⟩⟩, .regular ⟨.polynomial 18,[8, 378, 15],⟨areaIndex (1,4,8),true,(20713/62500)⟩⟩,
   .regular ⟨.polynomial 41,[39, 12, 5],⟨areaIndex (1,5,9),true,(108449/250000)⟩⟩, .regular ⟨.polynomial 19,[374, 8, 17],⟨areaIndex (2,4,8),true,(154459/500000)⟩⟩,
   .regular ⟨.polynomial 20,[375, 42, 8],⟨areaIndex (2,4,9),true,(202999/500000)⟩⟩, .regular ⟨.polynomial 42,[13, 10, 18],⟨areaIndex (2,5,8),true,(34283/100000)⟩⟩,
   .regular ⟨.polynomial 43,[372, 51, 20],⟨areaIndex (3,4,7),true,(311679/1000000)⟩⟩, .support 53 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [32, 37] ⟨areaIndex (0,1,4),true,(118367/1000000)⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,1,4, false⟩,[49, 385, 396, 40, 0, 38],⟨areaIndex (1,4,7),false,(411243/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,3,9, true⟩,[50, 386, 397, 41, 26, 388, 371],⟨areaIndex (3,7,9),true,(47177/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[365, 48, 397, 19, 401, 26, 372],⟨areaIndex (3,7,8),true,(101241/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,9, false⟩,[13, 377, 17, 402, 11, 384, 6],⟨areaIndex (2,8,9),true,(160103/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(160103/1000000)⟩, ⟨areaIndex (3,7,8),true,(101241/1000000)⟩, ⟨areaIndex (3,7,9),true,(47177/500000)⟩,
   ⟨areaIndex (1,4,7),false,(411243/1000000)⟩, ⟨areaIndex (0,1,4),true,(118367/1000000)⟩, ⟨areaIndex (3,4,7),true,(311679/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(34283/100000)⟩, ⟨areaIndex (2,4,9),true,(202999/500000)⟩, ⟨areaIndex (2,4,8),true,(154459/500000)⟩,
   ⟨areaIndex (1,5,9),true,(108449/250000)⟩, ⟨areaIndex (1,4,8),true,(20713/62500)⟩, ⟨areaIndex (0,3,4),true,(185517/500000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[14, 378, 18, 403, 399, 2, 16],⟨areaIndex (7,8,9),true,(6343/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[366, 378, 53, 404, 14, 392, 10],⟨areaIndex (1,8,9),true,(78249/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,1, true⟩,[366, 380, 12, 45, 373, 372],⟨areaIndex (0,1,8),false,(566381/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[367, 381, 13, 46, 415, 38, 404],⟨areaIndex (0,5,8),true,(202887/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,2,3, false⟩,[46, 30, 393, 23, 402, 44, 32],⟨areaIndex (2,3,7),true,(96779/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,2,9, false⟩,[47, 31, 394, 24, 400, 12, 5],⟨areaIndex (2,7,9),true,(75527/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[368, 11, 389, 1, 36, 47, 396],⟨areaIndex (1,5,7),true,(33923/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[369, 12, 390, 2, 369],⟨areaIndex (3,4,7),false,(578751/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[370, 13, 391, 3, 346, 388],⟨areaIndex (3,5,7),false,(585833/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[371, 387, 17, 37, 371],⟨areaIndex (2,3,8),false,(463391/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, false⟩,[348, 387, 16, 38, 372, 394],⟨areaIndex (2,4,8),false,(610389/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,0,1, false⟩,[0, 37, 28, 394, 426, 15, 48],⟨areaIndex (0,1,7),true,(131239/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(131239/1000000)⟩, ⟨areaIndex (2,4,8),false,(610389/1000000)⟩, ⟨areaIndex (2,3,8),false,(463391/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(585833/1000000)⟩, ⟨areaIndex (3,4,7),false,(578751/1000000)⟩, ⟨areaIndex (1,5,7),true,(33923/200000)⟩,
   ⟨areaIndex (2,7,9),true,(75527/500000)⟩, ⟨areaIndex (2,3,7),true,(96779/500000)⟩, ⟨areaIndex (0,5,8),true,(202887/1000000)⟩,
   ⟨areaIndex (0,1,8),false,(566381/1000000)⟩, ⟨areaIndex (1,8,9),true,(78249/500000)⟩, ⟨areaIndex (7,8,9),true,(6343/62500)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[4, 38, 13, 390, 406, 35],⟨areaIndex (1,3,8),true,(29519/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,4, false⟩,[4, 38, 14, 390, 377, 403, 16],⟨areaIndex (1,4,8),false,(640881/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[403, 15],⟨areaIndex (1,3,5),true,(701091/1000000)⟩⟩, .regular ⟨.polynomial 23,[32, 16],⟨areaIndex (2,3,4),true,(706519/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[33, 17],⟨areaIndex (2,3,5),true,(706519/1000000)⟩⟩, .regular ⟨.polynomial 45,[5, 41, 40],⟨areaIndex (0,1,3),true,(49211/125000)⟩⟩,
   .regular ⟨.polynomial 25,[6, 418, 407],⟨areaIndex (0,1,8),true,(317239/1000000)⟩⟩, .regular ⟨.polynomial 27,[40, 43, 14],⟨areaIndex (0,2,3),true,(413479/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[423, 16, 397],⟨areaIndex (0,3,5),true,(388887/1000000)⟩⟩, .regular ⟨.polynomial 30,[14, 410, 46],⟨areaIndex (1,5,8),true,(400029/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[405, 16, 38],⟨areaIndex (2,4,9),true,(406351/1000000)⟩⟩, .regular ⟨.polynomial 32,[400, 24, 48],⟨areaIndex (3,5,7),true,(66331/200000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(66331/200000)⟩, ⟨areaIndex (2,4,9),true,(406351/1000000)⟩, ⟨areaIndex (1,5,8),true,(400029/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(388887/1000000)⟩, ⟨areaIndex (0,2,3),true,(413479/1000000)⟩, ⟨areaIndex (0,1,8),true,(317239/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(49211/125000)⟩, ⟨areaIndex (2,3,5),true,(706519/1000000)⟩, ⟨areaIndex (2,3,4),true,(706519/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(701091/1000000)⟩, ⟨areaIndex (1,4,8),false,(640881/1000000)⟩, ⟨areaIndex (1,3,8),true,(29519/200000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 2,[439, 418, 28, 422, 395],⟨areaIndex (1,2,4),true,(3383/31250)⟩⟩, .regular ⟨.polynomial 3,[440, 10, 437, 423, 396],⟨areaIndex (1,2,5),true,(52023/500000)⟩⟩,
   .regular ⟨.polynomial 47,[6, 400, 429, 411, 16],⟨areaIndex (0,3,9),true,(101647/1000000)⟩⟩, .regular ⟨.polynomial 33,[11, 28, 22, 405, 19],⟨areaIndex (2,3,8),true,(77347/500000)⟩⟩,
   .regular ⟨.polynomial 34,[440, 11, 7, 2, 391],⟨areaIndex (0,2,5),true,(107269/1000000)⟩⟩, .regular ⟨.polynomial 35,[48, 432, 418, 40, 39, 53, 400],⟨areaIndex (4,7,8),true,(117933/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[23, 433, 419, 9, 8, 54, 401],⟨areaIndex (5,7,8),true,(68863/500000)⟩⟩, .regular ⟨.polynomial 8,[33, 440, 430, 15, 4, 414, 391],⟨areaIndex (0,3,7),true,(57313/500000)⟩⟩,
   .regular ⟨.polynomial 9,[33, 7, 421, 16, 19, 415, 21],⟨areaIndex (1,3,7),true,(14809/100000)⟩⟩, .regular ⟨.polynomial 48,[422, 10, 32, 8, 31, 416, 22],⟨areaIndex (1,7,9),true,(25939/250000)⟩⟩,
   .regular ⟨.polynomial 49,[16, 417, 45, 431, 38, 29, 398],⟨areaIndex (0,2,7),true,(52847/500000)⟩⟩, .regular ⟨.polynomial 37,[415, 432, 425, 30, 20, 418, 399],⟨areaIndex (2,5,7),true,(53511/500000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(53511/500000)⟩, ⟨areaIndex (0,2,7),true,(52847/500000)⟩, ⟨areaIndex (1,7,9),true,(25939/250000)⟩,
   ⟨areaIndex (1,3,7),true,(14809/100000)⟩, ⟨areaIndex (0,3,7),true,(57313/500000)⟩, ⟨areaIndex (5,7,8),true,(68863/500000)⟩,
   ⟨areaIndex (4,7,8),true,(117933/1000000)⟩, ⟨areaIndex (0,2,5),true,(107269/1000000)⟩, ⟨areaIndex (2,3,8),true,(77347/500000)⟩,
   ⟨areaIndex (0,3,9),true,(101647/1000000)⟩, ⟨areaIndex (1,2,5),true,(52023/500000)⟩, ⟨areaIndex (1,2,4),true,(3383/31250)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 38,[11, 12, 419, 21, 433, 416, 374],⟨areaIndex (1,4,7),true,(121007/1000000)⟩⟩, .regular ⟨.polynomial 39,[17, 410, 16, 45, 8, 415, 375],⟨areaIndex (0,4,8),true,(185847/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[436, 8, 22, 427, 13, 39, 402],⟨areaIndex (2,7,8),true,(12313/125000)⟩⟩, .regular ⟨.polynomial 13,[433, 438, 50, 5, 43, 41, 410],⟨areaIndex (4,7,9),true,(1017/6250)⟩⟩,
   .regular ⟨.polynomial 40,[25, 439, 19, 6, 452, 42, 411],⟨areaIndex (5,7,9),true,(16107/100000)⟩⟩, .regular ⟨.polynomial 50,[23, 411, 405],⟨areaIndex (0,3,4),false,(394047/500000)⟩⟩,
   .regular ⟨.polynomial 54,[24, 411, 405],⟨areaIndex (0,3,5),false,(842237/1000000)⟩⟩, .regular ⟨.polynomial 51,[31, 442, 9],⟨areaIndex (0,1,9),true,(65599/200000)⟩⟩,
   .regular ⟨.polynomial 52,[9, 443, 38],⟨areaIndex (0,2,9),true,(87437/250000)⟩⟩, .regular ⟨.polynomial 16,[448, 7, 423],⟨areaIndex (0,3,4),true,(371847/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[9, 435, 16],⟨areaIndex (1,4,8),true,(16597/50000)⟩⟩, .regular ⟨.polynomial 41,[40, 13, 6],⟨areaIndex (1,5,9),true,(434441/1000000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (1,5,9),true,(434441/1000000)⟩, ⟨areaIndex (1,4,8),true,(16597/50000)⟩, ⟨areaIndex (0,3,4),true,(371847/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(87437/250000)⟩, ⟨areaIndex (0,1,9),true,(65599/200000)⟩, ⟨areaIndex (0,3,5),false,(842237/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(394047/500000)⟩, ⟨areaIndex (5,7,9),true,(16107/100000)⟩, ⟨areaIndex (4,7,9),true,(1017/6250)⟩,
   ⟨areaIndex (2,7,8),true,(12313/125000)⟩, ⟨areaIndex (0,4,8),true,(185847/1000000)⟩, ⟨areaIndex (1,4,7),true,(121007/1000000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 19,[431, 9, 18],⟨areaIndex (2,4,8),true,(309437/1000000)⟩⟩, .regular ⟨.polynomial 20,[432, 43, 9],⟨areaIndex (2,4,9),true,(203387/500000)⟩⟩,
   .regular ⟨.polynomial 42,[14, 11, 19],⟨areaIndex (2,5,8),true,(85813/250000)⟩⟩, .regular ⟨.polynomial 43,[429, 52, 21],⟨areaIndex (3,4,7),true,(156087/500000)⟩⟩,
   .support 53 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [33, 38] ⟨areaIndex (0,1,4),true,(118497/1000000)⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,1,4, false⟩,[50, 442, 453, 41, 0, 39],⟨areaIndex (1,4,7),false,(205479/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,3,9, true⟩,[51, 443, 454, 42, 27, 445, 428],⟨areaIndex (3,7,9),true,(94419/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[422, 49, 454, 20, 458, 27, 429],⟨areaIndex (3,7,8),true,(101267/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,2,9, false⟩,[14, 434, 18, 459, 11, 441, 6],⟨areaIndex (2,8,9),true,(6413/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[15, 435, 19, 460, 456, 2, 17],⟨areaIndex (7,8,9),true,(50781/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[15, 435, 54, 461, 14, 449, 10],⟨areaIndex (1,8,9),true,(3133/20000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,1, true⟩,[423, 437, 12, 46, 430, 429],⟨areaIndex (0,1,8),false,(283149/500000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (0,1,8),false,(283149/500000)⟩, ⟨areaIndex (1,8,9),true,(3133/20000)⟩, ⟨areaIndex (7,8,9),true,(50781/500000)⟩,
   ⟨areaIndex (2,8,9),true,(6413/40000)⟩, ⟨areaIndex (3,7,8),true,(101267/1000000)⟩, ⟨areaIndex (3,7,9),true,(94419/1000000)⟩,
   ⟨areaIndex (1,4,7),false,(205479/500000)⟩, ⟨areaIndex (0,1,4),true,(118497/1000000)⟩, ⟨areaIndex (3,4,7),true,(156087/500000)⟩,
   ⟨areaIndex (2,5,8),true,(85813/250000)⟩, ⟨areaIndex (2,4,9),true,(203387/500000)⟩, ⟨areaIndex (2,4,8),true,(309437/1000000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[424, 438, 13, 47, 472, 39, 461],⟨areaIndex (0,5,8),true,(1017/5000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,2,3, false⟩,[47, 31, 450, 24, 459, 45, 33],⟨areaIndex (2,3,7),true,(96839/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,2,9, false⟩,[48, 32, 451, 25, 457, 12, 5],⟨areaIndex (2,7,9),true,(37811/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[425, 11, 446, 1, 37, 48, 453],⟨areaIndex (1,5,7),true,(169627/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[426, 12, 447, 2, 426],⟨areaIndex (3,4,7),false,(578631/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[427, 13, 448, 3, 403, 445],⟨areaIndex (3,5,7),false,(292847/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[428, 444, 17, 38, 428],⟨areaIndex (2,3,8),false,(57859/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, false⟩,[405, 444, 16, 39, 429, 451],⟨areaIndex (2,4,8),false,(305089/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,0,1, false⟩,[0, 38, 29, 451, 483, 15, 49],⟨areaIndex (0,1,7),true,(131293/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[4, 39, 13, 447, 463, 36],⟨areaIndex (1,3,8),true,(29537/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,4, false⟩,[4, 39, 14, 447, 434, 460, 16],⟨areaIndex (1,4,8),false,(160183/250000)⟩⟩, .regular ⟨.polynomial 22,[460, 15],⟨areaIndex (1,3,5),true,(701117/1000000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (1,3,5),true,(701117/1000000)⟩, ⟨areaIndex (1,4,8),false,(160183/250000)⟩, ⟨areaIndex (1,3,8),true,(29537/200000)⟩,
   ⟨areaIndex (0,1,7),true,(131293/1000000)⟩, ⟨areaIndex (2,4,8),false,(305089/500000)⟩, ⟨areaIndex (2,3,8),false,(57859/125000)⟩,
   ⟨areaIndex (3,5,7),false,(292847/500000)⟩, ⟨areaIndex (3,4,7),false,(578631/1000000)⟩, ⟨areaIndex (1,5,7),true,(169627/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(37811/250000)⟩, ⟨areaIndex (2,3,7),true,(96839/500000)⟩, ⟨areaIndex (0,5,8),true,(1017/5000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 23,[33, 16],⟨areaIndex (2,3,4),true,(706621/1000000)⟩⟩, .regular ⟨.polynomial 24,[34, 17],⟨areaIndex (2,3,5),true,(706621/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[5, 42, 41],⟨areaIndex (0,1,3),true,(394009/1000000)⟩⟩, .regular ⟨.polynomial 25,[6, 475, 464],⟨areaIndex (0,1,8),true,(317293/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[41, 44, 14],⟨areaIndex (0,2,3),true,(206999/500000)⟩⟩, .regular ⟨.polynomial 29,[480, 16, 454],⟨areaIndex (0,3,5),true,(1947/5000)⟩⟩,
   .regular ⟨.polynomial 30,[14, 467, 47],⟨areaIndex (1,5,8),true,(400353/1000000)⟩⟩, .regular ⟨.polynomial 46,[462, 16, 39],⟨areaIndex (2,4,9),true,(101741/250000)⟩⟩,
   .regular ⟨.polynomial 32,[457, 24, 49],⟨areaIndex (3,5,7),true,(331993/1000000)⟩⟩, .regular ⟨.polynomial 2,[496, 475, 28, 479, 452],⟨areaIndex (1,2,4),true,(108273/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[497, 10, 494, 480, 453],⟨areaIndex (1,2,5),true,(104049/1000000)⟩⟩, .regular ⟨.polynomial 47,[6, 457, 486, 468, 16],⟨areaIndex (0,3,9),true,(20373/200000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(20373/200000)⟩, ⟨areaIndex (1,2,5),true,(104049/1000000)⟩, ⟨areaIndex (1,2,4),true,(108273/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(331993/1000000)⟩, ⟨areaIndex (2,4,9),true,(101741/250000)⟩, ⟨areaIndex (1,5,8),true,(400353/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(1947/5000)⟩, ⟨areaIndex (0,2,3),true,(206999/500000)⟩, ⟨areaIndex (0,1,8),true,(317293/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(394009/1000000)⟩, ⟨areaIndex (2,3,5),true,(706621/1000000)⟩, ⟨areaIndex (2,3,4),true,(706621/1000000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 33,[11, 28, 22, 462, 19],⟨areaIndex (2,3,8),true,(30959/200000)⟩⟩, .regular ⟨.polynomial 34,[497, 11, 7, 2, 448],⟨areaIndex (0,2,5),true,(53667/500000)⟩⟩,
   .regular ⟨.polynomial 35,[49, 489, 475, 40, 39, 54, 457],⟨areaIndex (4,7,8),true,(59091/500000)⟩⟩, .regular ⟨.polynomial 36,[23, 490, 476, 9, 8, 55, 458],⟨areaIndex (5,7,8),true,(137901/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[33, 497, 487, 15, 4, 471, 448],⟨areaIndex (0,3,7),true,(114679/1000000)⟩⟩, .regular ⟨.polynomial 9,[33, 7, 478, 16, 19, 472, 21],⟨areaIndex (1,3,7),true,(148177/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[479, 10, 32, 8, 31, 473, 22],⟨areaIndex (1,7,9),true,(25981/250000)⟩⟩, .regular ⟨.polynomial 49,[16, 474, 45, 488, 38, 29, 455],⟨areaIndex (0,2,7),true,(105857/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[472, 489, 482, 30, 20, 475, 456],⟨areaIndex (2,5,7),true,(107039/1000000)⟩⟩, .regular ⟨.polynomial 38,[11, 12, 476, 21, 490, 473, 431],⟨areaIndex (1,4,7),true,(121057/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[17, 467, 16, 45, 8, 472, 432],⟨areaIndex (0,4,8),true,(37261/200000)⟩⟩, .regular ⟨.polynomial 12,[493, 8, 22, 484, 13, 39, 459],⟨areaIndex (2,7,8),true,(49273/500000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(49273/500000)⟩, ⟨areaIndex (0,4,8),true,(37261/200000)⟩, ⟨areaIndex (1,4,7),true,(121057/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(107039/1000000)⟩, ⟨areaIndex (0,2,7),true,(105857/1000000)⟩, ⟨areaIndex (1,7,9),true,(25981/250000)⟩,
   ⟨areaIndex (1,3,7),true,(148177/1000000)⟩, ⟨areaIndex (0,3,7),true,(114679/1000000)⟩, ⟨areaIndex (5,7,8),true,(137901/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(59091/500000)⟩, ⟨areaIndex (0,2,5),true,(53667/500000)⟩, ⟨areaIndex (2,3,8),true,(30959/200000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 13,[490, 495, 50, 5, 43, 41, 467],⟨areaIndex (4,7,9),true,(32591/200000)⟩⟩, .regular ⟨.polynomial 40,[25, 496, 19, 6, 509, 42, 468],⟨areaIndex (5,7,9),true,(129/800)⟩⟩,
   .regular ⟨.polynomial 50,[23, 468, 462],⟨areaIndex (0,3,4),false,(787773/1000000)⟩⟩, .regular ⟨.polynomial 54,[24, 468, 462],⟨areaIndex (0,3,5),false,(210479/250000)⟩⟩,
   .regular ⟨.polynomial 51,[31, 499, 9],⟨areaIndex (0,1,9),true,(328217/1000000)⟩⟩, .regular ⟨.polynomial 52,[9, 500, 38],⟨areaIndex (0,2,9),true,(350101/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[505, 7, 480],⟨areaIndex (0,3,4),true,(74461/200000)⟩⟩, .regular ⟨.polynomial 18,[9, 492, 16],⟨areaIndex (1,4,8),true,(332239/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[40, 13, 6],⟨areaIndex (1,5,9),true,(434801/1000000)⟩⟩, .regular ⟨.polynomial 19,[488, 9, 18],⟨areaIndex (2,4,8),true,(9679/31250)⟩⟩,
   .regular ⟨.polynomial 20,[489, 43, 9],⟨areaIndex (2,4,9),true,(407199/1000000)⟩⟩, .regular ⟨.polynomial 42,[14, 11, 19],⟨areaIndex (2,5,8),true,(171743/500000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(171743/500000)⟩, ⟨areaIndex (2,4,9),true,(407199/1000000)⟩, ⟨areaIndex (2,4,8),true,(9679/31250)⟩,
   ⟨areaIndex (1,5,9),true,(434801/1000000)⟩, ⟨areaIndex (1,4,8),true,(332239/1000000)⟩, ⟨areaIndex (0,3,4),true,(74461/200000)⟩,
   ⟨areaIndex (0,2,9),true,(350101/1000000)⟩, ⟨areaIndex (0,1,9),true,(328217/1000000)⟩, ⟨areaIndex (0,3,5),false,(210479/250000)⟩,
   ⟨areaIndex (0,3,4),false,(787773/1000000)⟩, ⟨areaIndex (5,7,9),true,(129/800)⟩, ⟨areaIndex (4,7,9),true,(32591/200000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 43,[486, 52, 21],⟨areaIndex (3,4,7),true,(312449/1000000)⟩⟩, .support 53 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [33, 38] ⟨areaIndex (0,1,4),true,(118563/1000000)⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,1,4, false⟩,[50, 499, 510, 41, 0, 39],⟨areaIndex (1,4,7),false,(205407/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,3,9, true⟩,[51, 500, 511, 42, 27, 502, 485],⟨areaIndex (3,7,9),true,(18891/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[479, 49, 511, 20, 515, 27, 486],⟨areaIndex (3,7,8),true,(633/6250)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,9, false⟩,[14, 491, 18, 516, 11, 498, 6],⟨areaIndex (2,8,9),true,(40111/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[15, 492, 19, 517, 513, 2, 17],⟨areaIndex (7,8,9),true,(50801/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[15, 492, 54, 518, 14, 506, 10],⟨areaIndex (1,8,9),true,(78369/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,1, true⟩,[480, 494, 12, 46, 487, 486],⟨areaIndex (0,1,8),false,(35391/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[481, 495, 13, 47, 529, 39, 518],⟨areaIndex (0,5,8),true,(203691/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,2,3, false⟩,[47, 31, 507, 24, 516, 45, 33],⟨areaIndex (2,3,7),true,(9687/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,2,9, false⟩,[48, 32, 508, 25, 514, 12, 5],⟨areaIndex (2,7,9),true,(151347/1000000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(151347/1000000)⟩, ⟨areaIndex (2,3,7),true,(9687/50000)⟩, ⟨areaIndex (0,5,8),true,(203691/1000000)⟩,
   ⟨areaIndex (0,1,8),false,(35391/62500)⟩, ⟨areaIndex (1,8,9),true,(78369/500000)⟩, ⟨areaIndex (7,8,9),true,(50801/500000)⟩,
   ⟨areaIndex (2,8,9),true,(40111/250000)⟩, ⟨areaIndex (3,7,8),true,(633/6250)⟩, ⟨areaIndex (3,7,9),true,(18891/200000)⟩,
   ⟨areaIndex (1,4,7),false,(205407/500000)⟩, ⟨areaIndex (0,1,4),true,(118563/1000000)⟩, ⟨areaIndex (3,4,7),true,(312449/1000000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[482, 11, 503, 1, 482],⟨areaIndex (3,4,7),false,(578569/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[483, 12, 504, 2, 459, 501],⟨areaIndex (3,5,7),false,(585623/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[484, 500, 16, 37, 484],⟨areaIndex (2,3,8),false,(462581/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, false⟩,[461, 500, 15, 38, 485, 507],⟨areaIndex (2,4,8),false,(61007/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,0,1, false⟩,[0, 37, 28, 507, 539, 14, 48],⟨areaIndex (0,1,7),true,(3283/25000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[4, 38, 12, 503, 519, 35],⟨areaIndex (1,3,8),true,(14773/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,4, false⟩,[4, 38, 13, 503, 490, 516, 15],⟨areaIndex (1,4,8),false,(640657/1000000)⟩⟩, .regular ⟨.polynomial 22,[516, 14],⟨areaIndex (1,3,5),true,(70113/100000)⟩⟩,
   .regular ⟨.polynomial 23,[32, 15],⟨areaIndex (2,3,4),true,(176669/250000)⟩⟩, .regular ⟨.polynomial 24,[33, 16],⟨areaIndex (2,3,5),true,(176669/250000)⟩⟩,
   .regular ⟨.polynomial 25,[5, 530, 519],⟨areaIndex (0,1,8),true,(7933/25000)⟩⟩, .regular ⟨.polynomial 27,[39, 42, 12],⟨areaIndex (0,2,3),true,(103569/250000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(103569/250000)⟩, ⟨areaIndex (0,1,8),true,(7933/25000)⟩, ⟨areaIndex (2,3,5),true,(176669/250000)⟩,
   ⟨areaIndex (2,3,4),true,(176669/250000)⟩, ⟨areaIndex (1,3,5),true,(70113/100000)⟩, ⟨areaIndex (1,4,8),false,(640657/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(14773/100000)⟩, ⟨areaIndex (0,1,7),true,(3283/25000)⟩, ⟨areaIndex (2,4,8),false,(61007/100000)⟩,
   ⟨areaIndex (2,3,8),false,(462581/1000000)⟩, ⟨areaIndex (3,5,7),false,(585623/1000000)⟩, ⟨areaIndex (3,4,7),false,(578569/1000000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 29,[535, 14, 509],⟨areaIndex (0,3,5),true,(389691/1000000)⟩⟩, .regular ⟨.polynomial 46,[516, 13, 36],⟨areaIndex (2,4,9),true,(203651/500000)⟩⟩,
   .regular ⟨.polynomial 32,[511, 21, 46],⟨areaIndex (3,5,7),true,(332181/1000000)⟩⟩, .regular ⟨.polynomial 2,[550, 529, 25, 533, 506],⟨areaIndex (1,2,4),true,(54141/500000)⟩⟩,
   .regular ⟨.polynomial 47,[4, 510, 539, 521, 13],⟨areaIndex (0,3,9),true,(20397/200000)⟩⟩, .regular ⟨.polynomial 35,[43, 540, 526, 34, 33, 48, 508],⟨areaIndex (4,7,8),true,(59161/500000)⟩⟩,
   .regular ⟨.polynomial 8,[26, 547, 537, 9, 1, 521, 498],⟨areaIndex (0,3,7),true,(114707/1000000)⟩⟩, .regular ⟨.polynomial 9,[26, 3, 528, 10, 13, 522, 15],⟨areaIndex (1,3,7),true,(148223/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[529, 6, 25, 4, 24, 523, 16],⟨areaIndex (1,7,9),true,(6501/62500)⟩⟩, .regular ⟨.polynomial 38,[5, 6, 524, 13, 538, 521, 479],⟨areaIndex (1,4,7),true,(30271/250000)⟩⟩,
   .regular ⟨.polynomial 12,[540, 4, 13, 531, 6, 29, 506],⟨areaIndex (2,7,8),true,(98569/1000000)⟩⟩, .regular ⟨.polynomial 13,[537, 542, 40, 2, 33, 31, 514],⟨areaIndex (4,7,9),true,(32617/200000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(32617/200000)⟩, ⟨areaIndex (2,7,8),true,(98569/1000000)⟩, ⟨areaIndex (1,4,7),true,(30271/250000)⟩,
   ⟨areaIndex (1,7,9),true,(6501/62500)⟩, ⟨areaIndex (1,3,7),true,(148223/1000000)⟩, ⟨areaIndex (0,3,7),true,(114707/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(59161/500000)⟩, ⟨areaIndex (0,3,9),true,(20397/200000)⟩, ⟨areaIndex (1,2,4),true,(54141/500000)⟩,
   ⟨areaIndex (3,5,7),true,(332181/1000000)⟩, ⟨areaIndex (2,4,9),true,(203651/500000)⟩, ⟨areaIndex (0,3,5),true,(389691/1000000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.polynomial 14,[19, 5, 4],⟨areaIndex (0,1,3),true,(1577/4000)⟩⟩, .regular ⟨.polynomial 18,[3, 534, 7],⟨areaIndex (1,4,8),true,(166203/500000)⟩⟩,
   .regular ⟨.polynomial 19,[529, 3, 8],⟨areaIndex (2,4,8),true,(309891/1000000)⟩⟩, .regular ⟨.polynomial 20,[530, 27, 3],⟨areaIndex (2,4,9),true,(50929/125000)⟩⟩,
   .regular ⟨.polynomial 43,[526, 35, 10],⟨areaIndex (3,4,7),true,(156301/500000)⟩⟩, .support 53 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [18, 22] ⟨areaIndex (0,1,4),true,(118597/1000000)⟩,
   .regular ⟨.polynomial 21,[20],⟨areaIndex (3,4,5),false,(73331/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,1,4, false⟩,[34, 540, 551, 26, 1, 24],⟨areaIndex (1,4,7),false,(410741/1000000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (1,4,7),false,(410741/1000000)⟩, ⟨areaIndex (3,4,5),false,(73331/250000)⟩, ⟨areaIndex (0,1,4),true,(118597/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(156301/500000)⟩, ⟨areaIndex (2,4,9),true,(50929/125000)⟩, ⟨areaIndex (2,4,8),true,(309891/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(166203/500000)⟩, ⟨areaIndex (0,1,3),true,(1577/4000)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(1577/4000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(389691/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(70113/100000)⟩, ⟨areaIndex (1,3,7),true,(148223/1000000)⟩, ⟨areaIndex (1,4,7),false,(410741/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(166203/500000)⟩, ⟨areaIndex (2,3,4),true,(176669/250000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(309891/1000000)⟩, ⟨areaIndex (2,4,9),true,(50929/125000)⟩,
   ⟨areaIndex (3,4,5),false,(73331/250000)⟩, ⟨areaIndex (3,4,7),true,(156301/500000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩]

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
  have hsub : exported.all (state42.contains) = true := by decide +kernel
  intro e he
  exact hb43 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmpmppStage1
