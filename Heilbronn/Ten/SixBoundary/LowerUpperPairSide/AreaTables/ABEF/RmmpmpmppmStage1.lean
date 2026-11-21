module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage AB_EF/rmmpmpmppm-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmmpmpmppmStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((108023/250000),(168467/200000)), ((81879/500000),(589857/1000000)), ((93/250),(110043/125000)), ((108089/200000),(907/1000)), ((72133/200000),(827173/1000000)), ((589757/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((222017/1000000),(122921/200000)), ((5191/40000),(534761/1000000)), ((241191/500000),(907/1000)), ((273053/1000000),(807987/1000000)), ((362341/500000),(1)), ((64891/500000),(38359/62500))]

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
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) false, Bracket.fact (2,4,7) true,
   Bracket.fact (2,4,8) false, Bracket.fact (0,7,9) true, Bracket.fact (0,8,9) false,
   Bracket.fact (1,4,7) true, Bracket.fact (4,8,9) true, Bracket.fact (5,8,9) false,
   Bracket.fact (1,5,8) false, Bracket.fact (3,5,7) true, Bracket.fact (4,7,9) true,
   Bracket.fact (0,2,8) true, Bracket.fact (0,2,7) true, Bracket.fact (5,7,9) true,
   Bracket.fact (3,5,8) true, Bracket.fact (1,5,7) false, Bracket.fact (1,4,8) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(401411287/500000000)⟩, ⟨areaIndex (2,4,5),false,(848986030553/1000000000000)⟩, ⟨areaIndex (2,3,5),false,(241351/250000)⟩,
   ⟨areaIndex (2,3,4),false,(127656169/200000000)⟩, ⟨areaIndex (1,3,5),false,(492385253/500000000)⟩, ⟨areaIndex (0,2,9),false,(347/500)⟩,
   ⟨areaIndex (0,2,4),false,(214342309067/250000000000)⟩, ⟨areaIndex (0,2,3),false,(22481561119/25000000000)⟩, ⟨areaIndex (0,1,4),false,(39487828643/50000000000)⟩,
   ⟨areaIndex (0,1,3),false,(176095620581/200000000000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(279/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(279/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,9),true,(279/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(72133/200000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,3,4),true,(279/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,8),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,5),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(93/1000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(279/1000)⟩,
   ⟨areaIndex (0,3,4),true,(20835171591/200000000000)⟩, ⟨areaIndex (0,2,9),true,(279/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩,
   ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(14498085311/40000000000)⟩, ⟨areaIndex (0,2,3),true,(347/500)⟩,
   ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(347/500)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (401411287/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (848986030553/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (127656169/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (492385253/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (0,2,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.acs_ceiling
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (214342309067/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (22481561119/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (39487828643/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (176095620581/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (72133/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (20835171591/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (14498085311/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,1,3) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨0,1,2,3,7⟩

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨0,1,3,4,5⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨1,0,3,4,7⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨2,0,1,3,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨3,0,1,2,7⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨3,0,1,2,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨3,0,2,7,8⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .six 0 2 1 3 4 7

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .six 0 3 1 2 4 7

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 1 3 0 5 7 9

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 2 4 0 3 7 8

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 2 4 3 5 7 8

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 2 5 0 1 3 7

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 2 5 0 3 4 7

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 2 5 1 3 4 7

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 4 7 0 1 2 3

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 7 8 0 1 2 3

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (0,2,7,8)

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .affine (0,3,7,8)

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .affine (2,3,4,8)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (2,5,7,8)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (3,5,7,8)

def clause22 : Clause := [(relation22.index facts true).getD []]

def terms23 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms24 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms25 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms25 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms26 : SignedPoly := [((-10137/20000),[]), ((1),[(0,1,3)]), ((1),[(1,7,8)]), ((1),[(3,7,8)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 0 1 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms27 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,3)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 0 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms27,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms28 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((1),[(1,7,8)]), ((1),[(3,7,8)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 1 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms29 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation30 : Relation := .fan (0,1,8) 7

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .fan (0,3,7) 8

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .fan (1,3,4) 8

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .fan (2,3,4) 8

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .fan (2,4,5) 7

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .fan (2,4,9) 8

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .fan (2,5,8) 7

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .fan (2,5,9) 7

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .fan (3,5,7) 8

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .fan (4,5,9) 8

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .plucker ⟨2,0,3,5,7⟩

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .plucker ⟨3,0,1,7,8⟩

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .plucker ⟨5,0,2,3,4⟩

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .six 0 3 1 2 5 7

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .six 0 7 2 3 4 5

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .six 1 7 2 4 5 9

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .six 2 3 0 5 7 9

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .six 2 7 0 1 3 5

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .six 4 8 1 2 3 5

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .six 8 9 0 2 3 5

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .affine (0,1,3,7)

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .affine (0,1,7,9)

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .affine (0,2,7,9)

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .affine (0,3,8,9)

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .affine (2,4,5,7)

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .fan (0,2,4) 7

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .plucker ⟨3,0,2,5,8⟩

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .six 7 9 0 2 3 5

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .affine (0,1,7,8)

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .affine (0,2,4,7)

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .affine (1,4,8,9)

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .affine (0,1,3,8)

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .affine (1,4,5,7)

def clause62 : Clause := [(relation62.index facts true).getD []]

def terms63 : SignedPoly := [((-1),[(3,4,7),(0,3,7)]), ((-1023/1000),[(3,4,7)]), ((1023/1000),[(0,3,4)])]

def clause63 : Clause := [(terms63.index facts).getD []]

theorem clause63_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause63).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms63 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 4) (c := 5) (d := 0) (e := 7) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms63,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation64 : Relation := .plucker ⟨1,2,3,4,7⟩

def clause64 : Clause := [(relation64.index facts false).getD []]

def relation65 : Relation := .six 0 3 1 2 4 8

def clause65 : Clause := [(relation65.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   clause23_holds S hs,
   clause24_holds S hs,
   clause25_holds S hs,
   clause26_holds S hs,
   clause27_holds S hs,
   clause28_holds S hs,
   clause29_holds S hs,
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   clause63_holds S hs,
   UpperPairSidePair.equation_clause hs relation64 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[9, 51, 29],⟨areaIndex (0,3,7),false,(694479/1000000)⟩⟩, .regular ⟨.polynomial 1,[55, 45, 54, 48, 8],⟨areaIndex (0,1,7),true,(161/1600)⟩⟩,
   .regular ⟨.polynomial 2,[55, 43, 54, 47, 10],⟨areaIndex (0,3,5),true,(93991/1000000)⟩⟩, .regular ⟨.polynomial 3,[56, 31, 1, 34, 11],⟨areaIndex (1,3,7),true,(14659/125000)⟩⟩,
   .regular ⟨.polynomial 4,[58, 28, 54, 36, 9],⟨areaIndex (1,2,3),true,(52731/500000)⟩⟩, .regular ⟨.polynomial 5,[55, 1, 49, 0, 14],⟨areaIndex (2,3,7),true,(31463/250000)⟩⟩,
   .regular ⟨.polynomial 6,[59, 30, 48, 1, 13],⟨areaIndex (1,3,9),true,(26123/250000)⟩⟩, .regular ⟨.polynomial 7,[57, 21, 50, 1, 6],⟨areaIndex (2,3,8),true,(109789/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[39, 55, 26, 62, 36, 58, 14],⟨areaIndex (1,3,7),true,(67903/500000)⟩⟩, .regular ⟨.polynomial 9,[45, 53, 37, 59, 43, 54, 18],⟨areaIndex (2,4,7),true,(7111/62500)⟩⟩,
   .regular ⟨.polynomial 10,[50, 3, 47, 40, 48, 1, 19],⟨areaIndex (5,7,9),true,(24671/250000)⟩⟩, .regular ⟨.polynomial 11,[55, 33, 25, 60, 54, 1, 14],⟨areaIndex (0,7,8),true,(110039/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(110039/1000000)⟩, ⟨areaIndex (5,7,9),true,(24671/250000)⟩, ⟨areaIndex (2,4,7),true,(7111/62500)⟩,
   ⟨areaIndex (1,3,7),true,(67903/500000)⟩, ⟨areaIndex (2,3,8),true,(109789/1000000)⟩, ⟨areaIndex (1,3,9),true,(26123/250000)⟩,
   ⟨areaIndex (2,3,7),true,(31463/250000)⟩, ⟨areaIndex (1,2,3),true,(52731/500000)⟩, ⟨areaIndex (1,3,7),true,(14659/125000)⟩,
   ⟨areaIndex (0,3,5),true,(93991/1000000)⟩, ⟨areaIndex (0,1,7),true,(161/1600)⟩, ⟨areaIndex (0,3,7),false,(694479/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[28, 34, 26, 35, 27, 2, 15],⟨areaIndex (5,7,8),true,(109779/1000000)⟩⟩, .regular ⟨.polynomial 13,[66, 33, 4, 61, 57, 48, 15],⟨areaIndex (0,1,7),true,(53407/500000)⟩⟩,
   .regular ⟨.polynomial 14,[59, 34, 32, 62, 58, 37, 16],⟨areaIndex (0,4,7),true,(141143/1000000)⟩⟩, .regular ⟨.polynomial 15,[46, 35, 33, 50, 43, 40, 16],⟨areaIndex (1,3,7),true,(137147/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[70, 34, 11, 1, 66, 44, 25],⟨areaIndex (2,4,7),true,(59839/500000)⟩⟩, .regular ⟨.polynomial 17,[71, 31, 12, 5, 67, 43, 26],⟨areaIndex (2,7,8),true,(48153/500000)⟩⟩,
   .regular ⟨.polynomial 18,[65, 6, 0],⟨areaIndex (0,2,8),true,(59869/200000)⟩⟩, .regular ⟨.polynomial 19,[62, 7, 33],⟨areaIndex (0,3,7),true,(296039/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[12, 42, 37],⟨areaIndex (2,3,4),true,(295789/1000000)⟩⟩, .regular ⟨.polynomial 21,[41, 3, 8],⟨areaIndex (2,5,8),true,(59817/200000)⟩⟩,
   .regular ⟨.polynomial 22,[37, 36, 9],⟨areaIndex (3,5,7),true,(295779/1000000)⟩⟩, .regular ⟨.polynomial 23,[18],⟨areaIndex (1,2,5),true,(52731/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(52731/500000)⟩, ⟨areaIndex (3,5,7),true,(295779/1000000)⟩, ⟨areaIndex (2,5,8),true,(59817/200000)⟩,
   ⟨areaIndex (2,3,4),true,(295789/1000000)⟩, ⟨areaIndex (0,3,7),true,(296039/1000000)⟩, ⟨areaIndex (0,2,8),true,(59869/200000)⟩,
   ⟨areaIndex (2,7,8),true,(48153/500000)⟩, ⟨areaIndex (2,4,7),true,(59839/500000)⟩, ⟨areaIndex (1,3,7),true,(137147/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(141143/1000000)⟩, ⟨areaIndex (0,1,7),true,(53407/500000)⟩, ⟨areaIndex (5,7,8),true,(109779/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[43],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 24,[50],⟨areaIndex (3,4,5),false,(153/500)⟩⟩,
   .regular ⟨.polynomial 25,[5],⟨areaIndex (2,4,5),false,(704211/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,3, false⟩,[35, 55, 12, 13, 77, 22, 6],⟨areaIndex (2,3,7),true,(50127/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,8, false⟩,[36, 56, 13, 14, 9, 61, 50],⟨areaIndex (2,7,8),true,(58649/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,9, false⟩,[37, 57, 14, 15, 75, 61, 50],⟨areaIndex (2,7,9),true,(140059/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,0,3, false⟩,[37, 2, 10, 77, 37],⟨areaIndex (0,3,7),false,(121151/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[38, 3, 11, 78, 72, 54, 50],⟨areaIndex (4,5,7),true,(36223/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[39, 24, 75, 13, 73, 55, 51],⟨areaIndex (4,5,8),true,(120681/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[38, 3, 70, 80, 72, 11, 43],⟨areaIndex (5,7,8),true,(15077/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,1,3, false⟩,[3, 48, 22, 77, 87, 18],⟨areaIndex (1,3,8),true,(127603/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,2,3, false⟩,[4, 49, 23, 78, 85, 7],⟨areaIndex (2,3,8),true,(137331/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(137331/1000000)⟩, ⟨areaIndex (1,3,8),true,(127603/1000000)⟩, ⟨areaIndex (5,7,8),true,(15077/125000)⟩,
   ⟨areaIndex (4,5,8),true,(120681/1000000)⟩, ⟨areaIndex (4,5,7),true,(36223/200000)⟩, ⟨areaIndex (0,3,7),false,(121151/200000)⟩,
   ⟨areaIndex (2,7,9),true,(140059/1000000)⟩, ⟨areaIndex (2,7,8),true,(58649/500000)⟩, ⟨areaIndex (2,3,7),true,(50127/250000)⟩,
   ⟨areaIndex (2,4,5),false,(704211/1000000)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[39, 53, 58, 0, 70, 20, 64],⟨areaIndex (1,7,8),true,(12429/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[12, 14, 57, 9, 91, 90, 89],⟨areaIndex (0,1,7),true,(2416/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,3, false⟩,[13, 15, 58, 10, 45, 35],⟨areaIndex (0,3,7),false,(587481/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[14, 16, 59, 11, 14],⟨areaIndex (3,5,7),false,(153373/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[13, 8, 60, 23, 43, 14],⟨areaIndex (3,4,7),false,(248759/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[0, 53, 55, 58, 38, 82, 81],⟨areaIndex (0,5,8),true,(18637/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,9, false⟩,[1, 54, 56, 59, 66, 63, 12],⟨areaIndex (2,8,9),true,(27313/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[3, 9, 57, 58, 38, 19, 77],⟨areaIndex (1,2,8),true,(97339/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,0,7, false⟩,[44, 54, 57, 59, 24, 84, 81],⟨areaIndex (0,7,8),true,(2913/25000)⟩⟩, .regular ⟨.polynomial 26,[8, 59],⟨areaIndex (0,1,3),true,(349641/500000)⟩⟩,
   .regular ⟨.polynomial 27,[17, 60],⟨areaIndex (0,2,3),true,(179287/250000)⟩⟩, .regular ⟨.polynomial 28,[10, 61],⟨areaIndex (1,3,5),true,(349641/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,3,5),true,(349641/500000)⟩, ⟨areaIndex (0,2,3),true,(179287/250000)⟩, ⟨areaIndex (0,1,3),true,(349641/500000)⟩,
   ⟨areaIndex (0,7,8),true,(2913/25000)⟩, ⟨areaIndex (1,2,8),true,(97339/1000000)⟩, ⟨areaIndex (2,8,9),true,(27313/200000)⟩,
   ⟨areaIndex (0,5,8),true,(18637/200000)⟩, ⟨areaIndex (3,4,7),false,(248759/500000)⟩, ⟨areaIndex (3,5,7),false,(153373/250000)⟩,
   ⟨areaIndex (0,3,7),false,(587481/1000000)⟩, ⟨areaIndex (0,1,7),true,(2416/15625)⟩, ⟨areaIndex (1,7,8),true,(12429/125000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 29,[19, 62],⟨areaIndex (2,3,5),true,(179287/250000)⟩⟩, .regular ⟨.polynomial 30,[11, 4, 12],⟨areaIndex (0,1,8),true,(23161/62500)⟩⟩,
   .regular ⟨.polynomial 31,[93, 5, 64],⟨areaIndex (0,3,7),true,(7563/25000)⟩⟩, .regular ⟨.polynomial 32,[16, 78, 68],⟨areaIndex (1,3,4),true,(313603/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[16, 74, 69],⟨areaIndex (2,3,4),true,(323331/1000000)⟩⟩, .regular ⟨.polynomial 34,[36, 73, 21],⟨areaIndex (2,4,5),true,(393793/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[76, 11, 65],⟨areaIndex (2,4,9),true,(64513/200000)⟩⟩, .regular ⟨.polynomial 36,[75, 26, 21],⟨areaIndex (2,5,8),true,(165457/500000)⟩⟩,
   .regular ⟨.polynomial 37,[76, 26, 45],⟨areaIndex (2,5,9),true,(331743/1000000)⟩⟩, .regular ⟨.polynomial 38,[72, 71, 23],⟨areaIndex (3,5,7),true,(38327/125000)⟩⟩,
   .regular ⟨.polynomial 39,[25, 69, 68],⟨areaIndex (4,5,9),true,(306681/1000000)⟩⟩, .regular ⟨.polynomial 3,[13, 87, 21, 7, 67],⟨areaIndex (1,3,7),true,(28749/200000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(28749/200000)⟩, ⟨areaIndex (4,5,9),true,(306681/1000000)⟩, ⟨areaIndex (3,5,7),true,(38327/125000)⟩,
   ⟨areaIndex (2,5,9),true,(331743/1000000)⟩, ⟨areaIndex (2,5,8),true,(165457/500000)⟩, ⟨areaIndex (2,4,9),true,(64513/200000)⟩,
   ⟨areaIndex (2,4,5),true,(393793/1000000)⟩, ⟨areaIndex (2,3,4),true,(323331/1000000)⟩, ⟨areaIndex (1,3,4),true,(313603/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(7563/25000)⟩, ⟨areaIndex (0,1,8),true,(23161/62500)⟩, ⟨areaIndex (2,3,5),true,(179287/250000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 4,[114, 84, 13, 92, 65],⟨areaIndex (1,2,3),true,(27141/250000)⟩⟩, .regular ⟨.polynomial 40,[14, 81, 109, 33, 36],⟨areaIndex (0,2,7),true,(23523/250000)⟩⟩,
   .regular ⟨.polynomial 6,[16, 86, 104, 1, 69],⟨areaIndex (1,3,9),true,(53/500)⟩⟩, .regular ⟨.polynomial 41,[17, 77, 106, 3, 24],⟨areaIndex (1,3,8),true,(133453/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[17, 78, 107, 36, 25],⟨areaIndex (2,3,8),true,(145267/1000000)⟩⟩, .regular ⟨.polynomial 42,[113, 84, 106, 16, 38],⟨areaIndex (0,3,5),true,(10699/100000)⟩⟩,
   .regular ⟨.polynomial 43,[42, 15, 86, 20, 100, 0, 73],⟨areaIndex (1,5,7),true,(118861/1000000)⟩⟩, .regular ⟨.polynomial 44,[14, 107, 86, 5, 13, 16, 42],⟨areaIndex (0,4,7),true,(87073/500000)⟩⟩,
   .regular ⟨.polynomial 45,[9, 102, 11, 96, 13, 1, 41],⟨areaIndex (1,7,9),true,(34689/250000)⟩⟩, .regular ⟨.polynomial 46,[109, 93, 106, 20, 107, 41, 76],⟨areaIndex (5,7,9),true,(2613/25000)⟩⟩,
   .regular ⟨.polynomial 15,[18, 90, 88, 46, 98, 21, 43],⟨areaIndex (1,3,7),true,(88953/500000)⟩⟩, .regular ⟨.polynomial 47,[25, 91, 5, 105, 123, 43, 75],⟨areaIndex (0,2,7),true,(47539/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(47539/500000)⟩, ⟨areaIndex (1,3,7),true,(88953/500000)⟩, ⟨areaIndex (5,7,9),true,(2613/25000)⟩,
   ⟨areaIndex (1,7,9),true,(34689/250000)⟩, ⟨areaIndex (0,4,7),true,(87073/500000)⟩, ⟨areaIndex (1,5,7),true,(118861/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(10699/100000)⟩, ⟨areaIndex (2,3,8),true,(145267/1000000)⟩, ⟨areaIndex (1,3,8),true,(133453/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(53/500)⟩, ⟨areaIndex (0,2,7),true,(23523/250000)⟩, ⟨areaIndex (1,2,3),true,(27141/250000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 16,[126, 90, 11, 4, 25, 100, 81],⟨areaIndex (2,4,7),true,(126689/1000000)⟩⟩, .regular ⟨.polynomial 48,[12, 40, 25, 95, 49, 90, 48],⟨areaIndex (1,4,8),true,(303/3125)⟩⟩,
   .regular ⟨.polynomial 49,[27, 84, 8, 31, 122, 87, 49],⟨areaIndex (0,8,9),true,(49589/500000)⟩⟩, .regular ⟨.polynomial 50,[84, 37, 4],⟨areaIndex (0,3,7),false,(547949/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[38, 113, 7],⟨areaIndex (0,1,9),true,(19319/50000)⟩⟩, .regular ⟨.polynomial 18,[5, 32, 48],⟨areaIndex (0,2,8),true,(5139/15625)⟩⟩,
   .regular ⟨.polynomial 52,[6, 115, 48],⟨areaIndex (0,2,9),true,(328137/1000000)⟩⟩, .regular ⟨.polynomial 53,[122, 4, 92],⟨areaIndex (0,3,9),true,(142589/500000)⟩⟩,
   .regular ⟨.polynomial 20,[15, 102, 97],⟨areaIndex (2,3,4),true,(331267/1000000)⟩⟩, .regular ⟨.polynomial 54,[8, 101, 49],⟨areaIndex (2,4,5),true,(100201/250000)⟩⟩,
   .regular ⟨.polynomial 23,[21],⟨areaIndex (1,2,5),true,(27141/250000)⟩⟩, .regular ⟨.polynomial 24,[34],⟨areaIndex (3,4,5),false,(70713/250000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(70713/250000)⟩, ⟨areaIndex (1,2,5),true,(27141/250000)⟩, ⟨areaIndex (2,4,5),true,(100201/250000)⟩,
   ⟨areaIndex (2,3,4),true,(331267/1000000)⟩, ⟨areaIndex (0,3,9),true,(142589/500000)⟩, ⟨areaIndex (0,2,9),true,(328137/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(5139/15625)⟩, ⟨areaIndex (0,1,9),true,(19319/50000)⟩, ⟨areaIndex (0,3,7),false,(547949/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(49589/500000)⟩, ⟨areaIndex (1,4,8),true,(303/3125)⟩, ⟨areaIndex (2,4,7),true,(126689/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 25,[3],⟨areaIndex (2,4,5),false,(668733/1000000)⟩⟩, .regular ⟨.polynomial 25,[3],⟨areaIndex (2,3,4),false,(149799/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,0,2, true⟩,[95, 22, 129, 36, 140, 93],⟨areaIndex (0,2,8),false,(164539/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,3, false⟩,[95, 115, 19, 49, 40, 26, 6],⟨areaIndex (2,3,7),true,(223831/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,8, false⟩,[96, 116, 20, 50, 10, 44, 110],⟨areaIndex (2,7,8),true,(24347/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,9, false⟩,[97, 117, 21, 51, 10, 121, 34],⟨areaIndex (2,7,9),true,(33127/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[97, 2, 39, 18, 131, 8, 109],⟨areaIndex (4,5,7),true,(49137/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[98, 26, 134, 13, 132, 9, 110],⟨areaIndex (4,5,8),true,(3901/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[5, 3, 47, 20, 12, 116, 105],⟨areaIndex (3,7,9),true,(25709/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[98, 3, 130, 21, 51, 37, 103],⟨areaIndex (5,7,8),true,(62463/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,1,3, false⟩,[18, 108, 49, 137, 48, 23],⟨areaIndex (1,3,8),true,(148879/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,1,9, false⟩,[19, 109, 50, 138, 18, 32, 26],⟨areaIndex (1,8,9),true,(79573/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(79573/500000)⟩, ⟨areaIndex (1,3,8),true,(148879/1000000)⟩, ⟨areaIndex (5,7,8),true,(62463/500000)⟩,
   ⟨areaIndex (3,7,9),true,(25709/200000)⟩, ⟨areaIndex (4,5,8),true,(3901/31250)⟩, ⟨areaIndex (4,5,7),true,(49137/250000)⟩,
   ⟨areaIndex (2,7,9),true,(33127/200000)⟩, ⟨areaIndex (2,7,8),true,(24347/200000)⟩, ⟨areaIndex (2,3,7),true,(223831/1000000)⟩,
   ⟨areaIndex (0,2,8),false,(164539/250000)⟩, ⟨areaIndex (2,3,4),false,(149799/250000)⟩, ⟨areaIndex (2,4,5),false,(668733/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,3), 8,2,3, false⟩,[20, 110, 51, 139, 49, 8],⟨areaIndex (2,3,8),true,(79853/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[11, 114, 119, 0, 131, 26, 125],⟨areaIndex (1,7,8),true,(53089/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[73, 40, 118, 10, 152, 52, 150],⟨areaIndex (0,1,7),true,(31033/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[74, 41, 119, 11, 52, 147],⟨areaIndex (0,2,7),true,(24121/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[75, 42, 120, 12, 75],⟨areaIndex (3,5,7),false,(590169/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[16, 10, 121, 28, 15, 17],⟨areaIndex (3,4,7),false,(455937/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,9, false⟩,[0, 114, 116, 119, 126, 47, 12],⟨areaIndex (2,8,9),true,(154641/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[2, 9, 117, 118, 42, 20, 137],⟨areaIndex (1,2,8),true,(98747/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,0,7, false⟩,[104, 114, 117, 119, 53, 144, 141],⟨areaIndex (0,7,8),true,(117271/1000000)⟩⟩, .regular ⟨.polynomial 26,[7, 119],⟨areaIndex (0,1,3),true,(176507/250000)⟩⟩,
   .regular ⟨.polynomial 27,[17, 120],⟨areaIndex (0,2,3),true,(144317/200000)⟩⟩, .regular ⟨.polynomial 28,[9, 121],⟨areaIndex (1,3,5),true,(176507/250000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,3,5),true,(176507/250000)⟩, ⟨areaIndex (0,2,3),true,(144317/200000)⟩, ⟨areaIndex (0,1,3),true,(176507/250000)⟩,
   ⟨areaIndex (0,7,8),true,(117271/1000000)⟩, ⟨areaIndex (1,2,8),true,(98747/1000000)⟩, ⟨areaIndex (2,8,9),true,(154641/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(455937/1000000)⟩, ⟨areaIndex (3,5,7),false,(590169/1000000)⟩, ⟨areaIndex (0,2,7),true,(24121/250000)⟩,
   ⟨areaIndex (0,1,7),true,(31033/200000)⟩, ⟨areaIndex (1,7,8),true,(53089/500000)⟩, ⟨areaIndex (2,3,8),true,(79853/500000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 29,[19, 122],⟨areaIndex (2,3,5),true,(144317/200000)⟩⟩, .regular ⟨.polynomial 0,[118, 10, 38],⟨areaIndex (0,3,7),false,(34213/62500)⟩⟩,
   .regular ⟨.polynomial 55,[10, 42, 37],⟨areaIndex (0,2,4),true,(397319/1000000)⟩⟩, .regular ⟨.polynomial 31,[154, 6, 125],⟨areaIndex (0,3,7),true,(303271/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[17, 38, 129],⟨areaIndex (1,3,4),true,(338839/1000000)⟩⟩, .regular ⟨.polynomial 33,[16, 135, 130],⟨areaIndex (2,3,4),true,(172853/500000)⟩⟩,
   .regular ⟨.polynomial 34,[41, 134, 23],⟨areaIndex (2,4,5),true,(416237/1000000)⟩⟩, .regular ⟨.polynomial 35,[137, 12, 126],⟨areaIndex (2,4,9),true,(340641/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[136, 26, 46],⟨areaIndex (2,5,9),true,(72631/200000)⟩⟩, .regular ⟨.polynomial 38,[132, 131, 23],⟨areaIndex (3,5,7),true,(155463/500000)⟩⟩,
   .regular ⟨.polynomial 39,[26, 129, 128],⟨areaIndex (4,5,9),true,(19427/62500)⟩⟩, .regular ⟨.polynomial 4,[173, 143, 12, 151, 124],⟨areaIndex (1,2,3),true,(109159/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(109159/1000000)⟩, ⟨areaIndex (4,5,9),true,(19427/62500)⟩, ⟨areaIndex (3,5,7),true,(155463/500000)⟩,
   ⟨areaIndex (2,5,9),true,(72631/200000)⟩, ⟨areaIndex (2,4,9),true,(340641/1000000)⟩, ⟨areaIndex (2,4,5),true,(416237/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(172853/500000)⟩, ⟨areaIndex (1,3,4),true,(338839/1000000)⟩, ⟨areaIndex (0,3,7),true,(303271/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(397319/1000000)⟩, ⟨areaIndex (0,3,7),false,(34213/62500)⟩, ⟨areaIndex (2,3,5),true,(144317/200000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 40,[13, 140, 168, 32, 95],⟨areaIndex (0,2,7),true,(96939/1000000)⟩⟩, .regular ⟨.polynomial 6,[15, 145, 41, 1, 128],⟨areaIndex (1,3,9),true,(107633/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[16, 136, 165, 51, 12],⟨areaIndex (1,3,8),true,(37543/250000)⟩⟩, .regular ⟨.polynomial 56,[57, 26, 166, 14, 130],⟨areaIndex (3,5,8),true,(46813/500000)⟩⟩,
   .regular ⟨.polynomial 7,[17, 138, 167, 36, 14],⟨areaIndex (2,3,8),true,(80309/500000)⟩⟩, .regular ⟨.polynomial 42,[173, 144, 166, 16, 40],⟨areaIndex (0,3,5),true,(113283/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[43, 14, 146, 20, 160, 0, 133],⟨areaIndex (1,5,7),true,(1896/15625)⟩⟩, .regular ⟨.polynomial 44,[13, 167, 146, 6, 12, 15, 102],⟨areaIndex (0,4,7),true,(92281/500000)⟩⟩,
   .regular ⟨.polynomial 45,[9, 162, 11, 156, 12, 1, 43],⟨areaIndex (1,7,9),true,(155541/1000000)⟩⟩, .regular ⟨.polynomial 11,[17, 151, 143, 18, 172, 56, 43],⟨areaIndex (0,7,8),true,(321/2500)⟩⟩,
   .regular ⟨.polynomial 12,[12, 152, 144, 15, 6, 57, 44],⟨areaIndex (5,7,8),true,(8291/62500)⟩⟩, .regular ⟨.polynomial 15,[18, 151, 149, 48, 159, 22, 46],⟨areaIndex (1,3,7),true,(38553/200000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(38553/200000)⟩, ⟨areaIndex (5,7,8),true,(8291/62500)⟩, ⟨areaIndex (0,7,8),true,(321/2500)⟩,
   ⟨areaIndex (1,7,9),true,(155541/1000000)⟩, ⟨areaIndex (0,4,7),true,(92281/500000)⟩, ⟨areaIndex (1,5,7),true,(1896/15625)⟩,
   ⟨areaIndex (0,3,5),true,(113283/1000000)⟩, ⟨areaIndex (2,3,8),true,(80309/500000)⟩, ⟨areaIndex (3,5,8),true,(46813/500000)⟩,
   ⟨areaIndex (1,3,8),true,(37543/250000)⟩, ⟨areaIndex (1,3,9),true,(107633/1000000)⟩, ⟨areaIndex (0,2,7),true,(96939/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 47,[26, 152, 6, 166, 184, 44, 136],⟨areaIndex (0,2,7),true,(6157/62500)⟩⟩, .regular ⟨.polynomial 16,[187, 151, 13, 5, 26, 161, 142],⟨areaIndex (2,4,7),true,(128567/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[14, 42, 26, 156, 51, 151, 109],⟨areaIndex (1,4,8),true,(24637/250000)⟩⟩, .regular ⟨.polynomial 57,[26, 172, 9, 45, 183, 42, 142],⟨areaIndex (5,7,9),true,(6799/62500)⟩⟩,
   .regular ⟨.polynomial 49,[29, 146, 10, 33, 184, 149, 111],⟨areaIndex (0,8,9),true,(51419/500000)⟩⟩, .regular ⟨.polynomial 50,[146, 38, 5],⟨areaIndex (0,3,7),false,(532549/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[39, 8, 40],⟨areaIndex (0,1,8),true,(389743/1000000)⟩⟩, .regular ⟨.polynomial 59,[6, 11, 5],⟨areaIndex (0,2,4),true,(411641/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[7, 10, 51],⟨areaIndex (0,2,8),true,(348647/1000000)⟩⟩, .regular ⟨.polynomial 52,[8, 178, 51],⟨areaIndex (0,2,9),true,(357147/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[185, 12, 156],⟨areaIndex (0,3,7),true,(393/1250)⟩⟩, .regular ⟨.polynomial 53,[186, 6, 156],⟨areaIndex (0,3,9),true,(144419/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(144419/500000)⟩, ⟨areaIndex (0,3,7),true,(393/1250)⟩, ⟨areaIndex (0,2,9),true,(357147/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(348647/1000000)⟩, ⟨areaIndex (0,2,4),true,(411641/1000000)⟩, ⟨areaIndex (0,1,8),true,(389743/1000000)⟩,
   ⟨areaIndex (0,3,7),false,(532549/1000000)⟩, ⟨areaIndex (0,8,9),true,(51419/500000)⟩, ⟨areaIndex (5,7,9),true,(6799/62500)⟩,
   ⟨areaIndex (1,4,8),true,(24637/250000)⟩, ⟨areaIndex (2,4,7),true,(128567/1000000)⟩, ⟨areaIndex (0,2,7),true,(6157/62500)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 60,[9, 48, 155],⟨areaIndex (1,4,9),true,(175347/500000)⟩⟩, .regular ⟨.polynomial 20,[20, 167, 162],⟨areaIndex (2,3,4),true,(173309/500000)⟩⟩,
   .regular ⟨.polynomial 54,[12, 166, 55],⟨areaIndex (2,4,5),true,(83623/200000)⟩⟩, .regular ⟨.polynomial 22,[23, 161, 16],⟨areaIndex (3,5,7),true,(159641/500000)⟩⟩,
   .regular ⟨.polynomial 23,[28],⟨areaIndex (1,2,5),true,(109159/1000000)⟩⟩, .regular ⟨.polynomial 24,[40],⟨areaIndex (3,4,5),false,(55683/200000)⟩⟩,
   .regular ⟨.polynomial 25,[4],⟨areaIndex (2,4,5),false,(326691/500000)⟩⟩, .regular ⟨.polynomial 25,[4],⟨areaIndex (2,3,4),false,(116377/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,0,2, true⟩,[161, 29, 195, 13, 206, 159],⟨areaIndex (0,2,8),false,(16027/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,3, false⟩,[161, 181, 25, 54, 46, 33, 7],⟨areaIndex (2,3,7),true,(22793/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,8, false⟩,[162, 182, 26, 55, 13, 50, 176],⟨areaIndex (2,7,8),true,(124447/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,9, false⟩,[163, 183, 27, 56, 13, 187, 39],⟨areaIndex (2,7,9),true,(172759/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(172759/1000000)⟩, ⟨areaIndex (2,7,8),true,(124447/1000000)⟩, ⟨areaIndex (2,3,7),true,(22793/100000)⟩,
   ⟨areaIndex (0,2,8),false,(16027/25000)⟩, ⟨areaIndex (2,3,4),false,(116377/200000)⟩, ⟨areaIndex (2,4,5),false,(326691/500000)⟩,
   ⟨areaIndex (3,4,5),false,(55683/200000)⟩, ⟨areaIndex (1,2,5),true,(109159/1000000)⟩, ⟨areaIndex (3,5,7),true,(159641/500000)⟩,
   ⟨areaIndex (2,4,5),true,(83623/200000)⟩, ⟨areaIndex (2,3,4),true,(173309/500000)⟩, ⟨areaIndex (1,4,9),true,(175347/500000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[163, 2, 13, 23, 197, 9, 175],⟨areaIndex (4,5,7),true,(103333/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[164, 32, 200, 16, 31, 48],⟨areaIndex (3,5,8),true,(47429/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[165, 33, 201, 17, 199, 11, 177],⟨areaIndex (4,5,8),true,(63311/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[6, 4, 29, 26, 15, 183, 172],⟨areaIndex (3,7,9),true,(16377/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,1,3, false⟩,[22, 174, 30, 203, 54, 28],⟨areaIndex (1,3,8),true,(156957/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,2,3, false⟩,[23, 175, 31, 204, 54, 7],⟨areaIndex (2,3,8),true,(33163/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[10, 179, 184, 0, 196, 30, 190],⟨areaIndex (1,7,8),true,(6809/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[138, 15, 183, 9, 217, 57, 215],⟨areaIndex (0,1,7),true,(155857/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[139, 16, 184, 10, 139],⟨areaIndex (3,5,7),false,(58607/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[14, 8, 185, 31, 13, 15],⟨areaIndex (3,4,7),false,(109837/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,9, false⟩,[0, 178, 180, 183, 44, 21, 37],⟨areaIndex (1,8,9),true,(21153/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,9, false⟩,[1, 179, 181, 184, 191, 51, 11],⟨areaIndex (2,8,9),true,(162303/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(162303/1000000)⟩, ⟨areaIndex (1,8,9),true,(21153/125000)⟩, ⟨areaIndex (3,4,7),false,(109837/250000)⟩,
   ⟨areaIndex (3,5,7),false,(58607/100000)⟩, ⟨areaIndex (0,1,7),true,(155857/1000000)⟩, ⟨areaIndex (1,7,8),true,(6809/62500)⟩,
   ⟨areaIndex (2,3,8),true,(33163/200000)⟩, ⟨areaIndex (1,3,8),true,(156957/1000000)⟩, ⟨areaIndex (3,7,9),true,(16377/125000)⟩,
   ⟨areaIndex (4,5,8),true,(63311/500000)⟩, ⟨areaIndex (3,5,8),true,(47429/500000)⟩, ⟨areaIndex (4,5,7),true,(103333/500000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[3, 37, 182, 10, 48, 19, 202],⟨areaIndex (1,2,8),true,(99221/1000000)⟩⟩, .regular ⟨.polynomial 26,[6, 183],⟨areaIndex (0,1,3),true,(354397/500000)⟩⟩,
   .regular ⟨.polynomial 27,[15, 184],⟨areaIndex (0,2,3),true,(724297/1000000)⟩⟩, .regular ⟨.polynomial 28,[8, 185],⟨areaIndex (1,3,5),true,(354397/500000)⟩⟩,
   .regular ⟨.polynomial 29,[17, 186],⟨areaIndex (2,3,5),true,(724297/1000000)⟩⟩, .regular ⟨.polynomial 0,[182, 9, 41],⟨areaIndex (0,3,7),false,(531857/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[13, 39, 191],⟨areaIndex (1,3,4),true,(69701/200000)⟩⟩, .regular ⟨.polynomial 33,[13, 197, 192],⟨areaIndex (2,3,4),true,(70363/200000)⟩⟩,
   .regular ⟨.polynomial 34,[42, 196, 19],⟨areaIndex (2,4,5),true,(428233/1000000)⟩⟩, .regular ⟨.polynomial 35,[199, 9, 188],⟨areaIndex (2,4,9),true,(348303/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[198, 22, 42],⟨areaIndex (2,5,9),true,(374543/1000000)⟩⟩, .regular ⟨.polynomial 38,[21, 193, 48],⟨areaIndex (3,5,7),true,(160257/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(160257/500000)⟩, ⟨areaIndex (2,5,9),true,(374543/1000000)⟩, ⟨areaIndex (2,4,9),true,(348303/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(428233/1000000)⟩, ⟨areaIndex (2,3,4),true,(70363/200000)⟩, ⟨areaIndex (1,3,4),true,(69701/200000)⟩,
   ⟨areaIndex (0,3,7),false,(531857/1000000)⟩, ⟨areaIndex (2,3,5),true,(724297/1000000)⟩, ⟨areaIndex (1,3,5),true,(354397/500000)⟩,
   ⟨areaIndex (0,2,3),true,(724297/1000000)⟩, ⟨areaIndex (0,1,3),true,(354397/500000)⟩, ⟨areaIndex (1,2,8),true,(99221/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 39,[21, 191, 190],⟨areaIndex (4,5,9),true,(156311/500000)⟩⟩, .regular ⟨.polynomial 4,[235, 205, 10, 213, 186],⟨areaIndex (1,2,3),true,(54761/500000)⟩⟩,
   .regular ⟨.polynomial 6,[12, 206, 38, 0, 189],⟨areaIndex (1,3,9),true,(108479/1000000)⟩⟩, .regular ⟨.polynomial 41,[13, 197, 226, 51, 9],⟨areaIndex (1,3,8),true,(31529/200000)⟩⟩,
   .regular ⟨.polynomial 56,[58, 22, 227, 11, 191],⟨areaIndex (3,5,8),true,(95793/1000000)⟩⟩, .regular ⟨.polynomial 7,[14, 199, 228, 31, 11],⟨areaIndex (2,3,8),true,(33301/200000)⟩⟩,
   .regular ⟨.polynomial 42,[234, 205, 227, 13, 35],⟨areaIndex (0,3,5),true,(116331/1000000)⟩⟩, .regular ⟨.polynomial 43,[38, 44, 207, 17, 221, 0, 194],⟨areaIndex (1,5,7),true,(123497/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[12, 228, 207, 55, 11, 45, 163],⟨areaIndex (0,4,7),true,(24327/125000)⟩⟩, .regular ⟨.polynomial 45,[8, 223, 10, 217, 11, 1, 38],⟨areaIndex (1,7,9),true,(163641/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[47, 212, 204, 50, 233, 56, 38],⟨areaIndex (0,7,8),true,(34147/250000)⟩⟩, .regular ⟨.polynomial 12,[11, 213, 205, 14, 6, 57, 39],⟨areaIndex (5,7,8),true,(70417/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(70417/500000)⟩, ⟨areaIndex (0,7,8),true,(34147/250000)⟩, ⟨areaIndex (1,7,9),true,(163641/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(24327/125000)⟩, ⟨areaIndex (1,5,7),true,(123497/1000000)⟩, ⟨areaIndex (0,3,5),true,(116331/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(33301/200000)⟩, ⟨areaIndex (3,5,8),true,(95793/1000000)⟩, ⟨areaIndex (1,3,8),true,(31529/200000)⟩,
   ⟨areaIndex (1,3,9),true,(108479/1000000)⟩, ⟨areaIndex (1,2,3),true,(54761/500000)⟩, ⟨areaIndex (4,5,9),true,(156311/500000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 15,[17, 212, 210, 43, 220, 19, 41],⟨areaIndex (1,3,7),true,(19931/100000)⟩⟩, .regular ⟨.polynomial 47,[23, 213, 6, 227, 245, 39, 197],⟨areaIndex (0,2,7),true,(12431/125000)⟩⟩,
   .regular ⟨.polynomial 16,[248, 212, 12, 5, 23, 222, 203],⟨areaIndex (2,4,7),true,(6509/50000)⟩⟩, .regular ⟨.polynomial 48,[13, 36, 23, 217, 46, 212, 170],⟨areaIndex (1,4,8),true,(99159/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[23, 233, 9, 40, 244, 36, 203],⟨areaIndex (5,7,9),true,(110803/1000000)⟩⟩, .regular ⟨.polynomial 49,[26, 207, 10, 29, 245, 210, 172],⟨areaIndex (0,8,9),true,(104619/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[207, 34, 5],⟨areaIndex (0,3,7),false,(8208/15625)⟩⟩, .regular ⟨.polynomial 61,[208, 242, 15],⟨areaIndex (0,1,8),false,(314917/500000)⟩⟩,
   .regular ⟨.polynomial 58,[36, 9, 37],⟨areaIndex (0,1,8),true,(401389/1000000)⟩⟩, .regular ⟨.polynomial 59,[7, 12, 6],⟨areaIndex (0,2,4),true,(106061/250000)⟩⟩,
   .regular ⟨.polynomial 18,[8, 11, 47],⟨areaIndex (0,2,8),true,(360483/1000000)⟩⟩, .regular ⟨.polynomial 52,[9, 240, 47],⟨areaIndex (0,2,9),true,(365207/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(365207/1000000)⟩, ⟨areaIndex (0,2,8),true,(360483/1000000)⟩, ⟨areaIndex (0,2,4),true,(106061/250000)⟩,
   ⟨areaIndex (0,1,8),true,(401389/1000000)⟩, ⟨areaIndex (0,1,8),false,(314917/500000)⟩, ⟨areaIndex (0,3,7),false,(8208/15625)⟩,
   ⟨areaIndex (0,8,9),true,(104619/1000000)⟩, ⟨areaIndex (5,7,9),true,(110803/1000000)⟩, ⟨areaIndex (1,4,8),true,(99159/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(6509/50000)⟩, ⟨areaIndex (0,2,7),true,(12431/125000)⟩, ⟨areaIndex (1,3,7),true,(19931/100000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 19,[247, 13, 218],⟨areaIndex (0,3,7),true,(80647/250000)⟩⟩, .regular ⟨.polynomial 53,[248, 7, 218],⟨areaIndex (0,3,9),true,(290619/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[234, 18, 49],⟨areaIndex (1,4,5),true,(423163/1000000)⟩⟩, .regular ⟨.polynomial 60,[11, 40, 218],⟨areaIndex (1,4,9),true,(361383/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[22, 230, 225],⟨areaIndex (2,3,4),true,(70501/200000)⟩⟩, .regular ⟨.polynomial 54,[14, 229, 52],⟨areaIndex (2,4,5),true,(214923/500000)⟩⟩,
   .regular ⟨.polynomial 22,[25, 224, 18],⟨areaIndex (3,5,7),true,(329627/1000000)⟩⟩, .support 63 ⟨areaIndex (3,4,7), areaIndex (0,3,7), areaIndex (0,3,4), (1023/1000)⟩ [229, 12] ⟨areaIndex (0,3,4),true,(135733/1000000)⟩,
   .regular ⟨.polynomial 23,[30],⟨areaIndex (1,2,5),true,(54761/500000)⟩⟩, .regular ⟨.polynomial 24,[40],⟨areaIndex (3,4,5),false,(275703/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[5],⟨areaIndex (2,4,5),false,(129499/200000)⟩⟩, .regular ⟨.polynomial 25,[5],⟨areaIndex (2,3,4),false,(285077/500000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(285077/500000)⟩, ⟨areaIndex (2,4,5),false,(129499/200000)⟩, ⟨areaIndex (3,4,5),false,(275703/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(54761/500000)⟩, ⟨areaIndex (0,3,4),true,(135733/1000000)⟩, ⟨areaIndex (3,5,7),true,(329627/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(214923/500000)⟩, ⟨areaIndex (2,3,4),true,(70501/200000)⟩, ⟨areaIndex (1,4,9),true,(361383/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(423163/1000000)⟩, ⟨areaIndex (0,3,9),true,(290619/1000000)⟩, ⟨areaIndex (0,3,7),true,(80647/250000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[225, 23, 11, 52, 257, 9, 235],⟨areaIndex (4,5,7),true,(53491/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,0,2, true⟩,[226, 33, 260, 16, 271, 224],⟨areaIndex (0,2,8),false,(79181/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,4,5, false⟩,[227, 34, 261, 17, 259, 11, 237],⟨areaIndex (4,5,8),true,(127873/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,8, false⟩,[227, 247, 30, 55, 16, 50, 241],⟨areaIndex (2,7,8),true,(126031/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,9, false⟩,[228, 248, 31, 56, 16, 252, 42],⟨areaIndex (2,7,9),true,(87719/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,2,3, false⟩,[21, 58, 30, 57, 50, 39, 35],⟨areaIndex (2,3,7),true,(114981/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[229, 36, 265, 19, 35, 49],⟨areaIndex (3,5,8),true,(24111/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[5, 3, 32, 29, 17, 247, 236],⟨areaIndex (3,7,9),true,(66159/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,1,3, false⟩,[25, 238, 33, 267, 54, 31],⟨areaIndex (1,3,8),true,(2512/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,2,3, false⟩,[26, 239, 34, 268, 54, 3],⟨areaIndex (2,3,8),true,(168939/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[10, 243, 248, 0, 260, 33, 254],⟨areaIndex (1,7,8),true,(5517/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[202, 16, 247, 5, 281, 57, 279],⟨areaIndex (0,1,7),true,(7807/50000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(7807/50000)⟩, ⟨areaIndex (1,7,8),true,(5517/50000)⟩, ⟨areaIndex (2,3,8),true,(168939/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(2512/15625)⟩, ⟨areaIndex (3,7,9),true,(66159/500000)⟩, ⟨areaIndex (3,5,8),true,(24111/250000)⟩,
   ⟨areaIndex (2,3,7),true,(114981/500000)⟩, ⟨areaIndex (2,7,9),true,(87719/500000)⟩, ⟨areaIndex (2,7,8),true,(126031/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(127873/1000000)⟩, ⟨areaIndex (0,2,8),false,(79181/125000)⟩, ⟨areaIndex (4,5,7),true,(53491/250000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[13, 11, 248, 33, 12, 14],⟨areaIndex (3,4,7),false,(429063/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[14, 12, 249, 34, 204, 248],⟨areaIndex (3,5,7),false,(72627/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,9, false⟩,[1, 242, 244, 247, 47, 22, 40],⟨areaIndex (1,8,9),true,(43813/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,9, false⟩,[2, 243, 245, 248, 255, 53, 10],⟨areaIndex (2,8,9),true,(33241/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[2, 40, 246, 9, 50, 19, 266],⟨areaIndex (1,2,8),true,(99649/1000000)⟩⟩, .regular ⟨.polynomial 26,[6, 247],⟨areaIndex (0,1,3),true,(71019/100000)⟩⟩,
   .regular ⟨.polynomial 27,[14, 248],⟨areaIndex (0,2,3),true,(725881/1000000)⟩⟩, .regular ⟨.polynomial 29,[15, 249],⟨areaIndex (2,3,5),true,(725881/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[245, 8, 43],⟨areaIndex (0,3,7),false,(525029/1000000)⟩⟩, .regular ⟨.polynomial 0,[246, 9, 32],⟨areaIndex (1,3,7),false,(401751/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[13, 42, 255],⟨areaIndex (1,3,4),true,(352927/1000000)⟩⟩, .regular ⟨.polynomial 33,[13, 261, 256],⟨areaIndex (2,3,4),true,(354939/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(354939/1000000)⟩, ⟨areaIndex (1,3,4),true,(352927/1000000)⟩, ⟨areaIndex (1,3,7),false,(401751/1000000)⟩,
   ⟨areaIndex (0,3,7),false,(525029/1000000)⟩, ⟨areaIndex (2,3,5),true,(725881/1000000)⟩, ⟨areaIndex (0,2,3),true,(725881/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(71019/100000)⟩, ⟨areaIndex (1,2,8),true,(99649/1000000)⟩, ⟨areaIndex (2,8,9),true,(33241/200000)⟩,
   ⟨areaIndex (1,8,9),true,(43813/250000)⟩, ⟨areaIndex (3,5,7),false,(72627/125000)⟩, ⟨areaIndex (3,4,7),false,(429063/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 34,[45, 260, 23],⟨areaIndex (2,4,5),true,(54643/125000)⟩⟩, .regular ⟨.polynomial 35,[263, 9, 252],⟨areaIndex (2,4,9),true,(70441/200000)⟩⟩,
   .regular ⟨.polynomial 37,[262, 21, 45],⟨areaIndex (2,5,9),true,(379241/1000000)⟩⟩, .regular ⟨.polynomial 38,[20, 257, 51],⟨areaIndex (3,5,7),true,(165139/500000)⟩⟩,
   .regular ⟨.polynomial 39,[25, 255, 254],⟨areaIndex (4,5,9),true,(313873/1000000)⟩⟩, .regular ⟨.polynomial 64,[63, 273, 279, 6, 7],⟨areaIndex (1,2,4),true,(2141/20000)⟩⟩,
   .regular ⟨.polynomial 4,[300, 270, 11, 278, 251],⟨areaIndex (1,2,3),true,(54867/500000)⟩⟩, .regular ⟨.polynomial 6,[13, 271, 41, 0, 254],⟨areaIndex (1,3,9),true,(108909/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[14, 262, 291, 55, 11],⟨areaIndex (1,3,8),true,(80551/500000)⟩⟩, .regular ⟨.polynomial 56,[62, 23, 292, 13, 256],⟨areaIndex (3,5,8),true,(96923/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[15, 264, 293, 28, 13],⟨areaIndex (2,3,8),true,(169311/1000000)⟩⟩, .regular ⟨.polynomial 42,[299, 270, 292, 15, 36],⟨areaIndex (0,3,5),true,(7351/62500)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(7351/62500)⟩, ⟨areaIndex (2,3,8),true,(169311/1000000)⟩, ⟨areaIndex (3,5,8),true,(96923/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(80551/500000)⟩, ⟨areaIndex (1,3,9),true,(108909/1000000)⟩, ⟨areaIndex (1,2,3),true,(54867/500000)⟩,
   ⟨areaIndex (1,2,4),true,(2141/20000)⟩, ⟨areaIndex (4,5,9),true,(313873/1000000)⟩, ⟨areaIndex (3,5,7),true,(165139/500000)⟩,
   ⟨areaIndex (2,5,9),true,(379241/1000000)⟩, ⟨areaIndex (2,4,9),true,(70441/200000)⟩, ⟨areaIndex (2,4,5),true,(54643/125000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 9,[6, 47, 280, 17, 286, 40, 261],⟨areaIndex (2,4,7),true,(32557/250000)⟩⟩, .regular ⟨.polynomial 65,[7, 296, 275, 19, 20, 41, 260],⟨areaIndex (1,4,8),true,(49779/500000)⟩⟩,
   .regular ⟨.polynomial 43,[41, 49, 274, 20, 288, 2, 261],⟨areaIndex (1,5,7),true,(62449/500000)⟩⟩, .regular ⟨.polynomial 44,[15, 295, 274, 61, 14, 50, 230],⟨areaIndex (0,4,7),true,(202067/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[11, 290, 13, 284, 14, 1, 41],⟨areaIndex (1,7,9),true,(16749/100000)⟩⟩, .regular ⟨.polynomial 11,[52, 279, 271, 55, 300, 4, 41],⟨areaIndex (0,7,8),true,(7153/50000)⟩⟩,
   .regular ⟨.polynomial 12,[14, 280, 272, 17, 8, 5, 42],⟨areaIndex (5,7,8),true,(29463/200000)⟩⟩, .regular ⟨.polynomial 15,[20, 279, 277, 46, 287, 23, 44],⟨areaIndex (1,3,7),true,(202141/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[26, 280, 8, 294, 312, 38, 264],⟨areaIndex (0,2,7),true,(99893/1000000)⟩⟩, .regular ⟨.polynomial 16,[315, 279, 14, 5, 26, 289, 270],⟨areaIndex (2,4,7),true,(131323/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[26, 299, 10, 41, 310, 38, 269],⟨areaIndex (5,7,9),true,(111699/1000000)⟩⟩, .regular ⟨.polynomial 49,[28, 273, 11, 31, 311, 276, 238],⟨areaIndex (0,8,9),true,(105517/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(105517/1000000)⟩, ⟨areaIndex (5,7,9),true,(111699/1000000)⟩, ⟨areaIndex (2,4,7),true,(131323/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(99893/1000000)⟩, ⟨areaIndex (1,3,7),true,(202141/1000000)⟩, ⟨areaIndex (5,7,8),true,(29463/200000)⟩,
   ⟨areaIndex (0,7,8),true,(7153/50000)⟩, ⟨areaIndex (1,7,9),true,(16749/100000)⟩, ⟨areaIndex (0,4,7),true,(202067/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(62449/500000)⟩, ⟨areaIndex (1,4,8),true,(49779/500000)⟩, ⟨areaIndex (2,4,7),true,(32557/250000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 50,[273, 36, 4],⟨areaIndex (0,3,7),false,(261099/500000)⟩⟩, .regular ⟨.polynomial 61,[274, 308, 16],⟨areaIndex (0,1,8),false,(626377/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[38, 8, 39],⟨areaIndex (0,1,8),true,(20477/50000)⟩⟩, .regular ⟨.polynomial 59,[6, 11, 5],⟨areaIndex (0,2,4),true,(433283/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[7, 10, 48],⟨areaIndex (0,2,8),true,(46123/125000)⟩⟩, .regular ⟨.polynomial 52,[8, 306, 48],⟨areaIndex (0,2,9),true,(368331/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[313, 12, 284],⟨areaIndex (0,3,7),true,(16453/50000)⟩⟩, .regular ⟨.polynomial 53,[314, 7, 284],⟨areaIndex (0,3,9),true,(291517/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[300, 17, 55],⟨areaIndex (1,4,5),true,(215931/500000)⟩⟩, .regular ⟨.polynomial 60,[19, 42, 284],⟨areaIndex (1,4,9),true,(36781/100000)⟩⟩,
   .regular ⟨.polynomial 20,[23, 296, 291],⟨areaIndex (2,3,4),true,(355311/1000000)⟩⟩, .regular ⟨.polynomial 54,[13, 295, 58],⟨areaIndex (2,4,5),true,(438287/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(438287/1000000)⟩, ⟨areaIndex (2,3,4),true,(355311/1000000)⟩, ⟨areaIndex (1,4,9),true,(36781/100000)⟩,
   ⟨areaIndex (1,4,5),true,(215931/500000)⟩, ⟨areaIndex (0,3,9),true,(291517/1000000)⟩, ⟨areaIndex (0,3,7),true,(16453/50000)⟩,
   ⟨areaIndex (0,2,9),true,(368331/1000000)⟩, ⟨areaIndex (0,2,8),true,(46123/125000)⟩, ⟨areaIndex (0,2,4),true,(433283/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(20477/50000)⟩, ⟨areaIndex (0,1,8),false,(626377/1000000)⟩, ⟨areaIndex (0,3,7),false,(261099/500000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 22,[26, 290, 17],⟨areaIndex (3,5,7),true,(168619/500000)⟩⟩, .support 63 ⟨areaIndex (3,4,7), areaIndex (0,3,7), areaIndex (0,3,4), (1023/1000)⟩ [295, 12] ⟨areaIndex (0,3,4),true,(68291/500000)⟩,
   .regular ⟨.polynomial 23,[31],⟨areaIndex (1,2,5),true,(54867/500000)⟩⟩, .regular ⟨.polynomial 24,[43],⟨areaIndex (3,4,5),false,(274119/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[5],⟨areaIndex (2,4,5),false,(644689/1000000)⟩⟩, .regular ⟨.polynomial 25,[5],⟨areaIndex (2,3,4),false,(561713/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[291, 22, 11, 54, 323, 9, 301],⟨areaIndex (4,5,7),true,(109821/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,0,2, true⟩,[292, 34, 326, 16, 337, 290],⟨areaIndex (0,2,8),false,(629917/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,4,5, false⟩,[293, 35, 327, 17, 325, 11, 303],⟨areaIndex (4,5,8),true,(16099/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,8, false⟩,[293, 313, 29, 57, 16, 52, 307],⟨areaIndex (2,7,8),true,(159/1250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,9, false⟩,[294, 314, 30, 58, 16, 318, 44],⟨areaIndex (2,7,9),true,(44167/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,2,3, false⟩,[21, 60, 29, 59, 52, 40, 36],⟨areaIndex (2,3,7),true,(116561/500000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(116561/500000)⟩, ⟨areaIndex (2,7,9),true,(44167/250000)⟩, ⟨areaIndex (2,7,8),true,(159/1250)⟩,
   ⟨areaIndex (4,5,8),true,(16099/125000)⟩, ⟨areaIndex (0,2,8),false,(629917/1000000)⟩, ⟨areaIndex (4,5,7),true,(109821/500000)⟩,
   ⟨areaIndex (2,3,4),false,(561713/1000000)⟩, ⟨areaIndex (2,4,5),false,(644689/1000000)⟩, ⟨areaIndex (3,4,5),false,(274119/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(54867/500000)⟩, ⟨areaIndex (0,3,4),true,(68291/500000)⟩, ⟨areaIndex (3,5,7),true,(168619/500000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[295, 37, 331, 19, 36, 52],⟨areaIndex (3,5,8),true,(97213/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[5, 3, 31, 28, 17, 313, 302],⟨areaIndex (3,7,9),true,(66543/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,1,3, false⟩,[25, 304, 32, 333, 56, 30],⟨areaIndex (1,3,8),true,(2031/12500)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,2,3, false⟩,[26, 305, 33, 334, 56, 3],⟨areaIndex (2,3,8),true,(21349/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[10, 309, 314, 0, 326, 32, 320],⟨areaIndex (1,7,8),true,(111069/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[268, 16, 313, 5, 347, 59, 345],⟨areaIndex (0,1,7),true,(39071/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[13, 11, 314, 32, 12, 14],⟨areaIndex (3,4,7),false,(4221/10000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[14, 12, 315, 33, 270, 314],⟨areaIndex (3,5,7),false,(577989/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,9, false⟩,[1, 308, 310, 313, 48, 22, 39],⟨areaIndex (1,8,9),true,(89429/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,9, false⟩,[2, 309, 311, 314, 321, 55, 10],⟨areaIndex (2,8,9),true,(5267/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[2, 39, 312, 9, 51, 19, 332],⟨areaIndex (1,2,8),true,(99957/1000000)⟩⟩, .regular ⟨.polynomial 26,[6, 313],⟨areaIndex (0,1,3),true,(710919/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(710919/1000000)⟩, ⟨areaIndex (1,2,8),true,(99957/1000000)⟩, ⟨areaIndex (2,8,9),true,(5267/31250)⟩,
   ⟨areaIndex (1,8,9),true,(89429/500000)⟩, ⟨areaIndex (3,5,7),false,(577989/1000000)⟩, ⟨areaIndex (3,4,7),false,(4221/10000)⟩,
   ⟨areaIndex (0,1,7),true,(39071/250000)⟩, ⟨areaIndex (1,7,8),true,(111069/1000000)⟩, ⟨areaIndex (2,3,8),true,(21349/125000)⟩,
   ⟨areaIndex (1,3,8),true,(2031/12500)⟩, ⟨areaIndex (3,7,9),true,(66543/500000)⟩, ⟨areaIndex (3,5,8),true,(97213/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 27,[14, 314],⟨areaIndex (0,2,3),true,(14541/20000)⟩⟩, .regular ⟨.polynomial 29,[15, 315],⟨areaIndex (2,3,5),true,(14541/20000)⟩⟩,
   .regular ⟨.polynomial 0,[311, 8, 42],⟨areaIndex (0,3,7),false,(261027/500000)⟩⟩, .regular ⟨.polynomial 0,[312, 9, 32],⟨areaIndex (1,3,7),false,(79027/200000)⟩⟩,
   .regular ⟨.polynomial 32,[13, 50, 321],⟨areaIndex (1,3,4),true,(177519/500000)⟩⟩, .regular ⟨.polynomial 33,[13, 327, 322],⟨areaIndex (2,3,4),true,(44599/125000)⟩⟩,
   .regular ⟨.polynomial 34,[44, 326, 23],⟨areaIndex (2,4,5),true,(88793/200000)⟩⟩, .regular ⟨.polynomial 35,[329, 9, 318],⟨areaIndex (2,4,9),true,(22159/62500)⟩⟩,
   .regular ⟨.polynomial 37,[328, 21, 45],⟨areaIndex (2,5,9),true,(381367/1000000)⟩⟩, .regular ⟨.polynomial 38,[20, 323, 50],⟨areaIndex (3,5,7),true,(42191/125000)⟩⟩,
   .regular ⟨.polynomial 39,[25, 321, 320],⟨areaIndex (4,5,9),true,(39349/125000)⟩⟩, .regular ⟨.polynomial 64,[64, 339, 345, 6, 7],⟨areaIndex (1,2,4),true,(109389/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(109389/1000000)⟩, ⟨areaIndex (4,5,9),true,(39349/125000)⟩, ⟨areaIndex (3,5,7),true,(42191/125000)⟩,
   ⟨areaIndex (2,5,9),true,(381367/1000000)⟩, ⟨areaIndex (2,4,9),true,(22159/62500)⟩, ⟨areaIndex (2,4,5),true,(88793/200000)⟩,
   ⟨areaIndex (2,3,4),true,(44599/125000)⟩, ⟨areaIndex (1,3,4),true,(177519/500000)⟩, ⟨areaIndex (1,3,7),false,(79027/200000)⟩,
   ⟨areaIndex (0,3,7),false,(261027/500000)⟩, ⟨areaIndex (2,3,5),true,(14541/20000)⟩, ⟨areaIndex (0,2,3),true,(14541/20000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 4,[366, 336, 11, 344, 317],⟨areaIndex (1,2,3),true,(109891/1000000)⟩⟩, .regular ⟨.polynomial 6,[13, 337, 41, 0, 320],⟨areaIndex (1,3,9),true,(21829/200000)⟩⟩,
   .regular ⟨.polynomial 41,[14, 328, 357, 54, 11],⟨areaIndex (1,3,8),true,(81327/500000)⟩⟩, .regular ⟨.polynomial 56,[63, 23, 358, 13, 322],⟨areaIndex (3,5,8),true,(12191/125000)⟩⟩,
   .regular ⟨.polynomial 7,[15, 330, 359, 28, 13],⟨areaIndex (2,3,8),true,(171047/1000000)⟩⟩, .regular ⟨.polynomial 42,[365, 336, 358, 15, 36],⟨areaIndex (0,3,5),true,(14787/125000)⟩⟩,
   .regular ⟨.polynomial 9,[6, 47, 346, 17, 352, 40, 327],⟨areaIndex (2,4,7),true,(66051/500000)⟩⟩, .regular ⟨.polynomial 65,[7, 362, 341, 19, 20, 41, 326],⟨areaIndex (1,4,8),true,(6251/62500)⟩⟩,
   .regular ⟨.polynomial 43,[41, 49, 340, 20, 354, 2, 327],⟨areaIndex (1,5,7),true,(125909/1000000)⟩⟩, .regular ⟨.polynomial 44,[15, 361, 340, 60, 14, 50, 296],⟨areaIndex (0,4,7),true,(207897/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[11, 356, 13, 350, 14, 1, 41],⟨areaIndex (1,7,9),true,(169667/1000000)⟩⟩, .regular ⟨.polynomial 11,[52, 345, 337, 55, 366, 4, 41],⟨areaIndex (0,7,8),true,(18511/125000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(18511/125000)⟩, ⟨areaIndex (1,7,9),true,(169667/1000000)⟩, ⟨areaIndex (0,4,7),true,(207897/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(125909/1000000)⟩, ⟨areaIndex (1,4,8),true,(6251/62500)⟩, ⟨areaIndex (2,4,7),true,(66051/500000)⟩,
   ⟨areaIndex (0,3,5),true,(14787/125000)⟩, ⟨areaIndex (2,3,8),true,(171047/1000000)⟩, ⟨areaIndex (3,5,8),true,(12191/125000)⟩,
   ⟨areaIndex (1,3,8),true,(81327/500000)⟩, ⟨areaIndex (1,3,9),true,(21829/200000)⟩, ⟨areaIndex (1,2,3),true,(109891/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 12,[14, 346, 338, 17, 8, 5, 42],⟨areaIndex (5,7,8),true,(38081/250000)⟩⟩, .regular ⟨.polynomial 15,[20, 345, 343, 46, 353, 23, 44],⟨areaIndex (1,3,7),true,(101793/500000)⟩⟩,
   .regular ⟨.polynomial 47,[26, 346, 8, 360, 378, 38, 330],⟨areaIndex (0,2,7),true,(4013/40000)⟩⟩, .regular ⟨.polynomial 16,[381, 345, 14, 5, 26, 355, 336],⟨areaIndex (2,4,7),true,(13221/100000)⟩⟩,
   .regular ⟨.polynomial 57,[26, 365, 10, 41, 376, 38, 335],⟨areaIndex (5,7,9),true,(112193/1000000)⟩⟩, .regular ⟨.polynomial 49,[28, 339, 11, 31, 377, 342, 304],⟨areaIndex (0,8,9),true,(53033/500000)⟩⟩,
   .regular ⟨.polynomial 50,[339, 36, 4],⟨areaIndex (0,3,7),false,(520609/1000000)⟩⟩, .regular ⟨.polynomial 61,[340, 374, 16],⟨areaIndex (0,1,8),false,(24993/40000)⟩⟩,
   .regular ⟨.polynomial 58,[38, 8, 39],⟨areaIndex (0,1,8),true,(415441/1000000)⟩⟩, .regular ⟨.polynomial 59,[6, 11, 5],⟨areaIndex (0,2,4),true,(27527/62500)⟩⟩,
   .regular ⟨.polynomial 18,[7, 10, 48],⟨areaIndex (0,2,8),true,(375613/1000000)⟩⟩, .regular ⟨.polynomial 52,[8, 372, 48],⟨areaIndex (0,2,9),true,(369993/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(369993/1000000)⟩, ⟨areaIndex (0,2,8),true,(375613/1000000)⟩, ⟨areaIndex (0,2,4),true,(27527/62500)⟩,
   ⟨areaIndex (0,1,8),true,(415441/1000000)⟩, ⟨areaIndex (0,1,8),false,(24993/40000)⟩, ⟨areaIndex (0,3,7),false,(520609/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(53033/500000)⟩, ⟨areaIndex (5,7,9),true,(112193/1000000)⟩, ⟨areaIndex (2,4,7),true,(13221/100000)⟩,
   ⟨areaIndex (0,2,7),true,(4013/40000)⟩, ⟨areaIndex (1,3,7),true,(101793/500000)⟩, ⟨areaIndex (5,7,8),true,(38081/250000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 19,[379, 12, 350],⟨areaIndex (0,3,7),true,(41761/125000)⟩⟩, .regular ⟨.polynomial 53,[380, 7, 350],⟨areaIndex (0,3,9),true,(146033/500000)⟩⟩,
   .regular ⟨.polynomial 62,[366, 17, 55],⟨areaIndex (1,4,5),true,(438551/1000000)⟩⟩, .regular ⟨.polynomial 60,[19, 42, 350],⟨areaIndex (1,4,9),true,(185937/500000)⟩⟩,
   .regular ⟨.polynomial 20,[23, 362, 357],⟨areaIndex (2,3,4),true,(357047/1000000)⟩⟩, .regular ⟨.polynomial 54,[13, 361, 58],⟨areaIndex (2,4,5),true,(111213/250000)⟩⟩,
   .regular ⟨.polynomial 22,[26, 356, 17],⟨areaIndex (3,5,7),true,(85713/250000)⟩⟩, .support 63 ⟨areaIndex (3,4,7), areaIndex (0,3,7), areaIndex (0,3,4), (1023/1000)⟩ [361, 12] ⟨areaIndex (0,3,4),true,(27403/200000)⟩,
   .regular ⟨.polynomial 23,[31],⟨areaIndex (1,2,5),true,(109891/1000000)⟩⟩, .regular ⟨.polynomial 24,[43],⟨areaIndex (3,4,5),false,(5459/20000)⟩⟩,
   .regular ⟨.polynomial 25,[5],⟨areaIndex (2,4,5),false,(642953/1000000)⟩⟩, .regular ⟨.polynomial 25,[5],⟨areaIndex (2,3,4),false,(138787/250000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(138787/250000)⟩, ⟨areaIndex (2,4,5),false,(642953/1000000)⟩, ⟨areaIndex (3,4,5),false,(5459/20000)⟩,
   ⟨areaIndex (1,2,5),true,(109891/1000000)⟩, ⟨areaIndex (0,3,4),true,(27403/200000)⟩, ⟨areaIndex (3,5,7),true,(85713/250000)⟩,
   ⟨areaIndex (2,4,5),true,(111213/250000)⟩, ⟨areaIndex (2,3,4),true,(357047/1000000)⟩, ⟨areaIndex (1,4,9),true,(185937/500000)⟩,
   ⟨areaIndex (1,4,5),true,(438551/1000000)⟩, ⟨areaIndex (0,3,9),true,(146033/500000)⟩, ⟨areaIndex (0,3,7),true,(41761/125000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[357, 22, 11, 54, 389, 9, 367],⟨areaIndex (4,5,7),true,(44823/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,0,2, true⟩,[358, 34, 392, 16, 403, 356],⟨areaIndex (0,2,8),false,(157083/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,4,5, false⟩,[359, 35, 393, 17, 391, 11, 369],⟨areaIndex (4,5,8),true,(64749/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,8, false⟩,[359, 379, 29, 57, 16, 52, 373],⟨areaIndex (2,7,8),true,(128111/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,9, false⟩,[360, 380, 30, 58, 16, 384, 44],⟨areaIndex (2,7,9),true,(88687/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,2,3, false⟩,[21, 60, 29, 59, 52, 40, 36],⟨areaIndex (2,3,7),true,(234893/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[361, 37, 397, 19, 36, 52],⟨areaIndex (3,5,8),true,(9769/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[5, 3, 31, 28, 17, 379, 368],⟨areaIndex (3,7,9),true,(133587/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,1,3, false⟩,[25, 370, 32, 399, 56, 30],⟨areaIndex (1,3,8),true,(40841/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,2,3, false⟩,[26, 371, 33, 400, 56, 3],⟨areaIndex (2,3,8),true,(85919/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[10, 375, 380, 0, 392, 32, 386],⟨areaIndex (1,7,8),true,(4461/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[334, 16, 379, 5, 413, 59, 411],⟨areaIndex (0,1,7),true,(78179/500000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(78179/500000)⟩, ⟨areaIndex (1,7,8),true,(4461/40000)⟩, ⟨areaIndex (2,3,8),true,(85919/500000)⟩,
   ⟨areaIndex (1,3,8),true,(40841/250000)⟩, ⟨areaIndex (3,7,9),true,(133587/1000000)⟩, ⟨areaIndex (3,5,8),true,(9769/100000)⟩,
   ⟨areaIndex (2,3,7),true,(234893/1000000)⟩, ⟨areaIndex (2,7,9),true,(88687/500000)⟩, ⟨areaIndex (2,7,8),true,(128111/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(64749/500000)⟩, ⟨areaIndex (0,2,8),false,(157083/250000)⟩, ⟨areaIndex (4,5,7),true,(44823/200000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[13, 11, 380, 32, 12, 14],⟨areaIndex (3,4,7),false,(416821/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,2, false⟩,[0, 373, 375, 378, 48, 49, 395],⟨areaIndex (1,2,8),true,(4017/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,9, false⟩,[1, 374, 376, 379, 48, 22, 39],⟨areaIndex (1,8,9),true,(181267/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,9, false⟩,[2, 375, 377, 380, 387, 55, 10],⟨areaIndex (2,8,9),true,(8509/50000)⟩⟩,
   .regular ⟨.polynomial 26,[5, 378],⟨areaIndex (0,1,3),true,(5691/8000)⟩⟩, .regular ⟨.polynomial 27,[13, 379],⟨areaIndex (0,2,3),true,(727961/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[14, 380],⟨areaIndex (2,3,5),true,(727961/1000000)⟩⟩, .regular ⟨.polynomial 0,[376, 7, 41],⟨areaIndex (0,3,7),false,(104107/200000)⟩⟩,
   .regular ⟨.polynomial 0,[377, 8, 31],⟨areaIndex (1,3,7),false,(390033/1000000)⟩⟩, .regular ⟨.polynomial 32,[12, 49, 386],⟨areaIndex (1,3,4),true,(17819/50000)⟩⟩,
   .regular ⟨.polynomial 33,[12, 392, 387],⟨areaIndex (2,3,4),true,(178919/500000)⟩⟩, .regular ⟨.polynomial 34,[43, 391, 22],⟨areaIndex (2,4,5),true,(17973/40000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(17973/40000)⟩, ⟨areaIndex (2,3,4),true,(178919/500000)⟩, ⟨areaIndex (1,3,4),true,(17819/50000)⟩,
   ⟨areaIndex (1,3,7),false,(390033/1000000)⟩, ⟨areaIndex (0,3,7),false,(104107/200000)⟩, ⟨areaIndex (2,3,5),true,(727961/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(727961/1000000)⟩, ⟨areaIndex (0,1,3),true,(5691/8000)⟩, ⟨areaIndex (2,8,9),true,(8509/50000)⟩,
   ⟨areaIndex (1,8,9),true,(181267/1000000)⟩, ⟨areaIndex (1,2,8),true,(4017/40000)⟩, ⟨areaIndex (3,4,7),false,(416821/1000000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 35,[394, 8, 383],⟨areaIndex (2,4,9),true,(17809/50000)⟩⟩, .regular ⟨.polynomial 37,[393, 20, 44],⟨areaIndex (2,5,9),true,(382567/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[19, 388, 49],⟨areaIndex (3,5,7),true,(171507/500000)⟩⟩, .regular ⟨.polynomial 39,[24, 386, 385],⟨areaIndex (4,5,9),true,(157749/500000)⟩⟩,
   .regular ⟨.polynomial 64,[63, 404, 410, 6, 7],⟨areaIndex (1,2,4),true,(55589/500000)⟩⟩, .regular ⟨.polynomial 4,[431, 401, 11, 409, 382],⟨areaIndex (1,2,3),true,(110013/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[13, 402, 40, 0, 385],⟨areaIndex (1,3,9),true,(109299/1000000)⟩⟩, .regular ⟨.polynomial 41,[14, 393, 422, 53, 11],⟨areaIndex (1,3,8),true,(163469/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[62, 22, 423, 13, 387],⟨areaIndex (3,5,8),true,(97889/1000000)⟩⟩, .regular ⟨.polynomial 7,[15, 395, 424, 27, 13],⟨areaIndex (2,3,8),true,(6881/40000)⟩⟩,
   .regular ⟨.polynomial 42,[430, 401, 423, 15, 35],⟨areaIndex (0,3,5),true,(118747/1000000)⟩⟩, .regular ⟨.polynomial 9,[6, 46, 411, 17, 417, 39, 392],⟨areaIndex (2,4,7),true,(133547/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(133547/1000000)⟩, ⟨areaIndex (0,3,5),true,(118747/1000000)⟩, ⟨areaIndex (2,3,8),true,(6881/40000)⟩,
   ⟨areaIndex (3,5,8),true,(97889/1000000)⟩, ⟨areaIndex (1,3,8),true,(163469/1000000)⟩, ⟨areaIndex (1,3,9),true,(109299/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(110013/1000000)⟩, ⟨areaIndex (1,2,4),true,(55589/500000)⟩, ⟨areaIndex (4,5,9),true,(157749/500000)⟩,
   ⟨areaIndex (3,5,7),true,(171507/500000)⟩, ⟨areaIndex (2,5,9),true,(382567/1000000)⟩, ⟨areaIndex (2,4,9),true,(17809/50000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 65,[7, 427, 406, 19, 22, 40, 391],⟨areaIndex (1,4,8),true,(100367/1000000)⟩⟩, .regular ⟨.polynomial 43,[40, 48, 405, 20, 419, 2, 392],⟨areaIndex (1,5,7),true,(5067/40000)⟩⟩,
   .regular ⟨.polynomial 44,[15, 426, 405, 59, 14, 49, 361],⟨areaIndex (0,4,7),true,(53121/250000)⟩⟩, .regular ⟨.polynomial 45,[11, 421, 13, 415, 14, 1, 40],⟨areaIndex (1,7,9),true,(85573/500000)⟩⟩,
   .regular ⟨.polynomial 11,[51, 410, 402, 54, 431, 4, 40],⟨areaIndex (0,7,8),true,(76061/500000)⟩⟩, .regular ⟨.polynomial 12,[14, 411, 403, 17, 8, 5, 41],⟨areaIndex (5,7,8),true,(156283/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[20, 410, 408, 45, 418, 23, 43],⟨areaIndex (1,3,7),true,(20453/100000)⟩⟩, .regular ⟨.polynomial 47,[26, 411, 8, 425, 443, 37, 395],⟨areaIndex (0,2,7),true,(50289/500000)⟩⟩,
   .regular ⟨.polynomial 57,[25, 429, 9, 39, 440, 36, 399],⟨areaIndex (5,7,9),true,(112521/1000000)⟩⟩, .regular ⟨.polynomial 49,[27, 403, 10, 29, 441, 406, 368],⟨areaIndex (0,8,9),true,(53229/500000)⟩⟩,
   .regular ⟨.polynomial 50,[403, 34, 3],⟨areaIndex (0,3,7),false,(519591/1000000)⟩⟩, .regular ⟨.polynomial 61,[404, 438, 15],⟨areaIndex (0,1,8),false,(62401/100000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (0,1,8),false,(62401/100000)⟩, ⟨areaIndex (0,3,7),false,(519591/1000000)⟩, ⟨areaIndex (0,8,9),true,(53229/500000)⟩,
   ⟨areaIndex (5,7,9),true,(112521/1000000)⟩, ⟨areaIndex (0,2,7),true,(50289/500000)⟩, ⟨areaIndex (1,3,7),true,(20453/100000)⟩,
   ⟨areaIndex (5,7,8),true,(156283/1000000)⟩, ⟨areaIndex (0,7,8),true,(76061/500000)⟩, ⟨areaIndex (1,7,9),true,(85573/500000)⟩,
   ⟨areaIndex (0,4,7),true,(53121/250000)⟩, ⟨areaIndex (1,5,7),true,(5067/40000)⟩, ⟨areaIndex (1,4,8),true,(100367/1000000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 58,[36, 7, 37],⟨areaIndex (0,1,8),true,(84001/200000)⟩⟩, .regular ⟨.polynomial 59,[5, 10, 13],⟨areaIndex (0,2,4),true,(446609/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[6, 9, 46],⟨areaIndex (0,2,8),true,(380811/1000000)⟩⟩, .regular ⟨.polynomial 52,[7, 436, 46],⟨areaIndex (0,2,9),true,(46369/125000)⟩⟩,
   .regular ⟨.polynomial 19,[443, 11, 414],⟨areaIndex (0,3,7),true,(169061/500000)⟩⟩, .regular ⟨.polynomial 53,[444, 7, 414],⟨areaIndex (0,3,9),true,(146229/500000)⟩⟩,
   .regular ⟨.polynomial 62,[430, 16, 53],⟨areaIndex (1,4,5),true,(44379/100000)⟩⟩, .regular ⟨.polynomial 60,[18, 40, 414],⟨areaIndex (1,4,9),true,(187317/500000)⟩⟩,
   .regular ⟨.polynomial 20,[22, 426, 421],⟨areaIndex (2,3,4),true,(14321/40000)⟩⟩, .regular ⟨.polynomial 54,[21, 425, 56],⟨areaIndex (2,4,5),true,(225331/500000)⟩⟩,
   .regular ⟨.polynomial 22,[25, 420, 16],⟨areaIndex (3,5,7),true,(86793/250000)⟩⟩, .support 63 ⟨areaIndex (3,4,7), areaIndex (0,3,7), areaIndex (0,3,4), (1023/1000)⟩ [425, 12] ⟨areaIndex (0,3,4),true,(137293/1000000)⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(137293/1000000)⟩, ⟨areaIndex (3,5,7),true,(86793/250000)⟩, ⟨areaIndex (2,4,5),true,(225331/500000)⟩,
   ⟨areaIndex (2,3,4),true,(14321/40000)⟩, ⟨areaIndex (1,4,9),true,(187317/500000)⟩, ⟨areaIndex (1,4,5),true,(44379/100000)⟩,
   ⟨areaIndex (0,3,9),true,(146229/500000)⟩, ⟨areaIndex (0,3,7),true,(169061/500000)⟩, ⟨areaIndex (0,2,9),true,(46369/125000)⟩,
   ⟨areaIndex (0,2,8),true,(380811/1000000)⟩, ⟨areaIndex (0,2,4),true,(446609/1000000)⟩, ⟨areaIndex (0,1,8),true,(84001/200000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 23,[30],⟨areaIndex (1,2,5),true,(110013/1000000)⟩⟩, .regular ⟨.polynomial 24,[42],⟨areaIndex (3,4,5),false,(272039/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[5],⟨areaIndex (2,4,5),false,(25679/40000)⟩⟩, .regular ⟨.polynomial 25,[5],⟨areaIndex (2,3,4),false,(274669/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[421, 21, 11, 52, 453, 9, 431],⟨areaIndex (4,5,7),true,(22771/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,0,2, true⟩,[422, 33, 456, 16, 467, 420],⟨areaIndex (0,2,8),false,(627499/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,4,5, false⟩,[423, 34, 457, 17, 455, 11, 433],⟨areaIndex (4,5,8),true,(130051/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,8, false⟩,[423, 443, 28, 55, 16, 53, 437],⟨areaIndex (2,7,8),true,(128889/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,9, false⟩,[424, 444, 29, 56, 16, 448, 43],⟨areaIndex (2,7,9),true,(44459/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,2,3, false⟩,[21, 58, 28, 57, 51, 39, 35],⟨areaIndex (2,3,7),true,(29499/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[425, 36, 461, 19, 35, 51],⟨areaIndex (3,5,8),true,(49/500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[5, 3, 30, 27, 17, 443, 432],⟨areaIndex (3,7,9),true,(8373/62500)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(8373/62500)⟩, ⟨areaIndex (3,5,8),true,(49/500)⟩, ⟨areaIndex (2,3,7),true,(29499/125000)⟩,
   ⟨areaIndex (2,7,9),true,(44459/250000)⟩, ⟨areaIndex (2,7,8),true,(128889/1000000)⟩, ⟨areaIndex (4,5,8),true,(130051/1000000)⟩,
   ⟨areaIndex (0,2,8),false,(627499/1000000)⟩, ⟨areaIndex (4,5,7),true,(22771/100000)⟩, ⟨areaIndex (2,3,4),false,(274669/500000)⟩,
   ⟨areaIndex (2,4,5),false,(25679/40000)⟩, ⟨areaIndex (3,4,5),false,(272039/1000000)⟩, ⟨areaIndex (1,2,5),true,(110013/1000000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,3), 8,1,3, false⟩,[25, 434, 31, 463, 55, 29],⟨areaIndex (1,3,8),true,(32787/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,2,3, false⟩,[26, 435, 32, 464, 55, 3],⟨areaIndex (2,3,8),true,(86267/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[10, 439, 444, 0, 456, 31, 450],⟨areaIndex (1,7,8),true,(111881/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[398, 16, 443, 5, 477, 58, 475],⟨areaIndex (0,1,7),true,(31281/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[13, 11, 444, 40, 12, 14],⟨areaIndex (3,4,7),false,(412073/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,2, false⟩,[0, 437, 439, 442, 47, 48, 459],⟨areaIndex (1,2,8),true,(50471/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,9, false⟩,[1, 438, 440, 443, 47, 22, 38],⟨areaIndex (1,8,9),true,(9157/50000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,9, false⟩,[2, 439, 441, 444, 451, 54, 10],⟨areaIndex (2,8,9),true,(171543/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[5, 442],⟨areaIndex (0,1,3),true,(711731/1000000)⟩⟩, .regular ⟨.polynomial 27,[13, 443],⟨areaIndex (0,2,3),true,(728739/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[14, 444],⟨areaIndex (2,3,5),true,(728739/1000000)⟩⟩, .regular ⟨.polynomial 0,[440, 7, 40],⟨areaIndex (0,3,7),false,(64943/125000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (0,3,7),false,(64943/125000)⟩, ⟨areaIndex (2,3,5),true,(728739/1000000)⟩, ⟨areaIndex (0,2,3),true,(728739/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(711731/1000000)⟩, ⟨areaIndex (2,8,9),true,(171543/1000000)⟩, ⟨areaIndex (1,8,9),true,(9157/50000)⟩,
   ⟨areaIndex (1,2,8),true,(50471/500000)⟩, ⟨areaIndex (3,4,7),false,(412073/1000000)⟩, ⟨areaIndex (0,1,7),true,(31281/200000)⟩,
   ⟨areaIndex (1,7,8),true,(111881/1000000)⟩, ⟨areaIndex (2,3,8),true,(86267/500000)⟩, ⟨areaIndex (1,3,8),true,(32787/200000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 0,[441, 8, 31],⟨areaIndex (1,3,7),false,(12061/31250)⟩⟩, .regular ⟨.polynomial 32,[12, 48, 450],⟨areaIndex (1,3,4),true,(178651/500000)⟩⟩,
   .regular ⟨.polynomial 33,[12, 456, 451],⟨areaIndex (2,3,4),true,(179267/500000)⟩⟩, .regular ⟨.polynomial 34,[51, 455, 22],⟨areaIndex (2,4,5),true,(454257/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[458, 8, 447],⟨areaIndex (2,4,9),true,(357543/1000000)⟩⟩, .regular ⟨.polynomial 37,[457, 20, 44],⟨areaIndex (2,5,9),true,(383357/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[19, 452, 48],⟨areaIndex (3,5,7),true,(347283/1000000)⟩⟩, .regular ⟨.polynomial 39,[24, 450, 449],⟨areaIndex (4,5,9),true,(316051/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[62, 468, 474, 6, 7],⟨areaIndex (1,2,4),true,(22521/200000)⟩⟩, .regular ⟨.polynomial 4,[495, 465, 11, 473, 446],⟨areaIndex (1,2,3),true,(110117/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[13, 466, 40, 0, 449],⟨areaIndex (1,3,9),true,(54709/500000)⟩⟩, .regular ⟨.polynomial 41,[14, 457, 486, 52, 11],⟨areaIndex (1,3,8),true,(164013/1000000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(164013/1000000)⟩, ⟨areaIndex (1,3,9),true,(54709/500000)⟩, ⟨areaIndex (1,2,3),true,(110117/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(22521/200000)⟩, ⟨areaIndex (4,5,9),true,(316051/1000000)⟩, ⟨areaIndex (3,5,7),true,(347283/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(383357/1000000)⟩, ⟨areaIndex (2,4,9),true,(357543/1000000)⟩, ⟨areaIndex (2,4,5),true,(454257/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(179267/500000)⟩, ⟨areaIndex (1,3,4),true,(178651/500000)⟩, ⟨areaIndex (1,3,7),false,(12061/31250)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 56,[61, 22, 487, 13, 451],⟨areaIndex (3,5,8),true,(98147/1000000)⟩⟩, .regular ⟨.polynomial 7,[15, 459, 488, 27, 13],⟨areaIndex (2,3,8),true,(172689/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[494, 465, 487, 15, 35],⟨areaIndex (0,3,5),true,(119041/1000000)⟩⟩, .regular ⟨.polynomial 9,[6, 46, 475, 17, 481, 39, 456],⟨areaIndex (2,4,7),true,(33679/250000)⟩⟩,
   .regular ⟨.polynomial 65,[7, 491, 470, 19, 22, 40, 455],⟨areaIndex (1,4,8),true,(50331/500000)⟩⟩, .regular ⟨.polynomial 43,[40, 48, 469, 20, 483, 2, 456],⟨areaIndex (1,5,7),true,(127281/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[15, 490, 469, 58, 14, 49, 425],⟨areaIndex (0,4,7),true,(108209/500000)⟩⟩, .regular ⟨.polynomial 45,[11, 485, 13, 479, 14, 1, 40],⟨areaIndex (1,7,9),true,(10763/62500)⟩⟩,
   .regular ⟨.polynomial 11,[51, 474, 466, 54, 495, 4, 40],⟨areaIndex (0,7,8),true,(155657/1000000)⟩⟩, .regular ⟨.polynomial 12,[14, 475, 467, 17, 8, 5, 41],⟨areaIndex (5,7,8),true,(31953/200000)⟩⟩,
   .regular ⟨.polynomial 15,[20, 474, 472, 45, 482, 23, 43],⟨areaIndex (1,3,7),true,(205141/1000000)⟩⟩, .regular ⟨.polynomial 47,[26, 475, 8, 489, 507, 37, 459],⟨areaIndex (0,2,7),true,(100743/1000000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(100743/1000000)⟩, ⟨areaIndex (1,3,7),true,(205141/1000000)⟩, ⟨areaIndex (5,7,8),true,(31953/200000)⟩,
   ⟨areaIndex (0,7,8),true,(155657/1000000)⟩, ⟨areaIndex (1,7,9),true,(10763/62500)⟩, ⟨areaIndex (0,4,7),true,(108209/500000)⟩,
   ⟨areaIndex (1,5,7),true,(127281/1000000)⟩, ⟨areaIndex (1,4,8),true,(50331/500000)⟩, ⟨areaIndex (2,4,7),true,(33679/250000)⟩,
   ⟨areaIndex (0,3,5),true,(119041/1000000)⟩, ⟨areaIndex (2,3,8),true,(172689/1000000)⟩, ⟨areaIndex (3,5,8),true,(98147/1000000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 57,[25, 493, 9, 39, 504, 36, 463],⟨areaIndex (5,7,9),true,(2819/25000)⟩⟩, .regular ⟨.polynomial 49,[27, 467, 10, 29, 505, 470, 432],⟨areaIndex (0,8,9),true,(26693/250000)⟩⟩,
   .regular ⟨.polynomial 50,[467, 34, 3],⟨areaIndex (0,3,7),false,(518933/1000000)⟩⟩, .regular ⟨.polynomial 61,[468, 502, 15],⟨areaIndex (0,1,8),false,(311733/500000)⟩⟩,
   .regular ⟨.polynomial 58,[36, 7, 37],⟨areaIndex (0,1,8),true,(423943/1000000)⟩⟩, .regular ⟨.polynomial 59,[5, 10, 13],⟨areaIndex (0,2,4),true,(451877/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[6, 9, 46],⟨areaIndex (0,2,8),true,(385289/1000000)⟩⟩, .regular ⟨.polynomial 52,[7, 500, 46],⟨areaIndex (0,2,9),true,(371579/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[507, 11, 478],⟨areaIndex (0,3,7),true,(341657/1000000)⟩⟩, .regular ⟨.polynomial 53,[508, 7, 478],⟨areaIndex (0,3,9),true,(73193/250000)⟩⟩,
   .regular ⟨.polynomial 62,[494, 16, 53],⟨areaIndex (1,4,5),true,(447991/1000000)⟩⟩, .regular ⟨.polynomial 60,[18, 40, 478],⟨areaIndex (1,4,9),true,(188401/500000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(188401/500000)⟩, ⟨areaIndex (1,4,5),true,(447991/1000000)⟩, ⟨areaIndex (0,3,9),true,(73193/250000)⟩,
   ⟨areaIndex (0,3,7),true,(341657/1000000)⟩, ⟨areaIndex (0,2,9),true,(371579/1000000)⟩, ⟨areaIndex (0,2,8),true,(385289/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(451877/1000000)⟩, ⟨areaIndex (0,1,8),true,(423943/1000000)⟩, ⟨areaIndex (0,1,8),false,(311733/500000)⟩,
   ⟨areaIndex (0,3,7),false,(518933/1000000)⟩, ⟨areaIndex (0,8,9),true,(26693/250000)⟩, ⟨areaIndex (5,7,9),true,(2819/25000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 20,[22, 490, 485],⟨areaIndex (2,3,4),true,(358689/1000000)⟩⟩, .regular ⟨.polynomial 54,[21, 489, 56],⟨areaIndex (2,4,5),true,(227713/500000)⟩⟩,
   .regular ⟨.polynomial 22,[25, 484, 16],⟨areaIndex (3,5,7),true,(5483/15625)⟩⟩, .support 63 ⟨areaIndex (3,4,7), areaIndex (0,3,7), areaIndex (0,3,4), (1023/1000)⟩ [489, 12] ⟨areaIndex (0,3,4),true,(2148/15625)⟩,
   .regular ⟨.polynomial 23,[30],⟨areaIndex (1,2,5),true,(110117/1000000)⟩⟩, .regular ⟨.polynomial 24,[42],⟨areaIndex (3,4,5),false,(271261/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[5],⟨areaIndex (2,4,5),false,(641311/1000000)⟩⟩, .regular ⟨.polynomial 25,[5],⟨areaIndex (2,3,4),false,(272287/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[485, 21, 11, 52, 517, 9, 495],⟨areaIndex (4,5,7),true,(230749/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,0,2, true⟩,[486, 33, 520, 16, 531, 484],⟨areaIndex (0,2,8),false,(9796/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,4,5, false⟩,[487, 34, 521, 17, 519, 11, 497],⟨areaIndex (4,5,8),true,(26099/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,8, false⟩,[487, 507, 28, 55, 16, 53, 501],⟨areaIndex (2,7,8),true,(25919/200000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(25919/200000)⟩, ⟨areaIndex (4,5,8),true,(26099/200000)⟩, ⟨areaIndex (0,2,8),false,(9796/15625)⟩,
   ⟨areaIndex (4,5,7),true,(230749/1000000)⟩, ⟨areaIndex (2,3,4),false,(272287/500000)⟩, ⟨areaIndex (2,4,5),false,(641311/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(271261/1000000)⟩, ⟨areaIndex (1,2,5),true,(110117/1000000)⟩, ⟨areaIndex (0,3,4),true,(2148/15625)⟩,
   ⟨areaIndex (3,5,7),true,(5483/15625)⟩, ⟨areaIndex (2,4,5),true,(227713/500000)⟩, ⟨areaIndex (2,3,4),true,(358689/1000000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 7,2,9, false⟩,[488, 508, 29, 56, 16, 512, 43],⟨areaIndex (2,7,9),true,(35639/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,2,3, false⟩,[21, 58, 28, 57, 51, 39, 35],⟨areaIndex (2,3,7),true,(9473/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[489, 36, 525, 19, 35, 51],⟨areaIndex (3,5,8),true,(6139/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[5, 3, 30, 27, 17, 507, 496],⟨areaIndex (3,7,9),true,(67147/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,1,3, false⟩,[25, 498, 31, 527, 55, 29],⟨areaIndex (1,3,8),true,(41079/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,2,3, false⟩,[26, 499, 32, 528, 55, 3],⟨areaIndex (2,3,8),true,(86521/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[10, 503, 508, 0, 520, 31, 514],⟨areaIndex (1,7,8),true,(2243/20000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[462, 16, 507, 5, 541, 58, 539],⟨areaIndex (0,1,7),true,(78221/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[13, 11, 508, 40, 12, 14],⟨areaIndex (3,4,7),false,(40819/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,2, false⟩,[0, 501, 503, 506, 47, 48, 523],⟨areaIndex (1,2,8),true,(50683/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,9, false⟩,[1, 502, 504, 507, 47, 22, 38],⟨areaIndex (1,8,9),true,(184643/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,9, false⟩,[2, 503, 505, 508, 515, 54, 10],⟨areaIndex (2,8,9),true,(86341/500000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(86341/500000)⟩, ⟨areaIndex (1,8,9),true,(184643/1000000)⟩, ⟨areaIndex (1,2,8),true,(50683/500000)⟩,
   ⟨areaIndex (3,4,7),false,(40819/100000)⟩, ⟨areaIndex (0,1,7),true,(78221/500000)⟩, ⟨areaIndex (1,7,8),true,(2243/20000)⟩,
   ⟨areaIndex (2,3,8),true,(86521/500000)⟩, ⟨areaIndex (1,3,8),true,(41079/250000)⟩, ⟨areaIndex (3,7,9),true,(67147/500000)⟩,
   ⟨areaIndex (3,5,8),true,(6139/62500)⟩, ⟨areaIndex (2,3,7),true,(9473/40000)⟩, ⟨areaIndex (2,7,9),true,(35639/200000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 26,[5, 506],⟨areaIndex (0,1,3),true,(89/125)⟩⟩, .regular ⟨.polynomial 27,[13, 507],⟨areaIndex (0,2,3),true,(145889/200000)⟩⟩,
   .regular ⟨.polynomial 29,[14, 508],⟨areaIndex (2,3,5),true,(145889/200000)⟩⟩, .regular ⟨.polynomial 0,[504, 7, 40],⟨areaIndex (0,3,7),false,(32431/62500)⟩⟩,
   .regular ⟨.polynomial 0,[505, 8, 31],⟨areaIndex (1,3,7),false,(19119/50000)⟩⟩, .regular ⟨.polynomial 32,[12, 48, 514],⟨areaIndex (1,3,4),true,(178989/500000)⟩⟩,
   .regular ⟨.polynomial 33,[12, 520, 515],⟨areaIndex (2,3,4),true,(179521/500000)⟩⟩, .regular ⟨.polynomial 34,[51, 519, 22],⟨areaIndex (2,4,5),true,(91693/200000)⟩⟩,
   .regular ⟨.polynomial 35,[522, 8, 511],⟨areaIndex (2,4,9),true,(179341/500000)⟩⟩, .regular ⟨.polynomial 37,[521, 20, 44],⟨areaIndex (2,5,9),true,(76791/200000)⟩⟩,
   .regular ⟨.polynomial 38,[19, 516, 48],⟨areaIndex (3,5,7),true,(350989/1000000)⟩⟩, .regular ⟨.polynomial 39,[24, 514, 513],⟨areaIndex (4,5,9),true,(63299/200000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(63299/200000)⟩, ⟨areaIndex (3,5,7),true,(350989/1000000)⟩, ⟨areaIndex (2,5,9),true,(76791/200000)⟩,
   ⟨areaIndex (2,4,9),true,(179341/500000)⟩, ⟨areaIndex (2,4,5),true,(91693/200000)⟩, ⟨areaIndex (2,3,4),true,(179521/500000)⟩,
   ⟨areaIndex (1,3,4),true,(178989/500000)⟩, ⟨areaIndex (1,3,7),false,(19119/50000)⟩, ⟨areaIndex (0,3,7),false,(32431/62500)⟩,
   ⟨areaIndex (2,3,5),true,(145889/200000)⟩, ⟨areaIndex (0,2,3),true,(145889/200000)⟩, ⟨areaIndex (0,1,3),true,(89/125)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.polynomial 64,[62, 532, 538, 6, 7],⟨areaIndex (1,2,4),true,(113847/1000000)⟩⟩, .regular ⟨.polynomial 4,[559, 529, 11, 537, 510],⟨areaIndex (1,2,3),true,(27553/250000)⟩⟩,
   .regular ⟨.polynomial 6,[13, 530, 40, 0, 513],⟨areaIndex (1,3,9),true,(21903/200000)⟩⟩, .regular ⟨.polynomial 41,[14, 521, 550, 52, 11],⟨areaIndex (1,3,8),true,(20547/125000)⟩⟩,
   .regular ⟨.polynomial 56,[61, 22, 551, 13, 515],⟨areaIndex (3,5,8),true,(12293/125000)⟩⟩, .regular ⟨.polynomial 7,[15, 523, 552, 27, 13],⟨areaIndex (2,3,8),true,(173181/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[558, 529, 551, 15, 35],⟨areaIndex (0,3,5),true,(119267/1000000)⟩⟩, .regular ⟨.polynomial 9,[6, 46, 539, 17, 545, 39, 520],⟨areaIndex (2,4,7),true,(2121/15625)⟩⟩,
   .regular ⟨.polynomial 65,[7, 555, 534, 19, 22, 40, 519],⟨areaIndex (1,4,8),true,(100903/1000000)⟩⟩, .regular ⟨.polynomial 43,[40, 48, 533, 20, 547, 2, 520],⟨areaIndex (1,5,7),true,(31951/250000)⟩⟩,
   .regular ⟨.polynomial 44,[15, 554, 533, 58, 14, 49, 489],⟨areaIndex (0,4,7),true,(219843/1000000)⟩⟩, .regular ⟨.polynomial 45,[11, 549, 13, 543, 14, 1, 40],⟨areaIndex (1,7,9),true,(2704/15625)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(2704/15625)⟩, ⟨areaIndex (0,4,7),true,(219843/1000000)⟩, ⟨areaIndex (1,5,7),true,(31951/250000)⟩,
   ⟨areaIndex (1,4,8),true,(100903/1000000)⟩, ⟨areaIndex (2,4,7),true,(2121/15625)⟩, ⟨areaIndex (0,3,5),true,(119267/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(173181/1000000)⟩, ⟨areaIndex (3,5,8),true,(12293/125000)⟩, ⟨areaIndex (1,3,8),true,(20547/125000)⟩,
   ⟨areaIndex (1,3,9),true,(21903/200000)⟩, ⟨areaIndex (1,2,3),true,(27553/250000)⟩, ⟨areaIndex (1,2,4),true,(113847/1000000)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.polynomial 11,[51, 538, 530, 54, 559, 4, 40],⟨areaIndex (0,7,8),true,(79349/500000)⟩⟩, .regular ⟨.polynomial 12,[14, 539, 531, 17, 8, 5, 41],⟨areaIndex (5,7,8),true,(40687/250000)⟩⟩,
   .regular ⟨.polynomial 15,[20, 538, 536, 45, 546, 23, 43],⟨areaIndex (1,3,7),true,(205599/1000000)⟩⟩, .regular ⟨.polynomial 47,[26, 539, 8, 553, 571, 37, 523],⟨areaIndex (0,2,7),true,(25217/250000)⟩⟩,
   .regular ⟨.polynomial 57,[25, 557, 9, 39, 568, 36, 527],⟨areaIndex (5,7,9),true,(112959/1000000)⟩⟩, .regular ⟨.polynomial 49,[27, 531, 10, 29, 569, 534, 496],⟨areaIndex (0,8,9),true,(107037/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[531, 34, 3],⟨areaIndex (0,3,7),false,(259219/500000)⟩⟩, .regular ⟨.polynomial 61,[532, 566, 15],⟨areaIndex (0,1,8),false,(623103/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[4, 9, 12],⟨areaIndex (0,2,4),true,(91291/200000)⟩⟩, .regular ⟨.polynomial 18,[5, 8, 45],⟨areaIndex (0,2,8),true,(389161/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[6, 563, 45],⟨areaIndex (0,2,9),true,(372063/1000000)⟩⟩, .regular ⟨.polynomial 19,[570, 10, 541],⟨areaIndex (0,3,7),true,(172349/500000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(172349/500000)⟩, ⟨areaIndex (0,2,9),true,(372063/1000000)⟩, ⟨areaIndex (0,2,8),true,(389161/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(91291/200000)⟩, ⟨areaIndex (0,1,8),false,(623103/1000000)⟩, ⟨areaIndex (0,3,7),false,(259219/500000)⟩,
   ⟨areaIndex (0,8,9),true,(107037/1000000)⟩, ⟨areaIndex (5,7,9),true,(112959/1000000)⟩, ⟨areaIndex (0,2,7),true,(25217/250000)⟩,
   ⟨areaIndex (1,3,7),true,(205599/1000000)⟩, ⟨areaIndex (5,7,8),true,(40687/250000)⟩, ⟨areaIndex (0,7,8),true,(79349/500000)⟩] ++ state42

theorem steps43_checked : replay facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.polynomial 53,[571, 6, 541],⟨areaIndex (0,3,9),true,(293037/1000000)⟩⟩, .regular ⟨.polynomial 60,[16, 38, 540],⟨areaIndex (1,4,9),true,(189273/500000)⟩⟩,
   .regular ⟨.polynomial 20,[20, 552, 547],⟨areaIndex (2,3,4),true,(359181/1000000)⟩⟩, .regular ⟨.polynomial 54,[19, 551, 54],⟨areaIndex (2,4,5),true,(459493/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[23, 546, 14],⟨areaIndex (3,5,7),true,(88523/250000)⟩⟩, .support 63 ⟨areaIndex (3,4,7), areaIndex (0,3,7), areaIndex (0,3,4), (1023/1000)⟩ [551, 10] ⟨areaIndex (0,3,4),true,(137607/1000000)⟩,
   .regular ⟨.polynomial 23,[28],⟨areaIndex (1,2,5),true,(27553/250000)⟩⟩, .regular ⟨.polynomial 24,[40],⟨areaIndex (3,4,5),false,(54111/200000)⟩⟩,
   .regular ⟨.polynomial 25,[5],⟨areaIndex (2,4,5),false,(640819/1000000)⟩⟩, .regular ⟨.polynomial 25,[5],⟨areaIndex (2,3,4),false,(540507/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,8, false⟩,[546, 566, 23, 50, 12, 48, 560],⟨areaIndex (2,7,8),true,(32551/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,9, false⟩,[547, 567, 24, 51, 12, 571, 38],⟨areaIndex (2,7,9),true,(17849/100000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(17849/100000)⟩, ⟨areaIndex (2,7,8),true,(32551/250000)⟩, ⟨areaIndex (2,3,4),false,(540507/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(640819/1000000)⟩, ⟨areaIndex (3,4,5),false,(54111/200000)⟩, ⟨areaIndex (1,2,5),true,(27553/250000)⟩,
   ⟨areaIndex (0,3,4),true,(137607/1000000)⟩, ⟨areaIndex (3,5,7),true,(88523/250000)⟩, ⟨areaIndex (2,4,5),true,(459493/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(359181/1000000)⟩, ⟨areaIndex (1,4,9),true,(189273/500000)⟩, ⟨areaIndex (0,3,9),true,(293037/1000000)⟩] ++ state43

theorem steps44_checked : replay facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,8), 7,2,3, false⟩,[16, 53, 23, 52, 46, 34, 30],⟨areaIndex (2,3,7),true,(9499/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[548, 0, 13, 21, 582, 9, 560],⟨areaIndex (4,5,7),true,(233481/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[549, 32, 585, 16, 31, 47],⟨areaIndex (3,5,8),true,(49203/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[550, 33, 586, 17, 584, 11, 562],⟨areaIndex (4,5,8),true,(65451/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,1,3, false⟩,[21, 558, 27, 587, 51, 25],⟨areaIndex (1,3,8),true,(164603/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,2,3, false⟩,[22, 559, 28, 588, 51, 4],⟨areaIndex (2,3,8),true,(3469/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[8, 563, 568, 0, 580, 27, 574],⟨areaIndex (1,7,8),true,(112373/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[522, 14, 567, 6, 601, 54, 599],⟨areaIndex (0,1,7),true,(156469/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[11, 6, 568, 36, 10, 12],⟨areaIndex (3,4,7),false,(202441/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,2, false⟩,[0, 561, 563, 566, 43, 44, 583],⟨areaIndex (1,2,8),true,(50871/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,9, false⟩,[1, 562, 564, 567, 43, 20, 34],⟨areaIndex (1,8,9),true,(37181/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,9, false⟩,[2, 563, 565, 568, 575, 50, 11],⟨areaIndex (2,8,9),true,(86831/500000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(86831/500000)⟩, ⟨areaIndex (1,8,9),true,(37181/200000)⟩, ⟨areaIndex (1,2,8),true,(50871/500000)⟩,
   ⟨areaIndex (3,4,7),false,(202441/500000)⟩, ⟨areaIndex (0,1,7),true,(156469/1000000)⟩, ⟨areaIndex (1,7,8),true,(112373/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(3469/20000)⟩, ⟨areaIndex (1,3,8),true,(164603/1000000)⟩, ⟨areaIndex (4,5,8),true,(65451/500000)⟩,
   ⟨areaIndex (3,5,8),true,(49203/500000)⟩, ⟨areaIndex (4,5,7),true,(233481/1000000)⟩, ⟨areaIndex (2,3,7),true,(9499/40000)⟩] ++ state44

theorem steps45_checked : replay facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step :=
  [.regular ⟨.polynomial 26,[5, 566],⟨areaIndex (0,1,3),true,(712223/1000000)⟩⟩, .regular ⟨.polynomial 27,[14, 567],⟨areaIndex (0,2,3),true,(365027/500000)⟩⟩,
   .regular ⟨.polynomial 29,[15, 568],⟨areaIndex (2,3,5),true,(365027/500000)⟩⟩, .regular ⟨.polynomial 0,[564, 7, 36],⟨areaIndex (0,3,7),false,(518411/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[565, 8, 28],⟨areaIndex (1,3,7),false,(23707/62500)⟩⟩, .regular ⟨.polynomial 32,[12, 44, 574],⟨areaIndex (1,3,4),true,(179253/500000)⟩⟩,
   .regular ⟨.polynomial 34,[46, 578, 16],⟨areaIndex (2,4,5),true,(18489/40000)⟩⟩, .regular ⟨.polynomial 35,[581, 7, 570],⟨areaIndex (2,4,9),true,(179831/500000)⟩⟩,
   .regular ⟨.polynomial 37,[580, 20, 39],⟨areaIndex (2,5,9),true,(384449/1000000)⟩⟩, .regular ⟨.polynomial 38,[18, 575, 43],⟨areaIndex (3,5,7),true,(177077/500000)⟩⟩,
   .regular ⟨.polynomial 39,[18, 573, 572],⟨areaIndex (4,5,9),true,(158451/500000)⟩⟩, .regular ⟨.polynomial 64,[57, 591, 597, 5, 6],⟨areaIndex (1,2,4),true,(2873/25000)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(2873/25000)⟩, ⟨areaIndex (4,5,9),true,(158451/500000)⟩, ⟨areaIndex (3,5,7),true,(177077/500000)⟩,
   ⟨areaIndex (2,5,9),true,(384449/1000000)⟩, ⟨areaIndex (2,4,9),true,(179831/500000)⟩, ⟨areaIndex (2,4,5),true,(18489/40000)⟩,
   ⟨areaIndex (1,3,4),true,(179253/500000)⟩, ⟨areaIndex (1,3,7),false,(23707/62500)⟩, ⟨areaIndex (0,3,7),false,(518411/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(365027/500000)⟩, ⟨areaIndex (0,2,3),true,(365027/500000)⟩, ⟨areaIndex (0,1,3),true,(712223/1000000)⟩] ++ state45

theorem steps46_checked : replay facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step :=
  [.regular ⟨.polynomial 4,[618, 588, 10, 596, 569],⟨areaIndex (1,2,3),true,(110293/1000000)⟩⟩, .regular ⟨.polynomial 6,[12, 589, 36, 0, 572],⟨areaIndex (1,3,9),true,(109597/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[13, 580, 609, 47, 10],⟨areaIndex (1,3,8),true,(41163/250000)⟩⟩, .regular ⟨.polynomial 56,[56, 21, 610, 12, 574],⟨areaIndex (3,5,8),true,(19701/200000)⟩⟩,
   .regular ⟨.polynomial 7,[14, 582, 611, 27, 12],⟨areaIndex (2,3,8),true,(173569/1000000)⟩⟩, .regular ⟨.polynomial 42,[617, 588, 610, 14, 32],⟨areaIndex (0,3,5),true,(119447/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[6, 42, 598, 16, 604, 36, 579],⟨areaIndex (2,4,7),true,(34159/250000)⟩⟩, .regular ⟨.polynomial 65,[7, 614, 593, 18, 21, 37, 578],⟨areaIndex (1,4,8),true,(10111/100000)⟩⟩,
   .regular ⟨.polynomial 43,[37, 44, 592, 19, 606, 2, 579],⟨areaIndex (1,5,7),true,(25651/200000)⟩⟩, .regular ⟨.polynomial 45,[10, 607, 12, 601, 13, 0, 36],⟨areaIndex (1,7,9),true,(21721/125000)⟩⟩,
   .regular ⟨.polynomial 11,[46, 596, 588, 49, 617, 3, 36],⟨areaIndex (0,7,8),true,(40339/250000)⟩⟩, .regular ⟨.polynomial 12,[13, 597, 589, 16, 7, 4, 37],⟨areaIndex (5,7,8),true,(20671/125000)⟩⟩]

def state47 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(20671/125000)⟩, ⟨areaIndex (0,7,8),true,(40339/250000)⟩, ⟨areaIndex (1,7,9),true,(21721/125000)⟩,
   ⟨areaIndex (1,5,7),true,(25651/200000)⟩, ⟨areaIndex (1,4,8),true,(10111/100000)⟩, ⟨areaIndex (2,4,7),true,(34159/250000)⟩,
   ⟨areaIndex (0,3,5),true,(119447/1000000)⟩, ⟨areaIndex (2,3,8),true,(173569/1000000)⟩, ⟨areaIndex (3,5,8),true,(19701/200000)⟩,
   ⟨areaIndex (1,3,8),true,(41163/250000)⟩, ⟨areaIndex (1,3,9),true,(109597/1000000)⟩, ⟨areaIndex (1,2,3),true,(110293/1000000)⟩] ++ state46

theorem steps47_checked : replay facts clauses state46 steps47 = some state47 := by decide +kernel

def steps48 : List Step :=
  [.regular ⟨.polynomial 15,[18, 596, 594, 41, 604, 21, 39],⟨areaIndex (1,3,7),true,(205963/1000000)⟩⟩, .regular ⟨.polynomial 47,[24, 597, 7, 611, 629, 36, 581],⟨areaIndex (0,2,7),true,(12621/125000)⟩⟩,
   .regular ⟨.polynomial 61,[587, 621, 11],⟨areaIndex (0,1,8),false,(622827/1000000)⟩⟩, .regular ⟨.polynomial 58,[31, 4, 32],⟨areaIndex (0,1,8),true,(215099/500000)⟩⟩,
   .regular ⟨.polynomial 19,[623, 5, 594],⟨areaIndex (0,3,7),true,(86839/250000)⟩⟩, .regular ⟨.polynomial 62,[609, 8, 39],⟨areaIndex (1,4,5),true,(28421/62500)⟩⟩,
   .regular ⟨.polynomial 60,[10, 31, 593],⟨areaIndex (1,4,9),true,(76003/200000)⟩⟩, .regular ⟨.polynomial 20,[14, 605, 600],⟨areaIndex (2,3,4),true,(359569/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[13, 604, 42],⟨areaIndex (2,4,5),true,(463117/1000000)⟩⟩, .regular ⟨.polynomial 22,[17, 599, 9],⟨areaIndex (3,5,7),true,(356873/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[31],⟨areaIndex (3,4,5),false,(134973/500000)⟩⟩, .regular ⟨.polynomial 25,[3],⟨areaIndex (2,4,5),false,(640431/1000000)⟩⟩]

def state48 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(640431/1000000)⟩, ⟨areaIndex (3,4,5),false,(134973/500000)⟩, ⟨areaIndex (3,5,7),true,(356873/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(463117/1000000)⟩, ⟨areaIndex (2,3,4),true,(359569/1000000)⟩, ⟨areaIndex (1,4,9),true,(76003/200000)⟩,
   ⟨areaIndex (1,4,5),true,(28421/62500)⟩, ⟨areaIndex (0,3,7),true,(86839/250000)⟩, ⟨areaIndex (0,1,8),true,(215099/500000)⟩,
   ⟨areaIndex (0,1,8),false,(622827/1000000)⟩, ⟨areaIndex (0,2,7),true,(12621/125000)⟩, ⟨areaIndex (1,3,7),true,(205963/1000000)⟩] ++ state47

theorem steps48_checked : replay facts clauses state47 steps48 = some state48 := by decide +kernel

def steps49 : List Step :=
  [.regular ⟨.polynomial 25,[3],⟨areaIndex (2,3,4),false,(536883/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,2,3, false⟩,[10, 42, 14, 41, 35, 24, 20],⟨areaIndex (2,3,7),true,(238009/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[597, 0, 9, 12, 631, 5, 609],⟨areaIndex (4,5,7),true,(58991/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[566, 5, 611, 1, 645, 38, 643],⟨areaIndex (0,1,7),true,(39123/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[4, 1, 612, 21, 3, 5],⟨areaIndex (3,4,7),false,(401969/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,9, false⟩,[0, 605, 607, 610, 27, 10, 19],⟨areaIndex (1,8,9),true,(187007/1000000)⟩⟩]

def state49 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(187007/1000000)⟩, ⟨areaIndex (3,4,7),false,(401969/1000000)⟩, ⟨areaIndex (0,1,7),true,(39123/250000)⟩,
   ⟨areaIndex (4,5,7),true,(58991/250000)⟩, ⟨areaIndex (2,3,7),true,(238009/1000000)⟩, ⟨areaIndex (2,3,4),false,(536883/1000000)⟩] ++ state48

theorem steps49_checked : replay facts clauses state48 steps49 = some state49 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(39123/250000)⟩, ⟨areaIndex (0,1,8),true,(215099/500000)⟩, ⟨areaIndex (0,2,3),true,(365027/500000)⟩,
   ⟨areaIndex (0,3,7),true,(86839/250000)⟩, ⟨areaIndex (1,3,7),true,(205963/1000000)⟩, ⟨areaIndex (1,4,5),true,(28421/62500)⟩,
   ⟨areaIndex (1,8,9),true,(187007/1000000)⟩, ⟨areaIndex (2,4,5),false,(640431/1000000)⟩, ⟨areaIndex (2,4,9),true,(179831/500000)⟩]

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
  have hsub : exported.all (state49.contains) = true := by decide +kernel
  intro e he
  exact hb50 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmmpmpmppmStage1
