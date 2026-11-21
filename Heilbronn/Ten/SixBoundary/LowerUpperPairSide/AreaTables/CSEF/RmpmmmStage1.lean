module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage CS_EF/rmpmmm-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSEF.RmpmmmStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((2537/20000),(10071/25000)), ((36647/250000),(11471/50000)), ((275107/500000),(203591/250000)), ((317551/500000),(23423/31250)), ((36647/250000),(11471/50000)), ((312577/500000),(23423/31250)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((19891/40000),(830847/1000000)), ((2763/12500),(250707/500000)), ((343781/1000000),(134867/200000)), ((705609/1000000),(212791/250000)), ((388817/500000),(1)), ((32311/250000),(434357/1000000))]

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
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) true, Bracket.fact (5,7,8) true,
   Bracket.fact (2,4,7) false, Bracket.fact (2,4,8) false, Bracket.fact (0,2,7) true,
   Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false, Bracket.fact (1,5,7) false,
   Bracket.fact (0,2,8) true, Bracket.fact (0,4,8) false, Bracket.fact (1,4,8) false,
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true,
   Bracket.fact (1,3,7) false, Bracket.fact (3,5,8) false, Bracket.fact (0,7,9) false,
   Bracket.fact (0,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (1,8,9) false,
   Bracket.fact (3,5,7) true, Bracket.fact (5,8,9) false, Bracket.fact (1,7,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(23336733911/62500000000)⟩, ⟨areaIndex (2,3,8),false,(67196326999/125000000000)⟩, ⟨areaIndex (2,3,5),false,(23423/31250)⟩,
   ⟨areaIndex (2,3,4),false,(11754972149/15625000000)⟩, ⟨areaIndex (1,3,5),false,(23423/31250)⟩, ⟨areaIndex (1,3,4),false,(213353/250000)⟩,
   ⟨areaIndex (0,3,9),false,(155073/250000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(279/1000)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩, ⟨areaIndex (2,8,9),true,(279/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(3870027851/15625000000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(78828441109/125000000000)⟩,
   ⟨areaIndex (2,3,4),true,(347/500)⟩, ⟨areaIndex (1,4,5),true,(36647/250000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(39163266089/62500000000)⟩, ⟨areaIndex (1,3,4),true,(38529/50000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,5),true,(50136413069/250000000000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(3235131273/6250000000)⟩, ⟨areaIndex (0,2,4),true,(4845216277/12500000000)⟩,
   ⟨areaIndex (0,2,3),true,(50812170741/125000000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(36647/250000)⟩,
   ⟨areaIndex (0,1,3),true,(12584602761/62500000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (23336733911/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,8) true false
      [((1),[11]), ((-1),[2, 11]), ((-1),[3, 10]), ((1),[2, 3])] (67196326999/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (23423/31250) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (11754972149/15625000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (23423/31250) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (213353/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (155073/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (3870027851/15625000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (78828441109/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (36647/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (39163266089/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (38529/50000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,2,5) true true
      [((-1),[2, 5]), ((1),[1, 5])] (50136413069/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (3235131273/6250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (4845216277/12500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (50812170741/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (36647/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (12584602761/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (2,3,4) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (3,4,5) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨2,3,4,7,8⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨3,0,1,4,7⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨3,1,4,5,7⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨3,1,4,5,8⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨3,2,4,5,8⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨3,4,5,7,8⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨4,2,3,7,8⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .six 4 8 1 2 3 5

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .affine (2,3,4,8)

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .affine (3,4,7,8)

def clause11 : Clause := [(relation11.index facts true).getD []]

def terms12 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause12 : Clause := [(terms12.index facts).getD []]

theorem clause12_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause12).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms12 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms12,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms13 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause13 : Clause := [(terms13.index facts).getD []]

theorem clause13_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause13).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms13 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms13,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms14 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause14 : Clause := [(terms14.index facts).getD []]

theorem clause14_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause14).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms14 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms14,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation15 : Relation := .fan (1,2,3) 7

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .fan (2,3,4) 8

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .fan (3,4,7) 8

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .plucker ⟨2,1,3,4,5⟩

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .plucker ⟨4,0,2,3,5⟩

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .plucker ⟨4,1,2,3,5⟩

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 3 7 0 1 2 4

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .six 3 8 1 2 4 5

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .six 4 8 1 3 5 7

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (2,3,4,7)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (2,3,7,8)

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .fan (2,3,8) 7

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .plucker ⟨5,0,1,2,4⟩

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .plucker ⟨5,0,2,3,4⟩

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .six 1 5 0 2 3 4

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .plucker ⟨3,1,4,7,8⟩

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .six 3 8 0 2 4 5

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .six 4 8 0 2 3 5

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .affine (0,3,4,8)

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .plucker ⟨1,0,2,3,4⟩

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .six 1 7 2 3 4 5

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .affine (0,3,7,9)

def clause37 : Clause := [(relation37.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   clause12_holds S hs,
   clause13_holds S hs,
   clause14_holds S hs,
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[3, 19, 17],⟨areaIndex (3,4,7),false,(566319/1000000)⟩⟩, .regular ⟨.polynomial 1,[1, 11, 9],⟨areaIndex (3,4,8),false,(46847/250000)⟩⟩,
   .regular ⟨.polynomial 2,[23, 17, 21, 18, 3],⟨areaIndex (2,4,7),true,(136151/1000000)⟩⟩, .regular ⟨.polynomial 3,[39, 15, 34, 26, 8],⟨areaIndex (0,3,7),true,(61117/500000)⟩⟩,
   .regular ⟨.polynomial 4,[28, 16, 27, 17, 9],⟨areaIndex (3,5,7),true,(235257/1000000)⟩⟩, .regular ⟨.polynomial 5,[30, 15, 29, 16, 5],⟨areaIndex (1,3,8),true,(347999/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[27, 16, 26, 17, 6],⟨areaIndex (2,3,8),true,(164963/500000)⟩⟩, .regular ⟨.polynomial 7,[19, 17, 18, 2, 7],⟨areaIndex (3,7,8),true,(64043/500000)⟩⟩,
   .regular ⟨.polynomial 8,[29, 15, 5, 19, 7],⟨areaIndex (2,4,8),true,(68163/500000)⟩⟩, .regular ⟨.polynomial 9,[37, 17, 33, 0, 36, 20, 11],⟨areaIndex (1,4,8),true,(173469/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[13, 1, 21],⟨areaIndex (2,3,8),false,(522993/1000000)⟩⟩, .regular ⟨.polynomial 11,[22, 3, 18],⟨areaIndex (3,4,7),true,(157043/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(157043/500000)⟩, ⟨areaIndex (2,3,8),false,(522993/1000000)⟩, ⟨areaIndex (1,4,8),true,(173469/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(68163/500000)⟩, ⟨areaIndex (3,7,8),true,(64043/500000)⟩, ⟨areaIndex (2,3,8),true,(164963/500000)⟩,
   ⟨areaIndex (1,3,8),true,(347999/1000000)⟩, ⟨areaIndex (3,5,7),true,(235257/1000000)⟩, ⟨areaIndex (0,3,7),true,(61117/500000)⟩,
   ⟨areaIndex (2,4,7),true,(136151/1000000)⟩, ⟨areaIndex (3,4,8),false,(46847/250000)⟩, ⟨areaIndex (3,4,7),false,(566319/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[40],⟨areaIndex (1,2,5),true,(279/1000)⟩⟩, .regular ⟨.polynomial 13,[26],⟨areaIndex (2,3,5),false,(721/1000)⟩⟩,
   .regular ⟨.polynomial 13,[34],⟨areaIndex (3,4,5),false,(369373/1000000)⟩⟩, .regular ⟨.polynomial 14,[36],⟨areaIndex (2,4,5),false,(153/500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[22, 25, 45, 12, 53, 44, 42],⟨areaIndex (1,2,7),true,(60443/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,3,7, true⟩,[22, 28, 7, 11, 40, 5],⟨areaIndex (3,7,8),true,(13821/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[21, 29, 9, 11, 5, 42, 40],⟨areaIndex (1,5,8),true,(12497/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[8, 1, 34, 38, 6, 43, 0],⟨areaIndex (1,5,7),true,(1623/5000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,2,4, true⟩,[9, 2, 35, 39, 41, 11],⟨areaIndex (2,4,7),true,(2953/20000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,3,4, true⟩,[10, 3, 36, 40, 24, 19],⟨areaIndex (3,4,7),false,(259041/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,3,5, true⟩,[11, 4, 37, 41, 8, 32],⟨areaIndex (3,5,7),false,(448043/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, false⟩,[8, 31, 33, 34, 44, 43],⟨areaIndex (2,3,8),true,(41689/125000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(41689/125000)⟩, ⟨areaIndex (3,5,7),false,(448043/1000000)⟩, ⟨areaIndex (3,4,7),false,(259041/500000)⟩,
   ⟨areaIndex (2,4,7),true,(2953/20000)⟩, ⟨areaIndex (1,5,7),true,(1623/5000)⟩, ⟨areaIndex (1,5,8),true,(12497/50000)⟩,
   ⟨areaIndex (3,7,8),true,(13821/100000)⟩, ⟨areaIndex (1,2,7),true,(60443/500000)⟩, ⟨areaIndex (2,4,5),false,(153/500)⟩,
   ⟨areaIndex (3,4,5),false,(369373/1000000)⟩, ⟨areaIndex (2,3,5),false,(721/1000)⟩, ⟨areaIndex (1,2,5),true,(279/1000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,3,7, true⟩,[9, 32, 34, 35, 12, 19],⟨areaIndex (3,7,8),true,(17289/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,4, true⟩,[3, 32, 0, 36, 46, 4],⟨areaIndex (2,4,8),true,(151083/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[9, 49, 45],⟨areaIndex (1,2,3),true,(153443/500000)⟩⟩, .regular ⟨.polynomial 0,[30, 46, 6],⟨areaIndex (3,4,7),false,(511669/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[31, 2, 39],⟨areaIndex (2,3,8),false,(127059/250000)⟩⟩, .regular ⟨.polynomial 17,[40, 4, 36],⟨areaIndex (3,4,7),true,(40539/125000)⟩⟩,
   .regular ⟨.polynomial 18,[3, 48, 17, 51, 16],⟨areaIndex (1,2,4),true,(14959/40000)⟩⟩, .regular ⟨.polynomial 2,[52, 46, 50, 5, 2],⟨areaIndex (2,4,7),true,(77319/500000)⟩⟩,
   .regular ⟨.polynomial 4,[56, 2, 55, 45, 37],⟨areaIndex (3,5,7),true,(268527/1000000)⟩⟩, .regular ⟨.polynomial 7,[3, 43, 44, 0, 18],⟨areaIndex (3,7,8),true,(149263/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[66, 47, 64, 55, 18],⟨areaIndex (0,3,4),true,(564337/1000000)⟩⟩, .regular ⟨.polynomial 20,[40, 19, 57, 56, 48],⟨areaIndex (1,2,4),false,(57137/100000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,2,4),false,(57137/100000)⟩, ⟨areaIndex (0,3,4),true,(564337/1000000)⟩, ⟨areaIndex (3,7,8),true,(149263/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(268527/1000000)⟩, ⟨areaIndex (2,4,7),true,(77319/500000)⟩, ⟨areaIndex (1,2,4),true,(14959/40000)⟩,
   ⟨areaIndex (3,4,7),true,(40539/125000)⟩, ⟨areaIndex (2,3,8),false,(127059/250000)⟩, ⟨areaIndex (3,4,7),false,(511669/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(153443/500000)⟩, ⟨areaIndex (2,4,8),true,(151083/1000000)⟩, ⟨areaIndex (3,7,8),true,(17289/125000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 8,[57, 43, 4, 47, 8],⟨areaIndex (2,4,8),true,(77123/500000)⟩⟩, .regular ⟨.polynomial 21,[74, 7, 69, 60, 72, 56, 1],⟨areaIndex (0,3,7),true,(69869/500000)⟩⟩,
   .regular ⟨.polynomial 22,[7, 48, 60, 14, 25, 49, 22],⟨areaIndex (1,3,8),true,(17911/50000)⟩⟩, .regular ⟨.polynomial 23,[63, 46, 19, 50, 62, 47, 16],⟨areaIndex (1,4,8),true,(108373/500000)⟩⟩,
   .regular ⟨.polynomial 24,[43, 59, 8],⟨areaIndex (3,4,7),false,(504681/1000000)⟩⟩, .regular ⟨.polynomial 10,[44, 4, 52],⟨areaIndex (2,3,8),false,(505073/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[61, 57, 8],⟨areaIndex (2,3,8),true,(335263/1000000)⟩⟩, .regular ⟨.polynomial 11,[54, 9, 50],⟨areaIndex (3,4,7),true,(335263/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[17],⟨areaIndex (1,2,5),true,(153443/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[51, 54, 74, 7, 82, 18, 71],⟨areaIndex (1,2,7),true,(125067/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,3,7, true⟩,[51, 57, 6, 7, 69, 2],⟨areaIndex (3,7,8),true,(150861/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[50, 58, 10, 4, 2, 71, 69],⟨areaIndex (1,5,8),true,(264821/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(264821/1000000)⟩, ⟨areaIndex (3,7,8),true,(150861/1000000)⟩, ⟨areaIndex (1,2,7),true,(125067/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(153443/500000)⟩, ⟨areaIndex (3,4,7),true,(335263/1000000)⟩, ⟨areaIndex (2,3,8),true,(335263/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(505073/1000000)⟩, ⟨areaIndex (3,4,7),false,(504681/1000000)⟩, ⟨areaIndex (1,4,8),true,(108373/500000)⟩,
   ⟨areaIndex (1,3,8),true,(17911/50000)⟩, ⟨areaIndex (0,3,7),true,(69869/500000)⟩, ⟨areaIndex (2,4,8),true,(77123/500000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[6, 1, 63, 67, 3, 72, 0],⟨areaIndex (1,5,7),true,(172001/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,2,4, true⟩,[7, 2, 64, 68, 70, 12],⟨areaIndex (2,4,7),true,(156189/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,3,5, true⟩,[8, 3, 65, 69, 36, 60],⟨areaIndex (3,5,7),false,(219179/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,3,7, true⟩,[36, 59, 61, 62, 7, 18],⟨areaIndex (3,7,8),true,(152021/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,5, true⟩,[11, 59, 0, 63, 76, 74, 3],⟨areaIndex (1,5,8),true,(135711/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,4, true⟩,[12, 60, 1, 64, 74, 3],⟨areaIndex (2,4,8),true,(39167/250000)⟩⟩,
   .regular ⟨.polynomial 15,[8, 77, 73],⟨areaIndex (1,2,3),true,(311067/1000000)⟩⟩, .regular ⟨.polynomial 0,[58, 74, 5],⟨areaIndex (3,4,7),false,(50313/100000)⟩⟩,
   .regular ⟨.polynomial 16,[59, 2, 67],⟨areaIndex (2,3,8),false,(502651/1000000)⟩⟩, .regular ⟨.polynomial 26,[76, 72, 5],⟨areaIndex (2,3,8),true,(338021/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[69, 6, 65],⟨areaIndex (3,4,7),true,(338021/1000000)⟩⟩, .regular ⟨.polynomial 18,[4, 77, 14, 80, 45],⟨areaIndex (1,2,4),true,(402253/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(402253/1000000)⟩, ⟨areaIndex (3,4,7),true,(338021/1000000)⟩, ⟨areaIndex (2,3,8),true,(338021/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(502651/1000000)⟩, ⟨areaIndex (3,4,7),false,(50313/100000)⟩, ⟨areaIndex (1,2,3),true,(311067/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(39167/250000)⟩, ⟨areaIndex (1,5,8),true,(135711/500000)⟩, ⟨areaIndex (3,7,8),true,(152021/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(219179/500000)⟩, ⟨areaIndex (2,4,7),true,(156189/1000000)⟩, ⟨areaIndex (1,5,7),true,(172001/500000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 2,[81, 75, 79, 6, 3],⟨areaIndex (2,4,7),true,(157389/1000000)⟩⟩, .regular ⟨.polynomial 4,[85, 2, 84, 74, 66],⟨areaIndex (3,5,7),true,(278593/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[3, 72, 73, 0, 47],⟨areaIndex (3,7,8),true,(155249/1000000)⟩⟩, .regular ⟨.polynomial 20,[3, 76, 85, 84, 68],⟨areaIndex (2,4,5),true,(31339/125000)⟩⟩,
   .regular ⟨.polynomial 20,[69, 48, 4, 77, 85],⟨areaIndex (1,4,5),false,(13411/62500)⟩⟩, .regular ⟨.polynomial 8,[86, 72, 4, 76, 9],⟨areaIndex (2,4,8),true,(157373/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[100, 2, 96, 21, 1],⟨areaIndex (0,2,5),true,(24167/100000)⟩⟩, .regular ⟨.polynomial 28,[0, 80, 97, 87, 51],⟨areaIndex (0,3,5),true,(412007/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[101, 90, 89, 102, 33, 23, 72],⟨areaIndex (0,2,4),true,(396667/1000000)⟩⟩, .regular ⟨.polynomial 21,[106, 10, 0, 92, 104, 88, 33],⟨areaIndex (0,3,7),true,(71721/500000)⟩⟩,
   .regular ⟨.polynomial 22,[10, 80, 92, 12, 25, 81, 54],⟨areaIndex (1,3,8),true,(7549/20000)⟩⟩, .regular ⟨.polynomial 23,[95, 78, 22, 82, 94, 79, 20],⟨areaIndex (1,4,8),true,(225651/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(225651/1000000)⟩, ⟨areaIndex (1,3,8),true,(7549/20000)⟩, ⟨areaIndex (0,3,7),true,(71721/500000)⟩,
   ⟨areaIndex (0,2,4),true,(396667/1000000)⟩, ⟨areaIndex (0,3,5),true,(412007/1000000)⟩, ⟨areaIndex (0,2,5),true,(24167/100000)⟩,
   ⟨areaIndex (2,4,8),true,(157373/1000000)⟩, ⟨areaIndex (1,4,5),false,(13411/62500)⟩, ⟨areaIndex (2,4,5),true,(31339/125000)⟩,
   ⟨areaIndex (3,7,8),true,(155249/1000000)⟩, ⟨areaIndex (3,5,7),true,(278593/1000000)⟩, ⟨areaIndex (2,4,7),true,(157389/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 25,[91, 87, 9],⟨areaIndex (2,3,8),true,(341249/1000000)⟩⟩, .regular ⟨.polynomial 11,[84, 10, 80],⟨areaIndex (3,4,7),true,(341249/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[19],⟨areaIndex (1,2,5),true,(311067/1000000)⟩⟩, .regular ⟨.polynomial 14,[11],⟨areaIndex (2,3,4),false,(93661/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[82, 85, 105, 6, 113, 21, 102],⟨areaIndex (1,2,7),true,(62847/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,3,7, true⟩,[82, 88, 5, 6, 100, 3],⟨areaIndex (3,7,8),true,(161063/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[2, 4, 17, 97, 2],⟨areaIndex (3,4,7),false,(498899/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[3, 90, 13, 6, 3],⟨areaIndex (2,3,8),false,(99783/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[0, 2, 95, 99, 5, 104, 27],⟨areaIndex (1,5,7),true,(350429/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,2,4, true⟩,[1, 3, 96, 100, 102, 15],⟨areaIndex (2,4,7),true,(158699/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,3,5, true⟩,[2, 4, 97, 101, 68, 92],⟨areaIndex (3,5,7),false,(43487/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,5, true⟩,[4, 90, 5, 94, 107, 105, 2],⟨areaIndex (1,5,8),true,(274067/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(274067/1000000)⟩, ⟨areaIndex (3,5,7),false,(43487/100000)⟩, ⟨areaIndex (2,4,7),true,(158699/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(350429/1000000)⟩, ⟨areaIndex (2,3,8),false,(99783/200000)⟩, ⟨areaIndex (3,4,7),false,(498899/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(161063/1000000)⟩, ⟨areaIndex (1,2,7),true,(62847/500000)⟩, ⟨areaIndex (2,3,4),false,(93661/125000)⟩,
   ⟨areaIndex (1,2,5),true,(311067/1000000)⟩, ⟨areaIndex (3,4,7),true,(341249/1000000)⟩, ⟨areaIndex (2,3,8),true,(341249/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,7), 8,2,4, true⟩,[5, 91, 6, 95, 105, 2],⟨areaIndex (2,4,8),true,(19869/125000)⟩⟩, .regular ⟨.polynomial 15,[8, 108, 104],⟨areaIndex (1,2,3),true,(155847/500000)⟩⟩,
   .regular ⟨.polynomial 0,[10, 105, 4],⟨areaIndex (3,4,7),false,(497589/1000000)⟩⟩, .regular ⟨.polynomial 16,[11, 2, 98],⟨areaIndex (2,3,8),false,(62167/125000)⟩⟩,
   .regular ⟨.polynomial 26,[107, 103, 10],⟨areaIndex (2,3,8),true,(347063/1000000)⟩⟩, .regular ⟨.polynomial 17,[100, 11, 96],⟨areaIndex (3,4,7),true,(347063/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[4, 26, 15, 111, 76],⟨areaIndex (1,2,4),true,(203901/500000)⟩⟩, .regular ⟨.polynomial 2,[112, 106, 110, 6, 3],⟨areaIndex (2,4,7),true,(79749/500000)⟩⟩,
   .regular ⟨.polynomial 30,[115, 103, 21, 2, 97],⟨areaIndex (3,7,8),true,(81817/500000)⟩⟩, .regular ⟨.polynomial 19,[24, 106, 123, 114, 77],⟨areaIndex (0,3,4),true,(143147/250000)⟩⟩,
   .regular ⟨.polynomial 20,[3, 107, 116, 115, 99],⟨areaIndex (2,4,5),true,(126263/500000)⟩⟩, .regular ⟨.polynomial 8,[116, 102, 3, 106, 8],⟨areaIndex (2,4,8),true,(159519/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(159519/1000000)⟩, ⟨areaIndex (2,4,5),true,(126263/500000)⟩, ⟨areaIndex (0,3,4),true,(143147/250000)⟩,
   ⟨areaIndex (3,7,8),true,(81817/500000)⟩, ⟨areaIndex (2,4,7),true,(79749/500000)⟩, ⟨areaIndex (1,2,4),true,(203901/500000)⟩,
   ⟨areaIndex (3,4,7),true,(347063/1000000)⟩, ⟨areaIndex (2,3,8),true,(347063/1000000)⟩, ⟨areaIndex (2,3,8),false,(62167/125000)⟩,
   ⟨areaIndex (3,4,7),false,(497589/1000000)⟩, ⟨areaIndex (1,2,3),true,(155847/500000)⟩, ⟨areaIndex (2,4,8),true,(19869/125000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 31,[130, 116, 28, 21, 100],⟨areaIndex (0,2,5),true,(124617/500000)⟩⟩, .regular ⟨.polynomial 28,[0, 110, 127, 117, 81],⟨areaIndex (0,3,5),true,(52363/125000)⟩⟩,
   .regular ⟨.polynomial 29,[131, 120, 119, 132, 4, 23, 102],⟨areaIndex (0,2,4),true,(403239/1000000)⟩⟩, .regular ⟨.polynomial 21,[136, 9, 0, 122, 134, 118, 63],⟨areaIndex (0,3,7),true,(145983/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[1, 110, 130, 11, 3, 111, 84],⟨areaIndex (0,3,8),true,(15189/50000)⟩⟩, .regular ⟨.polynomial 22,[10, 111, 123, 12, 26, 112, 85],⟨areaIndex (1,3,8),true,(192369/500000)⟩⟩,
   .regular ⟨.polynomial 33,[135, 110, 4, 6, 5, 113, 88],⟨areaIndex (0,4,8),true,(88631/500000)⟩⟩, .regular ⟨.polynomial 23,[127, 110, 22, 114, 126, 111, 20],⟨areaIndex (1,4,8),true,(45767/200000)⟩⟩,
   .regular ⟨.polynomial 34,[3, 1, 115],⟨areaIndex (0,3,4),true,(287021/500000)⟩⟩, .regular ⟨.polynomial 25,[124, 120, 12],⟨areaIndex (2,3,8),true,(174817/500000)⟩⟩,
   .regular ⟨.polynomial 11,[117, 13, 113],⟨areaIndex (3,4,7),true,(174817/500000)⟩⟩, .regular ⟨.polynomial 12,[21],⟨areaIndex (1,2,5),true,(155847/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(155847/500000)⟩, ⟨areaIndex (3,4,7),true,(174817/500000)⟩, ⟨areaIndex (2,3,8),true,(174817/500000)⟩,
   ⟨areaIndex (0,3,4),true,(287021/500000)⟩, ⟨areaIndex (1,4,8),true,(45767/200000)⟩, ⟨areaIndex (0,4,8),true,(88631/500000)⟩,
   ⟨areaIndex (1,3,8),true,(192369/500000)⟩, ⟨areaIndex (0,3,8),true,(15189/50000)⟩, ⟨areaIndex (0,3,7),true,(145983/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(403239/1000000)⟩, ⟨areaIndex (0,3,5),true,(52363/125000)⟩, ⟨areaIndex (0,2,5),true,(124617/500000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 14,[13],⟨areaIndex (2,3,4),false,(373737/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[115, 118, 138, 9, 146, 23, 135],⟨areaIndex (1,2,7),true,(31447/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,3,7, true⟩,[115, 121, 6, 8, 133, 3],⟨areaIndex (3,7,8),true,(167757/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[2, 4, 19, 130, 2],⟨areaIndex (3,4,7),false,(7734/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[3, 123, 16, 6, 3],⟨areaIndex (2,3,8),false,(98991/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[0, 2, 128, 132, 5, 137, 29],⟨areaIndex (1,5,7),true,(353061/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,2,4, true⟩,[1, 3, 129, 133, 135, 18],⟨areaIndex (2,4,7),true,(40093/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,3,5, true⟩,[2, 4, 130, 134, 101, 125],⟨areaIndex (3,5,7),false,(21629/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,5, true⟩,[4, 123, 5, 127, 140, 138, 2],⟨areaIndex (1,5,8),true,(68893/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,4, true⟩,[5, 124, 6, 128, 138, 2],⟨areaIndex (2,4,8),true,(80263/500000)⟩⟩,
   .regular ⟨.polynomial 15,[8, 141, 137],⟨areaIndex (1,2,3),true,(77947/250000)⟩⟩, .regular ⟨.polynomial 0,[10, 138, 4],⟨areaIndex (3,4,7),false,(247051/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(247051/500000)⟩, ⟨areaIndex (1,2,3),true,(77947/250000)⟩, ⟨areaIndex (2,4,8),true,(80263/500000)⟩,
   ⟨areaIndex (1,5,8),true,(68893/250000)⟩, ⟨areaIndex (3,5,7),false,(21629/50000)⟩, ⟨areaIndex (2,4,7),true,(40093/250000)⟩,
   ⟨areaIndex (1,5,7),true,(353061/1000000)⟩, ⟨areaIndex (2,3,8),false,(98991/200000)⟩, ⟨areaIndex (3,4,7),false,(7734/15625)⟩,
   ⟨areaIndex (3,7,8),true,(167757/1000000)⟩, ⟨areaIndex (1,2,7),true,(31447/250000)⟩, ⟨areaIndex (2,3,4),false,(373737/500000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 16,[11, 2, 131],⟨areaIndex (2,3,8),false,(123487/250000)⟩⟩, .regular ⟨.polynomial 26,[140, 136, 10],⟨areaIndex (2,3,8),true,(353757/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[133, 11, 129],⟨areaIndex (3,4,7),true,(353757/1000000)⟩⟩, .regular ⟨.polynomial 35,[160, 148, 158, 4, 87],⟨areaIndex (0,1,3),true,(41083/200000)⟩⟩,
   .regular ⟨.polynomial 18,[5, 29, 16, 145, 110],⟨areaIndex (1,2,4),true,(409223/1000000)⟩⟩, .regular ⟨.polynomial 2,[146, 140, 144, 7, 4],⟨areaIndex (2,4,7),true,(160889/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[2, 3, 21, 149, 131],⟨areaIndex (0,3,7),true,(18463/125000)⟩⟩, .regular ⟨.polynomial 30,[150, 138, 25, 4, 132],⟨areaIndex (3,7,8),true,(10601/62500)⟩⟩,
   .regular ⟨.polynomial 19,[29, 141, 158, 149, 112],⟨areaIndex (0,3,4),true,(28929/50000)⟩⟩, .regular ⟨.polynomial 20,[4, 142, 151, 150, 134],⟨areaIndex (2,4,5),true,(25299/100000)⟩⟩,
   .regular ⟨.polynomial 8,[151, 137, 4, 141, 10],⟨areaIndex (2,4,8),true,(160907/1000000)⟩⟩, .regular ⟨.polynomial 31,[165, 151, 33, 23, 135],⟨areaIndex (0,2,5),true,(252447/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(252447/1000000)⟩, ⟨areaIndex (2,4,8),true,(160907/1000000)⟩, ⟨areaIndex (2,4,5),true,(25299/100000)⟩,
   ⟨areaIndex (0,3,4),true,(28929/50000)⟩, ⟨areaIndex (3,7,8),true,(10601/62500)⟩, ⟨areaIndex (0,3,7),true,(18463/125000)⟩,
   ⟨areaIndex (2,4,7),true,(160889/1000000)⟩, ⟨areaIndex (1,2,4),true,(409223/1000000)⟩, ⟨areaIndex (0,1,3),true,(41083/200000)⟩,
   ⟨areaIndex (3,4,7),true,(353757/1000000)⟩, ⟨areaIndex (2,3,8),true,(353757/1000000)⟩, ⟨areaIndex (2,3,8),false,(123487/250000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 28,[0, 145, 162, 152, 116],⟨areaIndex (0,3,5),true,(421833/1000000)⟩⟩, .regular ⟨.polynomial 29,[166, 155, 154, 167, 4, 25, 137],⟨areaIndex (0,2,4),true,(40621/100000)⟩⟩,
   .regular ⟨.polynomial 32,[0, 144, 164, 12, 2, 145, 118],⟨areaIndex (0,3,8),true,(153847/500000)⟩⟩, .regular ⟨.polynomial 22,[10, 145, 157, 13, 27, 146, 119],⟨areaIndex (1,3,8),true,(48571/125000)⟩⟩,
   .regular ⟨.polynomial 33,[169, 144, 3, 5, 4, 147, 122],⟨areaIndex (0,4,8),true,(2799/15625)⟩⟩, .regular ⟨.polynomial 23,[161, 144, 23, 148, 160, 145, 21],⟨areaIndex (1,4,8),true,(230613/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[3, 1, 149],⟨areaIndex (0,3,4),true,(57983/100000)⟩⟩, .regular ⟨.polynomial 25,[158, 154, 11],⟨areaIndex (2,3,8),true,(11113/31250)⟩⟩,
   .regular ⟨.polynomial 11,[151, 12, 147],⟨areaIndex (3,4,7),true,(11113/31250)⟩⟩, .regular ⟨.polynomial 12,[22],⟨areaIndex (1,2,5),true,(77947/250000)⟩⟩,
   .regular ⟨.polynomial 14,[12],⟨areaIndex (2,3,4),false,(74701/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[149, 152, 172, 16, 180, 24, 169],⟨areaIndex (1,2,7),true,(62901/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(62901/500000)⟩, ⟨areaIndex (2,3,4),false,(74701/100000)⟩, ⟨areaIndex (1,2,5),true,(77947/250000)⟩,
   ⟨areaIndex (3,4,7),true,(11113/31250)⟩, ⟨areaIndex (2,3,8),true,(11113/31250)⟩, ⟨areaIndex (0,3,4),true,(57983/100000)⟩,
   ⟨areaIndex (1,4,8),true,(230613/1000000)⟩, ⟨areaIndex (0,4,8),true,(2799/15625)⟩, ⟨areaIndex (1,3,8),true,(48571/125000)⟩,
   ⟨areaIndex (0,3,8),true,(153847/500000)⟩, ⟨areaIndex (0,2,4),true,(40621/100000)⟩, ⟨areaIndex (0,3,5),true,(421833/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 8,3,7, true⟩,[149, 155, 6, 8, 167, 3],⟨areaIndex (3,7,8),true,(3441/20000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[2, 4, 19, 164, 2],⟨areaIndex (3,4,7),false,(493121/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[3, 157, 15, 6, 3],⟨areaIndex (2,3,8),false,(493103/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[0, 2, 162, 166, 5, 171, 30],⟨areaIndex (1,5,7),true,(177207/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,2,4, true⟩,[1, 3, 163, 167, 169, 17],⟨areaIndex (2,4,7),true,(40309/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,3,5, true⟩,[2, 4, 164, 168, 135, 159],⟨areaIndex (3,5,7),false,(431497/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,5, true⟩,[4, 157, 5, 161, 174, 172, 2],⟨areaIndex (1,5,8),true,(34539/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,4, true⟩,[5, 158, 6, 162, 172, 2],⟨areaIndex (2,4,8),true,(40323/250000)⟩⟩,
   .regular ⟨.polynomial 15,[8, 175, 171],⟨areaIndex (1,2,3),true,(155901/500000)⟩⟩, .regular ⟨.polynomial 0,[10, 172, 4],⟨areaIndex (3,4,7),false,(246387/500000)⟩⟩,
   .regular ⟨.polynomial 16,[11, 2, 165],⟨areaIndex (2,3,8),false,(246359/500000)⟩⟩, .regular ⟨.polynomial 26,[174, 170, 10],⟨areaIndex (2,3,8),true,(7161/20000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(7161/20000)⟩, ⟨areaIndex (2,3,8),false,(246359/500000)⟩, ⟨areaIndex (3,4,7),false,(246387/500000)⟩,
   ⟨areaIndex (1,2,3),true,(155901/500000)⟩, ⟨areaIndex (2,4,8),true,(40323/250000)⟩, ⟨areaIndex (1,5,8),true,(34539/125000)⟩,
   ⟨areaIndex (3,5,7),false,(431497/1000000)⟩, ⟨areaIndex (2,4,7),true,(40309/250000)⟩, ⟨areaIndex (1,5,7),true,(177207/500000)⟩,
   ⟨areaIndex (2,3,8),false,(493103/1000000)⟩, ⟨areaIndex (3,4,7),false,(493121/1000000)⟩, ⟨areaIndex (3,7,8),true,(3441/20000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 17,[167, 11, 163],⟨areaIndex (3,4,7),true,(7161/20000)⟩⟩, .regular ⟨.polynomial 35,[194, 182, 192, 4, 121],⟨areaIndex (0,1,3),true,(205419/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[5, 28, 16, 179, 144],⟨areaIndex (1,2,4),true,(409519/1000000)⟩⟩, .regular ⟨.polynomial 2,[180, 174, 178, 7, 4],⟨areaIndex (2,4,7),true,(32287/200000)⟩⟩,
   .regular ⟨.polynomial 3,[2, 3, 21, 183, 165],⟨areaIndex (0,3,7),true,(14937/100000)⟩⟩, .regular ⟨.polynomial 30,[184, 172, 25, 4, 166],⟨areaIndex (3,7,8),true,(86579/500000)⟩⟩,
   .regular ⟨.polynomial 19,[28, 175, 192, 183, 146],⟨areaIndex (0,3,4),true,(581289/1000000)⟩⟩, .regular ⟨.polynomial 20,[4, 176, 185, 184, 168],⟨areaIndex (2,4,5),true,(253087/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[185, 171, 4, 175, 10],⟨areaIndex (2,4,8),true,(40361/250000)⟩⟩, .regular ⟨.polynomial 31,[199, 185, 32, 23, 169],⟨areaIndex (0,2,5),true,(126859/500000)⟩⟩,
   .regular ⟨.polynomial 28,[0, 179, 196, 186, 150],⟨areaIndex (0,3,5),true,(26437/62500)⟩⟩, .regular ⟨.polynomial 29,[200, 189, 188, 201, 4, 25, 171],⟨areaIndex (0,2,4),true,(40741/100000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(40741/100000)⟩, ⟨areaIndex (0,3,5),true,(26437/62500)⟩, ⟨areaIndex (0,2,5),true,(126859/500000)⟩,
   ⟨areaIndex (2,4,8),true,(40361/250000)⟩, ⟨areaIndex (2,4,5),true,(253087/1000000)⟩, ⟨areaIndex (0,3,4),true,(581289/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(86579/500000)⟩, ⟨areaIndex (0,3,7),true,(14937/100000)⟩, ⟨areaIndex (2,4,7),true,(32287/200000)⟩,
   ⟨areaIndex (1,2,4),true,(409519/1000000)⟩, ⟨areaIndex (0,1,3),true,(205419/1000000)⟩, ⟨areaIndex (3,4,7),true,(7161/20000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 32,[0, 178, 198, 12, 2, 179, 152],⟨areaIndex (0,3,8),true,(1239/4000)⟩⟩, .regular ⟨.polynomial 22,[10, 179, 191, 13, 27, 180, 153],⟨areaIndex (1,3,8),true,(390743/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[203, 178, 3, 5, 4, 181, 156],⟨areaIndex (0,4,8),true,(89937/500000)⟩⟩, .regular ⟨.polynomial 23,[195, 178, 23, 182, 194, 179, 21],⟨areaIndex (1,4,8),true,(231483/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[3, 1, 183],⟨areaIndex (0,3,4),true,(18207/31250)⟩⟩, .regular ⟨.polynomial 25,[192, 188, 11],⟨areaIndex (2,3,8),true,(179579/500000)⟩⟩,
   .regular ⟨.polynomial 11,[185, 12, 181],⟨areaIndex (3,4,7),true,(179579/500000)⟩⟩, .regular ⟨.polynomial 12,[22],⟨areaIndex (1,2,5),true,(155901/500000)⟩⟩,
   .regular ⟨.polynomial 14,[12],⟨areaIndex (2,3,4),false,(746913/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[183, 186, 206, 16, 214, 24, 203],⟨areaIndex (1,2,7),true,(31451/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,3,7, true⟩,[183, 189, 6, 8, 201, 3],⟨areaIndex (3,7,8),true,(87289/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[2, 4, 19, 198, 2],⟨areaIndex (3,4,7),false,(246239/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(246239/500000)⟩, ⟨areaIndex (3,7,8),true,(87289/500000)⟩, ⟨areaIndex (1,2,7),true,(31451/250000)⟩,
   ⟨areaIndex (2,3,4),false,(746913/1000000)⟩, ⟨areaIndex (1,2,5),true,(155901/500000)⟩, ⟨areaIndex (3,4,7),true,(179579/500000)⟩,
   ⟨areaIndex (2,3,8),true,(179579/500000)⟩, ⟨areaIndex (0,3,4),true,(18207/31250)⟩, ⟨areaIndex (1,4,8),true,(231483/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(89937/500000)⟩, ⟨areaIndex (1,3,8),true,(390743/1000000)⟩, ⟨areaIndex (0,3,8),true,(1239/4000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[3, 191, 15, 6, 3],⟨areaIndex (2,3,8),false,(492469/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[0, 2, 196, 200, 5, 205, 30],⟨areaIndex (1,5,7),true,(71009/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,2,4, true⟩,[1, 3, 197, 201, 203, 17],⟨areaIndex (2,4,7),true,(32309/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,3,5, true⟩,[2, 4, 198, 202, 169, 193],⟨areaIndex (3,5,7),false,(107781/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,5, true⟩,[4, 191, 5, 195, 208, 206, 2],⟨areaIndex (1,5,8),true,(276601/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,4, true⟩,[5, 192, 6, 196, 206, 2],⟨areaIndex (2,4,8),true,(161561/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[8, 209, 205],⟨areaIndex (1,2,3),true,(77951/250000)⟩⟩, .regular ⟨.polynomial 0,[10, 206, 4],⟨areaIndex (3,4,7),false,(30773/62500)⟩⟩,
   .regular ⟨.polynomial 16,[11, 2, 199],⟨areaIndex (2,3,8),false,(7693/15625)⟩⟩, .regular ⟨.polynomial 26,[208, 204, 10],⟨areaIndex (2,3,8),true,(180289/500000)⟩⟩,
   .regular ⟨.polynomial 17,[201, 11, 197],⟨areaIndex (3,4,7),true,(180289/500000)⟩⟩, .regular ⟨.polynomial 18,[4, 27, 15, 212, 177],⟨areaIndex (1,2,4),true,(16383/40000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(16383/40000)⟩, ⟨areaIndex (3,4,7),true,(180289/500000)⟩, ⟨areaIndex (2,3,8),true,(180289/500000)⟩,
   ⟨areaIndex (2,3,8),false,(7693/15625)⟩, ⟨areaIndex (3,4,7),false,(30773/62500)⟩, ⟨areaIndex (1,2,3),true,(77951/250000)⟩,
   ⟨areaIndex (2,4,8),true,(161561/1000000)⟩, ⟨areaIndex (1,5,8),true,(276601/1000000)⟩, ⟨areaIndex (3,5,7),false,(107781/250000)⟩,
   ⟨areaIndex (2,4,7),true,(32309/200000)⟩, ⟨areaIndex (1,5,7),true,(71009/200000)⟩, ⟨areaIndex (2,3,8),false,(492469/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 2,[213, 207, 211, 6, 3],⟨areaIndex (2,4,7),true,(80803/500000)⟩⟩, .regular ⟨.polynomial 3,[35, 2, 20, 216, 198],⟨areaIndex (0,3,7),true,(150283/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[217, 205, 24, 3, 199],⟨areaIndex (3,7,8),true,(43807/250000)⟩⟩, .regular ⟨.polynomial 20,[3, 208, 217, 216, 200],⟨areaIndex (2,4,5),true,(50621/200000)⟩⟩,
   .regular ⟨.polynomial 8,[217, 203, 3, 207, 8],⟨areaIndex (2,4,8),true,(161609/1000000)⟩⟩, .regular ⟨.polynomial 31,[231, 217, 30, 21, 201],⟨areaIndex (0,2,5),true,(3972/15625)⟩⟩,
   .regular ⟨.polynomial 28,[0, 211, 228, 218, 182],⟨areaIndex (0,3,5),true,(423439/1000000)⟩⟩, .regular ⟨.polynomial 29,[232, 221, 220, 233, 26, 23, 203],⟨areaIndex (0,2,4),true,(50997/125000)⟩⟩,
   .regular ⟨.polynomial 32,[0, 210, 230, 10, 2, 211, 184],⟨areaIndex (0,3,8),true,(310839/1000000)⟩⟩, .regular ⟨.polynomial 22,[9, 211, 223, 11, 25, 212, 185],⟨areaIndex (1,3,8),true,(15679/40000)⟩⟩,
   .regular ⟨.polynomial 33,[235, 210, 3, 5, 4, 213, 188],⟨areaIndex (0,4,8),true,(90067/500000)⟩⟩, .regular ⟨.polynomial 23,[227, 210, 21, 214, 226, 211, 19],⟨areaIndex (1,4,8),true,(231819/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(231819/1000000)⟩, ⟨areaIndex (0,4,8),true,(90067/500000)⟩, ⟨areaIndex (1,3,8),true,(15679/40000)⟩,
   ⟨areaIndex (0,3,8),true,(310839/1000000)⟩, ⟨areaIndex (0,2,4),true,(50997/125000)⟩, ⟨areaIndex (0,3,5),true,(423439/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(3972/15625)⟩, ⟨areaIndex (2,4,8),true,(161609/1000000)⟩, ⟨areaIndex (2,4,5),true,(50621/200000)⟩,
   ⟨areaIndex (3,7,8),true,(43807/250000)⟩, ⟨areaIndex (0,3,7),true,(150283/1000000)⟩, ⟨areaIndex (2,4,7),true,(80803/500000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 34,[3, 1, 215],⟨areaIndex (0,3,4),true,(583973/1000000)⟩⟩, .regular ⟨.polynomial 25,[224, 220, 10],⟨areaIndex (2,3,8),true,(90307/250000)⟩⟩,
   .regular ⟨.polynomial 11,[217, 11, 213],⟨areaIndex (3,4,7),true,(90307/250000)⟩⟩, .regular ⟨.polynomial 12,[20],⟨areaIndex (1,2,5),true,(77951/250000)⟩⟩,
   .regular ⟨.polynomial 14,[12],⟨areaIndex (2,3,4),false,(149379/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[215, 218, 238, 15, 246, 22, 235],⟨areaIndex (1,2,7),true,(25161/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,3,7, true⟩,[215, 221, 6, 8, 233, 3],⟨areaIndex (3,7,8),true,(176047/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[2, 4, 18, 230, 2],⟨areaIndex (3,4,7),false,(492289/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[3, 223, 15, 6, 3],⟨areaIndex (2,3,8),false,(246143/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[0, 2, 228, 232, 5, 237, 28],⟨areaIndex (1,5,7),true,(22207/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,2,4, true⟩,[1, 3, 229, 233, 235, 17],⟨areaIndex (2,4,7),true,(161637/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,3,5, true⟩,[2, 4, 230, 234, 201, 225],⟨areaIndex (3,5,7),false,(431017/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(431017/1000000)⟩, ⟨areaIndex (2,4,7),true,(161637/1000000)⟩, ⟨areaIndex (1,5,7),true,(22207/62500)⟩,
   ⟨areaIndex (2,3,8),false,(246143/500000)⟩, ⟨areaIndex (3,4,7),false,(492289/1000000)⟩, ⟨areaIndex (3,7,8),true,(176047/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(25161/200000)⟩, ⟨areaIndex (2,3,4),false,(149379/200000)⟩, ⟨areaIndex (1,2,5),true,(77951/250000)⟩,
   ⟨areaIndex (3,4,7),true,(90307/250000)⟩, ⟨areaIndex (2,3,8),true,(90307/250000)⟩, ⟨areaIndex (0,3,4),true,(583973/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,7), 8,1,5, true⟩,[4, 223, 5, 227, 240, 238, 2],⟨areaIndex (1,5,8),true,(276701/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,4, true⟩,[5, 224, 6, 228, 238, 2],⟨areaIndex (2,4,8),true,(161641/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[8, 241, 237],⟨areaIndex (1,2,3),true,(62361/200000)⟩⟩, .regular ⟨.polynomial 0,[10, 238, 4],⟨areaIndex (3,4,7),false,(246129/500000)⟩⟩,
   .regular ⟨.polynomial 16,[11, 2, 231],⟨areaIndex (2,3,8),false,(246127/500000)⟩⟩, .regular ⟨.polynomial 26,[240, 236, 10],⟨areaIndex (2,3,8),true,(362047/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[233, 11, 229],⟨areaIndex (3,4,7),true,(362047/1000000)⟩⟩, .regular ⟨.polynomial 18,[4, 27, 15, 244, 209],⟨areaIndex (1,2,4),true,(81917/200000)⟩⟩,
   .regular ⟨.polynomial 2,[245, 239, 243, 6, 3],⟨areaIndex (2,4,7),true,(161653/1000000)⟩⟩, .regular ⟨.polynomial 30,[248, 236, 23, 2, 230],⟨areaIndex (3,7,8),true,(22053/125000)⟩⟩,
   .regular ⟨.polynomial 20,[2, 239, 248, 247, 231],⟨areaIndex (2,4,5),true,(253109/1000000)⟩⟩, .regular ⟨.polynomial 8,[248, 234, 2, 238, 7],⟨areaIndex (2,4,8),true,(80827/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(80827/500000)⟩, ⟨areaIndex (2,4,5),true,(253109/1000000)⟩, ⟨areaIndex (3,7,8),true,(22053/125000)⟩,
   ⟨areaIndex (2,4,7),true,(161653/1000000)⟩, ⟨areaIndex (1,2,4),true,(81917/200000)⟩, ⟨areaIndex (3,4,7),true,(362047/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(362047/1000000)⟩, ⟨areaIndex (2,3,8),false,(246127/500000)⟩, ⟨areaIndex (3,4,7),false,(246129/500000)⟩,
   ⟨areaIndex (1,2,3),true,(62361/200000)⟩, ⟨areaIndex (2,4,8),true,(161641/1000000)⟩, ⟨areaIndex (1,5,8),true,(276701/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 31,[262, 248, 29, 20, 232],⟨areaIndex (0,2,5),true,(50879/200000)⟩⟩, .regular ⟨.polynomial 28,[0, 242, 259, 249, 213],⟨areaIndex (0,3,5),true,(423609/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[263, 252, 251, 264, 25, 22, 234],⟨areaIndex (0,2,4),true,(408539/1000000)⟩⟩, .regular ⟨.polynomial 32,[0, 241, 261, 9, 2, 242, 215],⟨areaIndex (0,3,8),true,(311513/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[8, 242, 254, 10, 24, 243, 216],⟨areaIndex (1,3,8),true,(196341/500000)⟩⟩, .regular ⟨.polynomial 33,[266, 241, 3, 5, 4, 244, 219],⟨areaIndex (0,4,8),true,(180223/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[258, 241, 20, 245, 257, 242, 18],⟨areaIndex (1,4,8),true,(46387/200000)⟩⟩, .regular ⟨.polynomial 34,[3, 1, 246],⟨areaIndex (0,3,4),true,(18273/31250)⟩⟩,
   .regular ⟨.polynomial 25,[255, 251, 10],⟨areaIndex (2,3,8),true,(45303/125000)⟩⟩, .regular ⟨.polynomial 11,[248, 11, 244],⟨areaIndex (3,4,7),true,(45303/125000)⟩⟩,
   .regular ⟨.polynomial 12,[19],⟨areaIndex (1,2,5),true,(62361/200000)⟩⟩, .regular ⟨.polynomial 14,[12],⟨areaIndex (2,3,4),false,(746891/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(746891/1000000)⟩, ⟨areaIndex (1,2,5),true,(62361/200000)⟩, ⟨areaIndex (3,4,7),true,(45303/125000)⟩,
   ⟨areaIndex (2,3,8),true,(45303/125000)⟩, ⟨areaIndex (0,3,4),true,(18273/31250)⟩, ⟨areaIndex (1,4,8),true,(46387/200000)⟩,
   ⟨areaIndex (0,4,8),true,(180223/1000000)⟩, ⟨areaIndex (1,3,8),true,(196341/500000)⟩, ⟨areaIndex (0,3,8),true,(311513/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(408539/1000000)⟩, ⟨areaIndex (0,3,5),true,(423609/1000000)⟩, ⟨areaIndex (0,2,5),true,(50879/200000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 8,3,7, true⟩,[245, 251, 5, 7, 263, 2],⟨areaIndex (3,7,8),true,(176897/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[1, 3, 16, 260, 1],⟨areaIndex (3,4,7),false,(246119/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[2, 253, 14, 5, 2],⟨areaIndex (2,3,8),false,(492237/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[0, 2, 258, 262, 4, 267, 26],⟨areaIndex (1,5,7),true,(177713/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,2,4, true⟩,[1, 3, 259, 263, 265, 16],⟨areaIndex (2,4,7),true,(161661/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,3,5, true⟩,[2, 4, 260, 264, 231, 255],⟨areaIndex (3,5,7),false,(107747/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,5, true⟩,[4, 253, 5, 257, 270, 268, 2],⟨areaIndex (1,5,8),true,(4324/15625)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,4, true⟩,[5, 254, 6, 258, 268, 2],⟨areaIndex (2,4,8),true,(80831/500000)⟩⟩,
   .regular ⟨.polynomial 0,[8, 267, 3],⟨areaIndex (3,4,7),false,(49223/100000)⟩⟩, .regular ⟨.polynomial 16,[9, 1, 260],⟨areaIndex (2,3,8),false,(492229/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[269, 265, 9],⟨areaIndex (2,3,8),true,(362897/1000000)⟩⟩, .regular ⟨.polynomial 17,[262, 10, 258],⟨areaIndex (3,4,7),true,(362897/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(362897/1000000)⟩, ⟨areaIndex (2,3,8),true,(362897/1000000)⟩, ⟨areaIndex (2,3,8),false,(492229/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(49223/100000)⟩, ⟨areaIndex (2,4,8),true,(80831/500000)⟩, ⟨areaIndex (1,5,8),true,(4324/15625)⟩,
   ⟨areaIndex (3,5,7),false,(107747/250000)⟩, ⟨areaIndex (2,4,7),true,(161661/1000000)⟩, ⟨areaIndex (1,5,7),true,(177713/500000)⟩,
   ⟨areaIndex (2,3,8),false,(492237/1000000)⟩, ⟨areaIndex (3,4,7),false,(246119/500000)⟩, ⟨areaIndex (3,7,8),true,(176897/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 18,[33, 25, 13, 273, 238],⟨areaIndex (1,2,4),true,(102397/250000)⟩⟩, .regular ⟨.polynomial 2,[274, 268, 272, 5, 3],⟨areaIndex (2,4,7),true,(32333/200000)⟩⟩,
   .regular ⟨.polynomial 30,[277, 265, 21, 2, 259],⟨areaIndex (3,7,8),true,(35423/200000)⟩⟩, .regular ⟨.polynomial 20,[2, 268, 277, 276, 260],⟨areaIndex (2,4,5),true,(25311/100000)⟩⟩,
   .regular ⟨.polynomial 8,[277, 263, 2, 267, 7],⟨areaIndex (2,4,8),true,(32333/200000)⟩⟩, .regular ⟨.polynomial 31,[291, 277, 27, 18, 261],⟨areaIndex (0,2,5),true,(127233/500000)⟩⟩,
   .regular ⟨.polynomial 28,[0, 271, 288, 278, 242],⟨areaIndex (0,3,5),true,(211837/500000)⟩⟩, .regular ⟨.polynomial 29,[292, 281, 280, 293, 23, 20, 263],⟨areaIndex (0,2,4),true,(408857/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[0, 270, 290, 9, 2, 271, 244],⟨areaIndex (0,3,8),true,(31189/100000)⟩⟩, .regular ⟨.polynomial 22,[8, 271, 283, 10, 22, 272, 245],⟨areaIndex (1,3,8),true,(393091/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[295, 270, 3, 5, 4, 273, 248],⟨areaIndex (0,4,8),true,(180253/1000000)⟩⟩, .regular ⟨.polynomial 23,[287, 270, 19, 274, 286, 271, 17],⟨areaIndex (1,4,8),true,(9279/40000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(9279/40000)⟩, ⟨areaIndex (0,4,8),true,(180253/1000000)⟩, ⟨areaIndex (1,3,8),true,(393091/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(31189/100000)⟩, ⟨areaIndex (0,2,4),true,(408857/1000000)⟩, ⟨areaIndex (0,3,5),true,(211837/500000)⟩,
   ⟨areaIndex (0,2,5),true,(127233/500000)⟩, ⟨areaIndex (2,4,8),true,(32333/200000)⟩, ⟨areaIndex (2,4,5),true,(25311/100000)⟩,
   ⟨areaIndex (3,7,8),true,(35423/200000)⟩, ⟨areaIndex (2,4,7),true,(32333/200000)⟩, ⟨areaIndex (1,2,4),true,(102397/250000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 34,[3, 1, 275],⟨areaIndex (0,3,4),true,(585143/1000000)⟩⟩, .regular ⟨.polynomial 25,[284, 280, 10],⟨areaIndex (2,3,8),true,(72623/200000)⟩⟩,
   .regular ⟨.polynomial 11,[277, 11, 273],⟨areaIndex (3,4,7),true,(72623/200000)⟩⟩, .regular ⟨.polynomial 14,[11],⟨areaIndex (2,3,4),false,(74689/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,3,7, true⟩,[273, 279, 4, 6, 291, 1],⟨areaIndex (3,7,8),true,(177389/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[1, 2, 15, 288, 1],⟨areaIndex (3,4,7),false,(19689/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[2, 281, 13, 4, 2],⟨areaIndex (2,3,8),false,(19689/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[0, 2, 286, 290, 32, 295, 24],⟨areaIndex (1,5,7),true,(355479/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,2,4, true⟩,[1, 3, 287, 291, 293, 15],⟨areaIndex (2,4,7),true,(161667/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,3,5, true⟩,[2, 4, 288, 292, 259, 283],⟨areaIndex (3,5,7),false,(430981/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,4, true⟩,[4, 281, 5, 285, 295, 1],⟨areaIndex (2,4,8),true,(161667/1000000)⟩⟩, .regular ⟨.polynomial 0,[7, 294, 2],⟨areaIndex (3,4,7),false,(492223/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(492223/1000000)⟩, ⟨areaIndex (2,4,8),true,(161667/1000000)⟩, ⟨areaIndex (3,5,7),false,(430981/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(161667/1000000)⟩, ⟨areaIndex (1,5,7),true,(355479/1000000)⟩, ⟨areaIndex (2,3,8),false,(19689/40000)⟩,
   ⟨areaIndex (3,4,7),false,(19689/40000)⟩, ⟨areaIndex (3,7,8),true,(177389/1000000)⟩, ⟨areaIndex (2,3,4),false,(74689/100000)⟩,
   ⟨areaIndex (3,4,7),true,(72623/200000)⟩, ⟨areaIndex (2,3,8),true,(72623/200000)⟩, ⟨areaIndex (0,3,4),true,(585143/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 16,[8, 1, 287],⟨areaIndex (2,3,8),false,(492223/1000000)⟩⟩, .regular ⟨.polynomial 26,[296, 292, 8],⟨areaIndex (2,3,8),true,(363389/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[289, 9, 285],⟨areaIndex (3,4,7),true,(363389/1000000)⟩⟩, .regular ⟨.polynomial 2,[300, 294, 298, 4, 2],⟨areaIndex (2,4,7),true,(40417/250000)⟩⟩,
   .regular ⟨.polynomial 3,[122, 1, 15, 303, 285],⟨areaIndex (0,3,7),true,(75617/500000)⟩⟩, .regular ⟨.polynomial 4,[305, 2, 304, 294, 286],⟨areaIndex (3,5,7),true,(297219/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[305, 293, 20, 3, 287],⟨areaIndex (3,7,8),true,(35503/200000)⟩⟩, .regular ⟨.polynomial 8,[304, 290, 3, 294, 7],⟨areaIndex (2,4,8),true,(40417/250000)⟩⟩,
   .regular ⟨.polynomial 31,[318, 304, 25, 45, 288],⟨areaIndex (0,2,5),true,(254493/1000000)⟩⟩, .regular ⟨.polynomial 28,[0, 298, 315, 305, 269],⟨areaIndex (0,3,5),true,(423699/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[307, 14, 299, 76, 30, 309, 272],⟨areaIndex (1,4,7),true,(52937/125000)⟩⟩, .regular ⟨.polynomial 22,[34, 297, 309, 9, 48, 298, 271],⟨areaIndex (1,3,8),true,(196663/500000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(196663/500000)⟩, ⟨areaIndex (1,4,7),true,(52937/125000)⟩, ⟨areaIndex (0,3,5),true,(423699/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(254493/1000000)⟩, ⟨areaIndex (2,4,8),true,(40417/250000)⟩, ⟨areaIndex (3,7,8),true,(35503/200000)⟩,
   ⟨areaIndex (3,5,7),true,(297219/1000000)⟩, ⟨areaIndex (0,3,7),true,(75617/500000)⟩, ⟨areaIndex (2,4,7),true,(40417/250000)⟩,
   ⟨areaIndex (3,4,7),true,(363389/1000000)⟩, ⟨areaIndex (2,3,8),true,(363389/1000000)⟩, ⟨areaIndex (2,3,8),false,(492223/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 23,[312, 295, 16, 299, 311, 296, 14],⟨areaIndex (1,4,8),true,(23199/100000)⟩⟩, .regular ⟨.polynomial 37,[8, 318, 298],⟨areaIndex (0,3,9),true,(168617/500000)⟩⟩,
   .regular ⟨.polynomial 24,[22, 309, 10],⟨areaIndex (3,4,7),false,(246111/500000)⟩⟩, .regular ⟨.polynomial 10,[23, 7, 302],⟨areaIndex (2,3,8),false,(246111/500000)⟩⟩,
   .regular ⟨.polynomial 25,[311, 307, 9],⟨areaIndex (2,3,8),true,(72703/200000)⟩⟩, .regular ⟨.polynomial 11,[304, 10, 300],⟨areaIndex (3,4,7),true,(72703/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,2,5, false⟩,[299, 305, 5, 6, 55, 280, 278],⟨areaIndex (2,5,8),false,(417183/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,3,7, true⟩,[300, 306, 6, 7, 318, 1],⟨areaIndex (3,7,8),true,(177673/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,2,4, true⟩,[4, 0, 311, 315, 317, 12],⟨areaIndex (2,4,7),true,(161669/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,4, true⟩,[6, 304, 1, 308, 318, 0],⟨areaIndex (2,4,8),true,(161669/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(161669/1000000)⟩, ⟨areaIndex (2,4,7),true,(161669/1000000)⟩, ⟨areaIndex (3,7,8),true,(177673/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(417183/1000000)⟩, ⟨areaIndex (3,4,7),true,(72703/200000)⟩, ⟨areaIndex (2,3,8),true,(72703/200000)⟩,
   ⟨areaIndex (2,3,8),false,(246111/500000)⟩, ⟨areaIndex (3,4,7),false,(246111/500000)⟩, ⟨areaIndex (0,3,9),true,(168617/500000)⟩,
   ⟨areaIndex (1,4,8),true,(23199/100000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(423699/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(168617/500000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),true,(62361/200000)⟩, ⟨areaIndex (1,2,4),false,(57137/100000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(52937/125000)⟩, ⟨areaIndex (1,4,8),true,(23199/100000)⟩,
   ⟨areaIndex (2,3,4),true,(347/500)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(72703/200000)⟩,
   ⟨areaIndex (2,4,5),false,(153/500)⟩, ⟨areaIndex (2,4,8),true,(161669/1000000)⟩, ⟨areaIndex (2,5,8),false,(417183/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(279/1000)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩,
   ⟨areaIndex (3,4,7),true,(72703/200000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(297219/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩]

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


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSEF.RmpmmmStage1
