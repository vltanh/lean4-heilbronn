module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage AB_EF/rmpmpm-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmpmpmStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((59971/500000),(629237/1000000)), ((52837/500000),(299233/1000000)), ((93/250),(881867/1000000)), ((83191/200000),(907/1000)), ((52837/500000),(299233/1000000)), ((603047/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((57351/200000),(155947/200000)), ((5481/31250),(669273/1000000)), ((421099/1000000),(907/1000)), ((337541/1000000),(863229/1000000)), ((557493/1000000),(1)), ((119813/1000000),(600791/1000000))]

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
   Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) false, Bracket.fact (0,2,8) true,
   Bracket.fact (1,4,7) false, Bracket.fact (1,4,8) false, Bracket.fact (1,5,7) false,
   Bracket.fact (1,5,8) false, Bracket.fact (0,2,7) true, Bracket.fact (3,5,7) true,
   Bracket.fact (0,8,9) false, Bracket.fact (2,4,8) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,4,9),false,(394003131933/500000000000)⟩, ⟨areaIndex (2,3,5),false,(241351/250000)⟩, ⟨areaIndex (2,3,4),false,(434778841/500000000)⟩,
   ⟨areaIndex (1,3,4),false,(447163/500000)⟩, ⟨areaIndex (0,8,9),false,(743404003/1000000000)⟩, ⟨areaIndex (0,3,5),false,(440029/500000)⟩,
   ⟨areaIndex (0,3,4),false,(424388561119/500000000000)⟩, ⟨areaIndex (0,1,8),false,(20023002723/31250000000)⟩, ⟨areaIndex (0,1,4),false,(299233/1000000)⟩,
   ⟨areaIndex (0,1,3),false,(712352855779/1000000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(279/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(279/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(52837/500000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,4),true,(347/500)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩,
   ⟨areaIndex (1,4,5),true,(52837/500000)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩, ⟨areaIndex (1,3,8),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,3,4),true,(700767/1000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,8),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩,
   ⟨areaIndex (0,2,8),true,(279/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(102208913369/500000000000)⟩,
   ⟨areaIndex (0,1,8),true,(279/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(52837/500000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (394003131933/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (434778841/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (447163/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,8,9) false false
      [((-1),[10, 13]), ((1),[0, 10]), ((1),[11, 12]), ((-1),[0, 12])] (743404003/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (440029/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (424388561119/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,8) true false
      [((1),[1, 11]), ((-1),[0, 1]), ((1),[0, 10])] (20023002723/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (299233/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (712352855779/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (52837/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (52837/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (700767/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (102208913369/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (52837/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (1,3,4) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (2,3,4) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (2,3,4) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨1,0,2,3,4⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨1,3,4,7,8⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨2,1,3,4,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨3,1,4,7,8⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨4,1,2,3,7⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 1 8 2 3 4 7

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 2 4 0 3 5 8

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 2 4 1 3 7 8

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 3 5 0 2 4 8

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .affine (0,1,3,7)

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (0,2,3,7)

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (0,3,4,8)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (0,3,5,8)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (1,4,7,8)

def clause17 : Clause := [(relation17.index facts true).getD []]

def terms18 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause18 : Clause := [(terms18.index facts).getD []]

theorem clause18_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause18).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms18 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms18,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation19 : Relation := .fan (0,1,8) 7

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .fan (0,3,5) 8

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .fan (0,3,9) 7

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .fan (1,5,8) 7

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .six 0 3 1 4 7 8

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .six 0 3 1 5 7 8

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .six 2 7 1 3 4 5

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .six 3 5 1 2 4 7

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .six 7 8 1 2 3 4

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .affine (0,2,7,8)

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .affine (2,4,7,8)

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .affine (2,5,7,8)

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .affine (3,4,7,8)

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .affine (3,5,7,8)

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .fan (0,1,3) 7

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .six 2 7 0 1 3 4

def clause34 : Clause := [(relation34.index facts false).getD []]

def terms35 : SignedPoly := [((-1),[(0,3,9),(0,1,3)]), ((1023/1000),[(0,3,9)]), ((-1023/1000),[(1,3,9)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 9) (c := 2) (d := 1) (e := 0) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms36 : SignedPoly := [((-1),[(0,1,8),(1,4,8)]), ((-1023/1000),[(0,1,8)]), ((1023/1000),[(0,1,4)])]

def clause36 : Clause := [(terms36.index facts).getD []]

theorem clause36_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause36).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms36 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 0) (c := 5) (d := 4) (e := 8) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms36,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation37 : Relation := .affine (1,5,7,8)

def clause37 : Clause := [(relation37.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37]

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
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   clause18_holds S hs,
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   clause35_holds S hs,
   clause36_holds S hs,
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[3, 32, 17],⟨areaIndex (1,4,8),false,(354163/500000)⟩⟩, .regular ⟨.polynomial 1,[3, 27, 23],⟨areaIndex (3,4,7),false,(341779/500000)⟩⟩,
   .regular ⟨.polynomial 2,[4, 27, 19],⟨areaIndex (2,4,8),false,(341779/500000)⟩⟩, .regular ⟨.polynomial 3,[55, 37, 54, 40, 12],⟨areaIndex (1,2,4),true,(105283/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[56, 37, 54, 41, 13],⟨areaIndex (1,2,5),true,(20549/200000)⟩⟩, .regular ⟨.polynomial 5,[39, 33, 37, 34, 4],⟨areaIndex (1,3,7),true,(52109/500000)⟩⟩,
   .regular ⟨.polynomial 6,[2, 30, 41, 33, 6],⟨areaIndex (1,2,3),true,(9433/100000)⟩⟩, .regular ⟨.polynomial 7,[41, 21, 1, 24, 5],⟨areaIndex (1,3,8),true,(1369/12500)⟩⟩,
   .regular ⟨.polynomial 8,[4, 26, 42, 30, 10],⟨areaIndex (1,4,7),true,(13591/125000)⟩⟩, .regular ⟨.polynomial 9,[36, 37, 27, 45, 31, 1, 8],⟨areaIndex (2,3,7),true,(142129/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[54, 31, 25, 57, 52, 33, 12],⟨areaIndex (0,5,8),true,(61341/500000)⟩⟩, .regular ⟨.polynomial 11,[25, 7, 39, 38, 3, 33, 8],⟨areaIndex (1,3,7),true,(24729/200000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(24729/200000)⟩, ⟨areaIndex (0,5,8),true,(61341/500000)⟩, ⟨areaIndex (2,3,7),true,(142129/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(13591/125000)⟩, ⟨areaIndex (1,3,8),true,(1369/12500)⟩, ⟨areaIndex (1,2,3),true,(9433/100000)⟩,
   ⟨areaIndex (1,3,7),true,(52109/500000)⟩, ⟨areaIndex (1,2,5),true,(20549/200000)⟩, ⟨areaIndex (1,2,4),true,(105283/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(341779/500000)⟩, ⟨areaIndex (3,4,7),false,(341779/500000)⟩, ⟨areaIndex (1,4,8),false,(354163/500000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[59, 27, 33, 56, 57, 31, 13],⟨areaIndex (0,4,8),true,(127199/1000000)⟩⟩, .regular ⟨.polynomial 13,[62, 56, 1],⟨areaIndex (0,1,3),true,(61929/200000)⟩⟩,
   .regular ⟨.polynomial 14,[60, 57, 4],⟨areaIndex (0,2,3),true,(328129/1000000)⟩⟩, .regular ⟨.polynomial 15,[57, 2, 32],⟨areaIndex (0,3,4),true,(313199/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[58, 5, 31],⟨areaIndex (0,3,5),true,(154341/500000)⟩⟩, .regular ⟨.polynomial 17,[8, 45, 29],⟨areaIndex (1,4,8),true,(36841/125000)⟩⟩,
   .regular ⟨.polynomial 18,[37],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,3,9, true⟩,[26, 47, 58, 68, 60, 50, 32],⟨areaIndex (3,7,9),true,(119997/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[26, 37, 7, 62, 72, 13, 16],⟨areaIndex (1,2,8),true,(18909/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,3, false⟩,[27, 38, 8, 63, 7, 55],⟨areaIndex (1,3,8),true,(11071/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,2,3, false⟩,[28, 39, 9, 64, 7, 49],⟨areaIndex (2,3,8),true,(55997/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,4, false⟩,[28, 38, 12, 65, 74, 26, 53],⟨areaIndex (1,4,8),false,(682977/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,4,8),false,(682977/1000000)⟩, ⟨areaIndex (2,3,8),true,(55997/500000)⟩, ⟨areaIndex (1,3,8),true,(11071/100000)⟩,
   ⟨areaIndex (1,2,8),true,(18909/200000)⟩, ⟨areaIndex (3,7,9),true,(119997/1000000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (1,4,8),true,(36841/125000)⟩, ⟨areaIndex (0,3,5),true,(154341/500000)⟩, ⟨areaIndex (0,3,4),true,(313199/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(328129/1000000)⟩, ⟨areaIndex (0,1,3),true,(61929/200000)⟩, ⟨areaIndex (0,4,8),true,(127199/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,2,4, false⟩,[29, 39, 13, 66, 71, 26, 47],⟨areaIndex (2,4,8),false,(653009/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[29, 35, 63, 64, 77, 4, 60],⟨areaIndex (1,2,7),true,(93193/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,1, true⟩,[29, 43, 8, 4, 35, 34],⟨areaIndex (0,1,8),false,(9174/15625)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[30, 44, 9, 5, 77, 10, 67],⟨areaIndex (0,5,8),true,(82039/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,2,3, false⟩,[4, 40, 56, 19, 21, 55, 5],⟨areaIndex (2,3,7),true,(89399/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[31, 47, 51, 0, 24, 62, 59],⟨areaIndex (1,5,7),true,(83291/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[32, 48, 52, 1, 32],⟨areaIndex (3,4,7),false,(1868/3125)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,0,1, false⟩,[6, 43, 51, 53, 83, 82, 79],⟨areaIndex (0,1,7),true,(60647/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,2, false⟩,[1, 44, 46, 49, 25, 28, 6],⟨areaIndex (1,2,8),true,(381/4000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[2, 45, 47, 50, 67, 21],⟨areaIndex (1,3,8),true,(64131/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,3, false⟩,[3, 46, 48, 51, 61, 5],⟨areaIndex (2,3,8),true,(13579/100000)⟩⟩, .regular ⟨.polynomial 19,[3, 74, 63],⟨areaIndex (0,1,8),true,(153647/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(153647/500000)⟩, ⟨areaIndex (2,3,8),true,(13579/100000)⟩, ⟨areaIndex (1,3,8),true,(64131/500000)⟩,
   ⟨areaIndex (1,2,8),true,(381/4000)⟩, ⟨areaIndex (0,1,7),true,(60647/500000)⟩, ⟨areaIndex (3,4,7),false,(1868/3125)⟩,
   ⟨areaIndex (1,5,7),true,(83291/500000)⟩, ⟨areaIndex (2,3,7),true,(89399/500000)⟩, ⟨areaIndex (0,5,8),true,(82039/500000)⟩,
   ⟨areaIndex (0,1,8),false,(9174/15625)⟩, ⟨areaIndex (1,2,7),true,(93193/1000000)⟩, ⟨areaIndex (2,4,8),false,(653009/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 20,[78, 8, 51],⟨areaIndex (0,3,5),true,(175039/500000)⟩⟩, .regular ⟨.polynomial 21,[80, 75, 17],⟨areaIndex (0,3,9),true,(305997/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[41, 4, 55],⟨areaIndex (1,4,8),false,(84133/125000)⟩⟩, .regular ⟨.polynomial 22,[9, 67, 50],⟨areaIndex (1,5,8),true,(176291/500000)⟩⟩,
   .regular ⟨.polynomial 2,[42, 5, 57],⟨areaIndex (2,4,8),false,(10012/15625)⟩⟩, .regular ⟨.polynomial 3,[93, 75, 92, 34, 50],⟨areaIndex (1,2,4),true,(2637/25000)⟩⟩,
   .regular ⟨.polynomial 4,[94, 75, 92, 35, 51],⟨areaIndex (1,2,5),true,(102919/1000000)⟩⟩, .regular ⟨.polynomial 6,[1, 67, 78, 70, 43],⟨areaIndex (1,2,3),true,(47177/500000)⟩⟩,
   .regular ⟨.polynomial 8,[2, 62, 78, 66, 46],⟨areaIndex (1,4,7),true,(108791/1000000)⟩⟩, .regular ⟨.polynomial 23,[0, 87, 73, 29, 27, 88, 54],⟨areaIndex (4,7,8),true,(93569/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[16, 88, 74, 9, 6, 89, 55],⟨areaIndex (5,7,8),true,(56741/500000)⟩⟩, .regular ⟨.polynomial 11,[61, 5, 75, 74, 13, 69, 6],⟨areaIndex (1,3,7),true,(2693/20000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(2693/20000)⟩, ⟨areaIndex (5,7,8),true,(56741/500000)⟩, ⟨areaIndex (4,7,8),true,(93569/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(108791/1000000)⟩, ⟨areaIndex (1,2,3),true,(47177/500000)⟩, ⟨areaIndex (1,2,5),true,(102919/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(2637/25000)⟩, ⟨areaIndex (2,4,8),false,(10012/15625)⟩, ⟨areaIndex (1,5,8),true,(176291/500000)⟩,
   ⟨areaIndex (1,4,8),false,(84133/125000)⟩, ⟨areaIndex (0,3,9),true,(305997/1000000)⟩, ⟨areaIndex (0,3,5),true,(175039/500000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 25,[67, 22, 78, 19, 81, 70, 51],⟨areaIndex (2,5,7),true,(51493/500000)⟩⟩, .regular ⟨.polynomial 12,[96, 64, 70, 12, 94, 68, 30],⟨areaIndex (0,4,8),true,(78627/500000)⟩⟩,
   .regular ⟨.polynomial 26,[8, 66, 72, 83, 24, 69, 31],⟨areaIndex (1,4,7),true,(113161/1000000)⟩⟩, .regular ⟨.polynomial 27,[7, 5, 78, 79, 9, 65, 54],⟨areaIndex (2,7,8),true,(5813/62500)⟩⟩,
   .regular ⟨.polynomial 28,[98, 91, 0],⟨areaIndex (0,2,8),true,(8719/31250)⟩⟩, .regular ⟨.polynomial 15,[95, 3, 70],⟨areaIndex (0,3,4),true,(171627/500000)⟩⟩,
   .regular ⟨.polynomial 17,[3, 82, 8],⟨areaIndex (1,4,8),true,(29973/100000)⟩⟩, .regular ⟨.polynomial 29,[77, 3, 9],⟨areaIndex (2,4,8),true,(279577/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[7, 4, 9],⟨areaIndex (2,5,8),true,(77369/250000)⟩⟩, .regular ⟨.polynomial 31,[74, 71, 11],⟨areaIndex (3,4,7),true,(279569/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[73, 72, 11],⟨areaIndex (3,5,7),true,(149741/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,1,4, false⟩,[32, 87, 98, 27, 110, 20],⟨areaIndex (1,4,7),false,(88621/200000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,4,7),false,(88621/200000)⟩, ⟨areaIndex (3,5,7),true,(149741/500000)⟩, ⟨areaIndex (3,4,7),true,(279569/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(77369/250000)⟩, ⟨areaIndex (2,4,8),true,(279577/1000000)⟩, ⟨areaIndex (1,4,8),true,(29973/100000)⟩,
   ⟨areaIndex (0,3,4),true,(171627/500000)⟩, ⟨areaIndex (0,2,8),true,(8719/31250)⟩, ⟨areaIndex (2,7,8),true,(5813/62500)⟩,
   ⟨areaIndex (1,4,7),true,(113161/1000000)⟩, ⟨areaIndex (0,4,8),true,(78627/500000)⟩, ⟨areaIndex (2,5,7),true,(51493/500000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,8), 7,3,9, true⟩,[33, 88, 99, 28, 22, 91, 73],⟨areaIndex (3,7,9),true,(126737/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[65, 71, 99, 100, 113, 28, 96],⟨areaIndex (1,2,7),true,(93281/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,1, true⟩,[65, 79, 7, 28, 71, 70],⟨areaIndex (0,1,8),false,(144757/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[66, 80, 8, 29, 113, 26, 103],⟨areaIndex (0,5,8),true,(89579/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,2,3, false⟩,[25, 18, 92, 13, 20, 91, 29],⟨areaIndex (2,3,7),true,(11511/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[67, 7, 87, 0, 22, 98, 95],⟨areaIndex (1,5,7),true,(166719/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[68, 8, 88, 1, 68],⟨areaIndex (3,4,7),false,(296191/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[69, 9, 89, 2, 48, 86],⟨areaIndex (3,5,7),false,(37387/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, false⟩,[49, 83, 11, 33, 70, 91],⟨areaIndex (2,4,8),false,(79299/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,0,1, false⟩,[0, 23, 17, 91, 121, 120, 33],⟨areaIndex (0,1,7),true,(126273/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,2, false⟩,[3, 24, 84, 87, 26, 28, 8],⟨areaIndex (1,2,8),true,(19073/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[4, 25, 85, 88, 105, 23],⟨areaIndex (1,3,8),true,(65577/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(65577/500000)⟩, ⟨areaIndex (1,2,8),true,(19073/200000)⟩, ⟨areaIndex (0,1,7),true,(126273/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(79299/125000)⟩, ⟨areaIndex (3,5,7),false,(37387/62500)⟩, ⟨areaIndex (3,4,7),false,(296191/500000)⟩,
   ⟨areaIndex (1,5,7),true,(166719/1000000)⟩, ⟨areaIndex (2,3,7),true,(11511/62500)⟩, ⟨areaIndex (0,5,8),true,(89579/500000)⟩,
   ⟨areaIndex (0,1,8),false,(144757/250000)⟩, ⟨areaIndex (1,2,7),true,(93281/1000000)⟩, ⟨areaIndex (3,7,9),true,(126737/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,7), 8,2,3, false⟩,[5, 26, 86, 89, 99, 7],⟨areaIndex (2,3,8),true,(137867/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,4, false⟩,[5, 26, 87, 88, 76, 103, 13],⟨areaIndex (1,4,8),false,(668707/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[4, 117, 26],⟨areaIndex (0,1,3),true,(353923/1000000)⟩⟩, .regular ⟨.polynomial 19,[5, 114, 103],⟨areaIndex (0,1,8),true,(312273/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[118, 12, 91],⟨areaIndex (0,3,5),true,(182579/500000)⟩⟩, .regular ⟨.polynomial 21,[120, 115, 16],⟨areaIndex (0,3,9),true,(312737/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[12, 106, 31],⟨areaIndex (1,5,8),true,(373201/1000000)⟩⟩, .regular ⟨.polynomial 3,[131, 113, 130, 35, 88],⟨areaIndex (1,2,4),true,(26371/250000)⟩⟩,
   .regular ⟨.polynomial 4,[132, 113, 130, 36, 89],⟨areaIndex (1,2,5),true,(51461/500000)⟩⟩, .regular ⟨.polynomial 23,[30, 123, 109, 27, 26, 124, 90],⟨areaIndex (4,7,8),true,(98717/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[16, 124, 110, 5, 3, 125, 91],⟨areaIndex (5,7,8),true,(1477/12500)⟩⟩, .regular ⟨.polynomial 11,[97, 3, 111, 110, 11, 105, 14],⟨areaIndex (1,3,7),true,(34107/250000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(34107/250000)⟩, ⟨areaIndex (5,7,8),true,(1477/12500)⟩, ⟨areaIndex (4,7,8),true,(98717/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(51461/500000)⟩, ⟨areaIndex (1,2,4),true,(26371/250000)⟩, ⟨areaIndex (1,5,8),true,(373201/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(312737/1000000)⟩, ⟨areaIndex (0,3,5),true,(182579/500000)⟩, ⟨areaIndex (0,1,8),true,(312273/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(353923/1000000)⟩, ⟨areaIndex (1,4,8),false,(668707/1000000)⟩, ⟨areaIndex (2,3,8),true,(137867/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 34,[9, 106, 30, 22, 135, 19, 87],⟨areaIndex (0,2,7),true,(2949/31250)⟩⟩, .regular ⟨.polynomial 25,[104, 23, 115, 20, 118, 107, 88],⟨areaIndex (2,5,7),true,(10363/100000)⟩⟩,
   .regular ⟨.polynomial 12,[133, 101, 30, 9, 33, 105, 67],⟨areaIndex (0,4,8),true,(81063/500000)⟩⟩, .regular ⟨.polynomial 26,[7, 28, 109, 120, 25, 106, 68],⟨areaIndex (1,4,7),true,(57777/500000)⟩⟩,
   .regular ⟨.polynomial 27,[44, 6, 115, 116, 8, 102, 91],⟨areaIndex (2,7,8),true,(5847/62500)⟩⟩, .regular ⟨.polynomial 28,[4, 128, 0],⟨areaIndex (0,2,8),true,(7023/25000)⟩⟩,
   .regular ⟨.polynomial 15,[132, 3, 107],⟨areaIndex (0,3,4),true,(174063/500000)⟩⟩, .regular ⟨.polynomial 17,[3, 119, 9],⟨areaIndex (1,4,8),true,(307271/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[114, 3, 10],⟨areaIndex (2,4,8),true,(285269/1000000)⟩⟩, .regular ⟨.polynomial 30,[7, 4, 10],⟨areaIndex (2,5,8),true,(157671/500000)⟩⟩,
   .regular ⟨.polynomial 31,[111, 108, 12],⟨areaIndex (3,4,7),true,(284717/1000000)⟩⟩, .regular ⟨.polynomial 32,[110, 109, 12],⟨areaIndex (3,5,7),true,(1901/6250)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(1901/6250)⟩, ⟨areaIndex (3,4,7),true,(284717/1000000)⟩, ⟨areaIndex (2,5,8),true,(157671/500000)⟩,
   ⟨areaIndex (2,4,8),true,(285269/1000000)⟩, ⟨areaIndex (1,4,8),true,(307271/1000000)⟩, ⟨areaIndex (0,3,4),true,(174063/500000)⟩,
   ⟨areaIndex (0,2,8),true,(7023/25000)⟩, ⟨areaIndex (2,7,8),true,(5847/62500)⟩, ⟨areaIndex (1,4,7),true,(57777/500000)⟩,
   ⟨areaIndex (0,4,8),true,(81063/500000)⟩, ⟨areaIndex (2,5,7),true,(10363/100000)⟩, ⟨areaIndex (0,2,7),true,(2949/31250)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.support 35 ⟨areaIndex (0,3,9), areaIndex (0,1,3), areaIndex (1,3,9), (1023/1000)⟩ [18, 105] ⟨areaIndex (1,3,9),true,(47483/500000)⟩, .support 36 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [21, 23] ⟨areaIndex (0,1,4),true,(27037/250000)⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,1,4, false⟩,[35, 126, 137, 28, 0, 24],⟨areaIndex (1,4,7),false,(43653/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,3,9, true⟩,[36, 127, 138, 29, 21, 2, 112],⟨areaIndex (3,7,9),true,(4019/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[104, 110, 138, 139, 152, 29, 135],⟨areaIndex (1,2,7),true,(18659/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,1, true⟩,[104, 118, 9, 29, 110, 109],⟨areaIndex (0,1,8),false,(144423/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[105, 119, 10, 30, 152, 25, 142],⟨areaIndex (0,5,8),true,(186507/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,2,3, false⟩,[29, 21, 131, 15, 59, 130, 30],⟨areaIndex (2,3,7),true,(46317/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[106, 9, 126, 0, 23, 137, 134],⟨areaIndex (1,5,7),true,(41681/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[107, 10, 127, 1, 107],⟨areaIndex (3,4,7),false,(59129/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[108, 11, 128, 2, 87, 125],⟨areaIndex (3,5,7),false,(74617/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, false⟩,[88, 122, 13, 34, 109, 130],⟨areaIndex (2,4,8),false,(632159/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(632159/1000000)⟩, ⟨areaIndex (3,5,7),false,(74617/125000)⟩, ⟨areaIndex (3,4,7),false,(59129/100000)⟩,
   ⟨areaIndex (1,5,7),true,(41681/250000)⟩, ⟨areaIndex (2,3,7),true,(46317/250000)⟩, ⟨areaIndex (0,5,8),true,(186507/1000000)⟩,
   ⟨areaIndex (0,1,8),false,(144423/250000)⟩, ⟨areaIndex (1,2,7),true,(18659/200000)⟩, ⟨areaIndex (3,7,9),true,(4019/31250)⟩,
   ⟨areaIndex (1,4,7),false,(43653/100000)⟩, ⟨areaIndex (0,1,4),true,(27037/250000)⟩, ⟨areaIndex (1,3,9),true,(47483/500000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,4), 7,0,1, false⟩,[0, 26, 19, 130, 160, 10, 32],⟨areaIndex (0,1,7),true,(51/400)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,2, false⟩,[3, 27, 123, 126, 65, 29, 8],⟨areaIndex (1,2,8),true,(23847/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[4, 28, 124, 127, 144, 26],⟨areaIndex (1,3,8),true,(32919/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,3, false⟩,[5, 29, 125, 128, 138, 7],⟨areaIndex (2,3,8),true,(69147/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,4, false⟩,[5, 29, 126, 127, 115, 142, 13],⟨areaIndex (1,4,8),false,(83401/125000)⟩⟩, .regular ⟨.polynomial 33,[4, 156, 29],⟨areaIndex (0,1,3),true,(5577/15625)⟩⟩,
   .regular ⟨.polynomial 19,[5, 153, 142],⟨areaIndex (0,1,8),true,(627/2000)⟩⟩, .regular ⟨.polynomial 20,[157, 12, 130],⟨areaIndex (0,3,5),true,(372507/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[159, 154, 16],⟨areaIndex (0,3,9),true,(19663/62500)⟩⟩, .regular ⟨.polynomial 22,[12, 145, 34],⟨areaIndex (1,5,8),true,(94471/250000)⟩⟩,
   .regular ⟨.polynomial 3,[170, 152, 20, 74, 127],⟨areaIndex (1,2,4),true,(26453/250000)⟩⟩, .regular ⟨.polynomial 6,[0, 143, 154, 146, 119],⟨areaIndex (1,2,3),true,(94393/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(94393/1000000)⟩, ⟨areaIndex (1,2,4),true,(26453/250000)⟩, ⟨areaIndex (1,5,8),true,(94471/250000)⟩,
   ⟨areaIndex (0,3,9),true,(19663/62500)⟩, ⟨areaIndex (0,3,5),true,(372507/1000000)⟩, ⟨areaIndex (0,1,8),true,(627/2000)⟩,
   ⟨areaIndex (0,1,3),true,(5577/15625)⟩, ⟨areaIndex (1,4,8),false,(83401/125000)⟩, ⟨areaIndex (2,3,8),true,(69147/500000)⟩,
   ⟨areaIndex (1,3,8),true,(32919/250000)⟩, ⟨areaIndex (1,2,8),true,(23847/250000)⟩, ⟨areaIndex (0,1,7),true,(51/400)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 23,[32, 162, 148, 29, 28, 163, 129],⟨areaIndex (4,7,8),true,(2013/20000)⟩⟩, .regular ⟨.polynomial 24,[16, 163, 149, 5, 3, 164, 130],⟨areaIndex (5,7,8),true,(29933/250000)⟩⟩,
   .regular ⟨.polynomial 11,[136, 3, 150, 149, 11, 144, 14],⟨areaIndex (1,3,7),true,(27407/200000)⟩⟩, .regular ⟨.polynomial 34,[9, 145, 32, 22, 25, 19, 126],⟨areaIndex (0,2,7),true,(23959/250000)⟩⟩,
   .regular ⟨.polynomial 25,[143, 23, 154, 20, 157, 146, 127],⟨areaIndex (2,5,7),true,(103761/1000000)⟩⟩, .regular ⟨.polynomial 12,[172, 140, 32, 9, 35, 144, 106],⟨areaIndex (0,4,8),true,(6677/40000)⟩⟩,
   .regular ⟨.polynomial 26,[7, 30, 148, 159, 25, 145, 107],⟨areaIndex (1,4,7),true,(116209/1000000)⟩⟩, .regular ⟨.polynomial 27,[7, 6, 154, 155, 8, 141, 130],⟨areaIndex (2,7,8),true,(46897/500000)⟩⟩,
   .regular ⟨.polynomial 28,[4, 167, 0],⟨areaIndex (0,2,8),true,(28263/100000)⟩⟩, .regular ⟨.polynomial 15,[171, 3, 146],⟨areaIndex (0,3,4),true,(14117/40000)⟩⟩,
   .regular ⟨.polynomial 17,[3, 158, 9],⟨areaIndex (1,4,8),true,(309859/1000000)⟩⟩, .regular ⟨.polynomial 29,[153, 3, 10],⟨areaIndex (2,4,8),true,(71861/250000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(71861/250000)⟩, ⟨areaIndex (1,4,8),true,(309859/1000000)⟩, ⟨areaIndex (0,3,4),true,(14117/40000)⟩,
   ⟨areaIndex (0,2,8),true,(28263/100000)⟩, ⟨areaIndex (2,7,8),true,(46897/500000)⟩, ⟨areaIndex (1,4,7),true,(116209/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(6677/40000)⟩, ⟨areaIndex (2,5,7),true,(103761/1000000)⟩, ⟨areaIndex (0,2,7),true,(23959/250000)⟩,
   ⟨areaIndex (1,3,7),true,(27407/200000)⟩, ⟨areaIndex (5,7,8),true,(29933/250000)⟩, ⟨areaIndex (4,7,8),true,(2013/20000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 30,[7, 4, 10],⟨areaIndex (2,5,8),true,(317287/1000000)⟩⟩, .regular ⟨.polynomial 31,[150, 147, 12],⟨areaIndex (3,4,7),true,(5733/20000)⟩⟩,
   .regular ⟨.polynomial 32,[149, 148, 12],⟨areaIndex (3,5,7),true,(76433/250000)⟩⟩, .support 35 ⟨areaIndex (0,3,9), areaIndex (0,1,3), areaIndex (1,3,9), (1023/1000)⟩ [18, 144] ⟨areaIndex (1,3,9),true,(47767/500000)⟩,
   .support 36 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [21, 23] ⟨areaIndex (0,1,4),true,(109033/1000000)⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,1,4, false⟩,[35, 165, 176, 28, 0, 24],⟨areaIndex (1,4,7),false,(217417/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,3,9, true⟩,[36, 166, 177, 29, 21, 2, 151],⟨areaIndex (3,7,9),true,(129083/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[143, 149, 177, 178, 191, 29, 174],⟨areaIndex (1,2,7),true,(46649/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,1, true⟩,[143, 157, 9, 29, 149, 148],⟨areaIndex (0,1,8),false,(577451/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[144, 158, 10, 30, 191, 25, 181],⟨areaIndex (0,5,8),true,(189841/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,2,3, false⟩,[29, 21, 170, 15, 22, 169, 30],⟨areaIndex (2,3,7),true,(11601/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[145, 9, 165, 0, 62, 176, 173],⟨areaIndex (1,5,7),true,(6669/40000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(6669/40000)⟩, ⟨areaIndex (2,3,7),true,(11601/62500)⟩, ⟨areaIndex (0,5,8),true,(189841/1000000)⟩,
   ⟨areaIndex (0,1,8),false,(577451/1000000)⟩, ⟨areaIndex (1,2,7),true,(46649/500000)⟩, ⟨areaIndex (3,7,9),true,(129083/1000000)⟩,
   ⟨areaIndex (1,4,7),false,(217417/500000)⟩, ⟨areaIndex (0,1,4),true,(109033/1000000)⟩, ⟨areaIndex (1,3,9),true,(47767/500000)⟩,
   ⟨areaIndex (3,5,7),true,(76433/250000)⟩, ⟨areaIndex (3,4,7),true,(5733/20000)⟩, ⟨areaIndex (2,5,8),true,(317287/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[146, 10, 166, 1, 146],⟨areaIndex (3,4,7),false,(295471/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[147, 11, 167, 2, 126, 164],⟨areaIndex (3,5,7),false,(74567/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, false⟩,[127, 161, 13, 34, 148, 169],⟨areaIndex (2,4,8),false,(6317/10000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,0,1, false⟩,[0, 26, 19, 169, 199, 10, 32],⟨areaIndex (0,1,7),true,(63921/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,2, false⟩,[3, 27, 162, 165, 28, 29, 8],⟨areaIndex (1,2,8),true,(95453/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[4, 28, 163, 166, 183, 26],⟨areaIndex (1,3,8),true,(131849/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,3, false⟩,[5, 29, 164, 167, 177, 7],⟨areaIndex (2,3,8),true,(13843/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,4, false⟩,[5, 29, 165, 166, 154, 181, 13],⟨areaIndex (1,4,8),false,(83349/125000)⟩⟩,
   .regular ⟨.polynomial 33,[4, 195, 29],⟨areaIndex (0,1,3),true,(357877/1000000)⟩⟩, .regular ⟨.polynomial 19,[5, 192, 181],⟨areaIndex (0,1,8),true,(156921/500000)⟩⟩,
   .regular ⟨.polynomial 20,[196, 12, 169],⟨areaIndex (0,3,5),true,(375841/1000000)⟩⟩, .regular ⟨.polynomial 21,[198, 193, 16],⟨areaIndex (0,3,9),true,(315083/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(315083/1000000)⟩, ⟨areaIndex (0,3,5),true,(375841/1000000)⟩, ⟨areaIndex (0,1,8),true,(156921/500000)⟩,
   ⟨areaIndex (0,1,3),true,(357877/1000000)⟩, ⟨areaIndex (1,4,8),false,(83349/125000)⟩, ⟨areaIndex (2,3,8),true,(13843/100000)⟩,
   ⟨areaIndex (1,3,8),true,(131849/1000000)⟩, ⟨areaIndex (1,2,8),true,(95453/1000000)⟩, ⟨areaIndex (0,1,7),true,(63921/500000)⟩,
   ⟨areaIndex (2,4,8),false,(6317/10000)⟩, ⟨areaIndex (3,5,7),false,(74567/125000)⟩, ⟨areaIndex (3,4,7),false,(295471/500000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 22,[12, 184, 34],⟨areaIndex (1,5,8),true,(379457/1000000)⟩⟩, .regular ⟨.polynomial 3,[209, 191, 20, 37, 166],⟨areaIndex (1,2,4),true,(21187/200000)⟩⟩,
   .regular ⟨.polynomial 4,[210, 191, 208, 38, 167],⟨areaIndex (1,2,5),true,(102927/1000000)⟩⟩, .regular ⟨.polynomial 6,[1, 183, 194, 186, 159],⟨areaIndex (1,2,3),true,(94407/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[33, 202, 188, 30, 29, 203, 169],⟨areaIndex (4,7,8),true,(1017/10000)⟩⟩, .regular ⟨.polynomial 24,[17, 203, 189, 6, 4, 204, 170],⟨areaIndex (5,7,8),true,(120373/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[176, 4, 190, 189, 12, 184, 15],⟨areaIndex (1,3,7),true,(68589/500000)⟩⟩, .regular ⟨.polynomial 34,[10, 185, 33, 23, 26, 20, 166],⟨areaIndex (0,2,7),true,(48331/500000)⟩⟩,
   .regular ⟨.polynomial 25,[183, 24, 194, 21, 197, 186, 167],⟨areaIndex (2,5,7),true,(51901/500000)⟩⟩, .regular ⟨.polynomial 12,[212, 180, 33, 10, 36, 184, 146],⟨areaIndex (0,4,8),true,(3381/20000)⟩⟩,
   .regular ⟨.polynomial 26,[8, 31, 188, 199, 26, 185, 147],⟨areaIndex (1,4,7),true,(58217/500000)⟩⟩, .regular ⟨.polynomial 27,[7, 6, 194, 195, 9, 181, 170],⟨areaIndex (2,7,8),true,(587/6250)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(587/6250)⟩, ⟨areaIndex (1,4,7),true,(58217/500000)⟩, ⟨areaIndex (0,4,8),true,(3381/20000)⟩,
   ⟨areaIndex (2,5,7),true,(51901/500000)⟩, ⟨areaIndex (0,2,7),true,(48331/500000)⟩, ⟨areaIndex (1,3,7),true,(68589/500000)⟩,
   ⟨areaIndex (5,7,8),true,(120373/1000000)⟩, ⟨areaIndex (4,7,8),true,(1017/10000)⟩, ⟨areaIndex (1,2,3),true,(94407/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(102927/1000000)⟩, ⟨areaIndex (1,2,4),true,(21187/200000)⟩, ⟨areaIndex (1,5,8),true,(379457/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 28,[4, 207, 0],⟨areaIndex (0,2,8),true,(141791/500000)⟩⟩, .regular ⟨.polynomial 15,[211, 3, 186],⟨areaIndex (0,3,4),true,(7101/20000)⟩⟩,
   .regular ⟨.polynomial 17,[3, 198, 9],⟨areaIndex (1,4,8),true,(155567/500000)⟩⟩, .regular ⟨.polynomial 29,[193, 3, 10],⟨areaIndex (2,4,8),true,(14431/50000)⟩⟩,
   .regular ⟨.polynomial 30,[7, 4, 10],⟨areaIndex (2,5,8),true,(63619/200000)⟩⟩, .regular ⟨.polynomial 31,[190, 187, 12],⟨areaIndex (3,4,7),true,(2877/10000)⟩⟩,
   .regular ⟨.polynomial 32,[189, 188, 12],⟨areaIndex (3,5,7),true,(306373/1000000)⟩⟩, .support 35 ⟨areaIndex (0,3,9), areaIndex (0,1,3), areaIndex (1,3,9), (1023/1000)⟩ [19, 184] ⟨areaIndex (1,3,9),true,(95679/1000000)⟩,
   .support 36 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [22, 24] ⟨areaIndex (0,1,4),true,(109279/1000000)⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,1,4, false⟩,[36, 205, 216, 29, 0, 25],⟨areaIndex (1,4,7),false,(27151/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,3,9, true⟩,[37, 206, 217, 30, 22, 2, 191],⟨areaIndex (3,7,9),true,(64599/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[183, 189, 217, 218, 231, 30, 214],⟨areaIndex (1,2,7),true,(46653/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(46653/500000)⟩, ⟨areaIndex (3,7,9),true,(64599/500000)⟩, ⟨areaIndex (1,4,7),false,(27151/62500)⟩,
   ⟨areaIndex (0,1,4),true,(109279/1000000)⟩, ⟨areaIndex (1,3,9),true,(95679/1000000)⟩, ⟨areaIndex (3,5,7),true,(306373/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(2877/10000)⟩, ⟨areaIndex (2,5,8),true,(63619/200000)⟩, ⟨areaIndex (2,4,8),true,(14431/50000)⟩,
   ⟨areaIndex (1,4,8),true,(155567/500000)⟩, ⟨areaIndex (0,3,4),true,(7101/20000)⟩, ⟨areaIndex (0,2,8),true,(141791/500000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 8,0,1, true⟩,[183, 197, 9, 30, 189, 188],⟨areaIndex (0,1,8),false,(577371/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[184, 198, 10, 31, 231, 26, 221],⟨areaIndex (0,5,8),true,(191399/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,2,3, false⟩,[30, 21, 210, 15, 22, 209, 31],⟨areaIndex (2,3,7),true,(185721/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[185, 9, 205, 0, 24, 216, 213],⟨areaIndex (1,5,7),true,(166729/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[186, 10, 206, 1, 186],⟨areaIndex (3,4,7),false,(590837/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[187, 11, 207, 2, 166, 204],⟨areaIndex (3,5,7),false,(119283/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, false⟩,[167, 201, 13, 35, 188, 209],⟨areaIndex (2,4,8),false,(315777/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,0,1, false⟩,[0, 26, 19, 209, 239, 10, 33],⟨areaIndex (0,1,7),true,(127941/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,2, false⟩,[3, 27, 202, 205, 28, 30, 8],⟨areaIndex (1,2,8),true,(95483/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[4, 28, 203, 206, 223, 26],⟨areaIndex (1,3,8),true,(26379/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,3, false⟩,[5, 29, 204, 207, 217, 7],⟨areaIndex (2,3,8),true,(138471/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,4, false⟩,[5, 29, 205, 206, 194, 221, 13],⟨areaIndex (1,4,8),false,(16667/25000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,4,8),false,(16667/25000)⟩, ⟨areaIndex (2,3,8),true,(138471/1000000)⟩, ⟨areaIndex (1,3,8),true,(26379/200000)⟩,
   ⟨areaIndex (1,2,8),true,(95483/1000000)⟩, ⟨areaIndex (0,1,7),true,(127941/1000000)⟩, ⟨areaIndex (2,4,8),false,(315777/500000)⟩,
   ⟨areaIndex (3,5,7),false,(119283/200000)⟩, ⟨areaIndex (3,4,7),false,(590837/1000000)⟩, ⟨areaIndex (1,5,7),true,(166729/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(185721/1000000)⟩, ⟨areaIndex (0,5,8),true,(191399/1000000)⟩, ⟨areaIndex (0,1,8),false,(577371/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 33,[4, 235, 29],⟨areaIndex (0,1,3),true,(358119/1000000)⟩⟩, .regular ⟨.polynomial 19,[5, 232, 221],⟨areaIndex (0,1,8),true,(313941/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[236, 12, 209],⟨areaIndex (0,3,5),true,(377399/1000000)⟩⟩, .regular ⟨.polynomial 21,[238, 233, 16],⟨areaIndex (0,3,9),true,(157599/500000)⟩⟩,
   .regular ⟨.polynomial 22,[12, 224, 34],⟨areaIndex (1,5,8),true,(190051/500000)⟩⟩, .regular ⟨.polynomial 3,[249, 231, 20, 37, 206],⟨areaIndex (1,2,4),true,(10597/100000)⟩⟩,
   .regular ⟨.polynomial 4,[250, 231, 248, 38, 207],⟨areaIndex (1,2,5),true,(102929/1000000)⟩⟩, .regular ⟨.polynomial 6,[1, 223, 234, 226, 199],⟨areaIndex (1,2,3),true,(94411/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[33, 242, 228, 30, 29, 243, 209],⟨areaIndex (4,7,8),true,(102173/1000000)⟩⟩, .regular ⟨.polynomial 24,[17, 243, 229, 6, 4, 244, 210],⟨areaIndex (5,7,8),true,(120661/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[216, 4, 230, 229, 12, 224, 15],⟨areaIndex (1,3,7),true,(68611/500000)⟩⟩, .regular ⟨.polynomial 34,[10, 225, 33, 23, 26, 20, 206],⟨areaIndex (0,2,7),true,(6061/62500)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(6061/62500)⟩, ⟨areaIndex (1,3,7),true,(68611/500000)⟩, ⟨areaIndex (5,7,8),true,(120661/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(102173/1000000)⟩, ⟨areaIndex (1,2,3),true,(94411/1000000)⟩, ⟨areaIndex (1,2,5),true,(102929/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(10597/100000)⟩, ⟨areaIndex (1,5,8),true,(190051/500000)⟩, ⟨areaIndex (0,3,9),true,(157599/500000)⟩,
   ⟨areaIndex (0,3,5),true,(377399/1000000)⟩, ⟨areaIndex (0,1,8),true,(313941/1000000)⟩, ⟨areaIndex (0,1,3),true,(358119/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 25,[223, 24, 234, 21, 237, 226, 207],⟨areaIndex (2,5,7),true,(20763/200000)⟩⟩, .regular ⟨.polynomial 12,[252, 220, 33, 10, 36, 224, 186],⟨areaIndex (0,4,8),true,(170131/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[8, 31, 228, 239, 26, 225, 187],⟨areaIndex (1,4,7),true,(58261/500000)⟩⟩, .regular ⟨.polynomial 27,[7, 6, 234, 235, 9, 221, 210],⟨areaIndex (2,7,8),true,(46987/500000)⟩⟩,
   .regular ⟨.polynomial 28,[4, 247, 0],⟨areaIndex (0,2,8),true,(5679/20000)⟩⟩, .regular ⟨.polynomial 15,[251, 3, 226],⟨areaIndex (0,3,4),true,(356131/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[3, 238, 9],⟨areaIndex (1,4,8),true,(62339/200000)⟩⟩, .regular ⟨.polynomial 29,[233, 3, 10],⟨areaIndex (2,4,8),true,(289147/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[7, 4, 10],⟨areaIndex (2,5,8),true,(6369/20000)⟩⟩, .regular ⟨.polynomial 31,[230, 227, 12],⟨areaIndex (3,4,7),true,(288173/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[229, 228, 12],⟨areaIndex (3,5,7),true,(306661/1000000)⟩⟩, .support 35 ⟨areaIndex (0,3,9), areaIndex (0,1,3), areaIndex (1,3,9), (1023/1000)⟩ [19, 224] ⟨areaIndex (1,3,9),true,(95713/1000000)⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(95713/1000000)⟩, ⟨areaIndex (3,5,7),true,(306661/1000000)⟩, ⟨areaIndex (3,4,7),true,(288173/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(6369/20000)⟩, ⟨areaIndex (2,4,8),true,(289147/1000000)⟩, ⟨areaIndex (1,4,8),true,(62339/200000)⟩,
   ⟨areaIndex (0,3,4),true,(356131/1000000)⟩, ⟨areaIndex (0,2,8),true,(5679/20000)⟩, ⟨areaIndex (2,7,8),true,(46987/500000)⟩,
   ⟨areaIndex (1,4,7),true,(58261/500000)⟩, ⟨areaIndex (0,4,8),true,(170131/1000000)⟩, ⟨areaIndex (2,5,7),true,(20763/200000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.support 36 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [22, 24] ⟨areaIndex (0,1,4),true,(27337/250000)⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,1,4, false⟩,[36, 245, 256, 29, 0, 25],⟨areaIndex (1,4,7),false,(54287/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,3,9, true⟩,[37, 246, 257, 30, 22, 2, 231],⟨areaIndex (3,7,9),true,(129227/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[223, 229, 257, 258, 271, 30, 254],⟨areaIndex (1,2,7),true,(9331/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,1, true⟩,[223, 237, 9, 30, 229, 228],⟨areaIndex (0,1,8),false,(11547/20000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[224, 238, 10, 31, 271, 26, 261],⟨areaIndex (0,5,8),true,(4803/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,2,3, false⟩,[30, 21, 250, 15, 22, 249, 31],⟨areaIndex (2,3,7),true,(23219/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[225, 9, 245, 0, 24, 256, 253],⟨areaIndex (1,5,7),true,(16673/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[226, 10, 246, 1, 226],⟨areaIndex (3,4,7),false,(295403/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[227, 11, 247, 2, 206, 244],⟨areaIndex (3,5,7),false,(596379/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, false⟩,[207, 241, 13, 35, 228, 249],⟨areaIndex (2,4,8),false,(631509/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,0,1, false⟩,[0, 26, 19, 249, 279, 10, 33],⟨areaIndex (0,1,7),true,(127969/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(127969/1000000)⟩, ⟨areaIndex (2,4,8),false,(631509/1000000)⟩, ⟨areaIndex (3,5,7),false,(596379/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(295403/500000)⟩, ⟨areaIndex (1,5,7),true,(16673/100000)⟩, ⟨areaIndex (2,3,7),true,(23219/125000)⟩,
   ⟨areaIndex (0,5,8),true,(4803/25000)⟩, ⟨areaIndex (0,1,8),false,(11547/20000)⟩, ⟨areaIndex (1,2,7),true,(9331/100000)⟩,
   ⟨areaIndex (3,7,9),true,(129227/1000000)⟩, ⟨areaIndex (1,4,7),false,(54287/125000)⟩, ⟨areaIndex (0,1,4),true,(27337/250000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,7), 8,1,2, false⟩,[3, 27, 242, 245, 28, 30, 8],⟨areaIndex (1,2,8),true,(95493/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[4, 28, 243, 246, 263, 26],⟨areaIndex (1,3,8),true,(131909/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,3, false⟩,[5, 29, 244, 247, 257, 7],⟨areaIndex (2,3,8),true,(138483/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,4, false⟩,[5, 29, 245, 246, 234, 261, 13],⟨areaIndex (1,4,8),false,(83331/125000)⟩⟩,
   .regular ⟨.polynomial 33,[4, 275, 29],⟨areaIndex (0,1,3),true,(358191/1000000)⟩⟩, .regular ⟨.polynomial 19,[5, 272, 261],⟨areaIndex (0,1,8),true,(313969/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[276, 12, 249],⟨areaIndex (0,3,5),true,(9453/25000)⟩⟩, .regular ⟨.polynomial 21,[278, 273, 16],⟨areaIndex (0,3,9),true,(315227/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[12, 264, 34],⟨areaIndex (1,5,8),true,(380391/1000000)⟩⟩, .regular ⟨.polynomial 3,[289, 271, 20, 37, 246],⟨areaIndex (1,2,4),true,(105979/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[0, 262, 273, 265, 238],⟨areaIndex (1,2,3),true,(94413/1000000)⟩⟩, .regular ⟨.polynomial 23,[32, 281, 267, 29, 28, 282, 248],⟨areaIndex (4,7,8),true,(102399/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(102399/1000000)⟩, ⟨areaIndex (1,2,3),true,(94413/1000000)⟩, ⟨areaIndex (1,2,4),true,(105979/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(380391/1000000)⟩, ⟨areaIndex (0,3,9),true,(315227/1000000)⟩, ⟨areaIndex (0,3,5),true,(9453/25000)⟩,
   ⟨areaIndex (0,1,8),true,(313969/1000000)⟩, ⟨areaIndex (0,1,3),true,(358191/1000000)⟩, ⟨areaIndex (1,4,8),false,(83331/125000)⟩,
   ⟨areaIndex (2,3,8),true,(138483/1000000)⟩, ⟨areaIndex (1,3,8),true,(131909/1000000)⟩, ⟨areaIndex (1,2,8),true,(95493/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 24,[16, 282, 268, 5, 3, 283, 249],⟨areaIndex (5,7,8),true,(120793/1000000)⟩⟩, .regular ⟨.polynomial 11,[255, 3, 269, 268, 11, 263, 14],⟨areaIndex (1,3,7),true,(27447/200000)⟩⟩,
   .regular ⟨.polynomial 34,[9, 264, 32, 22, 25, 19, 245],⟨areaIndex (0,2,7),true,(24279/250000)⟩⟩, .regular ⟨.polynomial 25,[262, 23, 273, 20, 276, 265, 246],⟨areaIndex (2,5,7),true,(5191/50000)⟩⟩,
   .regular ⟨.polynomial 12,[291, 259, 32, 9, 35, 263, 225],⟨areaIndex (0,4,8),true,(170617/1000000)⟩⟩, .regular ⟨.polynomial 26,[7, 30, 267, 278, 25, 264, 226],⟨areaIndex (1,4,7),true,(116559/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[7, 6, 273, 274, 8, 260, 249],⟨areaIndex (2,7,8),true,(93999/1000000)⟩⟩, .regular ⟨.polynomial 28,[4, 286, 0],⟨areaIndex (0,2,8),true,(56823/200000)⟩⟩,
   .regular ⟨.polynomial 15,[290, 3, 265],⟨areaIndex (0,3,4),true,(356617/1000000)⟩⟩, .regular ⟨.polynomial 17,[3, 277, 9],⟨areaIndex (1,4,8),true,(155979/500000)⟩⟩,
   .regular ⟨.polynomial 29,[272, 3, 10],⟨areaIndex (2,4,8),true,(144699/500000)⟩⟩, .regular ⟨.polynomial 30,[7, 4, 10],⟨areaIndex (2,5,8),true,(79653/250000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(79653/250000)⟩, ⟨areaIndex (2,4,8),true,(144699/500000)⟩, ⟨areaIndex (1,4,8),true,(155979/500000)⟩,
   ⟨areaIndex (0,3,4),true,(356617/1000000)⟩, ⟨areaIndex (0,2,8),true,(56823/200000)⟩, ⟨areaIndex (2,7,8),true,(93999/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(116559/1000000)⟩, ⟨areaIndex (0,4,8),true,(170617/1000000)⟩, ⟨areaIndex (2,5,7),true,(5191/50000)⟩,
   ⟨areaIndex (0,2,7),true,(24279/250000)⟩, ⟨areaIndex (1,3,7),true,(27447/200000)⟩, ⟨areaIndex (5,7,8),true,(120793/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 31,[269, 266, 12],⟨areaIndex (3,4,7),true,(288399/1000000)⟩⟩, .regular ⟨.polynomial 32,[268, 267, 12],⟨areaIndex (3,5,7),true,(306793/1000000)⟩⟩,
   .support 35 ⟨areaIndex (0,3,9), areaIndex (0,1,3), areaIndex (1,3,9), (1023/1000)⟩ [18, 263] ⟨areaIndex (1,3,9),true,(47861/500000)⟩, .support 36 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [21, 23] ⟨areaIndex (0,1,4),true,(13671/125000)⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,1,4, false⟩,[35, 284, 295, 28, 0, 24],⟨areaIndex (1,4,7),false,(434263/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,3,9, true⟩,[36, 285, 296, 29, 21, 2, 270],⟨areaIndex (3,7,9),true,(64617/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[262, 268, 296, 297, 310, 29, 293],⟨areaIndex (1,2,7),true,(93311/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,1, true⟩,[262, 276, 9, 29, 268, 267],⟨areaIndex (0,1,8),false,(577343/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[263, 277, 10, 30, 310, 25, 300],⟨areaIndex (0,5,8),true,(38491/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,2,3, false⟩,[29, 21, 289, 15, 22, 288, 30],⟨areaIndex (2,3,7),true,(185763/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[264, 9, 284, 0, 63, 295, 292],⟨areaIndex (1,5,7),true,(166731/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[265, 10, 285, 1, 265],⟨areaIndex (3,4,7),false,(118159/200000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(118159/200000)⟩, ⟨areaIndex (1,5,7),true,(166731/1000000)⟩, ⟨areaIndex (2,3,7),true,(185763/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(38491/200000)⟩, ⟨areaIndex (0,1,8),false,(577343/1000000)⟩, ⟨areaIndex (1,2,7),true,(93311/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(64617/500000)⟩, ⟨areaIndex (1,4,7),false,(434263/1000000)⟩, ⟨areaIndex (0,1,4),true,(13671/125000)⟩,
   ⟨areaIndex (1,3,9),true,(47861/500000)⟩, ⟨areaIndex (3,5,7),true,(306793/1000000)⟩, ⟨areaIndex (3,4,7),true,(288399/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[266, 11, 286, 2, 245, 283],⟨areaIndex (3,5,7),false,(596367/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, false⟩,[246, 280, 13, 34, 267, 288],⟨areaIndex (2,4,8),false,(631497/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,0,1, false⟩,[0, 26, 19, 288, 318, 10, 32],⟨areaIndex (0,1,7),true,(63989/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,2, false⟩,[3, 27, 281, 284, 28, 29, 8],⟨areaIndex (1,2,8),true,(11937/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[4, 28, 282, 285, 302, 26],⟨areaIndex (1,3,8),true,(65957/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,3, false⟩,[5, 29, 283, 286, 296, 7],⟨areaIndex (2,3,8),true,(138487/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,4, false⟩,[5, 29, 284, 285, 273, 300, 13],⟨areaIndex (1,4,8),false,(333319/500000)⟩⟩, .regular ⟨.polynomial 33,[4, 314, 29],⟨areaIndex (0,1,3),true,(358213/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[5, 311, 300],⟨areaIndex (0,1,8),true,(156989/500000)⟩⟩, .regular ⟨.polynomial 20,[315, 12, 288],⟨areaIndex (0,3,5),true,(75691/200000)⟩⟩,
   .regular ⟨.polynomial 21,[317, 312, 16],⟨areaIndex (0,3,9),true,(157617/500000)⟩⟩, .regular ⟨.polynomial 22,[12, 303, 34],⟨areaIndex (1,5,8),true,(95131/250000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(95131/250000)⟩, ⟨areaIndex (0,3,9),true,(157617/500000)⟩, ⟨areaIndex (0,3,5),true,(75691/200000)⟩,
   ⟨areaIndex (0,1,8),true,(156989/500000)⟩, ⟨areaIndex (0,1,3),true,(358213/1000000)⟩, ⟨areaIndex (1,4,8),false,(333319/500000)⟩,
   ⟨areaIndex (2,3,8),true,(138487/1000000)⟩, ⟨areaIndex (1,3,8),true,(65957/500000)⟩, ⟨areaIndex (1,2,8),true,(11937/125000)⟩,
   ⟨areaIndex (0,1,7),true,(63989/500000)⟩, ⟨areaIndex (2,4,8),false,(631497/1000000)⟩, ⟨areaIndex (3,5,7),false,(596367/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 3,[328, 310, 20, 37, 285],⟨areaIndex (1,2,4),true,(52991/500000)⟩⟩, .regular ⟨.polynomial 23,[31, 319, 305, 28, 27, 320, 286],⟨areaIndex (4,7,8),true,(102501/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[15, 320, 306, 4, 2, 321, 287],⟨areaIndex (5,7,8),true,(60427/500000)⟩⟩, .regular ⟨.polynomial 11,[293, 2, 307, 306, 10, 301, 13],⟨areaIndex (1,3,7),true,(137239/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[8, 302, 31, 21, 24, 18, 283],⟨areaIndex (0,2,7),true,(3887/40000)⟩⟩, .regular ⟨.polynomial 25,[300, 22, 311, 19, 314, 303, 284],⟨areaIndex (2,5,7),true,(103821/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[329, 297, 31, 8, 34, 301, 263],⟨areaIndex (0,4,8),true,(85423/500000)⟩⟩, .regular ⟨.polynomial 26,[6, 29, 305, 316, 24, 302, 264],⟨areaIndex (1,4,7),true,(3643/31250)⟩⟩,
   .regular ⟨.polynomial 27,[45, 6, 311, 312, 7, 298, 287],⟨areaIndex (2,7,8),true,(9401/100000)⟩⟩, .regular ⟨.polynomial 28,[4, 324, 0],⟨areaIndex (0,2,8),true,(56837/200000)⟩⟩,
   .regular ⟨.polynomial 15,[328, 3, 303],⟨areaIndex (0,3,4),true,(178423/500000)⟩⟩, .regular ⟨.polynomial 17,[3, 315, 9],⟨areaIndex (1,4,8),true,(312077/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(312077/1000000)⟩, ⟨areaIndex (0,3,4),true,(178423/500000)⟩, ⟨areaIndex (0,2,8),true,(56837/200000)⟩,
   ⟨areaIndex (2,7,8),true,(9401/100000)⟩, ⟨areaIndex (1,4,7),true,(3643/31250)⟩, ⟨areaIndex (0,4,8),true,(85423/500000)⟩,
   ⟨areaIndex (2,5,7),true,(103821/1000000)⟩, ⟨areaIndex (0,2,7),true,(3887/40000)⟩, ⟨areaIndex (1,3,7),true,(137239/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(60427/500000)⟩, ⟨areaIndex (4,7,8),true,(102501/1000000)⟩, ⟨areaIndex (1,2,4),true,(52991/500000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 37,[25, 316, 9],⟨areaIndex (1,5,8),true,(76117/200000)⟩⟩, .regular ⟨.polynomial 29,[311, 4, 11],⟨areaIndex (2,4,8),true,(289511/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[8, 5, 11],⟨areaIndex (2,5,8),true,(63737/200000)⟩⟩, .regular ⟨.polynomial 31,[308, 305, 13],⟨areaIndex (3,4,7),true,(288501/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[307, 306, 13],⟨areaIndex (3,5,7),true,(153427/500000)⟩⟩, .support 35 ⟨areaIndex (0,3,9), areaIndex (0,1,3), areaIndex (1,3,9), (1023/1000)⟩ [18, 302] ⟨areaIndex (1,3,9),true,(23931/250000)⟩,
   .support 36 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [21, 23] ⟨areaIndex (0,1,4),true,(54687/500000)⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,1,4, false⟩,[35, 323, 334, 28, 0, 24],⟨areaIndex (1,4,7),false,(108563/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,3,9, true⟩,[36, 324, 335, 29, 21, 2, 309],⟨areaIndex (3,7,9),true,(32309/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[301, 307, 335, 336, 349, 29, 332],⟨areaIndex (1,2,7),true,(1458/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,1, true⟩,[301, 315, 10, 29, 307, 306],⟨areaIndex (0,1,8),false,(577341/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[302, 316, 11, 30, 349, 25, 339],⟨areaIndex (0,5,8),true,(19261/100000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(19261/100000)⟩, ⟨areaIndex (0,1,8),false,(577341/1000000)⟩, ⟨areaIndex (1,2,7),true,(1458/15625)⟩,
   ⟨areaIndex (3,7,9),true,(32309/250000)⟩, ⟨areaIndex (1,4,7),false,(108563/250000)⟩, ⟨areaIndex (0,1,4),true,(54687/500000)⟩,
   ⟨areaIndex (1,3,9),true,(23931/250000)⟩, ⟨areaIndex (3,5,7),true,(153427/500000)⟩, ⟨areaIndex (3,4,7),true,(288501/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(63737/200000)⟩, ⟨areaIndex (2,4,8),true,(289511/1000000)⟩, ⟨areaIndex (1,5,8),true,(76117/200000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(1,8,4), 7,2,3, false⟩,[29, 22, 328, 16, 61, 327, 30],⟨areaIndex (2,3,7),true,(92883/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[303, 9, 323, 0, 303],⟨areaIndex (3,4,7),false,(73849/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[304, 10, 324, 1, 283, 321],⟨areaIndex (3,5,7),false,(596363/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, false⟩,[284, 318, 12, 33, 305, 326],⟨areaIndex (2,4,8),false,(157873/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,0,1, false⟩,[0, 26, 19, 326, 356, 9, 31],⟨areaIndex (0,1,7),true,(127981/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[3, 27, 319, 322, 339, 25],⟨areaIndex (1,3,8),true,(26383/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,3, false⟩,[4, 28, 320, 323, 333, 5],⟨areaIndex (2,3,8),true,(138489/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,4, false⟩,[4, 28, 321, 322, 310, 337, 11],⟨areaIndex (1,4,8),false,(133327/200000)⟩⟩,
   .regular ⟨.polynomial 19,[3, 347, 336],⟨areaIndex (0,1,8),true,(313981/1000000)⟩⟩, .regular ⟨.polynomial 20,[351, 9, 324],⟨areaIndex (0,3,5),true,(37861/100000)⟩⟩,
   .regular ⟨.polynomial 21,[353, 348, 13],⟨areaIndex (0,3,9),true,(78809/250000)⟩⟩, .regular ⟨.polynomial 3,[363, 345, 16, 72, 320],⟨areaIndex (1,2,4),true,(105983/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(105983/1000000)⟩, ⟨areaIndex (0,3,9),true,(78809/250000)⟩, ⟨areaIndex (0,3,5),true,(37861/100000)⟩,
   ⟨areaIndex (0,1,8),true,(313981/1000000)⟩, ⟨areaIndex (1,4,8),false,(133327/200000)⟩, ⟨areaIndex (2,3,8),true,(138489/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(26383/200000)⟩, ⟨areaIndex (0,1,7),true,(127981/1000000)⟩, ⟨areaIndex (2,4,8),false,(157873/250000)⟩,
   ⟨areaIndex (3,5,7),false,(596363/1000000)⟩, ⟨areaIndex (3,4,7),false,(73849/125000)⟩, ⟨areaIndex (2,3,7),true,(92883/500000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 23,[28, 354, 340, 25, 24, 355, 321],⟨areaIndex (4,7,8),true,(102549/1000000)⟩⟩, .regular ⟨.polynomial 24,[50, 355, 341, 3, 24, 356, 322],⟨areaIndex (5,7,8),true,(60441/500000)⟩⟩,
   .regular ⟨.polynomial 12,[361, 329, 24, 4, 28, 333, 295],⟨areaIndex (0,4,8),true,(3419/20000)⟩⟩, .regular ⟨.polynomial 26,[3, 22, 337, 348, 17, 334, 296],⟨areaIndex (1,4,7),true,(116583/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[77, 3, 343, 344, 4, 330, 319],⟨areaIndex (2,7,8),true,(18803/200000)⟩⟩, .regular ⟨.polynomial 15,[359, 2, 334],⟨areaIndex (0,3,4),true,(7139/20000)⟩⟩,
   .regular ⟨.polynomial 17,[2, 346, 5],⟨areaIndex (1,4,8),true,(78033/250000)⟩⟩, .regular ⟨.polynomial 30,[37, 2, 5],⟨areaIndex (2,5,8),true,(159359/500000)⟩⟩,
   .regular ⟨.polynomial 31,[337, 334, 7],⟨areaIndex (3,4,7),true,(288549/1000000)⟩⟩, .support 35 ⟨areaIndex (0,3,9), areaIndex (0,1,3), areaIndex (1,3,9), (1023/1000)⟩ [10, 330] ⟨areaIndex (1,3,9),true,(3829/40000)⟩,
   .support 36 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [13, 14] ⟨areaIndex (0,1,4),true,(1709/15625)⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,1,4, false⟩,[24, 351, 362, 18, 0, 15],⟨areaIndex (1,4,7),false,(434249/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (1,4,7),false,(434249/1000000)⟩, ⟨areaIndex (0,1,4),true,(1709/15625)⟩, ⟨areaIndex (1,3,9),true,(3829/40000)⟩,
   ⟨areaIndex (3,4,7),true,(288549/1000000)⟩, ⟨areaIndex (2,5,8),true,(159359/500000)⟩, ⟨areaIndex (1,4,8),true,(78033/250000)⟩,
   ⟨areaIndex (0,3,4),true,(7139/20000)⟩, ⟨areaIndex (2,7,8),true,(18803/200000)⟩, ⟨areaIndex (1,4,7),true,(116583/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(3419/20000)⟩, ⟨areaIndex (5,7,8),true,(60441/500000)⟩, ⟨areaIndex (4,7,8),true,(102549/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,8), 7,3,9, true⟩,[25, 352, 363, 19, 13, 2, 337],⟨areaIndex (3,7,9),true,(129237/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,1, true⟩,[328, 342, 6, 19, 334, 333],⟨areaIndex (0,1,8),false,(28867/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[329, 343, 7, 20, 376, 16, 366],⟨areaIndex (0,5,8),true,(192681/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,2,3, false⟩,[19, 14, 355, 11, 88, 354, 20],⟨areaIndex (2,3,7),true,(185767/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[330, 7, 350, 0, 309, 347],⟨areaIndex (3,5,7),false,(298181/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, false⟩,[310, 344, 9, 22, 331, 352],⟨areaIndex (2,4,8),false,(63149/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,0,1, false⟩,[0, 17, 13, 352, 382, 7, 21],⟨areaIndex (0,1,7),true,(63991/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,4, false⟩,[2, 17, 345, 346, 334, 361, 7],⟨areaIndex (1,4,8),false,(333317/500000)⟩⟩,
   .regular ⟨.polynomial 20,[374, 5, 347],⟨areaIndex (0,3,5),true,(378681/1000000)⟩⟩, .regular ⟨.polynomial 21,[376, 371, 8],⟨areaIndex (0,3,9),true,(315237/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[18, 376, 362, 16, 15, 377, 343],⟨areaIndex (4,7,8),true,(102571/1000000)⟩⟩, .regular ⟨.polynomial 11,[349, 23, 363, 362, 29, 357, 5],⟨areaIndex (1,3,7),true,(137241/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(137241/1000000)⟩, ⟨areaIndex (4,7,8),true,(102571/1000000)⟩, ⟨areaIndex (0,3,9),true,(315237/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(378681/1000000)⟩, ⟨areaIndex (1,4,8),false,(333317/500000)⟩, ⟨areaIndex (0,1,7),true,(63991/500000)⟩,
   ⟨areaIndex (2,4,8),false,(63149/100000)⟩, ⟨areaIndex (3,5,7),false,(298181/500000)⟩, ⟨areaIndex (2,3,7),true,(185767/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(192681/1000000)⟩, ⟨areaIndex (0,1,8),false,(28867/50000)⟩, ⟨areaIndex (3,7,9),true,(129237/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 27,[97, 1, 363, 364, 24, 350, 339],⟨areaIndex (2,7,8),true,(94017/1000000)⟩⟩, .regular ⟨.polynomial 13,[6, 380, 1],⟨areaIndex (0,1,3),true,(358223/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[360, 1, 3],⟨areaIndex (2,4,8),true,(72397/250000)⟩⟩, .regular ⟨.polynomial 31,[356, 353, 4],⟨areaIndex (3,4,7),true,(288571/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,1,4, false⟩,[14, 368, 379, 9, 17, 8],⟨areaIndex (1,4,7),false,(54281/125000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (1,4,7),false,(54281/125000)⟩, ⟨areaIndex (3,4,7),true,(288571/1000000)⟩, ⟨areaIndex (2,4,8),true,(72397/250000)⟩,
   ⟨areaIndex (0,1,3),true,(358223/1000000)⟩, ⟨areaIndex (2,7,8),true,(94017/1000000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(358223/1000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(378681/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(315237/1000000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(137241/1000000)⟩, ⟨areaIndex (1,4,7),false,(54281/125000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(72397/250000)⟩,
   ⟨areaIndex (3,4,7),true,(288571/1000000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩]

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
  have hsub : exported.all (state28.contains) = true := by decide +kernel
  intro e he
  exact hb29 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmpmpmStage1
