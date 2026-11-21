module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage AB_SE/rppppm-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABSE.RppppmStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((96917/250000),(168467/200000)), ((75939/500000),(589857/1000000)), ((138977/250000),(440339/500000)), ((286843/500000),(907/1000)), ((138977/250000),(440339/500000)), ((286843/500000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((75939/500000),(7457/12500)), ((127601/1000000),(175523/250000)), ((346533/1000000),(393839/500000)), ((141673/500000),(369493/500000)), ((717693/1000000),(1)), ((127601/1000000),(531273/1000000))]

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
   Bracket.fact (3,7,8) true, Bracket.fact (4,7,8) true, Bracket.fact (5,7,8) true,
   Bracket.fact (1,7,9) false, Bracket.fact (1,8,9) false, Bracket.fact (0,3,7) false,
   Bracket.fact (0,3,8) false, Bracket.fact (0,4,7) false, Bracket.fact (3,5,7) true,
   Bracket.fact (0,4,8) false, Bracket.fact (3,5,8) true, Bracket.fact (0,2,7) true,
   Bracket.fact (1,5,7) false, Bracket.fact (0,2,8) true, Bracket.fact (1,5,8) false,
   Bracket.fact (1,3,8) true, Bracket.fact (2,4,7) true, Bracket.fact (2,4,8) true,
   Bracket.fact (0,7,9) true, Bracket.fact (0,8,9) false, Bracket.fact (1,3,7) true,
   Bracket.fact (4,7,9) true, Bracket.fact (5,7,9) true, Bracket.fact (4,8,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(184857727721/250000000000)⟩, ⟨areaIndex (2,4,5),false,(440339/500000)⟩, ⟨areaIndex (2,3,5),false,(237075139/250000000)⟩,
   ⟨areaIndex (0,3,9),false,(779399/1000000)⟩, ⟨areaIndex (0,2,9),false,(83676643213/125000000000)⟩, ⟨areaIndex (0,2,8),false,(153688897127/250000000000)⟩,
   ⟨areaIndex (0,2,4),false,(440339/500000)⟩, ⟨areaIndex (0,2,3),false,(89928404287/100000000000)⟩, ⟨areaIndex (0,1,3),false,(176095620581/200000000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,9),true,(279/1000)⟩, ⟨areaIndex (4,5,9),true,(65142272279/250000000000)⟩, ⟨areaIndex (3,7,9),true,(279/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(279/1000)⟩,
   ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(279/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(59661/500000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (1,3,8),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(279/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (0,8,9),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(286076921141/1000000000000)⟩,
   ⟨areaIndex (0,4,7),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(10071595713/100000000000)⟩,
   ⟨areaIndex (0,2,9),true,(279/1000)⟩, ⟨areaIndex (0,2,8),true,(279/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩,
   ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(347/500)⟩, ⟨areaIndex (0,2,3),true,(347/500)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(347/500)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (184857727721/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (440339/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (237075139/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (779399/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (83676643213/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,8) true false
      [((1),[2, 11]), ((-1),[0, 2]), ((1),[0, 10])] (153688897127/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (440339/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (89928404287/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (4,5,9) true true
      [((1),[4, 13]), ((1),[5, 12]), ((-1),[4, 5]), ((-1),[12])] (65142272279/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (59661/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,9) false true
      [((1),[4, 13]), ((-1),[0, 4]), ((-1),[12]), ((1),[0, 12])] (286076921141/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (10071595713/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,2,3) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,2,4) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨0,2,3,7,9⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨2,0,1,3,9⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨2,0,3,4,8⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨2,0,4,5,7⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨3,0,1,5,7⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .six 0 1 2 3 5 7

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .six 0 9 2 3 5 7

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 2 4 3 5 7 8

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 2 5 0 3 7 9

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 2 5 0 4 7 9

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 2 9 0 1 3 7

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 3 7 0 2 4 8

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 7 8 0 2 3 4

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 7 8 0 2 4 5

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (0,1,3,7)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (0,2,7,8)

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .affine (0,2,7,9)

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .affine (2,3,7,8)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (2,4,7,8)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (4,7,8,9)

def clause21 : Clause := [(relation21.index facts false).getD []]

def terms22 : SignedPoly := [((1),[(3,7,9),(1,3,7)]), ((-1023/1000),[(3,7,9)]), ((-1023/1000),[(1,3,9)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 9) (c := 2) (d := 1) (e := 7) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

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

def terms25 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,4)]), ((-1),[(0,7,8)]), ((-1),[(4,7,8)])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms25 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 4 0 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms26 : SignedPoly := [((-10137/20000),[]), ((1),[(2,4,5)]), ((-1),[(4,7,8)]), ((-1),[(5,7,8)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 4 5 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation27 : Relation := .fan (0,1,3) 7

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .fan (0,2,4) 8

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .fan (0,2,8) 7

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .fan (0,2,9) 7

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .fan (0,3,9) 8

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .fan (0,4,9) 8

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .fan (3,7,9) 8

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .plucker ⟨7,0,1,3,9⟩

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .six 2 4 0 3 7 8

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .six 4 8 0 2 3 9

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .six 7 9 0 1 3 5

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .affine (0,1,7,9)

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .fan (2,3,7) 8

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .fan (2,5,9) 7

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .six 0 9 1 3 7 8

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .six 0 9 2 3 7 8

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .six 2 5 1 3 7 9

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .affine (1,3,7,8)

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .affine (0,3,8,9)

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .affine (0,1,7,8)

def clause46 : Clause := [(relation46.index facts false).getD []]

def terms47 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause47 : Clause := [(terms47.index facts).getD []]

theorem clause47_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause47).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms47 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms47,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   clause22_holds S hs,
   clause23_holds S hs,
   clause24_holds S hs,
   clause25_holds S hs,
   clause26_holds S hs,
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   clause47_holds S hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[7, 47, 42],⟨areaIndex (2,3,7),false,(142657/200000)⟩⟩, .regular ⟨.polynomial 1,[7, 48, 40],⟨areaIndex (2,4,7),false,(347339/500000)⟩⟩,
   .regular ⟨.polynomial 2,[52, 37, 49, 43, 6],⟨areaIndex (0,3,7),true,(16897/125000)⟩⟩, .regular ⟨.polynomial 3,[56, 28, 53, 36, 7],⟨areaIndex (1,2,3),true,(13667/125000)⟩⟩,
   .regular ⟨.polynomial 4,[54, 26, 50, 32, 10],⟨areaIndex (2,3,8),true,(6943/62500)⟩⟩, .regular ⟨.polynomial 5,[54, 26, 53, 28, 6],⟨areaIndex (0,2,7),true,(102749/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[49, 37, 3, 38, 14],⟨areaIndex (3,5,7),true,(8501/62500)⟩⟩, .regular ⟨.polynomial 7,[0, 60, 28, 59, 33, 58, 9],⟨areaIndex (0,1,7),true,(108761/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[35, 43, 29, 49, 34, 45, 12],⟨areaIndex (3,5,7),true,(173937/1000000)⟩⟩, .regular ⟨.polynomial 9,[0, 31, 19, 37, 24, 33, 7],⟨areaIndex (3,5,8),true,(132169/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[24, 58, 45, 37, 51, 31, 10],⟨areaIndex (0,3,7),true,(157467/1000000)⟩⟩, .regular ⟨.polynomial 11,[23, 59, 46, 35, 49, 32, 11],⟨areaIndex (0,4,7),true,(158357/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(158357/1000000)⟩, ⟨areaIndex (0,3,7),true,(157467/1000000)⟩, ⟨areaIndex (3,5,8),true,(132169/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(173937/1000000)⟩, ⟨areaIndex (0,1,7),true,(108761/1000000)⟩, ⟨areaIndex (3,5,7),true,(8501/62500)⟩,
   ⟨areaIndex (0,2,7),true,(102749/1000000)⟩, ⟨areaIndex (2,3,8),true,(6943/62500)⟩, ⟨areaIndex (1,2,3),true,(13667/125000)⟩,
   ⟨areaIndex (0,3,7),true,(16897/125000)⟩, ⟨areaIndex (2,4,7),false,(347339/500000)⟩, ⟨areaIndex (2,3,7),false,(142657/200000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[43, 57, 1, 45, 4, 37, 20],⟨areaIndex (2,7,9),true,(116527/1000000)⟩⟩, .regular ⟨.polynomial 13,[62, 28, 35, 2, 59, 31, 12],⟨areaIndex (0,4,8),true,(147393/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[42, 50, 58, 34, 63, 29, 21],⟨areaIndex (4,7,8),true,(3781/40000)⟩⟩, .regular ⟨.polynomial 15,[39, 51, 55, 35, 63, 0, 21],⟨areaIndex (5,7,8),true,(93089/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[24, 8, 5],⟨areaIndex (1,3,7),false,(614251/1000000)⟩⟩, .regular ⟨.polynomial 17,[11, 53, 37],⟨areaIndex (0,2,8),true,(288749/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[12, 53, 5],⟨areaIndex (0,2,9),true,(78069/250000)⟩⟩, .regular ⟨.polynomial 19,[14, 39, 34],⟨areaIndex (2,3,7),true,(4642/15625)⟩⟩,
   .regular ⟨.polynomial 20,[42, 40, 5],⟨areaIndex (2,4,7),true,(11221/40000)⟩⟩, .regular ⟨.polynomial 21,[6, 32, 30],⟨areaIndex (4,7,9),true,(11221/40000)⟩⟩,
   .support 22 ⟨areaIndex (3,7,9), areaIndex (1,3,7), areaIndex (1,3,9), (1023/1000)⟩ [36, 5] ⟨areaIndex (1,3,9),true,(111477/1000000)⟩, .regular ⟨.polynomial 23,[19],⟨areaIndex (1,2,5),true,(13667/125000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(13667/125000)⟩, ⟨areaIndex (1,3,9),true,(111477/1000000)⟩, ⟨areaIndex (4,7,9),true,(11221/40000)⟩,
   ⟨areaIndex (2,4,7),true,(11221/40000)⟩, ⟨areaIndex (2,3,7),true,(4642/15625)⟩, ⟨areaIndex (0,2,9),true,(78069/250000)⟩,
   ⟨areaIndex (0,2,8),true,(288749/1000000)⟩, ⟨areaIndex (1,3,7),false,(614251/1000000)⟩, ⟨areaIndex (5,7,8),true,(93089/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(3781/40000)⟩, ⟨areaIndex (0,4,8),true,(147393/1000000)⟩, ⟨areaIndex (2,7,9),true,(116527/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[43],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[33, 56, 14, 17, 6, 58, 50],⟨areaIndex (2,7,9),true,(81241/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,2,3, false⟩,[32, 48, 12, 8, 76, 54],⟨areaIndex (2,3,8),true,(14051/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,5, false⟩,[32, 47, 63, 21, 70, 54, 17],⟨areaIndex (3,5,7),true,(38093/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,1,3, true⟩,[32, 2, 63, 22, 36, 24, 5],⟨areaIndex (1,3,7),false,(59071/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,2,3, true⟩,[33, 3, 64, 23, 36, 54],⟨areaIndex (2,3,7),false,(311021/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[34, 4, 65, 24, 70, 54, 43],⟨areaIndex (4,5,7),true,(40443/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,7), 8,0,3, true⟩,[2, 46, 60, 61, 83, 20],⟨areaIndex (0,3,8),true,(33513/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[7, 4, 53, 12, 85, 84, 83],⟨areaIndex (0,1,7),true,(2416/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,3,7), 8,0,4, true⟩,[3, 48, 53, 6, 82, 77, 21],⟨areaIndex (0,4,8),true,(24979/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,7), 8,4,5, false⟩,[4, 49, 54, 7, 58, 53, 3],⟨areaIndex (4,5,8),true,(20259/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[36, 4, 56, 14, 84, 83],⟨areaIndex (0,2,7),true,(10291/100000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(10291/100000)⟩, ⟨areaIndex (4,5,8),true,(20259/100000)⟩, ⟨areaIndex (0,4,8),true,(24979/125000)⟩,
   ⟨areaIndex (0,1,7),true,(2416/15625)⟩, ⟨areaIndex (0,3,8),true,(33513/250000)⟩, ⟨areaIndex (4,5,7),true,(40443/200000)⟩,
   ⟨areaIndex (2,3,7),false,(311021/500000)⟩, ⟨areaIndex (1,3,7),false,(59071/100000)⟩, ⟨areaIndex (3,5,7),true,(38093/200000)⟩,
   ⟨areaIndex (2,3,8),true,(14051/125000)⟩, ⟨areaIndex (2,7,9),true,(81241/500000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,2,4, true⟩,[37, 5, 57, 15, 37],⟨areaIndex (2,4,7),false,(585463/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,7), 8,3,9, true⟩,[0, 22, 57, 59, 62, 53, 51],⟨areaIndex (3,8,9),true,(24509/200000)⟩⟩,
   .regular ⟨.polynomial 25,[74, 23],⟨areaIndex (0,2,4),true,(1111/1600)⟩⟩, .regular ⟨.polynomial 26,[24, 23],⟨areaIndex (2,4,5),true,(10851/15625)⟩⟩,
   .regular ⟨.polynomial 27,[48, 7, 71],⟨areaIndex (0,3,7),false,(89371/200000)⟩⟩, .regular ⟨.polynomial 28,[47, 7, 63],⟨areaIndex (0,2,8),false,(293923/500000)⟩⟩,
   .regular ⟨.polynomial 29,[6, 78, 62],⟨areaIndex (0,2,8),true,(28891/100000)⟩⟩, .regular ⟨.polynomial 30,[7, 78, 17],⟨areaIndex (0,2,9),true,(44799/125000)⟩⟩,
   .regular ⟨.polynomial 31,[12, 78, 6],⟨areaIndex (0,3,9),true,(349597/1000000)⟩⟩, .regular ⟨.polynomial 32,[11, 79, 56],⟨areaIndex (0,4,9),true,(48229/125000)⟩⟩,
   .regular ⟨.polynomial 33,[61, 8, 55],⟨areaIndex (3,7,9),true,(61709/200000)⟩⟩, .regular ⟨.polynomial 4,[97, 69, 4, 75, 53],⟨areaIndex (2,3,8),true,(11243/100000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(11243/100000)⟩, ⟨areaIndex (3,7,9),true,(61709/200000)⟩, ⟨areaIndex (0,4,9),true,(48229/125000)⟩,
   ⟨areaIndex (0,3,9),true,(349597/1000000)⟩, ⟨areaIndex (0,2,9),true,(44799/125000)⟩, ⟨areaIndex (0,2,8),true,(28891/100000)⟩,
   ⟨areaIndex (0,2,8),false,(293923/500000)⟩, ⟨areaIndex (0,3,7),false,(89371/200000)⟩, ⟨areaIndex (2,4,5),true,(10851/15625)⟩,
   ⟨areaIndex (0,2,4),true,(1111/1600)⟩, ⟨areaIndex (3,8,9),true,(24509/200000)⟩, ⟨areaIndex (2,4,7),false,(585463/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 5,[9, 69, 96, 27, 49],⟨areaIndex (0,2,7),true,(102949/1000000)⟩⟩, .regular ⟨.polynomial 34,[16, 2, 84, 80, 8],⟨areaIndex (1,7,9),true,(16483/100000)⟩⟩,
   .regular ⟨.polynomial 35,[39, 72, 65, 11, 86, 78, 13],⟨areaIndex (0,3,8),true,(38567/250000)⟩⟩, .regular ⟨.polynomial 9,[23, 73, 35, 79, 66, 11, 14],⟨areaIndex (3,5,8),true,(79771/500000)⟩⟩,
   .regular ⟨.polynomial 10,[5, 100, 87, 79, 7, 73, 52],⟨areaIndex (0,3,7),true,(85031/500000)⟩⟩, .regular ⟨.polynomial 11,[31, 101, 88, 13, 7, 74, 53],⟨areaIndex (0,4,7),true,(171153/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[79, 20, 9, 76, 10, 71, 61],⟨areaIndex (4,8,9),true,(46941/500000)⟩⟩, .regular ⟨.polynomial 14,[83, 91, 99, 75, 16, 70, 62],⟨areaIndex (4,7,8),true,(23641/250000)⟩⟩,
   .regular ⟨.polynomial 15,[16, 92, 96, 76, 104, 0, 62],⟨areaIndex (5,7,8),true,(46571/500000)⟩⟩, .regular ⟨.polynomial 37,[89, 92, 100, 7, 108, 10, 65],⟨areaIndex (5,7,9),true,(123303/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[66, 25, 5],⟨areaIndex (1,3,7),false,(555793/1000000)⟩⟩, .regular ⟨.polynomial 38,[26, 94, 9],⟨areaIndex (0,1,9),true,(206227/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(206227/500000)⟩, ⟨areaIndex (1,3,7),false,(555793/1000000)⟩, ⟨areaIndex (5,7,9),true,(123303/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(46571/500000)⟩, ⟨areaIndex (4,7,8),true,(23641/250000)⟩, ⟨areaIndex (4,8,9),true,(46941/500000)⟩,
   ⟨areaIndex (0,4,7),true,(171153/1000000)⟩, ⟨areaIndex (0,3,7),true,(85031/500000)⟩, ⟨areaIndex (3,5,8),true,(79771/500000)⟩,
   ⟨areaIndex (0,3,8),true,(38567/250000)⟩, ⟨areaIndex (1,7,9),true,(16483/100000)⟩, ⟨areaIndex (0,2,7),true,(102949/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 17,[11, 96, 80],⟨areaIndex (0,2,8),true,(288949/1000000)⟩⟩, .regular ⟨.polynomial 18,[12, 96, 35],⟨areaIndex (0,2,9),true,(358431/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[14, 82, 77],⟨areaIndex (2,3,7),true,(29843/100000)⟩⟩, .regular ⟨.polynomial 20,[85, 83, 7],⟨areaIndex (2,4,7),true,(70141/250000)⟩⟩,
   .regular ⟨.polynomial 21,[8, 9, 73],⟨areaIndex (4,7,9),true,(140723/500000)⟩⟩, .support 22 ⟨areaIndex (3,7,9), areaIndex (1,3,7), areaIndex (1,3,9), (1023/1000)⟩ [18, 6] ⟨areaIndex (1,3,9),true,(140913/1000000)⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[74, 97, 13, 33, 4, 99, 91],⟨areaIndex (2,7,9),true,(177107/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,2,3, false⟩,[73, 89, 33, 6, 117, 95],⟨areaIndex (2,3,8),true,(28109/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,5, false⟩,[26, 88, 104, 19, 111, 95, 16],⟨areaIndex (3,5,7),true,(99867/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[27, 89, 105, 20, 109, 29, 34],⟨areaIndex (4,5,7),true,(103673/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[45, 1, 91, 7, 45],⟨areaIndex (2,3,7),false,(307133/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,7), 8,0,4, true⟩,[0, 86, 91, 3, 32, 115, 17],⟨areaIndex (0,4,8),true,(6359/31250)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(6359/31250)⟩, ⟨areaIndex (2,3,7),false,(307133/500000)⟩, ⟨areaIndex (4,5,7),true,(103673/500000)⟩,
   ⟨areaIndex (3,5,7),true,(99867/500000)⟩, ⟨areaIndex (2,3,8),true,(28109/250000)⟩, ⟨areaIndex (2,7,9),true,(177107/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(140913/1000000)⟩, ⟨areaIndex (4,7,9),true,(140723/500000)⟩, ⟨areaIndex (2,4,7),true,(70141/250000)⟩,
   ⟨areaIndex (2,3,7),true,(29843/100000)⟩, ⟨areaIndex (0,2,9),true,(358431/1000000)⟩, ⟨areaIndex (0,2,8),true,(288949/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[73, 2, 93, 8, 33, 120],⟨areaIndex (0,2,7),true,(51477/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,4, true⟩,[74, 3, 94, 9, 74],⟨areaIndex (2,4,7),false,(145083/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,7), 8,3,9, true⟩,[0, 18, 94, 96, 99, 90, 27],⟨areaIndex (3,8,9),true,(127541/1000000)⟩⟩, .regular ⟨.polynomial 25,[111, 19],⟨areaIndex (0,2,4),true,(347207/500000)⟩⟩,
   .regular ⟨.polynomial 26,[20, 19],⟨areaIndex (2,4,5),true,(173639/250000)⟩⟩, .regular ⟨.polynomial 28,[83, 5, 99],⟨areaIndex (0,2,8),false,(58419/100000)⟩⟩,
   .regular ⟨.polynomial 30,[5, 113, 11],⟨areaIndex (0,2,9),true,(373061/1000000)⟩⟩, .regular ⟨.polynomial 31,[28, 113, 4],⟨areaIndex (0,3,9),true,(374809/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[8, 114, 25],⟨areaIndex (0,4,9),true,(39037/100000)⟩⟩, .regular ⟨.polynomial 39,[13, 101, 96],⟨areaIndex (2,3,7),true,(74609/250000)⟩⟩,
   .regular ⟨.polynomial 40,[103, 15, 24],⟨areaIndex (2,5,9),true,(39341/100000)⟩⟩, .regular ⟨.polynomial 33,[98, 8, 92],⟨areaIndex (3,7,9),true,(313541/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(313541/1000000)⟩, ⟨areaIndex (2,5,9),true,(39341/100000)⟩, ⟨areaIndex (2,3,7),true,(74609/250000)⟩,
   ⟨areaIndex (0,4,9),true,(39037/100000)⟩, ⟨areaIndex (0,3,9),true,(374809/1000000)⟩, ⟨areaIndex (0,2,9),true,(373061/1000000)⟩,
   ⟨areaIndex (0,2,8),false,(58419/100000)⟩, ⟨areaIndex (2,4,5),true,(173639/250000)⟩, ⟨areaIndex (0,2,4),true,(347207/500000)⟩,
   ⟨areaIndex (3,8,9),true,(127541/1000000)⟩, ⟨areaIndex (2,4,7),false,(145083/250000)⟩, ⟨areaIndex (0,2,7),true,(51477/500000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 5,[8, 105, 132, 20, 85],⟨areaIndex (0,2,7),true,(51479/500000)⟩⟩, .regular ⟨.polynomial 41,[116, 119, 100, 25, 115, 120, 88],⟨areaIndex (1,7,8),true,(93603/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[4, 120, 101, 7, 18, 121, 89],⟨areaIndex (2,7,8),true,(93541/1000000)⟩⟩, .regular ⟨.polynomial 35,[34, 109, 102, 11, 123, 115, 13],⟨areaIndex (0,3,8),true,(19707/125000)⟩⟩,
   .regular ⟨.polynomial 9,[19, 110, 31, 116, 103, 11, 14],⟨areaIndex (3,5,8),true,(162463/1000000)⟩⟩, .regular ⟨.polynomial 10,[5, 137, 124, 116, 9, 110, 89],⟨areaIndex (0,3,7),true,(173861/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[25, 138, 125, 13, 9, 111, 90],⟨areaIndex (0,4,7),true,(171851/1000000)⟩⟩, .regular ⟨.polynomial 43,[122, 8, 7, 67, 25, 112, 66],⟨areaIndex (1,7,9),true,(8663/50000)⟩⟩,
   .regular ⟨.polynomial 36,[117, 20, 12, 114, 13, 109, 99],⟨areaIndex (4,8,9),true,(19677/200000)⟩⟩, .regular ⟨.polynomial 14,[121, 129, 137, 6, 17, 108, 100],⟨areaIndex (4,7,8),true,(94629/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[17, 130, 134, 7, 142, 0, 100],⟨areaIndex (5,7,8),true,(2913/31250)⟩⟩, .regular ⟨.polynomial 37,[127, 130, 138, 3, 146, 11, 103],⟨areaIndex (5,7,9),true,(124721/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(124721/1000000)⟩, ⟨areaIndex (5,7,8),true,(2913/31250)⟩, ⟨areaIndex (4,7,8),true,(94629/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(19677/200000)⟩, ⟨areaIndex (1,7,9),true,(8663/50000)⟩, ⟨areaIndex (0,4,7),true,(171851/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(173861/1000000)⟩, ⟨areaIndex (3,5,8),true,(162463/1000000)⟩, ⟨areaIndex (0,3,8),true,(19707/125000)⟩,
   ⟨areaIndex (2,7,8),true,(93541/1000000)⟩, ⟨areaIndex (1,7,8),true,(93603/1000000)⟩, ⟨areaIndex (0,2,7),true,(51479/500000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 16,[104, 63, 6],⟨areaIndex (1,3,7),false,(275997/500000)⟩⟩, .regular ⟨.polynomial 38,[64, 132, 5],⟨areaIndex (0,1,9),true,(105221/250000)⟩⟩,
   .regular ⟨.polynomial 17,[13, 134, 11],⟨areaIndex (0,2,8),true,(289499/1000000)⟩⟩, .regular ⟨.polynomial 18,[14, 134, 32],⟨areaIndex (0,2,9),true,(74613/200000)⟩⟩,
   .regular ⟨.polynomial 44,[130, 14, 115],⟨areaIndex (1,3,7),true,(279603/1000000)⟩⟩, .regular ⟨.polynomial 19,[33, 14, 116],⟨areaIndex (2,3,7),true,(298977/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[124, 15, 8],⟨areaIndex (2,4,7),true,(28117/100000)⟩⟩, .regular ⟨.polynomial 21,[9, 10, 112],⟨areaIndex (4,7,9),true,(143007/500000)⟩⟩,
   .support 22 ⟨areaIndex (3,7,9), areaIndex (1,3,7), areaIndex (1,3,9), (1023/1000)⟩ [20, 7] ⟨areaIndex (1,3,9),true,(144359/1000000)⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[113, 4, 15, 72, 5, 138, 130],⟨areaIndex (2,7,9),true,(11371/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[113, 4, 16, 21, 146, 29, 125],⟨areaIndex (4,5,7),true,(2093/10000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,2,3, false⟩,[113, 129, 35, 8, 157, 135],⟨areaIndex (2,3,8),true,(11251/100000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(11251/100000)⟩, ⟨areaIndex (4,5,7),true,(2093/10000)⟩, ⟨areaIndex (2,7,9),true,(11371/62500)⟩,
   ⟨areaIndex (1,3,9),true,(144359/1000000)⟩, ⟨areaIndex (4,7,9),true,(143007/500000)⟩, ⟨areaIndex (2,4,7),true,(28117/100000)⟩,
   ⟨areaIndex (2,3,7),true,(298977/1000000)⟩, ⟨areaIndex (1,3,7),true,(279603/1000000)⟩, ⟨areaIndex (0,2,9),true,(74613/200000)⟩,
   ⟨areaIndex (0,2,8),true,(289499/1000000)⟩, ⟨areaIndex (0,1,9),true,(105221/250000)⟩, ⟨areaIndex (1,3,7),false,(275997/500000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,8), 7,3,5, false⟩,[30, 21, 144, 23, 151, 135, 19],⟨areaIndex (3,5,7),true,(100459/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[84, 0, 130, 7, 84],⟨areaIndex (2,3,7),false,(306541/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,7), 8,0,4, true⟩,[0, 125, 23, 2, 34, 154, 19],⟨areaIndex (0,4,8),true,(203829/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[112, 4, 132, 8, 35, 159],⟨areaIndex (0,2,7),true,(51511/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,4, true⟩,[113, 5, 133, 9, 113],⟨areaIndex (2,4,7),false,(289189/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,7), 8,3,9, true⟩,[0, 19, 26, 135, 138, 129, 29],⟨areaIndex (3,8,9),true,(128461/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[150, 20],⟨areaIndex (0,2,4),true,(694479/1000000)⟩⟩, .regular ⟨.polynomial 26,[21, 20],⟨areaIndex (2,4,5),true,(138939/200000)⟩⟩,
   .regular ⟨.polynomial 28,[122, 5, 138],⟨areaIndex (0,2,8),false,(583849/1000000)⟩⟩, .regular ⟨.polynomial 29,[5, 153, 30],⟨areaIndex (0,2,8),true,(289563/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[6, 153, 12],⟨areaIndex (0,2,9),true,(188979/500000)⟩⟩, .regular ⟨.polynomial 31,[31, 153, 5],⟨areaIndex (0,3,9),true,(379117/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(379117/1000000)⟩, ⟨areaIndex (0,2,9),true,(188979/500000)⟩, ⟨areaIndex (0,2,8),true,(289563/1000000)⟩,
   ⟨areaIndex (0,2,8),false,(583849/1000000)⟩, ⟨areaIndex (2,4,5),true,(138939/200000)⟩, ⟨areaIndex (0,2,4),true,(694479/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(128461/1000000)⟩, ⟨areaIndex (2,4,7),false,(289189/500000)⟩, ⟨areaIndex (0,2,7),true,(51511/500000)⟩,
   ⟨areaIndex (0,4,8),true,(203829/1000000)⟩, ⟨areaIndex (2,3,7),false,(306541/500000)⟩, ⟨areaIndex (3,5,7),true,(100459/500000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 32,[9, 154, 27],⟨areaIndex (0,4,9),true,(197607/500000)⟩⟩, .regular ⟨.polynomial 39,[13, 34, 136],⟨areaIndex (2,3,7),true,(299051/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[143, 16, 26],⟨areaIndex (2,5,9),true,(399657/1000000)⟩⟩, .regular ⟨.polynomial 33,[138, 9, 132],⟨areaIndex (3,7,9),true,(314461/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[174, 146, 6, 152, 130],⟨areaIndex (2,3,8),true,(112519/1000000)⟩⟩, .regular ⟨.polynomial 5,[10, 146, 173, 22, 126],⟨areaIndex (0,2,7),true,(25757/250000)⟩⟩,
   .regular ⟨.polynomial 41,[25, 160, 141, 28, 156, 161, 129],⟨areaIndex (1,7,8),true,(94681/1000000)⟩⟩, .regular ⟨.polynomial 42,[5, 161, 142, 8, 2, 162, 130],⟨areaIndex (2,7,8),true,(1472/15625)⟩⟩,
   .regular ⟨.polynomial 35,[38, 150, 143, 13, 164, 156, 15],⟨areaIndex (0,3,8),true,(15881/100000)⟩⟩, .regular ⟨.polynomial 9,[20, 151, 34, 157, 144, 13, 16],⟨areaIndex (3,5,8),true,(4081/25000)⟩⟩,
   .regular ⟨.polynomial 10,[6, 178, 165, 157, 10, 151, 130],⟨areaIndex (0,3,7),true,(174519/1000000)⟩⟩, .regular ⟨.polynomial 11,[27, 179, 166, 15, 10, 152, 131],⟨areaIndex (0,4,7),true,(173053/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(173053/1000000)⟩, ⟨areaIndex (0,3,7),true,(174519/1000000)⟩, ⟨areaIndex (3,5,8),true,(4081/25000)⟩,
   ⟨areaIndex (0,3,8),true,(15881/100000)⟩, ⟨areaIndex (2,7,8),true,(1472/15625)⟩, ⟨areaIndex (1,7,8),true,(94681/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(25757/250000)⟩, ⟨areaIndex (2,3,8),true,(112519/1000000)⟩, ⟨areaIndex (3,7,9),true,(314461/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(399657/1000000)⟩, ⟨areaIndex (2,3,7),true,(299051/1000000)⟩, ⟨areaIndex (0,4,9),true,(197607/500000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 43,[31, 9, 8, 108, 27, 153, 107],⟨areaIndex (1,7,9),true,(21989/125000)⟩⟩, .regular ⟨.polynomial 36,[158, 22, 13, 155, 14, 150, 140],⟨areaIndex (4,8,9),true,(24843/250000)⟩⟩,
   .regular ⟨.polynomial 14,[162, 170, 178, 6, 19, 149, 141],⟨areaIndex (4,7,8),true,(9471/100000)⟩⟩, .regular ⟨.polynomial 15,[19, 171, 175, 7, 183, 0, 141],⟨areaIndex (5,7,8),true,(93309/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[168, 171, 179, 3, 187, 12, 144],⟨areaIndex (5,7,9),true,(62549/500000)⟩⟩, .regular ⟨.polynomial 16,[145, 104, 6],⟨areaIndex (1,3,7),false,(68917/125000)⟩⟩,
   .regular ⟨.polynomial 38,[105, 173, 5],⟨areaIndex (0,1,9),true,(26471/62500)⟩⟩, .regular ⟨.polynomial 17,[13, 175, 11],⟨areaIndex (0,2,8),true,(72559/250000)⟩⟩,
   .regular ⟨.polynomial 18,[14, 175, 34],⟨areaIndex (0,2,9),true,(94491/250000)⟩⟩, .regular ⟨.polynomial 44,[171, 14, 156],⟨areaIndex (1,3,7),true,(280681/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[17, 14, 157],⟨areaIndex (2,3,7),true,(299727/1000000)⟩⟩, .regular ⟨.polynomial 20,[165, 15, 8],⟨areaIndex (2,4,7),true,(140959/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(140959/500000)⟩, ⟨areaIndex (2,3,7),true,(299727/1000000)⟩, ⟨areaIndex (1,3,7),true,(280681/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(94491/250000)⟩, ⟨areaIndex (0,2,8),true,(72559/250000)⟩, ⟨areaIndex (0,1,9),true,(26471/62500)⟩,
   ⟨areaIndex (1,3,7),false,(68917/125000)⟩, ⟨areaIndex (5,7,9),true,(62549/500000)⟩, ⟨areaIndex (5,7,8),true,(93309/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(9471/100000)⟩, ⟨areaIndex (4,8,9),true,(24843/250000)⟩, ⟨areaIndex (1,7,9),true,(21989/125000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 21,[9, 10, 153],⟨areaIndex (4,7,9),true,(143541/500000)⟩⟩, .support 22 ⟨areaIndex (3,7,9), areaIndex (1,3,7), areaIndex (1,3,9), (1023/1000)⟩ [21, 7] ⟨areaIndex (1,3,9),true,(28997/200000)⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[154, 4, 15, 113, 5, 179, 171],⟨areaIndex (2,7,9),true,(183841/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[154, 4, 16, 21, 187, 31, 166],⟨areaIndex (4,5,7),true,(209767/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,2,3, false⟩,[154, 170, 37, 8, 198, 176],⟨areaIndex (2,3,8),true,(11261/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,5, false⟩,[32, 21, 185, 23, 192, 176, 19],⟨areaIndex (3,5,7),true,(100563/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[125, 0, 171, 7, 125],⟨areaIndex (2,3,7),false,(306437/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,7), 8,0,4, true⟩,[0, 166, 23, 2, 36, 195, 19],⟨areaIndex (0,4,8),true,(204107/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[153, 4, 173, 8, 37, 200],⟨areaIndex (0,2,7),true,(103107/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,4, true⟩,[154, 5, 174, 9, 154],⟨areaIndex (2,4,7),false,(577911/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,7), 8,3,9, true⟩,[0, 19, 26, 176, 179, 170, 30],⟨areaIndex (3,8,9),true,(64319/500000)⟩⟩, .regular ⟨.polynomial 25,[191, 20],⟨areaIndex (0,2,4),true,(4341/6250)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(4341/6250)⟩, ⟨areaIndex (3,8,9),true,(64319/500000)⟩, ⟨areaIndex (2,4,7),false,(577911/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(103107/1000000)⟩, ⟨areaIndex (0,4,8),true,(204107/1000000)⟩, ⟨areaIndex (2,3,7),false,(306437/500000)⟩,
   ⟨areaIndex (3,5,7),true,(100563/500000)⟩, ⟨areaIndex (2,3,8),true,(11261/100000)⟩, ⟨areaIndex (4,5,7),true,(209767/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(183841/1000000)⟩, ⟨areaIndex (1,3,9),true,(28997/200000)⟩, ⟨areaIndex (4,7,9),true,(143541/500000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 26,[21, 20],⟨areaIndex (2,4,5),true,(694869/1000000)⟩⟩, .regular ⟨.polynomial 28,[163, 5, 179],⟨areaIndex (0,2,8),false,(583571/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[5, 194, 30],⟨areaIndex (0,2,8),true,(58063/200000)⟩⟩, .regular ⟨.polynomial 30,[6, 194, 12],⟨areaIndex (0,2,9),true,(94987/250000)⟩⟩,
   .regular ⟨.polynomial 31,[31, 194, 5],⟨areaIndex (0,3,9),true,(11889/31250)⟩⟩, .regular ⟨.polynomial 32,[9, 195, 27],⟨areaIndex (0,4,9),true,(396479/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[13, 34, 177],⟨areaIndex (2,3,7),true,(149909/500000)⟩⟩, .regular ⟨.polynomial 40,[184, 16, 26],⟨areaIndex (2,5,9),true,(401939/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[179, 9, 173],⟨areaIndex (3,7,9),true,(157319/500000)⟩⟩, .regular ⟨.polynomial 4,[215, 187, 6, 193, 171],⟨areaIndex (2,3,8),true,(112621/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[10, 187, 214, 22, 167],⟨areaIndex (0,2,7),true,(25779/250000)⟩⟩, .regular ⟨.polynomial 41,[25, 201, 182, 28, 197, 202, 170],⟨areaIndex (1,7,8),true,(47563/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(47563/500000)⟩, ⟨areaIndex (0,2,7),true,(25779/250000)⟩, ⟨areaIndex (2,3,8),true,(112621/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(157319/500000)⟩, ⟨areaIndex (2,5,9),true,(401939/1000000)⟩, ⟨areaIndex (2,3,7),true,(149909/500000)⟩,
   ⟨areaIndex (0,4,9),true,(396479/1000000)⟩, ⟨areaIndex (0,3,9),true,(11889/31250)⟩, ⟨areaIndex (0,2,9),true,(94987/250000)⟩,
   ⟨areaIndex (0,2,8),true,(58063/200000)⟩, ⟨areaIndex (0,2,8),false,(583571/1000000)⟩, ⟨areaIndex (2,4,5),true,(694869/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 42,[5, 202, 183, 8, 2, 203, 171],⟨areaIndex (2,7,8),true,(94549/1000000)⟩⟩, .regular ⟨.polynomial 35,[38, 191, 184, 13, 205, 197, 15],⟨areaIndex (0,3,8),true,(159057/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[20, 192, 34, 198, 185, 13, 16],⟨areaIndex (3,5,8),true,(163453/1000000)⟩⟩, .regular ⟨.polynomial 10,[6, 219, 206, 198, 10, 192, 171],⟨areaIndex (0,3,7),true,(43677/250000)⟩⟩,
   .regular ⟨.polynomial 11,[27, 220, 207, 15, 10, 193, 172],⟨areaIndex (0,4,7),true,(21671/125000)⟩⟩, .regular ⟨.polynomial 43,[31, 9, 8, 149, 27, 194, 148],⟨areaIndex (1,7,9),true,(177179/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[199, 22, 13, 196, 14, 191, 181],⟨areaIndex (4,8,9),true,(3117/31250)⟩⟩, .regular ⟨.polynomial 14,[203, 211, 219, 6, 19, 190, 182],⟨areaIndex (4,7,8),true,(94757/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[19, 212, 216, 7, 224, 0, 182],⟨areaIndex (5,7,8),true,(93369/1000000)⟩⟩, .regular ⟨.polynomial 37,[209, 212, 220, 3, 228, 12, 185],⟨areaIndex (5,7,9),true,(125251/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[186, 145, 6],⟨areaIndex (1,3,7),false,(551147/1000000)⟩⟩, .regular ⟨.polynomial 38,[146, 214, 5],⟨areaIndex (0,1,9),true,(424803/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(424803/1000000)⟩, ⟨areaIndex (1,3,7),false,(551147/1000000)⟩, ⟨areaIndex (5,7,9),true,(125251/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(93369/1000000)⟩, ⟨areaIndex (4,7,8),true,(94757/1000000)⟩, ⟨areaIndex (4,8,9),true,(3117/31250)⟩,
   ⟨areaIndex (1,7,9),true,(177179/1000000)⟩, ⟨areaIndex (0,4,7),true,(21671/125000)⟩, ⟨areaIndex (0,3,7),true,(43677/250000)⟩,
   ⟨areaIndex (3,5,8),true,(163453/1000000)⟩, ⟨areaIndex (0,3,8),true,(159057/1000000)⟩, ⟨areaIndex (2,7,8),true,(94549/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 17,[13, 216, 11],⟨areaIndex (0,2,8),true,(58133/200000)⟩⟩, .regular ⟨.polynomial 18,[14, 216, 34],⟨areaIndex (0,2,9),true,(379957/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[212, 14, 197],⟨areaIndex (1,3,7),true,(140563/500000)⟩⟩, .regular ⟨.polynomial 19,[17, 14, 198],⟨areaIndex (2,3,7),true,(30017/100000)⟩⟩,
   .regular ⟨.polynomial 20,[206, 15, 8],⟨areaIndex (2,4,7),true,(141153/500000)⟩⟩, .regular ⟨.polynomial 21,[9, 10, 194],⟨areaIndex (4,7,9),true,(287501/1000000)⟩⟩,
   .support 22 ⟨areaIndex (3,7,9), areaIndex (1,3,7), areaIndex (1,3,9), (1023/1000)⟩ [21, 7] ⟨areaIndex (1,3,9),true,(1161/8000)⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[195, 4, 15, 154, 5, 220, 212],⟨areaIndex (2,7,9),true,(184621/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[195, 4, 16, 21, 228, 31, 207],⟨areaIndex (4,5,7),true,(209927/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,2,3, false⟩,[195, 211, 37, 8, 239, 217],⟨areaIndex (2,3,8),true,(28167/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,5, false⟩,[32, 21, 226, 23, 233, 217, 19],⟨areaIndex (3,5,7),true,(100613/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[166, 0, 212, 7, 166],⟨areaIndex (2,3,7),false,(306387/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,3,7),false,(306387/500000)⟩, ⟨areaIndex (3,5,7),true,(100613/500000)⟩, ⟨areaIndex (2,3,8),true,(28167/250000)⟩,
   ⟨areaIndex (4,5,7),true,(209927/1000000)⟩, ⟨areaIndex (2,7,9),true,(184621/1000000)⟩, ⟨areaIndex (1,3,9),true,(1161/8000)⟩,
   ⟨areaIndex (4,7,9),true,(287501/1000000)⟩, ⟨areaIndex (2,4,7),true,(141153/500000)⟩, ⟨areaIndex (2,3,7),true,(30017/100000)⟩,
   ⟨areaIndex (1,3,7),true,(140563/500000)⟩, ⟨areaIndex (0,2,9),true,(379957/1000000)⟩, ⟨areaIndex (0,2,8),true,(58133/200000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,7), 8,0,4, true⟩,[0, 207, 23, 2, 36, 236, 19],⟨areaIndex (0,4,8),true,(204201/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[194, 4, 214, 8, 37, 241],⟨areaIndex (0,2,7),true,(103157/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,4, true⟩,[195, 5, 215, 9, 195],⟨areaIndex (2,4,7),false,(577751/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,7), 8,3,9, true⟩,[0, 19, 26, 217, 220, 211, 30],⟨areaIndex (3,8,9),true,(32169/250000)⟩⟩,
   .regular ⟨.polynomial 25,[232, 20],⟨areaIndex (0,2,4),true,(694607/1000000)⟩⟩, .regular ⟨.polynomial 26,[21, 20],⟨areaIndex (2,4,5),true,(10859/15625)⟩⟩,
   .regular ⟨.polynomial 28,[204, 5, 220],⟨areaIndex (0,2,8),false,(583477/1000000)⟩⟩, .regular ⟨.polynomial 29,[5, 235, 30],⟨areaIndex (0,2,8),true,(145353/500000)⟩⟩,
   .regular ⟨.polynomial 30,[6, 235, 12],⟨areaIndex (0,2,9),true,(190389/500000)⟩⟩, .regular ⟨.polynomial 31,[31, 235, 5],⟨areaIndex (0,3,9),true,(380733/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[9, 236, 27],⟨areaIndex (0,4,9),true,(79389/200000)⟩⟩, .regular ⟨.polynomial 39,[13, 34, 218],⟨areaIndex (2,3,7),true,(300217/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(300217/1000000)⟩, ⟨areaIndex (0,4,9),true,(79389/200000)⟩, ⟨areaIndex (0,3,9),true,(380733/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(190389/500000)⟩, ⟨areaIndex (0,2,8),true,(145353/500000)⟩, ⟨areaIndex (0,2,8),false,(583477/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(10859/15625)⟩, ⟨areaIndex (0,2,4),true,(694607/1000000)⟩, ⟨areaIndex (3,8,9),true,(32169/250000)⟩,
   ⟨areaIndex (2,4,7),false,(577751/1000000)⟩, ⟨areaIndex (0,2,7),true,(103157/1000000)⟩, ⟨areaIndex (0,4,8),true,(204201/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 40,[225, 16, 26],⟨areaIndex (2,5,9),true,(50359/125000)⟩⟩, .regular ⟨.polynomial 33,[220, 9, 214],⟨areaIndex (3,7,9),true,(78669/250000)⟩⟩,
   .regular ⟨.polynomial 4,[256, 228, 6, 234, 212],⟨areaIndex (2,3,8),true,(56337/500000)⟩⟩, .regular ⟨.polynomial 5,[10, 228, 255, 22, 208],⟨areaIndex (0,2,7),true,(51581/500000)⟩⟩,
   .regular ⟨.polynomial 41,[25, 242, 223, 28, 238, 243, 211],⟨areaIndex (1,7,8),true,(9533/100000)⟩⟩, .regular ⟨.polynomial 42,[5, 243, 224, 8, 2, 244, 212],⟨areaIndex (2,7,8),true,(47351/500000)⟩⟩,
   .regular ⟨.polynomial 35,[38, 232, 225, 13, 246, 238, 15],⟨areaIndex (0,3,8),true,(159139/1000000)⟩⟩, .regular ⟨.polynomial 9,[20, 233, 34, 239, 226, 13, 16],⟨areaIndex (3,5,8),true,(20443/125000)⟩⟩,
   .regular ⟨.polynomial 10,[6, 260, 247, 239, 10, 233, 212],⟨areaIndex (0,3,7),true,(174749/1000000)⟩⟩, .regular ⟨.polynomial 11,[27, 261, 248, 15, 10, 234, 213],⟨areaIndex (0,4,7),true,(173493/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[31, 9, 8, 190, 27, 235, 189],⟨areaIndex (1,7,9),true,(44421/250000)⟩⟩, .regular ⟨.polynomial 36,[240, 22, 13, 237, 14, 232, 222],⟨areaIndex (4,8,9),true,(99869/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(99869/1000000)⟩, ⟨areaIndex (1,7,9),true,(44421/250000)⟩, ⟨areaIndex (0,4,7),true,(173493/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(174749/1000000)⟩, ⟨areaIndex (3,5,8),true,(20443/125000)⟩, ⟨areaIndex (0,3,8),true,(159139/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(47351/500000)⟩, ⟨areaIndex (1,7,8),true,(9533/100000)⟩, ⟨areaIndex (0,2,7),true,(51581/500000)⟩,
   ⟨areaIndex (2,3,8),true,(56337/500000)⟩, ⟨areaIndex (3,7,9),true,(78669/250000)⟩, ⟨areaIndex (2,5,9),true,(50359/125000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 14,[244, 252, 260, 6, 19, 231, 223],⟨areaIndex (4,7,8),true,(94779/1000000)⟩⟩, .regular ⟨.polynomial 15,[19, 253, 257, 7, 265, 0, 223],⟨areaIndex (5,7,8),true,(93399/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[250, 253, 261, 3, 269, 12, 226],⟨areaIndex (5,7,9),true,(31327/250000)⟩⟩, .regular ⟨.polynomial 16,[227, 186, 6],⟨areaIndex (1,3,7),false,(275553/500000)⟩⟩,
   .regular ⟨.polynomial 38,[187, 255, 5],⟨areaIndex (0,1,9),true,(106327/250000)⟩⟩, .regular ⟨.polynomial 17,[13, 257, 11],⟨areaIndex (0,2,8),true,(18179/62500)⟩⟩,
   .regular ⟨.polynomial 18,[14, 257, 34],⟨areaIndex (0,2,9),true,(380783/1000000)⟩⟩, .regular ⟨.polynomial 44,[253, 14, 238],⟨areaIndex (1,3,7),true,(28133/100000)⟩⟩,
   .regular ⟨.polynomial 19,[17, 14, 239],⟨areaIndex (2,3,7),true,(37547/125000)⟩⟩, .regular ⟨.polynomial 20,[247, 15, 8],⟨areaIndex (2,4,7),true,(282481/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[9, 10, 235],⟨areaIndex (4,7,9),true,(8989/31250)⟩⟩, .support 22 ⟨areaIndex (3,7,9), areaIndex (1,3,7), areaIndex (1,3,9), (1023/1000)⟩ [21, 7] ⟨areaIndex (1,3,9),true,(29031/200000)⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(29031/200000)⟩, ⟨areaIndex (4,7,9),true,(8989/31250)⟩, ⟨areaIndex (2,4,7),true,(282481/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(37547/125000)⟩, ⟨areaIndex (1,3,7),true,(28133/100000)⟩, ⟨areaIndex (0,2,9),true,(380783/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(18179/62500)⟩, ⟨areaIndex (0,1,9),true,(106327/250000)⟩, ⟨areaIndex (1,3,7),false,(275553/500000)⟩,
   ⟨areaIndex (5,7,9),true,(31327/250000)⟩, ⟨areaIndex (5,7,8),true,(93399/1000000)⟩, ⟨areaIndex (4,7,8),true,(94779/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[236, 4, 15, 195, 5, 261, 253],⟨areaIndex (2,7,9),true,(23119/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[236, 4, 16, 21, 269, 31, 248],⟨areaIndex (4,5,7),true,(26247/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,2,3, false⟩,[236, 252, 37, 8, 280, 258],⟨areaIndex (2,3,8),true,(22539/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,5, false⟩,[32, 21, 267, 23, 274, 258, 19],⟨areaIndex (3,5,7),true,(40253/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[207, 0, 253, 7, 207],⟨areaIndex (2,3,7),false,(122547/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,7), 8,0,4, true⟩,[0, 248, 23, 2, 36, 277, 19],⟨areaIndex (0,4,8),true,(204241/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[235, 4, 255, 8, 37, 282],⟨areaIndex (0,2,7),true,(5159/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,4, true⟩,[236, 5, 256, 9, 236],⟨areaIndex (2,4,7),false,(288851/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,7), 8,3,9, true⟩,[0, 19, 26, 258, 261, 252, 30],⟨areaIndex (3,8,9),true,(25737/200000)⟩⟩, .regular ⟨.polynomial 25,[273, 20],⟨areaIndex (0,2,4),true,(694629/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[21, 20],⟨areaIndex (2,4,5),true,(173757/250000)⟩⟩, .regular ⟨.polynomial 28,[245, 5, 261],⟨areaIndex (0,2,8),false,(583437/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,2,8),false,(583437/1000000)⟩, ⟨areaIndex (2,4,5),true,(173757/250000)⟩, ⟨areaIndex (0,2,4),true,(694629/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(25737/200000)⟩, ⟨areaIndex (2,4,7),false,(288851/500000)⟩, ⟨areaIndex (0,2,7),true,(5159/50000)⟩,
   ⟨areaIndex (0,4,8),true,(204241/1000000)⟩, ⟨areaIndex (2,3,7),false,(122547/200000)⟩, ⟨areaIndex (3,5,7),true,(40253/200000)⟩,
   ⟨areaIndex (2,3,8),true,(22539/200000)⟩, ⟨areaIndex (4,5,7),true,(26247/125000)⟩, ⟨areaIndex (2,7,9),true,(23119/125000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 29,[5, 276, 30],⟨areaIndex (0,2,8),true,(145441/500000)⟩⟩, .regular ⟨.polynomial 30,[6, 276, 12],⟨areaIndex (0,2,9),true,(95283/250000)⟩⟩,
   .regular ⟨.polynomial 31,[31, 276, 5],⟨areaIndex (0,3,9),true,(47603/125000)⟩⟩, .regular ⟨.polynomial 32,[9, 277, 27],⟨areaIndex (0,4,9),true,(39711/100000)⟩⟩,
   .regular ⟨.polynomial 39,[13, 34, 259],⟨areaIndex (2,3,7),true,(300397/1000000)⟩⟩, .regular ⟨.polynomial 40,[266, 16, 26],⟨areaIndex (2,5,9),true,(20163/50000)⟩⟩,
   .regular ⟨.polynomial 33,[261, 9, 255],⟨areaIndex (3,7,9),true,(62937/200000)⟩⟩, .regular ⟨.polynomial 4,[297, 269, 6, 275, 253],⟨areaIndex (2,3,8),true,(112697/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[10, 269, 296, 22, 249],⟨areaIndex (0,2,7),true,(103183/1000000)⟩⟩, .regular ⟨.polynomial 41,[25, 283, 264, 28, 279, 284, 252],⟨areaIndex (1,7,8),true,(47707/500000)⟩⟩,
   .regular ⟨.polynomial 42,[5, 284, 265, 8, 2, 285, 253],⟨areaIndex (2,7,8),true,(94769/1000000)⟩⟩, .regular ⟨.polynomial 35,[38, 273, 266, 13, 287, 279, 15],⟨areaIndex (0,3,8),true,(159163/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(159163/1000000)⟩, ⟨areaIndex (2,7,8),true,(94769/1000000)⟩, ⟨areaIndex (1,7,8),true,(47707/500000)⟩,
   ⟨areaIndex (0,2,7),true,(103183/1000000)⟩, ⟨areaIndex (2,3,8),true,(112697/1000000)⟩, ⟨areaIndex (3,7,9),true,(62937/200000)⟩,
   ⟨areaIndex (2,5,9),true,(20163/50000)⟩, ⟨areaIndex (2,3,7),true,(300397/1000000)⟩, ⟨areaIndex (0,4,9),true,(39711/100000)⟩,
   ⟨areaIndex (0,3,9),true,(47603/125000)⟩, ⟨areaIndex (0,2,9),true,(95283/250000)⟩, ⟨areaIndex (0,2,8),true,(145441/500000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 9,[20, 274, 34, 280, 267, 13, 16],⟨areaIndex (3,5,8),true,(81789/500000)⟩⟩, .regular ⟨.polynomial 10,[6, 301, 288, 280, 10, 274, 253],⟨areaIndex (0,3,7),true,(174761/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[27, 302, 289, 15, 10, 275, 254],⟨areaIndex (0,4,7),true,(86769/500000)⟩⟩, .regular ⟨.polynomial 43,[31, 9, 8, 231, 27, 276, 230],⟨areaIndex (1,7,9),true,(177899/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[281, 22, 13, 278, 14, 273, 263],⟨areaIndex (4,8,9),true,(99919/1000000)⟩⟩, .regular ⟨.polynomial 14,[285, 293, 301, 6, 19, 272, 264],⟨areaIndex (4,7,8),true,(23697/250000)⟩⟩,
   .regular ⟨.polynomial 15,[19, 294, 298, 7, 306, 0, 264],⟨areaIndex (5,7,8),true,(23353/250000)⟩⟩, .regular ⟨.polynomial 37,[291, 294, 302, 3, 310, 12, 267],⟨areaIndex (5,7,9),true,(31333/250000)⟩⟩,
   .regular ⟨.polynomial 16,[268, 227, 6],⟨areaIndex (1,3,7),false,(275547/500000)⟩⟩, .regular ⟨.polynomial 38,[228, 296, 5],⟨areaIndex (0,1,9),true,(425523/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[13, 298, 11],⟨areaIndex (0,2,8),true,(36369/125000)⟩⟩, .regular ⟨.polynomial 18,[14, 298, 34],⟨areaIndex (0,2,9),true,(76227/200000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(76227/200000)⟩, ⟨areaIndex (0,2,8),true,(36369/125000)⟩, ⟨areaIndex (0,1,9),true,(425523/1000000)⟩,
   ⟨areaIndex (1,3,7),false,(275547/500000)⟩, ⟨areaIndex (5,7,9),true,(31333/250000)⟩, ⟨areaIndex (5,7,8),true,(23353/250000)⟩,
   ⟨areaIndex (4,7,8),true,(23697/250000)⟩, ⟨areaIndex (4,8,9),true,(99919/1000000)⟩, ⟨areaIndex (1,7,9),true,(177899/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(86769/500000)⟩, ⟨areaIndex (0,3,7),true,(174761/1000000)⟩, ⟨areaIndex (3,5,8),true,(81789/500000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 44,[294, 14, 279],⟨areaIndex (1,3,7),true,(140707/500000)⟩⟩, .regular ⟨.polynomial 19,[17, 14, 280],⟨areaIndex (2,3,7),true,(150233/500000)⟩⟩,
   .regular ⟨.polynomial 20,[288, 15, 8],⟨areaIndex (2,4,7),true,(282557/1000000)⟩⟩, .regular ⟨.polynomial 21,[9, 10, 276],⟨areaIndex (4,7,9),true,(287707/1000000)⟩⟩,
   .support 22 ⟨areaIndex (3,7,9), areaIndex (1,3,7), areaIndex (1,3,9), (1023/1000)⟩ [21, 7] ⟨areaIndex (1,3,9),true,(72581/500000)⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[277, 4, 15, 236, 5, 302, 294],⟨areaIndex (2,7,9),true,(46273/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[277, 4, 16, 21, 310, 31, 289],⟨areaIndex (4,5,7),true,(104997/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,2,3, false⟩,[277, 293, 37, 8, 321, 299],⟨areaIndex (2,3,8),true,(112707/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,5, false⟩,[32, 21, 308, 23, 315, 299, 19],⟨areaIndex (3,5,7),true,(201281/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[248, 0, 294, 7, 248],⟨areaIndex (2,3,7),false,(612719/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,7), 8,0,4, true⟩,[0, 289, 23, 2, 36, 318, 19],⟨areaIndex (0,4,8),true,(6383/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[276, 4, 296, 8, 37, 323],⟨areaIndex (0,2,7),true,(103191/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(103191/1000000)⟩, ⟨areaIndex (0,4,8),true,(6383/31250)⟩, ⟨areaIndex (2,3,7),false,(612719/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(201281/1000000)⟩, ⟨areaIndex (2,3,8),true,(112707/1000000)⟩, ⟨areaIndex (4,5,7),true,(104997/500000)⟩,
   ⟨areaIndex (2,7,9),true,(46273/250000)⟩, ⟨areaIndex (1,3,9),true,(72581/500000)⟩, ⟨areaIndex (4,7,9),true,(287707/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(282557/1000000)⟩, ⟨areaIndex (2,3,7),true,(150233/500000)⟩, ⟨areaIndex (1,3,7),true,(140707/500000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,2,4, true⟩,[277, 5, 297, 9, 277],⟨areaIndex (2,4,7),false,(144421/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,7), 8,3,9, true⟩,[0, 19, 26, 299, 302, 293, 30],⟨areaIndex (3,8,9),true,(8043/62500)⟩⟩,
   .regular ⟨.polynomial 25,[314, 20],⟨areaIndex (0,2,4),true,(347319/500000)⟩⟩, .regular ⟨.polynomial 26,[21, 20],⟨areaIndex (2,4,5),true,(13901/20000)⟩⟩,
   .regular ⟨.polynomial 28,[286, 5, 302],⟨areaIndex (0,2,8),false,(291711/500000)⟩⟩, .regular ⟨.polynomial 29,[5, 317, 30],⟨areaIndex (0,2,8),true,(3637/12500)⟩⟩,
   .regular ⟨.polynomial 30,[6, 317, 12],⟨areaIndex (0,2,9),true,(381283/1000000)⟩⟩, .regular ⟨.polynomial 31,[31, 317, 5],⟨areaIndex (0,3,9),true,(380851/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[9, 318, 27],⟨areaIndex (0,4,9),true,(15887/40000)⟩⟩, .regular ⟨.polynomial 39,[13, 34, 300],⟨areaIndex (2,3,7),true,(75119/250000)⟩⟩,
   .regular ⟨.polynomial 40,[307, 16, 26],⟨areaIndex (2,5,9),true,(12607/31250)⟩⟩, .regular ⟨.polynomial 33,[302, 9, 296],⟨areaIndex (3,7,9),true,(4917/15625)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(4917/15625)⟩, ⟨areaIndex (2,5,9),true,(12607/31250)⟩, ⟨areaIndex (2,3,7),true,(75119/250000)⟩,
   ⟨areaIndex (0,4,9),true,(15887/40000)⟩, ⟨areaIndex (0,3,9),true,(380851/1000000)⟩, ⟨areaIndex (0,2,9),true,(381283/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(3637/12500)⟩, ⟨areaIndex (0,2,8),false,(291711/500000)⟩, ⟨areaIndex (2,4,5),true,(13901/20000)⟩,
   ⟨areaIndex (0,2,4),true,(347319/500000)⟩, ⟨areaIndex (3,8,9),true,(8043/62500)⟩, ⟨areaIndex (2,4,7),false,(144421/250000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 4,[338, 310, 6, 316, 294],⟨areaIndex (2,3,8),true,(28177/250000)⟩⟩, .regular ⟨.polynomial 5,[10, 310, 337, 22, 290],⟨areaIndex (0,2,7),true,(12899/125000)⟩⟩,
   .regular ⟨.polynomial 41,[25, 324, 305, 28, 320, 325, 293],⟨areaIndex (1,7,8),true,(1909/20000)⟩⟩, .regular ⟨.polynomial 42,[5, 325, 306, 8, 2, 326, 294],⟨areaIndex (2,7,8),true,(94797/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[38, 314, 307, 13, 328, 320, 15],⟨areaIndex (0,3,8),true,(159171/1000000)⟩⟩, .regular ⟨.polynomial 9,[20, 315, 34, 321, 308, 13, 16],⟨areaIndex (3,5,8),true,(20449/125000)⟩⟩,
   .regular ⟨.polynomial 10,[6, 342, 329, 321, 10, 315, 294],⟨areaIndex (0,3,7),true,(34953/200000)⟩⟩, .regular ⟨.polynomial 11,[27, 343, 330, 15, 10, 316, 295],⟨areaIndex (0,4,7),true,(173557/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[31, 9, 8, 272, 27, 317, 271],⟨areaIndex (1,7,9),true,(44497/250000)⟩⟩, .regular ⟨.polynomial 14,[325, 333, 341, 5, 18, 312, 304],⟨areaIndex (4,7,8),true,(94793/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[18, 334, 338, 6, 346, 0, 304],⟨areaIndex (5,7,8),true,(46709/500000)⟩⟩, .regular ⟨.polynomial 37,[331, 334, 342, 2, 350, 11, 307],⟨areaIndex (5,7,9),true,(125341/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(125341/1000000)⟩, ⟨areaIndex (5,7,8),true,(46709/500000)⟩, ⟨areaIndex (4,7,8),true,(94793/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(44497/250000)⟩, ⟨areaIndex (0,4,7),true,(173557/1000000)⟩, ⟨areaIndex (0,3,7),true,(34953/200000)⟩,
   ⟨areaIndex (3,5,8),true,(20449/125000)⟩, ⟨areaIndex (0,3,8),true,(159171/1000000)⟩, ⟨areaIndex (2,7,8),true,(94797/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(1909/20000)⟩, ⟨areaIndex (0,2,7),true,(12899/125000)⟩, ⟨areaIndex (2,3,8),true,(28177/250000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 16,[308, 267, 5],⟨areaIndex (1,3,7),false,(55109/100000)⟩⟩, .regular ⟨.polynomial 38,[268, 336, 4],⟨areaIndex (0,1,9),true,(106403/250000)⟩⟩,
   .regular ⟨.polynomial 17,[12, 338, 10],⟨areaIndex (0,2,8),true,(290989/1000000)⟩⟩, .regular ⟨.polynomial 18,[13, 338, 33],⟨areaIndex (0,2,9),true,(95321/250000)⟩⟩,
   .regular ⟨.polynomial 44,[334, 13, 319],⟨areaIndex (1,3,7),true,(5629/20000)⟩⟩, .regular ⟨.polynomial 19,[16, 13, 320],⟨areaIndex (2,3,7),true,(60101/200000)⟩⟩,
   .regular ⟨.polynomial 20,[328, 14, 8],⟨areaIndex (2,4,7),true,(28259/100000)⟩⟩, .support 22 ⟨areaIndex (3,7,9), areaIndex (1,3,7), areaIndex (1,3,9), (1023/1000)⟩ [19, 6] ⟨areaIndex (1,3,9),true,(29033/200000)⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[316, 3, 13, 275, 4, 341, 333],⟨areaIndex (2,7,9),true,(185151/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[316, 3, 14, 19, 349, 29, 328],⟨areaIndex (4,5,7),true,(210001/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,2,3, false⟩,[316, 332, 35, 7, 360, 338],⟨areaIndex (2,3,8),true,(14089/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,5, false⟩,[30, 19, 347, 21, 354, 338, 17],⟨areaIndex (3,5,7),true,(201287/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(201287/1000000)⟩, ⟨areaIndex (2,3,8),true,(14089/125000)⟩, ⟨areaIndex (4,5,7),true,(210001/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(185151/1000000)⟩, ⟨areaIndex (1,3,9),true,(29033/200000)⟩, ⟨areaIndex (2,4,7),true,(28259/100000)⟩,
   ⟨areaIndex (2,3,7),true,(60101/200000)⟩, ⟨areaIndex (1,3,7),true,(5629/20000)⟩, ⟨areaIndex (0,2,9),true,(95321/250000)⟩,
   ⟨areaIndex (0,2,8),true,(290989/1000000)⟩, ⟨areaIndex (0,1,9),true,(106403/250000)⟩, ⟨areaIndex (1,3,7),false,(55109/100000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[287, 0, 333, 6, 287],⟨areaIndex (2,3,7),false,(612713/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,7), 8,0,4, true⟩,[0, 328, 21, 2, 34, 357, 17],⟨areaIndex (0,4,8),true,(204263/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[315, 4, 335, 7, 35, 362],⟨areaIndex (0,2,7),true,(20639/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,4, true⟩,[316, 5, 336, 8, 316],⟨areaIndex (2,4,7),false,(577677/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,7), 8,3,9, true⟩,[0, 18, 24, 338, 341, 332, 28],⟨areaIndex (3,8,9),true,(128689/1000000)⟩⟩, .regular ⟨.polynomial 25,[353, 19],⟨areaIndex (0,2,4),true,(694643/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[20, 19],⟨areaIndex (2,4,5),true,(695061/1000000)⟩⟩, .regular ⟨.polynomial 30,[4, 354, 10],⟨areaIndex (0,2,9),true,(190673/500000)⟩⟩,
   .regular ⟨.polynomial 31,[27, 354, 3],⟨areaIndex (0,3,9),true,(19043/50000)⟩⟩, .regular ⟨.polynomial 39,[10, 29, 336],⟨areaIndex (2,3,7),true,(300509/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[343, 13, 22],⟨areaIndex (2,5,9),true,(100873/250000)⟩⟩, .regular ⟨.polynomial 33,[338, 6, 332],⟨areaIndex (3,7,9),true,(314689/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(314689/1000000)⟩, ⟨areaIndex (2,5,9),true,(100873/250000)⟩, ⟨areaIndex (2,3,7),true,(300509/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(19043/50000)⟩, ⟨areaIndex (0,2,9),true,(190673/500000)⟩, ⟨areaIndex (2,4,5),true,(695061/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(694643/1000000)⟩, ⟨areaIndex (3,8,9),true,(128689/1000000)⟩, ⟨areaIndex (2,4,7),false,(577677/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(20639/200000)⟩, ⟨areaIndex (0,4,8),true,(204263/1000000)⟩, ⟨areaIndex (2,3,7),false,(612713/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 5,[6, 345, 372, 17, 325],⟨areaIndex (0,2,7),true,(25799/250000)⟩⟩, .regular ⟨.polynomial 41,[20, 359, 340, 23, 355, 360, 328],⟨areaIndex (1,7,8),true,(19093/200000)⟩⟩,
   .regular ⟨.polynomial 42,[4, 360, 341, 6, 15, 361, 329],⟨areaIndex (2,7,8),true,(94809/1000000)⟩⟩, .regular ⟨.polynomial 35,[32, 349, 342, 9, 363, 355, 11],⟨areaIndex (0,3,8),true,(6367/40000)⟩⟩,
   .regular ⟨.polynomial 10,[4, 376, 363, 355, 7, 349, 328],⟨areaIndex (0,3,7),true,(87383/500000)⟩⟩, .regular ⟨.polynomial 43,[24, 6, 5, 305, 21, 350, 304],⟨areaIndex (1,7,9),true,(89013/500000)⟩⟩,
   .regular ⟨.polynomial 14,[358, 366, 374, 3, 12, 345, 337],⟨areaIndex (4,7,8),true,(47397/500000)⟩⟩, .regular ⟨.polynomial 15,[12, 367, 371, 4, 379, 0, 337],⟨areaIndex (5,7,8),true,(4671/50000)⟩⟩,
   .regular ⟨.polynomial 38,[299, 367, 2],⟨areaIndex (0,1,9),true,(8513/20000)⟩⟩, .regular ⟨.polynomial 17,[8, 369, 6],⟨areaIndex (0,2,8),true,(58201/200000)⟩⟩,
   .regular ⟨.polynomial 18,[9, 369, 25],⟨areaIndex (0,2,9),true,(381347/1000000)⟩⟩, .regular ⟨.polynomial 45,[7, 369, 18],⟨areaIndex (0,3,9),true,(5951/15625)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(5951/15625)⟩, ⟨areaIndex (0,2,9),true,(381347/1000000)⟩, ⟨areaIndex (0,2,8),true,(58201/200000)⟩,
   ⟨areaIndex (0,1,9),true,(8513/20000)⟩, ⟨areaIndex (5,7,8),true,(4671/50000)⟩, ⟨areaIndex (4,7,8),true,(47397/500000)⟩,
   ⟨areaIndex (1,7,9),true,(89013/500000)⟩, ⟨areaIndex (0,3,7),true,(87383/500000)⟩, ⟨areaIndex (0,3,8),true,(6367/40000)⟩,
   ⟨areaIndex (2,7,8),true,(94809/1000000)⟩, ⟨areaIndex (1,7,8),true,(19093/200000)⟩, ⟨areaIndex (0,2,7),true,(25799/250000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 44,[366, 10, 351],⟨areaIndex (1,3,7),true,(56293/200000)⟩⟩, .regular ⟨.polynomial 19,[26, 10, 352],⟨areaIndex (2,3,7),true,(300521/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[360, 11, 7],⟨areaIndex (2,4,7),true,(282603/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[347, 2, 10, 306, 4, 372, 364],⟨areaIndex (2,7,9),true,(23147/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[347, 2, 11, 15, 380, 21, 359],⟨areaIndex (4,5,7),true,(210003/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,2,3, false⟩,[347, 363, 27, 7, 391, 369],⟨areaIndex (2,3,8),true,(56357/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[343, 1, 363, 3, 24, 390],⟨areaIndex (0,2,7),true,(103197/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,4, true⟩,[344, 2, 364, 4, 344],⟨areaIndex (2,4,7),false,(23107/40000)⟩⟩,
   .regular ⟨.polynomial 25,[380, 13],⟨areaIndex (0,2,4),true,(173661/250000)⟩⟩, .regular ⟨.polynomial 26,[14, 13],⟨areaIndex (2,4,5),true,(86883/125000)⟩⟩,
   .regular ⟨.polynomial 30,[3, 381, 6],⟨areaIndex (0,2,9),true,(381373/1000000)⟩⟩, .regular ⟨.polynomial 39,[5, 20, 362],⟨areaIndex (2,3,7),true,(300523/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(300523/1000000)⟩, ⟨areaIndex (0,2,9),true,(381373/1000000)⟩, ⟨areaIndex (2,4,5),true,(86883/125000)⟩,
   ⟨areaIndex (0,2,4),true,(173661/250000)⟩, ⟨areaIndex (2,4,7),false,(23107/40000)⟩, ⟨areaIndex (0,2,7),true,(103197/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(56357/500000)⟩, ⟨areaIndex (4,5,7),true,(210003/1000000)⟩, ⟨areaIndex (2,7,9),true,(23147/125000)⟩,
   ⟨areaIndex (2,4,7),true,(282603/1000000)⟩, ⟨areaIndex (2,3,7),true,(300521/1000000)⟩, ⟨areaIndex (1,3,7),true,(56293/200000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 41,[11, 382, 363, 15, 378, 383, 351],⟨areaIndex (1,7,8),true,(95471/1000000)⟩⟩, .regular ⟨.polynomial 42,[1, 383, 364, 2, 7, 384, 352],⟨areaIndex (2,7,8),true,(18963/200000)⟩⟩,
   .regular ⟨.polynomial 35,[21, 372, 365, 5, 386, 378, 6],⟨areaIndex (0,3,8),true,(19897/125000)⟩⟩, .regular ⟨.polynomial 10,[27, 399, 386, 378, 15, 372, 351],⟨areaIndex (0,3,7),true,(174767/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[380, 388, 396, 2, 7, 367, 359],⟨areaIndex (4,7,8),true,(18959/200000)⟩⟩, .regular ⟨.polynomial 46,[320, 389, 4],⟨areaIndex (0,1,8),true,(68619/200000)⟩⟩,
   .regular ⟨.polynomial 45,[3, 388, 37],⟨areaIndex (0,3,9),true,(76173/200000)⟩⟩, .regular ⟨.polynomial 19,[13, 5, 370],⟨areaIndex (2,3,7),true,(300529/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[378, 6, 3],⟨areaIndex (2,4,7),true,(28261/100000)⟩⟩, .regular ⟨.polynomial 47,[11],⟨areaIndex (2,3,4),false,(38117/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[365, 2, 6, 15, 398, 12, 377],⟨areaIndex (4,5,7),true,(42001/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[360, 0, 380, 2, 14, 407],⟨areaIndex (0,2,7),true,(51599/500000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(51599/500000)⟩, ⟨areaIndex (4,5,7),true,(42001/200000)⟩, ⟨areaIndex (2,3,4),false,(38117/125000)⟩,
   ⟨areaIndex (2,4,7),true,(28261/100000)⟩, ⟨areaIndex (2,3,7),true,(300529/1000000)⟩, ⟨areaIndex (0,3,9),true,(76173/200000)⟩,
   ⟨areaIndex (0,1,8),true,(68619/200000)⟩, ⟨areaIndex (4,7,8),true,(18959/200000)⟩, ⟨areaIndex (0,3,7),true,(174767/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(19897/125000)⟩, ⟨areaIndex (2,7,8),true,(18963/200000)⟩, ⟨areaIndex (1,7,8),true,(95471/1000000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(68619/200000)⟩, ⟨areaIndex (0,2,3),true,(347/500)⟩, ⟨areaIndex (0,2,7),true,(51599/500000)⟩,
   ⟨areaIndex (0,3,8),true,(19897/125000)⟩, ⟨areaIndex (0,3,9),true,(76173/200000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,4),false,(38117/125000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(314689/1000000)⟩]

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
  have hsub : exported.all (state29.contains) = true := by decide +kernel
  intro e he
  exact hb30 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABSE.RppppmStage1
