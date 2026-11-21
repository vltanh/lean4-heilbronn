module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_EF/rppmmp-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RppmmpStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(8937/31250)), ((21139/200000),(248177/500000)), ((245459/500000),(881577/1000000)), ((83193/200000),(907/1000)), ((21139/200000),(293619/500000)), ((221037/500000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((132049/500000),(702907/1000000)), ((145531/500000),(333687/500000)), ((5153/20000),(907/1000)), ((8292/15625),(907/1000)), ((159939/200000),(1)), ((119863/1000000),(724319/1000000))]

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
   Bracket.fact (0,3,7) true, Bracket.fact (2,4,7) true, Bracket.fact (2,4,8) false,
   Bracket.fact (3,5,8) false, Bracket.fact (4,8,9) true, Bracket.fact (1,7,9) false,
   Bracket.fact (1,3,7) true, Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true,
   Bracket.fact (0,2,7) true, Bracket.fact (0,2,8) true, Bracket.fact (0,3,8) true,
   Bracket.fact (4,7,9) true, Bracket.fact (0,7,9) false, Bracket.fact (0,8,9) false,
   Bracket.fact (5,8,9) false, Bracket.fact (3,5,7) true]

def seeds : List Endpoint :=
  [⟨areaIndex (4,7,9),false,(590338100647/1000000000000)⟩, ⟨areaIndex (3,4,5),false,(286629098471/500000000000)⟩, ⟨areaIndex (2,4,9),false,(788106338137/1000000000000)⟩,
   ⟨areaIndex (2,3,4),false,(858479261/1000000000)⟩, ⟨areaIndex (1,4,9),false,(178861/200000)⟩, ⟨areaIndex (1,3,4),false,(178861/200000)⟩,
   ⟨areaIndex (1,2,9),false,(280993037179/500000000000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(84884049911/100000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,9),true,(279/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,7),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(279/1000)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(279/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,4,9),true,(347/500)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (1,3,9),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,4),true,(347/500)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(279/1000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩,
   ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,8),true,(279/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩,
   ⟨areaIndex (0,3,4),true,(347/500)⟩, ⟨areaIndex (0,2,8),true,(279/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩,
   ⟨areaIndex (0,2,3),true,(66306200409/250000000000)⟩, ⟨areaIndex (0,1,8),true,(93/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(21139/200000)⟩, ⟨areaIndex (0,1,3),true,(15115950089/100000000000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,7,9) true false
      [((1),[8, 13]), ((-1),[8]), ((-1),[4, 13]), ((-1),[9, 12]), ((1),[4, 9]), ((1),[12])] (590338100647/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (286629098471/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (788106338137/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (858479261/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,2,9) true false
      [((1),[2, 13]), ((-1),[1, 13])] (280993037179/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (84884049911/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (66306200409/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (21139/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (15115950089/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,3,4) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (1,3,4) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (1,4,9) 8

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨1,0,2,4,9⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨1,2,3,4,9⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨1,3,4,7,8⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨3,0,2,4,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨4,0,1,3,5⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨4,0,1,3,7⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨4,0,7,8,9⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨4,1,7,8,9⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 0 3 1 2 7 8

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 0 3 1 4 7 8

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 0 3 2 4 8 9

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 1 4 0 3 7 9

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 1 8 0 4 7 9

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 4 9 0 1 3 7

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 4 9 0 2 3 8

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 7 8 0 1 3 4

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .affine (0,2,7,8)

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .affine (0,3,4,8)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (0,3,7,8)

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .affine (1,2,7,8)

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .affine (1,3,4,8)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (1,3,7,8)

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .affine (1,4,8,9)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (2,3,4,8)

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (2,4,8,9)

def clause27 : Clause := [(relation27.index facts true).getD []]

def terms28 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms29 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms30 : SignedPoly := [((-10137/20000),[]), ((1),[(0,3,4)]), ((-1),[(0,7,8)]), ((-1),[(4,7,8)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 4 0 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation31 : Relation := .fan (0,3,4) 7

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .fan (0,3,5) 7

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .fan (1,2,4) 7

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .fan (1,2,8) 7

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .fan (1,8,9) 7

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .fan (2,4,5) 7

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .fan (2,4,9) 8

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .plucker ⟨3,1,2,4,9⟩

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .plucker ⟨4,0,3,7,8⟩

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .plucker ⟨4,1,3,7,8⟩

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .six 2 4 1 3 7 8

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .six 2 4 1 7 8 9

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .affine (3,4,7,8)

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .affine (4,7,8,9)

def clause44 : Clause := [(relation44.index facts false).getD []]

def terms45 : SignedPoly := [((1),[(1,2,8),(1,3,8)]), ((-1023/1000),[(1,2,8)]), ((1023/1000),[(1,2,3)])]

def clause45 : Clause := [(terms45.index facts).getD []]

theorem clause45_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause45).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms45 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 2) (c := 9) (d := 3) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms45,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation46 : Relation := .plucker ⟨4,1,2,3,8⟩

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .six 3 8 1 2 4 9

def clause47 : Clause := [(relation47.index facts false).getD []]

def terms48 : SignedPoly := [((-10137/20000),[]), ((-1),[(0,4,9)]), ((-1),[(0,7,8)]), ((-1),[(4,7,8)])]

def clause48 : Clause := [(terms48.index facts).getD []]

theorem clause48_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause48).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms48 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 9 4 0 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms48,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation49 : Relation := .affine (1,2,4,7)

def clause49 : Clause := [(relation49.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   clause28_holds S hs,
   clause29_holds S hs,
   clause30_holds S hs,
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   clause45_holds S hs,
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   clause48_holds S hs,
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[9, 40, 20],⟨areaIndex (0,3,8),false,(662841/1000000)⟩⟩, .regular ⟨.polynomial 1,[6, 33, 21],⟨areaIndex (1,3,8),false,(141661/200000)⟩⟩,
   .regular ⟨.polynomial 2,[6, 34, 13],⟨areaIndex (1,8,9),false,(141661/200000)⟩⟩, .regular ⟨.polynomial 3,[57, 34, 55, 39, 10],⟨areaIndex (0,1,9),true,(47927/500000)⟩⟩,
   .regular ⟨.polynomial 4,[42, 37, 40, 39, 8],⟨areaIndex (1,2,3),true,(101183/1000000)⟩⟩, .regular ⟨.polynomial 5,[40, 35, 39, 37, 3],⟨areaIndex (1,4,7),true,(25833/250000)⟩⟩,
   .regular ⟨.polynomial 6,[54, 25, 51, 35, 9],⟨areaIndex (0,3,9),true,(103913/1000000)⟩⟩, .regular ⟨.polynomial 7,[59, 29, 48, 42, 16],⟨areaIndex (1,4,5),true,(4431/40000)⟩⟩,
   .regular ⟨.polynomial 8,[60, 29, 53, 2, 13],⟨areaIndex (0,4,7),true,(113161/1000000)⟩⟩, .regular ⟨.polynomial 9,[0, 20, 48, 22, 9],⟨areaIndex (0,4,8),true,(127157/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[4, 21, 41, 23, 10],⟨areaIndex (1,4,8),true,(125609/1000000)⟩⟩, .regular ⟨.polynomial 11,[34, 64, 41, 59, 48, 54, 10],⟨areaIndex (1,2,7),true,(19513/200000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(19513/200000)⟩, ⟨areaIndex (1,4,8),true,(125609/1000000)⟩, ⟨areaIndex (0,4,8),true,(127157/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(113161/1000000)⟩, ⟨areaIndex (1,4,5),true,(4431/40000)⟩, ⟨areaIndex (0,3,9),true,(103913/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(25833/250000)⟩, ⟨areaIndex (1,2,3),true,(101183/1000000)⟩, ⟨areaIndex (0,1,9),true,(47927/500000)⟩,
   ⟨areaIndex (1,8,9),false,(141661/200000)⟩, ⟨areaIndex (1,3,8),false,(141661/200000)⟩, ⟨areaIndex (0,3,8),false,(662841/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[25, 65, 42, 57, 1, 55, 11],⟨areaIndex (1,4,7),true,(136203/1000000)⟩⟩, .regular ⟨.polynomial 13,[39, 6, 24, 61, 38, 55, 22],⟨areaIndex (2,8,9),true,(26429/200000)⟩⟩,
   .regular ⟨.polynomial 14,[57, 45, 30, 66, 7, 1, 19],⟨areaIndex (0,7,9),true,(98987/1000000)⟩⟩, .regular ⟨.polynomial 15,[27, 64, 0, 4, 54, 45, 12],⟨areaIndex (0,4,7),true,(36327/250000)⟩⟩,
   .regular ⟨.polynomial 16,[69, 28, 59, 47, 66, 35, 24],⟨areaIndex (1,3,7),true,(5243/40000)⟩⟩, .regular ⟨.polynomial 17,[65, 28, 59, 42, 63, 36, 25],⟨areaIndex (2,3,8),true,(145947/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[71, 31, 63, 48, 70, 35, 23],⟨areaIndex (0,7,8),true,(309/3125)⟩⟩, .regular ⟨.polynomial 19,[66, 0, 42],⟨areaIndex (0,2,8),true,(3561/12500)⟩⟩,
   .regular ⟨.polynomial 20,[29, 10, 40],⟨areaIndex (0,3,8),false,(157171/250000)⟩⟩, .regular ⟨.polynomial 21,[64, 2, 38],⟨areaIndex (0,3,8),true,(3561/12500)⟩⟩,
   .regular ⟨.polynomial 22,[10, 52, 45],⟨areaIndex (1,2,8),true,(56713/200000)⟩⟩, .regular ⟨.polynomial 23,[28, 12, 43],⟨areaIndex (1,3,8),false,(42231/62500)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,3,8),false,(42231/62500)⟩, ⟨areaIndex (1,2,8),true,(56713/200000)⟩, ⟨areaIndex (0,3,8),true,(3561/12500)⟩,
   ⟨areaIndex (0,3,8),false,(157171/250000)⟩, ⟨areaIndex (0,2,8),true,(3561/12500)⟩, ⟨areaIndex (0,7,8),true,(309/3125)⟩,
   ⟨areaIndex (2,3,8),true,(145947/1000000)⟩, ⟨areaIndex (1,3,7),true,(5243/40000)⟩, ⟨areaIndex (0,4,7),true,(36327/250000)⟩,
   ⟨areaIndex (0,7,9),true,(98987/1000000)⟩, ⟨areaIndex (2,8,9),true,(26429/200000)⟩, ⟨areaIndex (1,4,7),true,(136203/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[7, 54, 41],⟨areaIndex (1,3,8),true,(12683/40000)⟩⟩, .regular ⟨.polynomial 25,[14, 29, 36],⟨areaIndex (1,8,9),false,(42231/62500)⟩⟩,
   .regular ⟨.polynomial 26,[8, 52, 46],⟨areaIndex (2,3,4),true,(331947/1000000)⟩⟩, .regular ⟨.polynomial 27,[53, 13, 38],⟨areaIndex (2,4,9),true,(63629/200000)⟩⟩,
   .regular ⟨.polynomial 28,[50],⟨areaIndex (2,3,5),false,(721/1000)⟩⟩, .regular ⟨.polynomial 29,[2],⟨areaIndex (2,4,5),false,(668053/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[58],⟨areaIndex (2,3,4),false,(721/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,9, false⟩,[40, 52, 15, 74, 27, 64, 62],⟨areaIndex (1,7,9),true,(19973/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,2,3, false⟩,[41, 53, 16, 75, 80, 5],⟨areaIndex (2,3,7),true,(123543/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,1,2, false⟩,[12, 50, 14, 76, 87, 28, 10],⟨areaIndex (1,2,7),true,(30619/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,4,5, false⟩,[13, 51, 15, 77, 75, 56, 48],⟨areaIndex (4,5,7),true,(61127/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[40, 55, 24, 10, 86, 79, 76],⟨areaIndex (0,5,8),true,(29781/250000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(29781/250000)⟩, ⟨areaIndex (4,5,7),true,(61127/500000)⟩, ⟨areaIndex (1,2,7),true,(30619/250000)⟩,
   ⟨areaIndex (2,3,7),true,(123543/1000000)⟩, ⟨areaIndex (1,7,9),true,(19973/125000)⟩, ⟨areaIndex (2,3,4),false,(721/1000)⟩,
   ⟨areaIndex (2,4,5),false,(668053/1000000)⟩, ⟨areaIndex (2,3,5),false,(721/1000)⟩, ⟨areaIndex (2,4,9),true,(63629/200000)⟩,
   ⟨areaIndex (2,3,4),true,(331947/1000000)⟩, ⟨areaIndex (1,8,9),false,(42231/62500)⟩, ⟨areaIndex (1,3,8),true,(12683/40000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[41, 56, 25, 11, 72, 65, 8],⟨areaIndex (2,8,9),true,(21603/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[13, 54, 67, 20, 88, 81, 1],⟨areaIndex (0,5,7),true,(123667/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,0,4, true⟩,[12, 48, 6, 68, 90, 28, 77],⟨areaIndex (0,4,7),true,(95871/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,3, true⟩,[8, 59, 65, 21, 87, 48],⟨areaIndex (0,3,8),false,(595651/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[9, 60, 66, 22, 35, 45],⟨areaIndex (1,3,8),false,(325273/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[12, 59, 65, 8, 95, 94, 92],⟨areaIndex (0,1,7),true,(100501/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[12, 7, 66, 69, 11, 43],⟨areaIndex (3,4,7),false,(600063/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,1,2, true⟩,[45, 54, 6, 69, 50, 49],⟨areaIndex (1,2,8),false,(164771/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[1, 57, 61, 64, 88, 85, 6],⟨areaIndex (0,5,8),true,(126579/1000000)⟩⟩, .regular ⟨.polynomial 30,[26, 58],⟨areaIndex (0,3,4),true,(69873/100000)⟩⟩,
   .regular ⟨.polynomial 31,[55, 89, 7],⟨areaIndex (3,4,7),false,(564099/1000000)⟩⟩, .regular ⟨.polynomial 32,[90, 9, 65],⟨areaIndex (0,3,5),true,(309667/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(309667/1000000)⟩, ⟨areaIndex (3,4,7),false,(564099/1000000)⟩, ⟨areaIndex (0,3,4),true,(69873/100000)⟩,
   ⟨areaIndex (0,5,8),true,(126579/1000000)⟩, ⟨areaIndex (1,2,8),false,(164771/250000)⟩, ⟨areaIndex (3,4,7),false,(600063/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(100501/1000000)⟩, ⟨areaIndex (1,3,8),false,(325273/500000)⟩, ⟨areaIndex (0,3,8),false,(595651/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(95871/500000)⟩, ⟨areaIndex (0,5,7),true,(123667/1000000)⟩, ⟨areaIndex (2,8,9),true,(21603/125000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 33,[14, 35, 75],⟨areaIndex (1,2,4),true,(351679/1000000)⟩⟩, .regular ⟨.polynomial 34,[15, 79, 72],⟨areaIndex (1,2,8),true,(77119/250000)⟩⟩,
   .regular ⟨.polynomial 35,[80, 18, 60],⟨areaIndex (1,8,9),true,(43223/125000)⟩⟩, .regular ⟨.polynomial 36,[78, 75, 16],⟨areaIndex (2,4,5),true,(154127/500000)⟩⟩,
   .regular ⟨.polynomial 37,[78, 15, 63],⟨areaIndex (2,4,9),true,(44853/125000)⟩⟩, .regular ⟨.polynomial 4,[4, 86, 89, 88, 57],⟨areaIndex (1,2,3),true,(108741/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[0, 73, 89, 83, 23],⟨areaIndex (1,3,9),true,(103543/1000000)⟩⟩, .regular ⟨.polynomial 39,[9, 68, 16, 75, 8],⟨areaIndex (0,4,8),true,(146807/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[91, 69, 43, 76, 9],⟨areaIndex (1,4,8),true,(136871/1000000)⟩⟩, .regular ⟨.polynomial 12,[70, 110, 87, 11, 0, 100, 17],⟨areaIndex (1,4,7),true,(9629/62500)⟩⟩,
   .regular ⟨.polynomial 41,[41, 84, 88, 31, 33, 85, 65],⟨areaIndex (3,7,8),true,(18701/200000)⟩⟩, .regular ⟨.polynomial 42,[89, 6, 8, 86, 27, 85, 66],⟨areaIndex (7,8,9),true,(103609/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(103609/1000000)⟩, ⟨areaIndex (3,7,8),true,(18701/200000)⟩, ⟨areaIndex (1,4,7),true,(9629/62500)⟩,
   ⟨areaIndex (1,4,8),true,(136871/1000000)⟩, ⟨areaIndex (0,4,8),true,(146807/1000000)⟩, ⟨areaIndex (1,3,9),true,(103543/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(108741/1000000)⟩, ⟨areaIndex (2,4,9),true,(44853/125000)⟩, ⟨areaIndex (2,4,5),true,(154127/500000)⟩,
   ⟨areaIndex (1,8,9),true,(43223/125000)⟩, ⟨areaIndex (1,2,8),true,(77119/250000)⟩, ⟨areaIndex (1,2,4),true,(351679/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 16,[113, 72, 103, 91, 18, 79, 68],⟨areaIndex (1,3,7),true,(32967/250000)⟩⟩, .regular ⟨.polynomial 17,[109, 72, 39, 8, 41, 80, 69],⟨areaIndex (2,3,8),true,(17427/100000)⟩⟩,
   .regular ⟨.polynomial 18,[115, 75, 16, 92, 114, 3, 67],⟨areaIndex (0,7,8),true,(12429/125000)⟩⟩, .regular ⟨.polynomial 24,[2, 93, 4],⟨areaIndex (1,3,8),true,(318373/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[2, 90, 84],⟨areaIndex (2,3,4),true,(36027/100000)⟩⟩, .regular ⟨.polynomial 43,[85, 6, 78],⟨areaIndex (3,4,7),true,(55901/200000)⟩⟩,
   .regular ⟨.polynomial 44,[79, 77, 6],⟨areaIndex (4,7,9),true,(289609/1000000)⟩⟩, .support 45 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [17, 26] ⟨areaIndex (1,2,3),true,(112309/1000000)⟩,
   .regular ⟨.polynomial 29,[16],⟨areaIndex (2,3,4),false,(345873/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,9, false⟩,[78, 3, 30, 112, 65, 14, 100],⟨areaIndex (1,7,9),true,(40781/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,1,2, false⟩,[30, 11, 7, 113, 124, 2, 20],⟨areaIndex (1,2,7),true,(25973/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[27, 94, 101, 0, 63, 19, 85],⟨areaIndex (4,5,7),true,(125881/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(125881/1000000)⟩, ⟨areaIndex (1,2,7),true,(25973/200000)⟩, ⟨areaIndex (1,7,9),true,(40781/250000)⟩,
   ⟨areaIndex (2,3,4),false,(345873/500000)⟩, ⟨areaIndex (1,2,3),true,(112309/1000000)⟩, ⟨areaIndex (4,7,9),true,(289609/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(55901/200000)⟩, ⟨areaIndex (2,3,4),true,(36027/100000)⟩, ⟨areaIndex (1,3,8),true,(318373/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(12429/125000)⟩, ⟨areaIndex (2,3,8),true,(17427/100000)⟩, ⟨areaIndex (1,3,7),true,(32967/250000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[77, 92, 15, 8, 108, 101, 19],⟨areaIndex (2,8,9),true,(187633/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,4, true⟩,[32, 14, 103, 12, 125, 27, 17],⟨areaIndex (0,4,7),true,(99403/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[33, 15, 104, 13, 125, 26, 29],⟨areaIndex (0,5,7),true,(6539/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,3, true⟩,[6, 95, 101, 13, 123, 84],⟨areaIndex (0,3,8),false,(584943/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[7, 96, 102, 14, 8, 81],⟨areaIndex (1,3,8),false,(638741/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[30, 90, 18, 97, 29, 118, 2],⟨areaIndex (0,5,8),true,(134949/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[15, 91],⟨areaIndex (0,3,4),true,(349641/500000)⟩⟩, .regular ⟨.polynomial 31,[88, 122, 5],⟨areaIndex (3,4,7),false,(111407/200000)⟩⟩,
   .regular ⟨.polynomial 32,[123, 5, 98],⟨areaIndex (0,3,5),true,(15839/50000)⟩⟩, .regular ⟨.polynomial 33,[10, 23, 108],⟨areaIndex (1,2,4),true,(376929/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[11, 112, 105],⟨areaIndex (1,2,8),true,(63173/200000)⟩⟩, .regular ⟨.polynomial 35,[113, 13, 23],⟨areaIndex (1,8,9),true,(359733/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(359733/1000000)⟩, ⟨areaIndex (1,2,8),true,(63173/200000)⟩, ⟨areaIndex (1,2,4),true,(376929/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(15839/50000)⟩, ⟨areaIndex (3,4,7),false,(111407/200000)⟩, ⟨areaIndex (0,3,4),true,(349641/500000)⟩,
   ⟨areaIndex (0,5,8),true,(134949/1000000)⟩, ⟨areaIndex (1,3,8),false,(638741/1000000)⟩, ⟨areaIndex (0,3,8),false,(584943/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(6539/50000)⟩, ⟨areaIndex (0,4,7),true,(99403/500000)⟩, ⟨areaIndex (2,8,9),true,(187633/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 36,[111, 108, 12],⟨areaIndex (2,4,5),true,(311881/1000000)⟩⟩, .regular ⟨.polynomial 37,[111, 12, 96],⟨areaIndex (2,4,9),true,(373633/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[4, 31, 122, 121, 90],⟨areaIndex (1,2,3),true,(115811/1000000)⟩⟩, .regular ⟨.polynomial 38,[0, 106, 122, 116, 18],⟨areaIndex (1,3,9),true,(13609/125000)⟩⟩,
   .regular ⟨.polynomial 39,[9, 101, 14, 108, 8],⟨areaIndex (0,4,8),true,(7497/50000)⟩⟩, .regular ⟨.polynomial 46,[7, 109, 124, 115, 20],⟨areaIndex (1,4,8),true,(71989/500000)⟩⟩,
   .regular ⟨.polynomial 12,[103, 143, 120, 11, 0, 133, 14],⟨areaIndex (1,4,7),true,(79051/500000)⟩⟩, .regular ⟨.polynomial 41,[30, 117, 121, 26, 27, 118, 98],⟨areaIndex (3,7,8),true,(1943/20000)⟩⟩,
   .regular ⟨.polynomial 42,[122, 6, 8, 119, 22, 118, 99],⟨areaIndex (7,8,9),true,(1679/15625)⟩⟩, .regular ⟨.polynomial 47,[11, 108, 7, 29, 129, 113, 97],⟨areaIndex (2,3,8),true,(90941/500000)⟩⟩,
   .regular ⟨.polynomial 16,[147, 27, 137, 125, 52, 113, 102],⟨areaIndex (1,3,7),true,(13369/100000)⟩⟩, .regular ⟨.polynomial 18,[148, 108, 16, 125, 147, 3, 100],⟨areaIndex (0,7,8),true,(1249/12500)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(1249/12500)⟩, ⟨areaIndex (1,3,7),true,(13369/100000)⟩, ⟨areaIndex (2,3,8),true,(90941/500000)⟩,
   ⟨areaIndex (7,8,9),true,(1679/15625)⟩, ⟨areaIndex (3,7,8),true,(1943/20000)⟩, ⟨areaIndex (1,4,7),true,(79051/500000)⟩,
   ⟨areaIndex (1,4,8),true,(71989/500000)⟩, ⟨areaIndex (0,4,8),true,(7497/50000)⟩, ⟨areaIndex (1,3,9),true,(13609/125000)⟩,
   ⟨areaIndex (1,2,3),true,(115811/1000000)⟩, ⟨areaIndex (2,4,9),true,(373633/1000000)⟩, ⟨areaIndex (2,4,5),true,(311881/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 24,[1, 126, 4],⟨areaIndex (1,3,8),true,(1012/3125)⟩⟩, .regular ⟨.polynomial 26,[3, 123, 117],⟨areaIndex (2,3,4),true,(183941/500000)⟩⟩,
   .regular ⟨.polynomial 43,[118, 6, 111],⟨areaIndex (3,4,7),true,(5663/20000)⟩⟩, .regular ⟨.polynomial 44,[112, 110, 6],⟨areaIndex (4,7,9),true,(18341/62500)⟩⟩,
   .support 45 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [17, 23] ⟨areaIndex (1,2,3),true,(23729/200000)⟩, .regular ⟨.polynomial 29,[16],⟨areaIndex (2,3,4),false,(688119/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,1,9, false⟩,[111, 3, 28, 145, 98, 14, 133],⟨areaIndex (1,7,9),true,(41109/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,1,2, false⟩,[27, 11, 7, 146, 157, 2, 20],⟨areaIndex (1,2,7),true,(132813/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[60, 127, 134, 0, 96, 19, 118],⟨areaIndex (4,5,7),true,(126393/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[110, 125, 15, 8, 141, 134, 19],⟨areaIndex (2,8,9),true,(194621/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,4, true⟩,[29, 14, 136, 11, 158, 27, 17],⟨areaIndex (0,4,7),true,(201381/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[30, 15, 137, 12, 158, 26, 29],⟨areaIndex (0,5,7),true,(67181/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(67181/500000)⟩, ⟨areaIndex (0,4,7),true,(201381/1000000)⟩, ⟨areaIndex (2,8,9),true,(194621/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(126393/1000000)⟩, ⟨areaIndex (1,2,7),true,(132813/1000000)⟩, ⟨areaIndex (1,7,9),true,(41109/250000)⟩,
   ⟨areaIndex (2,3,4),false,(688119/1000000)⟩, ⟨areaIndex (1,2,3),true,(23729/200000)⟩, ⟨areaIndex (4,7,9),true,(18341/62500)⟩,
   ⟨areaIndex (3,4,7),true,(5663/20000)⟩, ⟨areaIndex (2,3,4),true,(183941/500000)⟩, ⟨areaIndex (1,3,8),true,(1012/3125)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,0,3, true⟩,[6, 128, 134, 14, 156, 117],⟨areaIndex (0,3,8),false,(9118/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[7, 129, 135, 15, 8, 114],⟨areaIndex (1,3,8),false,(318269/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[30, 123, 18, 130, 29, 151, 2],⟨areaIndex (0,5,8),true,(68633/500000)⟩⟩, .regular ⟨.polynomial 30,[15, 124],⟨areaIndex (0,3,4),true,(69977/100000)⟩⟩,
   .regular ⟨.polynomial 31,[121, 155, 5],⟨areaIndex (3,4,7),false,(27723/50000)⟩⟩, .regular ⟨.polynomial 32,[156, 5, 131],⟨areaIndex (0,3,5),true,(160181/500000)⟩⟩,
   .regular ⟨.polynomial 33,[10, 23, 141],⟨areaIndex (1,2,4),true,(76783/200000)⟩⟩, .regular ⟨.polynomial 34,[11, 145, 138],⟨areaIndex (1,2,8),true,(318813/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[146, 13, 23],⟨areaIndex (1,8,9),true,(91223/250000)⟩⟩, .regular ⟨.polynomial 36,[144, 141, 12],⟨areaIndex (2,4,5),true,(312393/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[144, 12, 129],⟨areaIndex (2,4,9),true,(380621/1000000)⟩⟩, .regular ⟨.polynomial 4,[4, 31, 155, 154, 123],⟨areaIndex (1,2,3),true,(118907/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(118907/1000000)⟩, ⟨areaIndex (2,4,9),true,(380621/1000000)⟩, ⟨areaIndex (2,4,5),true,(312393/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(91223/250000)⟩, ⟨areaIndex (1,2,8),true,(318813/1000000)⟩, ⟨areaIndex (1,2,4),true,(76783/200000)⟩,
   ⟨areaIndex (0,3,5),true,(160181/500000)⟩, ⟨areaIndex (3,4,7),false,(27723/50000)⟩, ⟨areaIndex (0,3,4),true,(69977/100000)⟩,
   ⟨areaIndex (0,5,8),true,(68633/500000)⟩, ⟨areaIndex (1,3,8),false,(318269/500000)⟩, ⟨areaIndex (0,3,8),false,(9118/15625)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 38,[0, 139, 155, 149, 18],⟨areaIndex (1,3,9),true,(21973/200000)⟩⟩, .regular ⟨.polynomial 39,[9, 134, 14, 141, 8],⟨areaIndex (0,4,8),true,(3023/20000)⟩⟩,
   .regular ⟨.polynomial 46,[7, 142, 157, 148, 20],⟨areaIndex (1,4,8),true,(145681/1000000)⟩⟩, .regular ⟨.polynomial 12,[136, 176, 153, 11, 0, 166, 14],⟨areaIndex (1,4,7),true,(39707/250000)⟩⟩,
   .regular ⟨.polynomial 41,[29, 150, 154, 26, 27, 151, 131],⟨areaIndex (3,7,8),true,(12367/125000)⟩⟩, .regular ⟨.polynomial 42,[155, 6, 8, 152, 22, 151, 132],⟨areaIndex (7,8,9),true,(109069/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[11, 141, 7, 29, 162, 146, 130],⟨areaIndex (2,3,8),true,(187423/1000000)⟩⟩, .regular ⟨.polynomial 16,[180, 27, 170, 158, 85, 146, 135],⟨areaIndex (1,3,7),true,(2687/20000)⟩⟩,
   .regular ⟨.polynomial 18,[181, 141, 16, 158, 180, 3, 133],⟨areaIndex (0,7,8),true,(50091/500000)⟩⟩, .regular ⟨.polynomial 24,[1, 159, 4],⟨areaIndex (1,3,8),true,(163143/500000)⟩⟩,
   .regular ⟨.polynomial 26,[3, 156, 150],⟨areaIndex (2,3,4),true,(373423/1000000)⟩⟩, .regular ⟨.polynomial 43,[151, 6, 144],⟨areaIndex (3,4,7),true,(35617/125000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(35617/125000)⟩, ⟨areaIndex (2,3,4),true,(373423/1000000)⟩, ⟨areaIndex (1,3,8),true,(163143/500000)⟩,
   ⟨areaIndex (0,7,8),true,(50091/500000)⟩, ⟨areaIndex (1,3,7),true,(2687/20000)⟩, ⟨areaIndex (2,3,8),true,(187423/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(109069/1000000)⟩, ⟨areaIndex (3,7,8),true,(12367/125000)⟩, ⟨areaIndex (1,4,7),true,(39707/250000)⟩,
   ⟨areaIndex (1,4,8),true,(145681/1000000)⟩, ⟨areaIndex (0,4,8),true,(3023/20000)⟩, ⟨areaIndex (1,3,9),true,(21973/200000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 44,[145, 143, 6],⟨areaIndex (4,7,9),true,(295069/1000000)⟩⟩, .support 45 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [17, 23] ⟨areaIndex (1,2,3),true,(120439/1000000)⟩,
   .regular ⟨.polynomial 29,[16],⟨areaIndex (2,3,4),false,(687607/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,9, false⟩,[144, 3, 28, 178, 131, 14, 166],⟨areaIndex (1,7,9),true,(164711/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,4,9, false⟩,[145, 4, 29, 179, 144, 155],⟨areaIndex (4,7,9),false,(552839/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,1,2, false⟩,[28, 12, 8, 180, 191, 3, 21],⟨areaIndex (1,2,7),true,(66849/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[94, 161, 168, 0, 130, 20, 152],⟨areaIndex (4,5,7),true,(25293/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[144, 159, 16, 9, 175, 168, 20],⟨areaIndex (2,8,9),true,(98969/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,4, true⟩,[30, 15, 170, 12, 192, 28, 18],⟨areaIndex (0,4,7),true,(50521/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[31, 16, 171, 13, 192, 27, 30],⟨areaIndex (0,5,7),true,(135561/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,3, true⟩,[7, 162, 168, 15, 190, 151],⟨areaIndex (0,3,8),false,(116671/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[8, 163, 169, 16, 9, 148],⟨areaIndex (1,3,8),false,(636103/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,3,8),false,(636103/1000000)⟩, ⟨areaIndex (0,3,8),false,(116671/200000)⟩, ⟨areaIndex (0,5,7),true,(135561/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(50521/250000)⟩, ⟨areaIndex (2,8,9),true,(98969/500000)⟩, ⟨areaIndex (4,5,7),true,(25293/200000)⟩,
   ⟨areaIndex (1,2,7),true,(66849/500000)⟩, ⟨areaIndex (4,7,9),false,(552839/1000000)⟩, ⟨areaIndex (1,7,9),true,(164711/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(687607/1000000)⟩, ⟨areaIndex (1,2,3),true,(120439/1000000)⟩, ⟨areaIndex (4,7,9),true,(295069/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[31, 157, 19, 164, 30, 185, 2],⟨areaIndex (0,5,8),true,(69137/500000)⟩⟩, .regular ⟨.polynomial 30,[16, 158],⟨areaIndex (0,3,4),true,(10938/15625)⟩⟩,
   .regular ⟨.polynomial 48,[17, 159],⟨areaIndex (0,4,9),true,(10938/15625)⟩⟩, .regular ⟨.polynomial 31,[156, 190, 6],⟨areaIndex (3,4,7),false,(553757/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[191, 6, 166],⟨areaIndex (0,3,5),true,(321561/1000000)⟩⟩, .regular ⟨.polynomial 33,[11, 25, 176],⟨areaIndex (1,2,4),true,(192763/500000)⟩⟩,
   .regular ⟨.polynomial 34,[12, 180, 173],⟨areaIndex (1,2,8),true,(159849/500000)⟩⟩, .regular ⟨.polynomial 35,[181, 15, 25],⟨areaIndex (1,8,9),true,(18339/50000)⟩⟩,
   .regular ⟨.polynomial 36,[179, 176, 13],⟨areaIndex (2,4,5),true,(62493/200000)⟩⟩, .regular ⟨.polynomial 37,[179, 13, 164],⟨areaIndex (2,4,9),true,(191969/500000)⟩⟩,
   .regular ⟨.polynomial 38,[20, 173, 189, 183, 19],⟨areaIndex (1,3,9),true,(55077/500000)⟩⟩, .regular ⟨.polynomial 9,[14, 166, 8, 168, 18],⟨areaIndex (0,4,8),true,(37939/250000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(37939/250000)⟩, ⟨areaIndex (1,3,9),true,(55077/500000)⟩, ⟨areaIndex (2,4,9),true,(191969/500000)⟩,
   ⟨areaIndex (2,4,5),true,(62493/200000)⟩, ⟨areaIndex (1,8,9),true,(18339/50000)⟩, ⟨areaIndex (1,2,8),true,(159849/500000)⟩,
   ⟨areaIndex (1,2,4),true,(192763/500000)⟩, ⟨areaIndex (0,3,5),true,(321561/1000000)⟩, ⟨areaIndex (3,4,7),false,(553757/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(10938/15625)⟩, ⟨areaIndex (0,3,4),true,(10938/15625)⟩, ⟨areaIndex (0,5,8),true,(69137/500000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 46,[6, 176, 191, 182, 21],⟨areaIndex (1,4,8),true,(146007/1000000)⟩⟩, .regular ⟨.polynomial 12,[170, 210, 187, 11, 0, 200, 14],⟨areaIndex (1,4,7),true,(2484/15625)⟩⟩,
   .regular ⟨.polynomial 41,[30, 184, 188, 27, 28, 185, 165],⟨areaIndex (3,7,8),true,(99973/1000000)⟩⟩, .regular ⟨.polynomial 42,[189, 5, 7, 186, 23, 185, 166],⟨areaIndex (7,8,9),true,(54863/500000)⟩⟩,
   .regular ⟨.polynomial 47,[10, 175, 6, 30, 196, 180, 164],⟨areaIndex (2,3,8),true,(189841/1000000)⟩⟩, .regular ⟨.polynomial 16,[214, 28, 204, 192, 119, 180, 169],⟨areaIndex (1,3,7),true,(134627/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[215, 175, 16, 192, 214, 3, 167],⟨areaIndex (0,7,8),true,(25083/250000)⟩⟩, .regular ⟨.polynomial 24,[1, 193, 4],⟨areaIndex (1,3,8),true,(819/2500)⟩⟩,
   .regular ⟨.polynomial 26,[3, 190, 184],⟨areaIndex (2,3,4),true,(375841/1000000)⟩⟩, .regular ⟨.polynomial 43,[185, 6, 178],⟨areaIndex (3,4,7),true,(285973/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[179, 177, 6],⟨areaIndex (4,7,9),true,(147863/500000)⟩⟩, .support 45 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [16, 23] ⟨areaIndex (1,2,3),true,(120909/1000000)⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(120909/1000000)⟩, ⟨areaIndex (4,7,9),true,(147863/500000)⟩, ⟨areaIndex (3,4,7),true,(285973/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(375841/1000000)⟩, ⟨areaIndex (1,3,8),true,(819/2500)⟩, ⟨areaIndex (0,7,8),true,(25083/250000)⟩,
   ⟨areaIndex (1,3,7),true,(134627/1000000)⟩, ⟨areaIndex (2,3,8),true,(189841/1000000)⟩, ⟨areaIndex (7,8,9),true,(54863/500000)⟩,
   ⟨areaIndex (3,7,8),true,(99973/1000000)⟩, ⟨areaIndex (1,4,7),true,(2484/15625)⟩, ⟨areaIndex (1,4,8),true,(146007/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 29,[15],⟨areaIndex (2,3,4),false,(137507/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,9, false⟩,[178, 3, 28, 212, 165, 14, 200],⟨areaIndex (1,7,9),true,(20599/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,4,9, false⟩,[179, 4, 29, 213, 178, 189],⟨areaIndex (4,7,9),false,(552033/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,1,2, false⟩,[28, 12, 8, 214, 225, 3, 20],⟨areaIndex (1,2,7),true,(6697/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[128, 195, 202, 0, 164, 19, 186],⟨areaIndex (4,5,7),true,(5059/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[178, 193, 16, 9, 209, 202, 19],⟨areaIndex (2,8,9),true,(7983/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,4, true⟩,[30, 15, 204, 12, 226, 28, 18],⟨areaIndex (0,4,7),true,(202337/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[31, 16, 205, 13, 226, 26, 30],⟨areaIndex (0,5,7),true,(67999/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,3, true⟩,[7, 196, 202, 15, 224, 185],⟨areaIndex (0,3,8),false,(583327/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[8, 197, 203, 16, 9, 182],⟨areaIndex (1,3,8),false,(636013/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[30, 191, 19, 198, 29, 219, 2],⟨areaIndex (0,5,8),true,(69303/500000)⟩⟩, .regular ⟨.polynomial 30,[16, 192],⟨areaIndex (0,3,4),true,(350091/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(350091/500000)⟩, ⟨areaIndex (0,5,8),true,(69303/500000)⟩, ⟨areaIndex (1,3,8),false,(636013/1000000)⟩,
   ⟨areaIndex (0,3,8),false,(583327/1000000)⟩, ⟨areaIndex (0,5,7),true,(67999/500000)⟩, ⟨areaIndex (0,4,7),true,(202337/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(7983/40000)⟩, ⟨areaIndex (4,5,7),true,(5059/40000)⟩, ⟨areaIndex (1,2,7),true,(6697/50000)⟩,
   ⟨areaIndex (4,7,9),false,(552033/1000000)⟩, ⟨areaIndex (1,7,9),true,(20599/125000)⟩, ⟨areaIndex (2,3,4),false,(137507/200000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 48,[17, 193],⟨areaIndex (0,4,9),true,(350091/500000)⟩⟩, .regular ⟨.polynomial 31,[190, 224, 6],⟨areaIndex (3,4,7),false,(17297/31250)⟩⟩,
   .regular ⟨.polynomial 32,[225, 6, 200],⟨areaIndex (0,3,5),true,(160999/500000)⟩⟩, .regular ⟨.polynomial 33,[11, 25, 210],⟨areaIndex (1,2,4),true,(96479/250000)⟩⟩,
   .regular ⟨.polynomial 34,[12, 214, 207],⟨areaIndex (1,2,8),true,(15997/50000)⟩⟩, .regular ⟨.polynomial 35,[215, 15, 25],⟨areaIndex (1,8,9),true,(183759/500000)⟩⟩,
   .regular ⟨.polynomial 36,[213, 210, 13],⟨areaIndex (2,4,5),true,(12499/40000)⟩⟩, .regular ⟨.polynomial 37,[213, 13, 198],⟨areaIndex (2,4,9),true,(15423/40000)⟩⟩,
   .regular ⟨.polynomial 38,[20, 207, 223, 217, 19],⟨areaIndex (1,3,9),true,(110229/1000000)⟩⟩, .regular ⟨.polynomial 9,[14, 200, 8, 202, 18],⟨areaIndex (0,4,8),true,(30409/200000)⟩⟩,
   .regular ⟨.polynomial 46,[6, 210, 225, 216, 21],⟨areaIndex (1,4,8),true,(5843/40000)⟩⟩, .regular ⟨.polynomial 12,[204, 244, 221, 11, 0, 234, 14],⟨areaIndex (1,4,7),true,(79509/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(79509/500000)⟩, ⟨areaIndex (1,4,8),true,(5843/40000)⟩, ⟨areaIndex (0,4,8),true,(30409/200000)⟩,
   ⟨areaIndex (1,3,9),true,(110229/1000000)⟩, ⟨areaIndex (2,4,9),true,(15423/40000)⟩, ⟨areaIndex (2,4,5),true,(12499/40000)⟩,
   ⟨areaIndex (1,8,9),true,(183759/500000)⟩, ⟨areaIndex (1,2,8),true,(15997/50000)⟩, ⟨areaIndex (1,2,4),true,(96479/250000)⟩,
   ⟨areaIndex (0,3,5),true,(160999/500000)⟩, ⟨areaIndex (3,4,7),false,(17297/31250)⟩, ⟨areaIndex (0,4,9),true,(350091/500000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 41,[30, 218, 222, 27, 28, 219, 199],⟨areaIndex (3,7,8),true,(100453/1000000)⟩⟩, .regular ⟨.polynomial 42,[223, 5, 7, 220, 23, 219, 200],⟨areaIndex (7,8,9),true,(5501/50000)⟩⟩,
   .regular ⟨.polynomial 47,[10, 209, 6, 30, 230, 214, 198],⟨areaIndex (2,3,8),true,(95523/500000)⟩⟩, .regular ⟨.polynomial 16,[248, 28, 238, 226, 153, 214, 203],⟨areaIndex (1,3,7),true,(6737/50000)⟩⟩,
   .regular ⟨.polynomial 18,[249, 209, 16, 226, 248, 3, 201],⟨areaIndex (0,7,8),true,(25101/250000)⟩⟩, .regular ⟨.polynomial 24,[1, 227, 4],⟨areaIndex (1,3,8),true,(328193/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[3, 224, 218],⟨areaIndex (2,3,4),true,(188523/500000)⟩⟩, .regular ⟨.polynomial 43,[219, 6, 212],⟨areaIndex (3,4,7),true,(286453/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[213, 211, 6],⟨areaIndex (4,7,9),true,(14801/50000)⟩⟩, .support 45 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [16, 23] ⟨areaIndex (1,2,3),true,(30257/250000)⟩,
   .regular ⟨.polynomial 29,[15],⟨areaIndex (2,3,4),false,(27501/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,9, false⟩,[212, 3, 28, 246, 199, 14, 234],⟨areaIndex (1,7,9),true,(82407/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(82407/500000)⟩, ⟨areaIndex (2,3,4),false,(27501/40000)⟩, ⟨areaIndex (1,2,3),true,(30257/250000)⟩,
   ⟨areaIndex (4,7,9),true,(14801/50000)⟩, ⟨areaIndex (3,4,7),true,(286453/1000000)⟩, ⟨areaIndex (2,3,4),true,(188523/500000)⟩,
   ⟨areaIndex (1,3,8),true,(328193/1000000)⟩, ⟨areaIndex (0,7,8),true,(25101/250000)⟩, ⟨areaIndex (1,3,7),true,(6737/50000)⟩,
   ⟨areaIndex (2,3,8),true,(95523/500000)⟩, ⟨areaIndex (7,8,9),true,(5501/50000)⟩, ⟨areaIndex (3,7,8),true,(100453/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 7,4,9, false⟩,[213, 4, 29, 247, 212, 223],⟨areaIndex (4,7,9),false,(551743/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,1,2, false⟩,[28, 12, 8, 248, 259, 3, 20],⟨areaIndex (1,2,7),true,(26801/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[162, 229, 236, 0, 198, 19, 220],⟨areaIndex (4,5,7),true,(126477/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[212, 227, 16, 9, 243, 236, 19],⟨areaIndex (2,8,9),true,(200369/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,4, true⟩,[30, 15, 238, 12, 260, 28, 18],⟨areaIndex (0,4,7),true,(101221/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[31, 16, 239, 13, 260, 26, 30],⟨areaIndex (0,5,7),true,(68073/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,3, true⟩,[7, 230, 236, 15, 258, 219],⟨areaIndex (0,3,8),false,(583323/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[8, 231, 237, 16, 9, 216],⟨areaIndex (1,3,8),false,(635993/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[30, 225, 19, 232, 29, 253, 2],⟨areaIndex (0,5,8),true,(5549/40000)⟩⟩, .regular ⟨.polynomial 30,[16, 226],⟨areaIndex (0,3,4),true,(350127/500000)⟩⟩,
   .regular ⟨.polynomial 48,[17, 227],⟨areaIndex (0,4,9),true,(350127/500000)⟩⟩, .regular ⟨.polynomial 31,[224, 258, 6],⟨areaIndex (3,4,7),false,(553399/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(553399/1000000)⟩, ⟨areaIndex (0,4,9),true,(350127/500000)⟩, ⟨areaIndex (0,3,4),true,(350127/500000)⟩,
   ⟨areaIndex (0,5,8),true,(5549/40000)⟩, ⟨areaIndex (1,3,8),false,(635993/1000000)⟩, ⟨areaIndex (0,3,8),false,(583323/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(68073/500000)⟩, ⟨areaIndex (0,4,7),true,(101221/500000)⟩, ⟨areaIndex (2,8,9),true,(200369/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(126477/1000000)⟩, ⟨areaIndex (1,2,7),true,(26801/200000)⟩, ⟨areaIndex (4,7,9),false,(551743/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 32,[259, 6, 234],⟨areaIndex (0,3,5),true,(161073/500000)⟩⟩, .regular ⟨.polynomial 33,[11, 25, 244],⟨areaIndex (1,2,4),true,(386023/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[12, 248, 241],⟨areaIndex (1,2,8),true,(64001/200000)⟩⟩, .regular ⟨.polynomial 35,[249, 15, 25],⟨areaIndex (1,8,9),true,(183917/500000)⟩⟩,
   .regular ⟨.polynomial 36,[247, 244, 13],⟨areaIndex (2,4,5),true,(312477/1000000)⟩⟩, .regular ⟨.polynomial 37,[247, 13, 232],⟨areaIndex (2,4,9),true,(386369/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[20, 241, 257, 251, 19],⟨areaIndex (1,3,9),true,(110247/1000000)⟩⟩, .regular ⟨.polynomial 9,[14, 234, 8, 236, 18],⟨areaIndex (0,4,8),true,(30431/200000)⟩⟩,
   .regular ⟨.polynomial 46,[6, 244, 259, 250, 21],⟨areaIndex (1,4,8),true,(36523/250000)⟩⟩, .regular ⟨.polynomial 12,[238, 278, 255, 11, 0, 268, 14],⟨areaIndex (1,4,7),true,(159033/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[30, 252, 256, 27, 28, 253, 233],⟨areaIndex (3,7,8),true,(50341/500000)⟩⟩, .regular ⟨.polynomial 42,[257, 5, 7, 254, 23, 253, 234],⟨areaIndex (7,8,9),true,(27539/250000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(27539/250000)⟩, ⟨areaIndex (3,7,8),true,(50341/500000)⟩, ⟨areaIndex (1,4,7),true,(159033/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(36523/250000)⟩, ⟨areaIndex (0,4,8),true,(30431/200000)⟩, ⟨areaIndex (1,3,9),true,(110247/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(386369/1000000)⟩, ⟨areaIndex (2,4,5),true,(312477/1000000)⟩, ⟨areaIndex (1,8,9),true,(183917/500000)⟩,
   ⟨areaIndex (1,2,8),true,(64001/200000)⟩, ⟨areaIndex (1,2,4),true,(386023/1000000)⟩, ⟨areaIndex (0,3,5),true,(161073/500000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 47,[10, 243, 6, 30, 264, 248, 232],⟨areaIndex (2,3,8),true,(47901/250000)⟩⟩, .regular ⟨.polynomial 16,[282, 28, 272, 260, 187, 248, 237],⟨areaIndex (1,3,7),true,(134791/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[283, 243, 16, 260, 282, 3, 235],⟨areaIndex (0,7,8),true,(50219/500000)⟩⟩, .regular ⟨.polynomial 24,[1, 261, 4],⟨areaIndex (1,3,8),true,(328473/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[3, 258, 252],⟨areaIndex (2,3,4),true,(94401/250000)⟩⟩, .regular ⟨.polynomial 43,[253, 6, 246],⟨areaIndex (3,4,7),true,(143341/500000)⟩⟩,
   .regular ⟨.polynomial 44,[247, 245, 6],⟨areaIndex (4,7,9),true,(74039/250000)⟩⟩, .support 45 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [16, 23] ⟨areaIndex (1,2,3),true,(121059/1000000)⟩,
   .regular ⟨.polynomial 29,[15],⟨areaIndex (2,3,4),false,(687523/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,9, false⟩,[246, 3, 28, 280, 233, 14, 268],⟨areaIndex (1,7,9),true,(8241/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,1,2, false⟩,[27, 11, 7, 281, 292, 2, 19],⟨areaIndex (1,2,7),true,(67011/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[244, 259, 14, 7, 275, 268, 17],⟨areaIndex (2,8,9),true,(12547/62500)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(12547/62500)⟩, ⟨areaIndex (1,2,7),true,(67011/500000)⟩, ⟨areaIndex (1,7,9),true,(8241/50000)⟩,
   ⟨areaIndex (2,3,4),false,(687523/1000000)⟩, ⟨areaIndex (1,2,3),true,(121059/1000000)⟩, ⟨areaIndex (4,7,9),true,(74039/250000)⟩,
   ⟨areaIndex (3,4,7),true,(143341/500000)⟩, ⟨areaIndex (2,3,4),true,(94401/250000)⟩, ⟨areaIndex (1,3,8),true,(328473/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(50219/500000)⟩, ⟨areaIndex (1,3,7),true,(134791/1000000)⟩, ⟨areaIndex (2,3,8),true,(47901/250000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,8), 7,0,4, true⟩,[28, 13, 270, 10, 292, 26, 16],⟨areaIndex (0,4,7),true,(101241/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[29, 14, 271, 11, 292, 24, 28],⟨areaIndex (0,5,7),true,(68099/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,3, true⟩,[5, 262, 268, 13, 290, 251],⟨areaIndex (0,3,8),false,(291661/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[6, 263, 269, 14, 7, 248],⟨areaIndex (1,3,8),false,(158997/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[28, 257, 17, 264, 27, 285, 2],⟨areaIndex (0,5,8),true,(8673/62500)⟩⟩, .regular ⟨.polynomial 30,[14, 258],⟨areaIndex (0,3,4),true,(10942/15625)⟩⟩,
   .regular ⟨.polynomial 31,[255, 289, 5],⟨areaIndex (3,4,7),false,(553359/1000000)⟩⟩, .regular ⟨.polynomial 32,[290, 5, 265],⟨areaIndex (0,3,5),true,(161099/500000)⟩⟩,
   .regular ⟨.polynomial 33,[9, 22, 275],⟨areaIndex (1,2,4),true,(77211/200000)⟩⟩, .regular ⟨.polynomial 34,[10, 279, 272],⟨areaIndex (1,2,8),true,(160011/500000)⟩⟩,
   .regular ⟨.polynomial 35,[280, 12, 22],⟨areaIndex (1,8,9),true,(45997/125000)⟩⟩, .regular ⟨.polynomial 37,[277, 11, 262],⟨areaIndex (2,4,9),true,(6043/15625)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(6043/15625)⟩, ⟨areaIndex (1,8,9),true,(45997/125000)⟩, ⟨areaIndex (1,2,8),true,(160011/500000)⟩,
   ⟨areaIndex (1,2,4),true,(77211/200000)⟩, ⟨areaIndex (0,3,5),true,(161099/500000)⟩, ⟨areaIndex (3,4,7),false,(553359/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(10942/15625)⟩, ⟨areaIndex (0,5,8),true,(8673/62500)⟩, ⟨areaIndex (1,3,8),false,(158997/250000)⟩,
   ⟨areaIndex (0,3,8),false,(291661/500000)⟩, ⟨areaIndex (0,5,7),true,(68099/500000)⟩, ⟨areaIndex (0,4,7),true,(101241/500000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 46,[3, 272, 287, 278, 15],⟨areaIndex (1,4,8),true,(146097/1000000)⟩⟩, .regular ⟨.polynomial 12,[266, 306, 283, 7, 0, 296, 10],⟨areaIndex (1,4,7),true,(497/3125)⟩⟩,
   .regular ⟨.polynomial 41,[24, 280, 284, 21, 22, 281, 261],⟨areaIndex (3,7,8),true,(100789/1000000)⟩⟩, .regular ⟨.polynomial 42,[285, 3, 4, 282, 17, 281, 262],⟨areaIndex (7,8,9),true,(5511/50000)⟩⟩,
   .regular ⟨.polynomial 47,[7, 271, 4, 24, 292, 276, 260],⟨areaIndex (2,3,8),true,(191869/1000000)⟩⟩, .regular ⟨.polynomial 16,[310, 22, 300, 288, 215, 276, 265],⟨areaIndex (1,3,7),true,(67407/500000)⟩⟩,
   .regular ⟨.polynomial 18,[311, 271, 12, 288, 310, 3, 263],⟨areaIndex (0,7,8),true,(20091/200000)⟩⟩, .regular ⟨.polynomial 49,[20, 5, 286],⟨areaIndex (1,2,4),true,(193031/500000)⟩⟩,
   .regular ⟨.polynomial 24,[2, 290, 5],⟨areaIndex (1,3,8),true,(328603/1000000)⟩⟩, .regular ⟨.polynomial 26,[4, 287, 281],⟨areaIndex (2,3,4),true,(377869/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[275, 273, 6],⟨areaIndex (4,7,9),true,(14811/50000)⟩⟩, .support 45 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [13, 19] ⟨areaIndex (1,2,3),true,(121067/1000000)⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(121067/1000000)⟩, ⟨areaIndex (4,7,9),true,(14811/50000)⟩, ⟨areaIndex (2,3,4),true,(377869/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(328603/1000000)⟩, ⟨areaIndex (1,2,4),true,(193031/500000)⟩, ⟨areaIndex (0,7,8),true,(20091/200000)⟩,
   ⟨areaIndex (1,3,7),true,(67407/500000)⟩, ⟨areaIndex (2,3,8),true,(191869/1000000)⟩, ⟨areaIndex (7,8,9),true,(5511/50000)⟩,
   ⟨areaIndex (3,7,8),true,(100789/1000000)⟩, ⟨areaIndex (1,4,7),true,(497/3125)⟩, ⟨areaIndex (1,4,8),true,(146097/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,8), 7,1,2, false⟩,[21, 9, 5, 307, 318, 0, 14],⟨areaIndex (1,2,7),true,(134027/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[270, 285, 12, 4, 301, 294, 13],⟨areaIndex (2,8,9),true,(25117/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[22, 11, 296, 8, 317, 18, 21],⟨areaIndex (0,5,7),true,(136217/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[30, 287, 293, 10, 3, 272],⟨areaIndex (1,3,8),false,(635987/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,4, true⟩,[31, 288, 294, 11, 8, 303],⟨areaIndex (1,4,8),true,(73049/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[22, 282, 14, 289, 21, 310, 2],⟨areaIndex (0,5,8),true,(138783/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[11, 283],⟨areaIndex (0,3,4),true,(140061/200000)⟩⟩, .regular ⟨.polynomial 32,[314, 4, 289],⟨areaIndex (0,3,5),true,(322217/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[7, 18, 299],⟨areaIndex (1,2,4),true,(386067/1000000)⟩⟩, .regular ⟨.polynomial 34,[8, 303, 296],⟨areaIndex (1,2,8),true,(320027/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[300, 8, 285],⟨areaIndex (2,4,9),true,(48367/125000)⟩⟩, .regular ⟨.polynomial 12,[288, 328, 305, 4, 6, 318, 32],⟨areaIndex (1,4,7),true,(159043/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(159043/1000000)⟩, ⟨areaIndex (2,4,9),true,(48367/125000)⟩, ⟨areaIndex (1,2,8),true,(320027/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(386067/1000000)⟩, ⟨areaIndex (0,3,5),true,(322217/1000000)⟩, ⟨areaIndex (0,3,4),true,(140061/200000)⟩,
   ⟨areaIndex (0,5,8),true,(138783/1000000)⟩, ⟨areaIndex (1,4,8),true,(73049/500000)⟩, ⟨areaIndex (1,3,8),false,(635987/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(136217/1000000)⟩, ⟨areaIndex (2,8,9),true,(25117/125000)⟩, ⟨areaIndex (1,2,7),true,(134027/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 41,[18, 302, 306, 14, 15, 303, 283],⟨areaIndex (3,7,8),true,(100839/1000000)⟩⟩, .regular ⟨.polynomial 47,[4, 292, 2, 16, 313, 297, 281],⟨areaIndex (2,3,8),true,(95997/500000)⟩⟩,
   .regular ⟨.polynomial 16,[331, 15, 321, 309, 236, 297, 286],⟨areaIndex (1,3,7),true,(5393/40000)⟩⟩, .regular ⟨.polynomial 18,[332, 292, 8, 309, 331, 2, 284],⟨areaIndex (0,7,8),true,(50231/500000)⟩⟩,
   .regular ⟨.polynomial 49,[15, 4, 307],⟨areaIndex (1,2,4),true,(38607/100000)⟩⟩, .support 45 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [7, 13] ⟨areaIndex (1,2,3),true,(121069/1000000)⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,1,2, false⟩,[39, 5, 2, 325, 336, 0, 8],⟨areaIndex (1,2,7),true,(134029/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[15, 6, 313, 4, 334, 11, 13],⟨areaIndex (0,5,7),true,(136223/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,4, true⟩,[47, 304, 310, 6, 3, 319],⟨areaIndex (1,4,8),true,(146099/1000000)⟩⟩, .regular ⟨.polynomial 30,[5, 298],⟨areaIndex (0,3,4),true,(87539/125000)⟩⟩,
   .regular ⟨.polynomial 32,[329, 2, 304],⟨areaIndex (0,3,5),true,(322223/1000000)⟩⟩, .regular ⟨.polynomial 12,[300, 340, 317, 1, 2, 330, 44],⟨areaIndex (1,4,7),true,(39761/250000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(39761/250000)⟩, ⟨areaIndex (0,3,5),true,(322223/1000000)⟩, ⟨areaIndex (0,3,4),true,(87539/125000)⟩,
   ⟨areaIndex (1,4,8),true,(146099/1000000)⟩, ⟨areaIndex (0,5,7),true,(136223/1000000)⟩, ⟨areaIndex (1,2,7),true,(134029/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(121069/1000000)⟩, ⟨areaIndex (1,2,4),true,(38607/100000)⟩, ⟨areaIndex (0,7,8),true,(50231/500000)⟩,
   ⟨areaIndex (1,3,7),true,(5393/40000)⟩, ⟨areaIndex (2,3,8),true,(95997/500000)⟩, ⟨areaIndex (3,7,8),true,(100839/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 49,[5, 0, 315],⟨areaIndex (1,2,4),true,(386073/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(386073/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(87539/125000)⟩, ⟨areaIndex (0,3,5),true,(322223/1000000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),true,(386073/1000000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,4,7),true,(39761/250000)⟩,
   ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩]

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


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RppmmpStage1
