module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage AB_EF/rmppmmmmm-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmppmmmmmStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(419911/500000)), ((21139/200000),(580603/1000000)), ((406669/1000000),(881577/1000000)), ((83193/200000),(907/1000)), ((21139/200000),(293619/500000)), ((83193/200000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((39739/200000),(181481/250000)), ((212863/1000000),(199217/250000)), ((76939/200000),(907/1000)), ((508943/1000000),(907/1000)), ((71/100),(1)), ((119863/1000000),(116829/200000))]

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
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (2,4,7) true,
   Bracket.fact (2,4,8) false, Bracket.fact (3,5,8) false, Bracket.fact (0,7,9) false,
   Bracket.fact (1,4,7) false, Bracket.fact (4,8,9) false, Bracket.fact (0,2,8) true,
   Bracket.fact (1,5,8) false, Bracket.fact (0,8,9) false, Bracket.fact (0,2,7) true,
   Bracket.fact (3,5,7) true, Bracket.fact (1,5,7) false, Bracket.fact (1,4,8) false,
   Bracket.fact (4,7,9) true, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,4,9),false,(347/500)⟩, ⟨areaIndex (3,4,5),false,(116807/200000)⟩, ⟨areaIndex (2,3,4),false,(433157209/500000000)⟩,
   ⟨areaIndex (1,4,9),false,(178861/200000)⟩, ⟨areaIndex (1,4,5),false,(293619/500000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (1,3,4),false,(178861/200000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,3,4),false,(84884049911/100000000000)⟩,
   ⟨areaIndex (0,2,4),false,(846296644443/1000000000000)⟩, ⟨areaIndex (0,2,3),false,(449522289853/500000000000)⟩, ⟨areaIndex (0,1,8),false,(400361151167/500000000000)⟩,
   ⟨areaIndex (0,1,3),false,(439412874167/500000000000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(279/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(279/1000)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(83193/200000)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩,
   ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,5,8),true,(279/1000)⟩, ⟨areaIndex (1,5,7),true,(93/1000)⟩,
   ⟨areaIndex (1,4,8),true,(279/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(83193/200000)⟩, ⟨areaIndex (1,3,4),true,(347/500)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,1,8),true,(279/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(21139/200000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.cap_seed hs (3,4,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.2
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (116807/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (433157209/500000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (293619/500000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (846296644443/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (449522289853/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,8) true false
      [((1),[1, 11]), ((-1),[0, 1]), ((1),[0, 10])] (400361151167/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (439412874167/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (83193/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (83193/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (21139/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (1,3,4) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (3,4,5) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨1,2,3,4,9⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨3,1,2,4,9⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨3,1,4,5,8⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨3,2,4,5,8⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨4,0,1,3,5⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨5,0,1,3,4⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨8,1,3,4,5⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 0 7 1 3 4 5

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 1 7 3 4 5 8

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 2 7 1 3 4 9

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .affine (0,2,3,7)

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .affine (1,3,4,8)

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (2,3,4,8)

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (3,4,5,8)

def clause15 : Clause := [(relation15.index facts true).getD []]

def terms16 : SignedPoly := [((-1),[(0,1,8),(1,4,8)]), ((-1023/1000),[(0,1,8)]), ((1023/1000),[(0,1,4)])]

def clause16 : Clause := [(terms16.index facts).getD []]

theorem clause16_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause16).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms16 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 0) (c := 5) (d := 4) (e := 8) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms16,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms17 : SignedPoly := [((1),[(3,4,7),(3,4,5)]), ((-1023/1000),[(3,4,7)]), ((1023/1000),[(3,5,7)])]

def clause17 : Clause := [(terms17.index facts).getD []]

theorem clause17_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause17).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms17 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 7) (c := 0) (d := 5) (e := 4) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms17,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms18 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause18 : Clause := [(terms18.index facts).getD []]

theorem clause18_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause18).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms18 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms18,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms19 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause19 : Clause := [(terms19.index facts).getD []]

theorem clause19_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause19).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms19 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms19,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation20 : Relation := .fan (0,1,8) 7

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .fan (0,3,9) 7

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .fan (1,2,4) 7

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .fan (1,5,8) 7

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .fan (2,3,4) 8

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .fan (2,4,5) 7

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .fan (2,5,8) 7

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .plucker ⟨1,3,4,7,8⟩

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .six 0 7 2 3 4 5

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .affine (0,1,3,7)

def clause29 : Clause := [(relation29.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   clause16_holds S hs,
   clause17_holds S hs,
   clause18_holds S hs,
   clause19_holds S hs,
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[6, 33, 18],⟨areaIndex (1,3,8),false,(104461/200000)⟩⟩, .regular ⟨.polynomial 1,[2, 19, 17],⟨areaIndex (4,5,8),false,(79607/200000)⟩⟩,
   .regular ⟨.polynomial 2,[42, 37, 40, 39, 5],⟨areaIndex (1,2,3),true,(101183/1000000)⟩⟩, .regular ⟨.polynomial 3,[0, 20, 40, 30, 5],⟨areaIndex (1,3,9),true,(6693/62500)⟩⟩,
   .regular ⟨.polynomial 4,[41, 20, 40, 22, 5],⟨areaIndex (1,3,8),true,(176747/1000000)⟩⟩, .regular ⟨.polynomial 5,[34, 21, 33, 23, 6],⟨areaIndex (2,3,8),true,(13833/125000)⟩⟩,
   .regular ⟨.polynomial 6,[58, 26, 51, 43, 14],⟨areaIndex (1,4,5),true,(4431/40000)⟩⟩, .regular ⟨.polynomial 7,[58, 27, 52, 43, 11],⟨areaIndex (0,3,5),true,(5503/50000)⟩⟩,
   .regular ⟨.polynomial 8,[41, 24, 39, 26, 7],⟨areaIndex (4,5,8),true,(19871/200000)⟩⟩, .regular ⟨.polynomial 9,[46, 53, 29, 59, 2, 56, 14],⟨areaIndex (0,4,7),true,(101791/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[30, 40, 26, 44, 28, 42, 8],⟨areaIndex (1,3,7),true,(54323/500000)⟩⟩, .regular ⟨.polynomial 11,[48, 32, 28, 50, 7, 36, 14],⟨areaIndex (2,3,7),true,(112319/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(112319/1000000)⟩, ⟨areaIndex (1,3,7),true,(54323/500000)⟩, ⟨areaIndex (0,4,7),true,(101791/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(19871/200000)⟩, ⟨areaIndex (0,3,5),true,(5503/50000)⟩, ⟨areaIndex (1,4,5),true,(4431/40000)⟩,
   ⟨areaIndex (2,3,8),true,(13833/125000)⟩, ⟨areaIndex (1,3,8),true,(176747/1000000)⟩, ⟨areaIndex (1,3,9),true,(6693/62500)⟩,
   ⟨areaIndex (1,2,3),true,(101183/1000000)⟩, ⟨areaIndex (4,5,8),false,(79607/200000)⟩, ⟨areaIndex (1,3,8),false,(104461/200000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[60, 59, 0],⟨areaIndex (0,2,3),true,(298319/1000000)⟩⟩, .regular ⟨.polynomial 13,[19, 8, 31],⟨areaIndex (1,4,8),false,(312279/500000)⟩⟩,
   .regular ⟨.polynomial 14,[8, 38, 32],⟨areaIndex (2,3,4),true,(37083/125000)⟩⟩, .regular ⟨.polynomial 15,[33, 31, 6],⟨areaIndex (3,4,5),true,(57071/200000)⟩⟩,
   .support 16 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [65, 2] ⟨areaIndex (0,1,4),true,(54333/500000)⟩, .support 17 ⟨areaIndex (3,4,7), areaIndex (3,4,5), areaIndex (3,5,7), (1023/1000)⟩ [36, 18] ⟨areaIndex (3,5,7),true,(119717/1000000)⟩,
   .regular ⟨.polynomial 18,[2],⟨areaIndex (2,3,5),false,(142929/200000)⟩⟩, .regular ⟨.polynomial 19,[4],⟨areaIndex (2,4,5),false,(87917/125000)⟩⟩,
   .regular ⟨.polynomial 19,[46],⟨areaIndex (2,3,4),false,(721/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,5,8, true⟩,[33, 10, 68, 71, 64, 52, 37],⟨areaIndex (5,7,8),true,(112683/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,2,3, false⟩,[33, 52, 64, 72, 9, 19, 16],⟨areaIndex (2,3,7),true,(6259/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[33, 0, 70, 71, 68, 49, 7],⟨areaIndex (4,5,7),true,(66069/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(66069/500000)⟩, ⟨areaIndex (2,3,7),true,(6259/50000)⟩, ⟨areaIndex (5,7,8),true,(112683/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(721/1000)⟩, ⟨areaIndex (2,4,5),false,(87917/125000)⟩, ⟨areaIndex (2,3,5),false,(142929/200000)⟩,
   ⟨areaIndex (3,5,7),true,(119717/1000000)⟩, ⟨areaIndex (0,1,4),true,(54333/500000)⟩, ⟨areaIndex (3,4,5),true,(57071/200000)⟩,
   ⟨areaIndex (2,3,4),true,(37083/125000)⟩, ⟨areaIndex (1,4,8),false,(312279/500000)⟩, ⟨areaIndex (0,2,3),true,(298319/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[33, 49, 14, 72, 70, 51, 41],⟨areaIndex (3,7,9),true,(133879/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[32, 39, 66, 15, 78, 65, 63],⟨areaIndex (1,2,7),true,(112653/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[32, 45, 60, 15, 77, 18, 71],⟨areaIndex (0,5,7),true,(47387/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[33, 45, 60, 22, 78, 19, 72],⟨areaIndex (0,5,8),true,(49161/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,1,5, false⟩,[34, 46, 61, 23, 33, 32],⟨areaIndex (1,5,8),false,(50473/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,4,5, false⟩,[35, 47, 62, 24, 22, 13],⟨areaIndex (4,5,8),true,(100543/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[1, 8, 60, 62, 27, 58, 24],⟨areaIndex (2,3,7),true,(5541/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,2,5, false⟩,[10, 49, 55, 25, 12, 11],⟨areaIndex (2,5,8),false,(620729/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[0, 10, 54, 55, 85, 83, 81],⟨areaIndex (0,1,7),true,(120867/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[34, 3, 49, 51, 80, 23, 6],⟨areaIndex (0,7,8),true,(47341/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,1,4, false⟩,[35, 4, 50, 52, 40, 27],⟨areaIndex (1,4,8),false,(591853/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,5, false⟩,[36, 5, 51, 53, 40, 39],⟨areaIndex (1,5,8),false,(768337/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,5,8),false,(768337/1000000)⟩, ⟨areaIndex (1,4,8),false,(591853/1000000)⟩, ⟨areaIndex (0,7,8),true,(47341/500000)⟩,
   ⟨areaIndex (0,1,7),true,(120867/1000000)⟩, ⟨areaIndex (2,5,8),false,(620729/1000000)⟩, ⟨areaIndex (2,3,7),true,(5541/40000)⟩,
   ⟨areaIndex (4,5,8),true,(100543/1000000)⟩, ⟨areaIndex (1,5,8),false,(50473/62500)⟩, ⟨areaIndex (0,5,8),true,(49161/500000)⟩,
   ⟨areaIndex (0,5,7),true,(47387/500000)⟩, ⟨areaIndex (1,2,7),true,(112653/1000000)⟩, ⟨areaIndex (3,7,9),true,(133879/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,2,3, false⟩,[37, 6, 52, 54, 21, 64],⟨areaIndex (2,3,8),true,(28369/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[37, 50, 52, 55, 6, 62, 58],⟨areaIndex (2,7,8),true,(991/10000)⟩⟩,
   .regular ⟨.polynomial 20,[5, 4, 68],⟨areaIndex (0,1,8),true,(308549/1000000)⟩⟩, .regular ⟨.polynomial 21,[86, 80, 14],⟨areaIndex (0,3,9),true,(319879/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[14, 74, 65],⟨areaIndex (1,2,4),true,(298653/1000000)⟩⟩, .regular ⟨.polynomial 23,[73, 71, 19],⟨areaIndex (1,5,8),true,(298683/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[5, 66, 60],⟨areaIndex (2,3,4),true,(74869/250000)⟩⟩, .regular ⟨.polynomial 25,[68, 66, 19],⟨areaIndex (2,4,5),true,(159069/500000)⟩⟩,
   .regular ⟨.polynomial 26,[67, 6, 22],⟨areaIndex (2,5,8),true,(304783/1000000)⟩⟩, .regular ⟨.polynomial 1,[63, 61, 15],⟨areaIndex (3,4,5),true,(286543/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[5, 42, 84, 83, 49],⟨areaIndex (1,2,3),true,(26983/250000)⟩⟩, .regular ⟨.polynomial 27,[84, 77, 42, 81, 12],⟨areaIndex (1,3,7),true,(136823/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(136823/1000000)⟩, ⟨areaIndex (1,2,3),true,(26983/250000)⟩, ⟨areaIndex (3,4,5),true,(286543/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(304783/1000000)⟩, ⟨areaIndex (2,4,5),true,(159069/500000)⟩, ⟨areaIndex (2,3,4),true,(74869/250000)⟩,
   ⟨areaIndex (1,5,8),true,(298683/1000000)⟩, ⟨areaIndex (1,2,4),true,(298653/1000000)⟩, ⟨areaIndex (0,3,9),true,(319879/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(308549/1000000)⟩, ⟨areaIndex (2,7,8),true,(991/10000)⟩, ⟨areaIndex (2,3,8),true,(28369/250000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 3,[1, 65, 85, 75, 27],⟨areaIndex (1,3,9),true,(65641/500000)⟩⟩, .regular ⟨.polynomial 5,[6, 65, 77, 67, 50],⟨areaIndex (2,3,8),true,(28481/250000)⟩⟩,
   .regular ⟨.polynomial 6,[33, 4, 95, 87, 58],⟨areaIndex (1,4,5),true,(112717/1000000)⟩⟩, .regular ⟨.polynomial 7,[102, 5, 96, 87, 55],⟨areaIndex (0,3,5),true,(22251/200000)⟩⟩,
   .regular ⟨.polynomial 8,[85, 68, 10, 70, 51],⟨areaIndex (4,5,8),true,(5143/50000)⟩⟩, .regular ⟨.polynomial 28,[10, 26, 7, 101, 9, 100, 34],⟨areaIndex (0,4,7),true,(23681/200000)⟩⟩,
   .regular ⟨.polynomial 29,[21, 101, 6],⟨areaIndex (0,1,3),true,(35069/100000)⟩⟩, .regular ⟨.polynomial 14,[5, 79, 73],⟨areaIndex (2,3,4),true,(74981/250000)⟩⟩,
   .regular ⟨.polynomial 15,[74, 72, 3],⟨areaIndex (3,4,5),true,(14443/50000)⟩⟩, .support 16 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [18, 22] ⟨areaIndex (0,1,4),true,(130039/1000000)⟩,
   .regular ⟨.polynomial 18,[1],⟨areaIndex (2,3,5),false,(35557/50000)⟩⟩, .regular ⟨.polynomial 19,[15],⟨areaIndex (2,3,4),false,(340931/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(340931/500000)⟩, ⟨areaIndex (2,3,5),false,(35557/50000)⟩, ⟨areaIndex (0,1,4),true,(130039/1000000)⟩,
   ⟨areaIndex (3,4,5),true,(14443/50000)⟩, ⟨areaIndex (2,3,4),true,(74981/250000)⟩, ⟨areaIndex (0,1,3),true,(35069/100000)⟩,
   ⟨areaIndex (0,4,7),true,(23681/200000)⟩, ⟨areaIndex (4,5,8),true,(5143/50000)⟩, ⟨areaIndex (0,3,5),true,(22251/200000)⟩,
   ⟨areaIndex (1,4,5),true,(112717/1000000)⟩, ⟨areaIndex (2,3,8),true,(28481/250000)⟩, ⟨areaIndex (1,3,9),true,(65641/500000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[70, 29, 107, 108, 105, 16, 3],⟨areaIndex (4,5,7),true,(136549/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[71, 30, 108, 109, 33, 16, 77],⟨areaIndex (5,7,8),true,(115727/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[71, 87, 8, 110, 22, 89, 79],⟨areaIndex (3,7,9),true,(138371/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[70, 77, 104, 9, 116, 22, 101],⟨areaIndex (1,2,7),true,(11473/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[70, 83, 98, 16, 115, 12, 109],⟨areaIndex (0,5,7),true,(47449/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[71, 83, 98, 60, 116, 13, 110],⟨areaIndex (0,5,8),true,(19739/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[30, 4, 96, 98, 19, 94, 16],⟨areaIndex (2,3,7),true,(145941/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[8, 49, 90, 0, 120, 12, 118],⟨areaIndex (0,1,7),true,(126699/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[69, 15, 84, 86, 115, 14, 3],⟨areaIndex (0,7,8),true,(97347/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,4, false⟩,[70, 16, 85, 87, 75, 18],⟨areaIndex (1,4,8),false,(73943/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, false⟩,[71, 17, 86, 88, 14, 98],⟨areaIndex (2,3,8),true,(28499/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[71, 84, 86, 89, 4, 96, 92],⟨areaIndex (2,7,8),true,(50047/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(50047/500000)⟩, ⟨areaIndex (2,3,8),true,(28499/250000)⟩, ⟨areaIndex (1,4,8),false,(73943/125000)⟩,
   ⟨areaIndex (0,7,8),true,(97347/1000000)⟩, ⟨areaIndex (0,1,7),true,(126699/1000000)⟩, ⟨areaIndex (2,3,7),true,(145941/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(19739/200000)⟩, ⟨areaIndex (0,5,7),true,(47449/500000)⟩, ⟨areaIndex (1,2,7),true,(11473/100000)⟩,
   ⟨areaIndex (3,7,9),true,(138371/1000000)⟩, ⟨areaIndex (5,7,8),true,(115727/1000000)⟩, ⟨areaIndex (4,5,7),true,(136549/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 20,[4, 3, 102],⟨areaIndex (0,1,8),true,(158523/500000)⟩⟩, .regular ⟨.polynomial 21,[120, 114, 10],⟨areaIndex (0,3,9),true,(324371/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[10, 108, 99],⟨areaIndex (1,2,4),true,(30073/100000)⟩⟩, .regular ⟨.polynomial 23,[107, 105, 13],⟨areaIndex (1,5,8),true,(301727/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[5, 100, 94],⟨areaIndex (2,3,4),true,(74999/250000)⟩⟩, .regular ⟨.polynomial 25,[102, 100, 16],⟨areaIndex (2,4,5),true,(322549/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[101, 6, 16],⟨areaIndex (2,5,8),true,(308821/1000000)⟩⟩, .regular ⟨.polynomial 2,[4, 30, 117, 116, 82],⟨areaIndex (1,2,3),true,(29079/250000)⟩⟩,
   .regular ⟨.polynomial 27,[117, 110, 75, 114, 10],⟨areaIndex (1,3,7),true,(27379/200000)⟩⟩, .regular ⟨.polynomial 3,[1, 98, 118, 108, 21],⟨areaIndex (1,3,9),true,(17781/125000)⟩⟩,
   .regular ⟨.polynomial 5,[5, 98, 110, 100, 83],⟨areaIndex (2,3,8),true,(114007/1000000)⟩⟩, .regular ⟨.polynomial 6,[25, 26, 128, 120, 91],⟨areaIndex (1,4,5),true,(120287/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(120287/1000000)⟩, ⟨areaIndex (2,3,8),true,(114007/1000000)⟩, ⟨areaIndex (1,3,9),true,(17781/125000)⟩,
   ⟨areaIndex (1,3,7),true,(27379/200000)⟩, ⟨areaIndex (1,2,3),true,(29079/250000)⟩, ⟨areaIndex (2,5,8),true,(308821/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(322549/1000000)⟩, ⟨areaIndex (2,3,4),true,(74999/250000)⟩, ⟨areaIndex (1,5,8),true,(301727/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(30073/100000)⟩, ⟨areaIndex (0,3,9),true,(324371/1000000)⟩, ⟨areaIndex (0,1,8),true,(158523/500000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 7,[135, 27, 129, 120, 88],⟨areaIndex (0,3,5),true,(55811/500000)⟩⟩, .regular ⟨.polynomial 8,[118, 101, 9, 103, 84],⟨areaIndex (4,5,8),true,(51701/500000)⟩⟩,
   .regular ⟨.polynomial 28,[9, 21, 29, 134, 8, 133, 27],⟨areaIndex (0,4,7),true,(11999/100000)⟩⟩, .regular ⟨.polynomial 14,[4, 111, 105],⟨areaIndex (2,3,4),true,(300007/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[106, 104, 2],⟨areaIndex (3,4,5),true,(144701/500000)⟩⟩, .support 16 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [16, 19] ⟨areaIndex (0,1,4),true,(26743/200000)⟩,
   .regular ⟨.polynomial 18,[1],⟨areaIndex (2,3,5),false,(355299/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[101, 24, 138, 139, 136, 13, 2],⟨areaIndex (4,5,7),true,(137061/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[102, 25, 139, 140, 26, 13, 108],⟨areaIndex (5,7,8),true,(116249/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[102, 118, 6, 141, 19, 120, 110],⟨areaIndex (3,7,9),true,(27773/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[101, 108, 135, 7, 147, 19, 132],⟨areaIndex (1,2,7),true,(114949/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[101, 114, 129, 14, 146, 10, 140],⟨areaIndex (0,5,7),true,(11867/125000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(11867/125000)⟩, ⟨areaIndex (1,2,7),true,(114949/1000000)⟩, ⟨areaIndex (3,7,9),true,(27773/200000)⟩,
   ⟨areaIndex (5,7,8),true,(116249/1000000)⟩, ⟨areaIndex (4,5,7),true,(137061/1000000)⟩, ⟨areaIndex (2,3,5),false,(355299/500000)⟩,
   ⟨areaIndex (0,1,4),true,(26743/200000)⟩, ⟨areaIndex (3,4,5),true,(144701/500000)⟩, ⟨areaIndex (2,3,4),true,(300007/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(11999/100000)⟩, ⟨areaIndex (4,5,8),true,(51701/500000)⟩, ⟨areaIndex (0,3,5),true,(55811/500000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[102, 114, 129, 91, 147, 11, 141],⟨areaIndex (0,5,8),true,(98809/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[61, 4, 127, 129, 17, 125, 14],⟨areaIndex (2,3,7),true,(30181/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,1,4, false⟩,[99, 12, 114, 116, 104, 14],⟨areaIndex (1,4,8),false,(295169/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, false⟩,[100, 13, 115, 117, 11, 127],⟨areaIndex (2,3,8),true,(114009/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[100, 113, 115, 118, 2, 125, 121],⟨areaIndex (2,7,8),true,(100759/1000000)⟩⟩, .regular ⟨.polynomial 21,[148, 142, 7],⟨areaIndex (0,3,9),true,(64973/200000)⟩⟩,
   .regular ⟨.polynomial 22,[7, 136, 127],⟨areaIndex (1,2,4),true,(300949/1000000)⟩⟩, .regular ⟨.polynomial 23,[135, 133, 10],⟨areaIndex (1,5,8),true,(302249/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[4, 128, 122],⟨areaIndex (2,3,4),true,(300009/1000000)⟩⟩, .regular ⟨.polynomial 25,[130, 128, 13],⟨areaIndex (2,4,5),true,(323061/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[129, 5, 13],⟨areaIndex (2,5,8),true,(38751/125000)⟩⟩, .regular ⟨.polynomial 2,[4, 25, 145, 144, 110],⟨areaIndex (1,2,3),true,(60019/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(60019/500000)⟩, ⟨areaIndex (2,5,8),true,(38751/125000)⟩, ⟨areaIndex (2,4,5),true,(323061/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(300009/1000000)⟩, ⟨areaIndex (1,5,8),true,(302249/1000000)⟩, ⟨areaIndex (1,2,4),true,(300949/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(64973/200000)⟩, ⟨areaIndex (2,7,8),true,(100759/1000000)⟩, ⟨areaIndex (2,3,8),true,(114009/1000000)⟩,
   ⟨areaIndex (1,4,8),false,(295169/500000)⟩, ⟨areaIndex (2,3,7),true,(30181/200000)⟩, ⟨areaIndex (0,5,8),true,(98809/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 27,[145, 138, 103, 142, 9],⟨areaIndex (1,3,7),true,(68587/500000)⟩⟩, .regular ⟨.polynomial 6,[19, 20, 154, 146, 117],⟨areaIndex (1,4,5),true,(15203/125000)⟩⟩,
   .regular ⟨.polynomial 7,[161, 21, 155, 146, 114],⟨areaIndex (0,3,5),true,(111707/1000000)⟩⟩, .regular ⟨.polynomial 8,[144, 127, 7, 129, 110],⟨areaIndex (4,5,8),true,(20699/200000)⟩⟩,
   .regular ⟨.polynomial 28,[7, 16, 23, 160, 6, 159, 21],⟨areaIndex (0,4,7),true,(120237/1000000)⟩⟩, .regular ⟨.polynomial 15,[131, 129, 1],⟨areaIndex (3,4,5),true,(57899/200000)⟩⟩,
   .regular ⟨.polynomial 18,[0],⟨areaIndex (2,3,5),false,(142101/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[125, 17, 162, 163, 160, 9, 1],⟨areaIndex (4,5,7),true,(34281/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[126, 18, 163, 164, 19, 9, 132],⟨areaIndex (5,7,8),true,(116423/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[126, 142, 4, 165, 15, 144, 134],⟨areaIndex (3,7,9),true,(138919/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[124, 137, 152, 9, 169, 7, 163],⟨areaIndex (0,5,7),true,(18989/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[83, 2, 149, 151, 11, 147, 19],⟨areaIndex (2,3,7),true,(151471/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(151471/1000000)⟩, ⟨areaIndex (0,5,7),true,(18989/200000)⟩, ⟨areaIndex (3,7,9),true,(138919/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(116423/1000000)⟩, ⟨areaIndex (4,5,7),true,(34281/250000)⟩, ⟨areaIndex (2,3,5),false,(142101/200000)⟩,
   ⟨areaIndex (3,4,5),true,(57899/200000)⟩, ⟨areaIndex (0,4,7),true,(120237/1000000)⟩, ⟨areaIndex (4,5,8),true,(20699/200000)⟩,
   ⟨areaIndex (0,3,5),true,(111707/1000000)⟩, ⟨areaIndex (1,4,5),true,(15203/125000)⟩, ⟨areaIndex (1,3,7),true,(68587/500000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,1,4, false⟩,[121, 8, 136, 138, 126, 10],⟨areaIndex (1,4,8),false,(295063/500000)⟩⟩, .regular ⟨.polynomial 21,[168, 162, 3],⟨areaIndex (0,3,9),true,(324919/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[154, 152, 5],⟨areaIndex (1,5,8),true,(302423/1000000)⟩⟩, .regular ⟨.polynomial 25,[148, 146, 7],⟨areaIndex (2,4,5),true,(80781/250000)⟩⟩,
   .regular ⟨.polynomial 27,[161, 154, 119, 158, 3],⟨areaIndex (1,3,7),true,(17153/125000)⟩⟩, .regular ⟨.polynomial 7,[176, 11, 170, 161, 129],⟨areaIndex (0,3,5),true,(55861/500000)⟩⟩,
   .regular ⟨.polynomial 8,[159, 142, 3, 144, 125],⟨areaIndex (4,5,8),true,(51763/500000)⟩⟩, .regular ⟨.polynomial 28,[22, 8, 13, 175, 3, 174, 12],⟨areaIndex (0,4,7),true,(120277/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[146, 144, 1],⟨areaIndex (3,4,5),true,(144763/500000)⟩⟩, .regular ⟨.polynomial 18,[0],⟨areaIndex (2,3,5),false,(355237/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[140, 10, 177, 178, 175, 6, 1],⟨areaIndex (4,5,7),true,(68567/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[140, 156, 3, 179, 9, 158, 148],⟨areaIndex (3,7,9),true,(5557/40000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(5557/40000)⟩, ⟨areaIndex (4,5,7),true,(68567/500000)⟩, ⟨areaIndex (2,3,5),false,(355237/500000)⟩,
   ⟨areaIndex (3,4,5),true,(144763/500000)⟩, ⟨areaIndex (0,4,7),true,(120277/1000000)⟩, ⟨areaIndex (4,5,8),true,(51763/500000)⟩,
   ⟨areaIndex (0,3,5),true,(55861/500000)⟩, ⟨areaIndex (1,3,7),true,(17153/125000)⟩, ⟨areaIndex (2,4,5),true,(80781/250000)⟩,
   ⟨areaIndex (1,5,8),true,(302423/1000000)⟩, ⟨areaIndex (0,3,9),true,(324919/1000000)⟩, ⟨areaIndex (1,4,8),false,(295063/500000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[138, 151, 166, 7, 183, 6, 177],⟨areaIndex (0,5,7),true,(47473/500000)⟩⟩, .regular ⟨.polynomial 21,[180, 174, 1],⟨areaIndex (0,3,9),true,(12997/40000)⟩⟩,
   .regular ⟨.polynomial 25,[159, 157, 3],⟨areaIndex (2,4,5),true,(161567/500000)⟩⟩, .regular ⟨.polynomial 28,[30, 2, 6, 183, 0, 182, 5],⟨areaIndex (0,4,7),true,(3759/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[145, 161, 0, 184, 2, 163, 153],⟨areaIndex (3,7,9),true,(69463/500000)⟩⟩, .regular ⟨.polynomial 21,[184, 178, 0],⟨areaIndex (0,3,9),true,(162463/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(162463/500000)⟩, ⟨areaIndex (3,7,9),true,(69463/500000)⟩, ⟨areaIndex (0,4,7),true,(3759/31250)⟩,
   ⟨areaIndex (2,4,5),true,(161567/500000)⟩, ⟨areaIndex (0,3,9),true,(12997/40000)⟩, ⟨areaIndex (0,5,7),true,(47473/500000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(162463/500000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩]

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
  have hsub : exported.all (state11.contains) = true := by decide +kernel
  intro e he
  exact hb12 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmppmmmmmStage1
