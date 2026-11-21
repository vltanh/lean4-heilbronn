module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_EF/rmpppmppp-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpppmpppStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(334543/500000)), ((21139/200000),(276867/500000)), ((216769/500000),(881577/1000000)), ((83193/200000),(907/1000)), ((21139/200000),(293619/500000)), ((461283/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((123769/500000),(7533/10000)), ((119863/1000000),(631633/1000000)), ((257133/1000000),(907/1000)), ((35959/100000),(883087/1000000)), ((159939/200000),(1)), ((119863/1000000),(92853/125000))]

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
   Bracket.fact (0,7,9) true, Bracket.fact (4,8,9) true, Bracket.fact (1,7,9) false,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (4,7,9) true,
   Bracket.fact (0,2,8) true, Bracket.fact (0,2,7) true, Bracket.fact (5,7,9) true,
   Bracket.fact (3,5,7) true, Bracket.fact (0,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(55531526957/62500000000)⟩, ⟨areaIndex (2,4,9),false,(101248956079/125000000000)⟩, ⟨areaIndex (2,3,5),false,(479840483/500000000)⟩,
   ⟨areaIndex (1,4,9),false,(178861/200000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,3,4),false,(178861/200000)⟩,
   ⟨areaIndex (1,2,9),false,(36021485673/62500000000)⟩, ⟨areaIndex (1,2,8),false,(342585653867/500000000000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,1,9),false,(177479309423/250000000000)⟩, ⟨areaIndex (0,1,3),false,(200206767719/250000000000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(279/1000)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(279/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,9),true,(347/500)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(21139/200000)⟩,
   ⟨areaIndex (1,3,9),true,(93/1000)⟩, ⟨areaIndex (1,3,8),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,3,4),true,(347/500)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,8),true,(279/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(93/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,2,9),true,(279/1000)⟩,
   ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,1,9),true,(279/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(21139/200000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (55531526957/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (101248956079/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (479840483/500000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,2,9) true false
      [((1),[2, 13]), ((-1),[1, 13])] (36021485673/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,8) true false
      [((1),[2, 11]), ((-1),[1, 11])] (342585653867/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (177479309423/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (200206767719/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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

def relation1 : Relation := .plucker ⟨1,2,3,4,9⟩

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨1,3,4,7,8⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨3,1,2,5,8⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨4,1,2,8,9⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .six 1 4 0 3 7 9

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .six 2 9 1 3 4 8

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .six 3 5 1 2 4 8

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .six 7 9 0 1 3 5

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .affine (1,3,4,8)

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .affine (2,3,4,8)

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .affine (2,4,8,9)

def clause11 : Clause := [(relation11.index facts true).getD []]

def terms12 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause12 : Clause := [(terms12.index facts).getD []]

theorem clause12_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause12).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms12 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms12,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms13 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause13 : Clause := [(terms13.index facts).getD []]

theorem clause13_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause13).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms13 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms13,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms14 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause14 : Clause := [(terms14.index facts).getD []]

theorem clause14_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause14).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms14 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms14,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation15 : Relation := .fan (0,3,5) 8

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .fan (1,2,4) 7

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .fan (1,3,8) 7

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .fan (2,4,5) 7

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .fan (3,5,7) 8

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .plucker ⟨3,1,4,5,8⟩

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .plucker ⟨4,1,3,7,8⟩

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .six 0 7 2 3 5 9

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .six 2 4 1 3 5 8

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .six 2 4 3 5 7 8

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (0,1,3,7)

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (2,5,7,8)

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (3,5,7,8)

def clause29 : Clause := [(relation29.index facts true).getD []]

def terms30 : SignedPoly := [((1),[(1,2,8),(1,3,8)]), ((-1023/1000),[(1,2,8)]), ((1023/1000),[(1,2,3)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 2) (c := 9) (d := 3) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms31 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((-1),[(1,7,8)]), ((-1),[(5,7,8)])]

def clause31 : Clause := [(terms31.index facts).getD []]

theorem clause31_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause31).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms31 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms31,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation32 : Relation := .fan (2,3,4) 8

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .affine (1,2,4,7)

def clause33 : Clause := [(relation33.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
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
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   clause30_holds S hs,
   clause31_holds S hs,
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[5, 34, 20],⟨areaIndex (1,3,8),false,(141661/200000)⟩⟩, .regular ⟨.polynomial 1,[45, 37, 42, 41, 4],⟨areaIndex (1,2,3),true,(101183/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[42, 34, 40, 36, 1],⟨areaIndex (1,4,7),true,(25833/250000)⟩⟩, .regular ⟨.polynomial 3,[1, 21, 40, 33, 7],⟨areaIndex (2,3,8),true,(205051/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[48, 17, 37, 30, 5],⟨areaIndex (1,4,8),true,(22343/200000)⟩⟩, .regular ⟨.polynomial 5,[22, 60, 50, 45, 52, 2, 8],⟨areaIndex (0,3,7),true,(93907/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[26, 47, 1, 35, 43, 31, 11],⟨areaIndex (2,8,9),true,(108329/1000000)⟩⟩, .regular ⟨.polynomial 7,[51, 25, 33, 46, 49, 28, 9],⟨areaIndex (1,4,8),true,(121327/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[47, 53, 57, 39, 62, 25, 19],⟨areaIndex (5,7,9),true,(61897/500000)⟩⟩, .regular ⟨.polynomial 9,[14, 1, 29],⟨areaIndex (1,3,8),false,(339989/500000)⟩⟩,
   .regular ⟨.polynomial 10,[6, 36, 30],⟨areaIndex (2,3,4),true,(391051/1000000)⟩⟩, .regular ⟨.polynomial 11,[37, 4, 24],⟨areaIndex (2,4,9),true,(294329/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(294329/1000000)⟩, ⟨areaIndex (2,3,4),true,(391051/1000000)⟩, ⟨areaIndex (1,3,8),false,(339989/500000)⟩,
   ⟨areaIndex (5,7,9),true,(61897/500000)⟩, ⟨areaIndex (1,4,8),true,(121327/1000000)⟩, ⟨areaIndex (2,8,9),true,(108329/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(93907/1000000)⟩, ⟨areaIndex (1,4,8),true,(22343/200000)⟩, ⟨areaIndex (2,3,8),true,(205051/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(25833/250000)⟩, ⟨areaIndex (1,2,3),true,(101183/1000000)⟩, ⟨areaIndex (1,3,8),false,(141661/200000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[33],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 12,[43],⟨areaIndex (3,4,5),false,(153/500)⟩⟩,
   .regular ⟨.polynomial 13,[3],⟨areaIndex (2,4,5),false,(608949/1000000)⟩⟩, .regular ⟨.polynomial 13,[43],⟨areaIndex (2,3,4),false,(721/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[27, 54, 10, 69, 66, 57, 45],⟨areaIndex (2,7,9),true,(573/5000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[27, 48, 62, 70, 65, 54, 33],⟨areaIndex (3,7,8),true,(58683/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[25, 40, 50, 61, 53, 46, 33],⟨areaIndex (4,5,7),true,(119969/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[24, 39, 11, 56, 73, 68, 65],⟨areaIndex (0,5,8),true,(118233/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[25, 40, 12, 57, 61, 49, 8],⟨areaIndex (2,8,9),true,(155809/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[11, 3, 53, 59, 75, 70, 1],⟨areaIndex (0,5,7),true,(12189/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,1,4, true⟩,[12, 4, 54, 60, 62, 14],⟨areaIndex (1,4,7),true,(111511/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[10, 41, 46, 19, 21, 27],⟨areaIndex (1,3,8),false,(143421/250000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,3,8),false,(143421/250000)⟩, ⟨areaIndex (1,4,7),true,(111511/1000000)⟩, ⟨areaIndex (0,5,7),true,(12189/100000)⟩,
   ⟨areaIndex (2,8,9),true,(155809/1000000)⟩, ⟨areaIndex (0,5,8),true,(118233/1000000)⟩, ⟨areaIndex (4,5,7),true,(119969/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(58683/500000)⟩, ⟨areaIndex (2,7,9),true,(573/5000)⟩, ⟨areaIndex (2,3,4),false,(721/1000)⟩,
   ⟨areaIndex (2,4,5),false,(608949/1000000)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[9, 5, 48, 51, 8, 10],⟨areaIndex (3,4,7),false,(136877/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,1,2, true⟩,[26, 38, 4, 51, 33, 31],⟨areaIndex (1,2,8),false,(663889/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[26, 17, 9, 50, 82, 80, 78],⟨areaIndex (0,1,7),true,(28117/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[2, 41, 9, 47, 76, 73, 5],⟨areaIndex (0,5,8),true,(129501/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,4, true⟩,[3, 42, 10, 48, 68, 5],⟨areaIndex (1,4,8),true,(17103/125000)⟩⟩, .regular ⟨.polynomial 14,[51, 11],⟨areaIndex (2,3,5),true,(22413/31250)⟩⟩,
   .regular ⟨.polynomial 15,[78, 2, 48],⟨areaIndex (0,3,5),true,(315501/1000000)⟩⟩, .regular ⟨.polynomial 16,[74, 8, 58],⟨areaIndex (1,2,4),true,(297511/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[70, 64, 14],⟨areaIndex (1,3,8),true,(151683/500000)⟩⟩, .regular ⟨.polynomial 18,[60, 57, 14],⟨areaIndex (2,4,5),true,(305969/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[52, 16, 46],⟨areaIndex (3,5,7),true,(151683/500000)⟩⟩, .regular ⟨.polynomial 1,[3, 71, 76, 75, 38],⟨areaIndex (1,2,3),true,(25777/250000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(25777/250000)⟩, ⟨areaIndex (3,5,7),true,(151683/500000)⟩, ⟨areaIndex (2,4,5),true,(305969/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(151683/500000)⟩, ⟨areaIndex (1,2,4),true,(297511/1000000)⟩, ⟨areaIndex (0,3,5),true,(315501/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(22413/31250)⟩, ⟨areaIndex (1,4,8),true,(17103/125000)⟩, ⟨areaIndex (0,5,8),true,(129501/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(28117/250000)⟩, ⟨areaIndex (1,2,8),false,(663889/1000000)⟩, ⟨areaIndex (3,4,7),false,(136877/250000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 2,[76, 68, 74, 7, 12],⟨areaIndex (1,4,7),true,(26937/200000)⟩⟩, .regular ⟨.polynomial 20,[26, 61, 7, 64, 22],⟨areaIndex (2,3,7),true,(21157/125000)⟩⟩,
   .regular ⟨.polynomial 3,[2, 56, 5, 8, 42],⟨areaIndex (2,3,8),true,(229423/1000000)⟩⟩, .regular ⟨.polynomial 21,[79, 57, 6, 60, 43],⟨areaIndex (3,4,8),true,(3747/40000)⟩⟩,
   .regular ⟨.polynomial 22,[10, 59, 69, 61, 24],⟨areaIndex (3,5,9),true,(104507/1000000)⟩⟩, .regular ⟨.polynomial 23,[81, 55, 4, 1, 16],⟨areaIndex (1,4,8),true,(70463/500000)⟩⟩,
   .regular ⟨.polynomial 24,[12, 87, 1, 93, 71, 20, 42],⟨areaIndex (0,3,7),true,(6173/62500)⟩⟩, .regular ⟨.polynomial 25,[82, 69, 61, 11, 10, 9, 27],⟨areaIndex (1,5,8),true,(256631/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[9, 70, 26, 10, 62, 71, 28],⟨areaIndex (5,7,8),true,(25233/250000)⟩⟩, .regular ⟨.polynomial 27,[18, 2, 83],⟨areaIndex (0,1,3),true,(76059/250000)⟩⟩,
   .regular ⟨.polynomial 10,[7, 72, 6],⟨areaIndex (2,3,4),true,(208049/500000)⟩⟩, .regular ⟨.polynomial 28,[71, 69, 2],⟨areaIndex (2,5,8),true,(71733/250000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(71733/250000)⟩, ⟨areaIndex (2,3,4),true,(208049/500000)⟩, ⟨areaIndex (0,1,3),true,(76059/250000)⟩,
   ⟨areaIndex (5,7,8),true,(25233/250000)⟩, ⟨areaIndex (1,5,8),true,(256631/1000000)⟩, ⟨areaIndex (0,3,7),true,(6173/62500)⟩,
   ⟨areaIndex (1,4,8),true,(70463/500000)⟩, ⟨areaIndex (3,5,9),true,(104507/1000000)⟩, ⟨areaIndex (3,4,8),true,(3747/40000)⟩,
   ⟨areaIndex (2,3,8),true,(229423/1000000)⟩, ⟨areaIndex (2,3,7),true,(21157/125000)⟩, ⟨areaIndex (1,4,7),true,(26937/200000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 29,[66, 30, 3],⟨areaIndex (3,5,7),true,(155649/500000)⟩⟩, .support 30 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [91, 25] ⟨areaIndex (1,2,3),true,(6127/50000)⟩,
   .regular ⟨.polynomial 12,[20],⟨areaIndex (3,4,5),false,(8837/31250)⟩⟩, .regular ⟨.polynomial 13,[4],⟨areaIndex (2,4,5),false,(291951/500000)⟩⟩,
   .regular ⟨.polynomial 13,[18],⟨areaIndex (2,3,4),false,(694031/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[63, 84, 98, 26, 101, 20, 69],⟨areaIndex (3,7,8),true,(60279/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[28, 76, 86, 97, 89, 20, 69],⟨areaIndex (4,5,7),true,(124611/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[59, 73, 11, 22, 5, 25],⟨areaIndex (2,3,8),true,(14453/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[32, 2, 88, 94, 110, 25, 28],⟨areaIndex (0,5,7),true,(67493/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,1,4, true⟩,[33, 3, 89, 95, 97, 15],⟨areaIndex (1,4,7),true,(135349/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[5, 18, 84, 2, 67, 66],⟨areaIndex (1,2,8),false,(165047/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[46, 10, 83, 21, 115, 13, 113],⟨areaIndex (0,1,7),true,(114659/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(114659/1000000)⟩, ⟨areaIndex (1,2,8),false,(165047/250000)⟩, ⟨areaIndex (1,4,7),true,(135349/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(67493/500000)⟩, ⟨areaIndex (2,3,8),true,(14453/62500)⟩, ⟨areaIndex (4,5,7),true,(124611/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(60279/500000)⟩, ⟨areaIndex (2,3,4),false,(694031/1000000)⟩, ⟨areaIndex (2,4,5),false,(291951/500000)⟩,
   ⟨areaIndex (3,4,5),false,(8837/31250)⟩, ⟨areaIndex (1,2,3),true,(6127/50000)⟩, ⟨areaIndex (3,5,7),true,(155649/500000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[47, 78, 12, 4, 10, 64],⟨areaIndex (1,3,8),false,(112567/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[9, 6, 85, 88, 8, 10],⟨areaIndex (3,4,7),false,(51799/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[0, 76, 8, 22, 31, 108, 5],⟨areaIndex (0,5,8),true,(7027/50000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,4, true⟩,[1, 77, 9, 23, 103, 5],⟨areaIndex (1,4,8),true,(149077/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[96, 19],⟨areaIndex (1,3,5),true,(350391/500000)⟩⟩, .regular ⟨.polynomial 14,[87, 11],⟨areaIndex (2,3,5),true,(90051/125000)⟩⟩,
   .regular ⟨.polynomial 15,[114, 3, 84],⟨areaIndex (0,3,5),true,(16327/50000)⟩⟩, .regular ⟨.polynomial 16,[110, 9, 94],⟨areaIndex (1,2,4),true,(321349/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[106, 100, 14],⟨areaIndex (1,3,8),true,(153279/500000)⟩⟩, .regular ⟨.polynomial 32,[13, 95, 29],⟨areaIndex (2,3,4),true,(417923/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[97, 94, 15],⟨areaIndex (2,4,5),true,(310611/1000000)⟩⟩, .regular ⟨.polynomial 19,[89, 17, 26],⟨areaIndex (3,5,7),true,(31449/100000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(31449/100000)⟩, ⟨areaIndex (2,4,5),true,(310611/1000000)⟩, ⟨areaIndex (2,3,4),true,(417923/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(153279/500000)⟩, ⟨areaIndex (1,2,4),true,(321349/1000000)⟩, ⟨areaIndex (0,3,5),true,(16327/50000)⟩,
   ⟨areaIndex (2,3,5),true,(90051/125000)⟩, ⟨areaIndex (1,3,5),true,(350391/500000)⟩, ⟨areaIndex (1,4,8),true,(149077/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(7027/50000)⟩, ⟨areaIndex (3,4,7),false,(51799/100000)⟩, ⟨areaIndex (1,3,8),false,(112567/200000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 2,[112, 104, 110, 8, 11],⟨areaIndex (1,4,7),true,(27861/200000)⟩⟩, .regular ⟨.polynomial 20,[3, 97, 7, 100, 21],⟨areaIndex (2,3,7),true,(36261/200000)⟩⟩,
   .regular ⟨.polynomial 3,[24, 92, 5, 8, 78],⟨areaIndex (2,3,8),true,(58637/250000)⟩⟩, .regular ⟨.polynomial 21,[115, 93, 6, 96, 79],⟨areaIndex (3,4,8),true,(3759/40000)⟩⟩,
   .regular ⟨.polynomial 22,[10, 95, 105, 97, 23],⟨areaIndex (3,5,9),true,(27249/250000)⟩⟩, .regular ⟨.polynomial 23,[117, 91, 4, 1, 15],⟨areaIndex (1,4,8),true,(149873/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[12, 123, 1, 129, 107, 21, 78],⟨areaIndex (0,3,7),true,(50471/500000)⟩⟩, .regular ⟨.polynomial 25,[14, 105, 97, 11, 10, 8, 26],⟨areaIndex (1,5,8),true,(68541/250000)⟩⟩,
   .regular ⟨.polynomial 26,[8, 106, 26, 9, 98, 107, 27],⟨areaIndex (5,7,8),true,(54279/500000)⟩⟩, .regular ⟨.polynomial 27,[21, 2, 119],⟨areaIndex (0,1,3),true,(308601/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[7, 108, 6],⟨areaIndex (2,3,4),true,(421523/1000000)⟩⟩, .regular ⟨.polynomial 28,[107, 105, 2],⟨areaIndex (2,5,8),true,(147279/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(147279/500000)⟩, ⟨areaIndex (2,3,4),true,(421523/1000000)⟩, ⟨areaIndex (0,1,3),true,(308601/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(54279/500000)⟩, ⟨areaIndex (1,5,8),true,(68541/250000)⟩, ⟨areaIndex (0,3,7),true,(50471/500000)⟩,
   ⟨areaIndex (1,4,8),true,(149873/1000000)⟩, ⟨areaIndex (3,5,9),true,(27249/250000)⟩, ⟨areaIndex (3,4,8),true,(3759/40000)⟩,
   ⟨areaIndex (2,3,8),true,(58637/250000)⟩, ⟨areaIndex (2,3,7),true,(36261/200000)⟩, ⟨areaIndex (1,4,7),true,(27861/200000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 29,[102, 30, 3],⟨areaIndex (3,5,7),true,(80529/250000)⟩⟩, .support 30 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [127, 24] ⟨areaIndex (1,2,3),true,(125499/1000000)⟩,
   .regular ⟨.polynomial 12,[20],⟨areaIndex (3,4,5),false,(34949/125000)⟩⟩, .regular ⟨.polynomial 13,[4],⟨areaIndex (2,4,5),false,(578477/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[17],⟨areaIndex (2,3,4),false,(689389/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[99, 120, 134, 29, 137, 20, 105],⟨areaIndex (3,7,8),true,(7561/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[31, 112, 122, 133, 125, 19, 105],⟨areaIndex (4,5,7),true,(62721/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[95, 109, 11, 22, 5, 25],⟨areaIndex (2,3,8),true,(117413/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[31, 2, 124, 130, 146, 25, 29],⟨areaIndex (0,5,7),true,(34861/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,1,4, true⟩,[32, 3, 125, 131, 133, 15],⟨areaIndex (1,4,7),true,(139437/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[5, 18, 120, 2, 103, 102],⟨areaIndex (1,2,8),false,(659071/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[82, 10, 119, 21, 151, 13, 149],⟨areaIndex (0,1,7),true,(57553/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(57553/500000)⟩, ⟨areaIndex (1,2,8),false,(659071/1000000)⟩, ⟨areaIndex (1,4,7),true,(139437/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(34861/250000)⟩, ⟨areaIndex (2,3,8),true,(117413/500000)⟩, ⟨areaIndex (4,5,7),true,(62721/500000)⟩,
   ⟨areaIndex (3,7,8),true,(7561/62500)⟩, ⟨areaIndex (2,3,4),false,(689389/1000000)⟩, ⟨areaIndex (2,4,5),false,(578477/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(34949/125000)⟩, ⟨areaIndex (1,2,3),true,(125499/1000000)⟩, ⟨areaIndex (3,5,7),true,(80529/250000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[83, 114, 12, 4, 10, 100],⟨areaIndex (1,3,8),false,(277103/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[9, 6, 121, 124, 8, 10],⟨areaIndex (3,4,7),false,(512677/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[0, 112, 8, 22, 31, 144, 5],⟨areaIndex (0,5,8),true,(143877/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,4, true⟩,[1, 113, 9, 23, 139, 5],⟨areaIndex (1,4,8),true,(151451/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[132, 19],⟨areaIndex (1,3,5),true,(88551/125000)⟩⟩, .regular ⟨.polynomial 14,[123, 11],⟨areaIndex (2,3,5),true,(360413/500000)⟩⟩,
   .regular ⟨.polynomial 15,[150, 3, 120],⟨areaIndex (0,3,5),true,(329877/1000000)⟩⟩, .regular ⟨.polynomial 16,[146, 9, 130],⟨areaIndex (1,2,4),true,(325437/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[142, 136, 14],⟨areaIndex (1,3,8),true,(9593/31250)⟩⟩, .regular ⟨.polynomial 32,[13, 131, 29],⟨areaIndex (2,3,4),true,(421801/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[133, 130, 15],⟨areaIndex (2,4,5),true,(155721/500000)⟩⟩, .regular ⟨.polynomial 19,[125, 17, 26],⟨areaIndex (3,5,7),true,(161267/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(161267/500000)⟩, ⟨areaIndex (2,4,5),true,(155721/500000)⟩, ⟨areaIndex (2,3,4),true,(421801/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(9593/31250)⟩, ⟨areaIndex (1,2,4),true,(325437/1000000)⟩, ⟨areaIndex (0,3,5),true,(329877/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(360413/500000)⟩, ⟨areaIndex (1,3,5),true,(88551/125000)⟩, ⟨areaIndex (1,4,8),true,(151451/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(143877/1000000)⟩, ⟨areaIndex (3,4,7),false,(512677/1000000)⟩, ⟨areaIndex (1,3,8),false,(277103/500000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 2,[148, 140, 146, 8, 11],⟨areaIndex (1,4,7),true,(141873/1000000)⟩⟩, .regular ⟨.polynomial 20,[3, 133, 7, 136, 21],⟨areaIndex (2,3,7),true,(11481/62500)⟩⟩,
   .regular ⟨.polynomial 3,[24, 128, 5, 8, 114],⟨areaIndex (2,3,8),true,(11763/50000)⟩⟩, .regular ⟨.polynomial 21,[151, 129, 6, 132, 115],⟨areaIndex (3,4,8),true,(47007/500000)⟩⟩,
   .regular ⟨.polynomial 22,[10, 131, 141, 133, 23],⟨areaIndex (3,5,9),true,(54893/500000)⟩⟩, .regular ⟨.polynomial 23,[153, 127, 4, 1, 15],⟨areaIndex (1,4,8),true,(37977/250000)⟩⟩,
   .regular ⟨.polynomial 24,[12, 159, 1, 165, 143, 21, 114],⟨areaIndex (0,3,7),true,(3173/31250)⟩⟩, .regular ⟨.polynomial 25,[14, 141, 133, 11, 10, 8, 26],⟨areaIndex (1,5,8),true,(69537/250000)⟩⟩,
   .regular ⟨.polynomial 26,[8, 142, 26, 9, 134, 143, 27],⟨areaIndex (5,7,8),true,(110709/1000000)⟩⟩, .regular ⟨.polynomial 27,[21, 2, 155],⟨areaIndex (0,1,3),true,(154821/500000)⟩⟩,
   .regular ⟨.polynomial 10,[7, 144, 6],⟨areaIndex (2,3,4),true,(211137/500000)⟩⟩, .regular ⟨.polynomial 28,[143, 141, 2],⟨areaIndex (2,5,8),true,(296709/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(296709/1000000)⟩, ⟨areaIndex (2,3,4),true,(211137/500000)⟩, ⟨areaIndex (0,1,3),true,(154821/500000)⟩,
   ⟨areaIndex (5,7,8),true,(110709/1000000)⟩, ⟨areaIndex (1,5,8),true,(69537/250000)⟩, ⟨areaIndex (0,3,7),true,(3173/31250)⟩,
   ⟨areaIndex (1,4,8),true,(37977/250000)⟩, ⟨areaIndex (3,5,9),true,(54893/500000)⟩, ⟨areaIndex (3,4,8),true,(47007/500000)⟩,
   ⟨areaIndex (2,3,8),true,(11763/50000)⟩, ⟨areaIndex (2,3,7),true,(11481/62500)⟩, ⟨areaIndex (1,4,7),true,(141873/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 29,[138, 30, 3],⟨areaIndex (3,5,7),true,(64937/200000)⟩⟩, .support 30 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [163, 24] ⟨areaIndex (1,2,3),true,(31963/250000)⟩,
   .regular ⟨.polynomial 12,[20],⟨areaIndex (3,4,5),false,(139587/500000)⟩⟩, .regular ⟨.polynomial 13,[4],⟨areaIndex (2,4,5),false,(288863/500000)⟩⟩,
   .regular ⟨.polynomial 13,[17],⟨areaIndex (2,3,4),false,(344279/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[135, 156, 170, 29, 173, 20, 141],⟨areaIndex (3,7,8),true,(121031/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[31, 148, 158, 169, 161, 19, 141],⟨areaIndex (4,5,7),true,(25123/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[131, 145, 11, 22, 5, 25],⟨areaIndex (2,3,8),true,(235481/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[31, 2, 160, 166, 182, 25, 29],⟨areaIndex (0,5,7),true,(141287/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,1,4, true⟩,[32, 3, 161, 167, 169, 15],⟨areaIndex (1,4,7),true,(141949/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[5, 18, 156, 2, 139, 138],⟨areaIndex (1,2,8),false,(329443/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[118, 10, 155, 21, 187, 13, 185],⟨areaIndex (0,1,7),true,(115213/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(115213/1000000)⟩, ⟨areaIndex (1,2,8),false,(329443/500000)⟩, ⟨areaIndex (1,4,7),true,(141949/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(141287/1000000)⟩, ⟨areaIndex (2,3,8),true,(235481/1000000)⟩, ⟨areaIndex (4,5,7),true,(25123/200000)⟩,
   ⟨areaIndex (3,7,8),true,(121031/1000000)⟩, ⟨areaIndex (2,3,4),false,(344279/500000)⟩, ⟨areaIndex (2,4,5),false,(288863/500000)⟩,
   ⟨areaIndex (3,4,5),false,(139587/500000)⟩, ⟨areaIndex (1,2,3),true,(31963/250000)⟩, ⟨areaIndex (3,5,7),true,(64937/200000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[119, 150, 12, 4, 10, 136],⟨areaIndex (1,3,8),false,(551617/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[9, 6, 157, 160, 8, 10],⟨areaIndex (3,4,7),false,(63977/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[0, 148, 8, 22, 31, 180, 5],⟨areaIndex (0,5,8),true,(144911/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,4, true⟩,[1, 149, 9, 23, 175, 5],⟨areaIndex (1,4,8),true,(76089/500000)⟩⟩,
   .regular ⟨.polynomial 31,[168, 19],⟨areaIndex (1,3,5),true,(710559/1000000)⟩⟩, .regular ⟨.polynomial 14,[159, 11],⟨areaIndex (2,3,5),true,(720881/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[186, 3, 156],⟨areaIndex (0,3,5),true,(330911/1000000)⟩⟩, .regular ⟨.polynomial 16,[182, 9, 166],⟨areaIndex (1,2,4),true,(327949/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[178, 172, 14],⟨areaIndex (1,3,8),true,(307031/1000000)⟩⟩, .regular ⟨.polynomial 32,[13, 167, 29],⟨areaIndex (2,3,4),true,(84499/200000)⟩⟩,
   .regular ⟨.polynomial 18,[169, 166, 15],⟨areaIndex (2,4,5),true,(62323/200000)⟩⟩, .regular ⟨.polynomial 19,[161, 17, 26],⟨areaIndex (3,5,7),true,(16237/50000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(16237/50000)⟩, ⟨areaIndex (2,4,5),true,(62323/200000)⟩, ⟨areaIndex (2,3,4),true,(84499/200000)⟩,
   ⟨areaIndex (1,3,8),true,(307031/1000000)⟩, ⟨areaIndex (1,2,4),true,(327949/1000000)⟩, ⟨areaIndex (0,3,5),true,(330911/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(720881/1000000)⟩, ⟨areaIndex (1,3,5),true,(710559/1000000)⟩, ⟨areaIndex (1,4,8),true,(76089/500000)⟩,
   ⟨areaIndex (0,5,8),true,(144911/1000000)⟩, ⟨areaIndex (3,4,7),false,(63977/125000)⟩, ⟨areaIndex (1,3,8),false,(551617/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 2,[184, 176, 182, 8, 11],⟨areaIndex (1,4,7),true,(142661/1000000)⟩⟩, .regular ⟨.polynomial 20,[3, 169, 7, 172, 21],⟨areaIndex (2,3,7),true,(23007/125000)⟩⟩,
   .regular ⟨.polynomial 3,[24, 164, 5, 8, 150],⟨areaIndex (2,3,8),true,(117769/500000)⟩⟩, .regular ⟨.polynomial 21,[187, 165, 6, 168, 151],⟨areaIndex (3,4,8),true,(4701/50000)⟩⟩,
   .regular ⟨.polynomial 22,[10, 167, 177, 169, 23],⟨areaIndex (3,5,9),true,(54963/500000)⟩⟩, .regular ⟨.polynomial 23,[189, 163, 4, 1, 15],⟨areaIndex (1,4,8),true,(15231/100000)⟩⟩,
   .regular ⟨.polynomial 24,[12, 195, 1, 201, 179, 21, 150],⟨areaIndex (0,3,7),true,(101749/1000000)⟩⟩, .regular ⟨.polynomial 25,[14, 177, 169, 11, 10, 8, 26],⟨areaIndex (1,5,8),true,(17451/62500)⟩⟩,
   .regular ⟨.polynomial 26,[8, 178, 26, 9, 170, 179, 27],⟨areaIndex (5,7,8),true,(22239/200000)⟩⟩, .regular ⟨.polynomial 27,[21, 2, 191],⟨areaIndex (0,1,3),true,(154981/500000)⟩⟩,
   .regular ⟨.polynomial 10,[7, 180, 6],⟨areaIndex (2,3,4),true,(211279/500000)⟩⟩, .regular ⟨.polynomial 28,[179, 177, 2],⟨areaIndex (2,5,8),true,(59439/200000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(59439/200000)⟩, ⟨areaIndex (2,3,4),true,(211279/500000)⟩, ⟨areaIndex (0,1,3),true,(154981/500000)⟩,
   ⟨areaIndex (5,7,8),true,(22239/200000)⟩, ⟨areaIndex (1,5,8),true,(17451/62500)⟩, ⟨areaIndex (0,3,7),true,(101749/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(15231/100000)⟩, ⟨areaIndex (3,5,9),true,(54963/500000)⟩, ⟨areaIndex (3,4,8),true,(4701/50000)⟩,
   ⟨areaIndex (2,3,8),true,(117769/500000)⟩, ⟨areaIndex (2,3,7),true,(23007/125000)⟩, ⟨areaIndex (1,4,7),true,(142661/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 29,[174, 30, 3],⟨areaIndex (3,5,7),true,(162613/500000)⟩⟩, .support 30 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [199, 24] ⟨areaIndex (1,2,3),true,(128559/1000000)⟩,
   .regular ⟨.polynomial 12,[20],⟨areaIndex (3,4,5),false,(279119/1000000)⟩⟩, .regular ⟨.polynomial 13,[4],⟨areaIndex (2,4,5),false,(288721/500000)⟩⟩,
   .regular ⟨.polynomial 13,[17],⟨areaIndex (2,3,4),false,(137677/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[171, 192, 206, 29, 209, 20, 177],⟨areaIndex (3,7,8),true,(60519/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[31, 184, 194, 205, 197, 19, 177],⟨areaIndex (4,5,7),true,(7853/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[167, 181, 11, 22, 5, 25],⟨areaIndex (2,3,8),true,(58901/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[31, 2, 196, 202, 218, 25, 29],⟨areaIndex (0,5,7),true,(70931/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,1,4, true⟩,[32, 3, 197, 203, 205, 15],⟨areaIndex (1,4,7),true,(142683/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[5, 18, 192, 2, 175, 174],⟨areaIndex (1,2,8),false,(13177/20000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[154, 10, 191, 21, 223, 13, 221],⟨areaIndex (0,1,7),true,(57623/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(57623/500000)⟩, ⟨areaIndex (1,2,8),false,(13177/20000)⟩, ⟨areaIndex (1,4,7),true,(142683/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(70931/500000)⟩, ⟨areaIndex (2,3,8),true,(58901/250000)⟩, ⟨areaIndex (4,5,7),true,(7853/62500)⟩,
   ⟨areaIndex (3,7,8),true,(60519/500000)⟩, ⟨areaIndex (2,3,4),false,(137677/200000)⟩, ⟨areaIndex (2,4,5),false,(288721/500000)⟩,
   ⟨areaIndex (3,4,5),false,(279119/1000000)⟩, ⟨areaIndex (1,2,3),true,(128559/1000000)⟩, ⟨areaIndex (3,5,7),true,(162613/500000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[155, 186, 12, 4, 10, 172],⟨areaIndex (1,3,8),false,(275507/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[9, 6, 193, 196, 8, 10],⟨areaIndex (3,4,7),false,(511603/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[0, 184, 8, 22, 31, 216, 5],⟨areaIndex (0,5,8),true,(145227/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,4, true⟩,[1, 185, 9, 23, 211, 5],⟨areaIndex (1,4,8),true,(76189/500000)⟩⟩,
   .regular ⟨.polynomial 31,[204, 19],⟨areaIndex (1,3,5),true,(142209/200000)⟩⟩, .regular ⟨.polynomial 14,[195, 11],⟨areaIndex (2,3,5),true,(90111/125000)⟩⟩,
   .regular ⟨.polynomial 15,[222, 3, 192],⟨areaIndex (0,3,5),true,(331227/1000000)⟩⟩, .regular ⟨.polynomial 16,[218, 9, 202],⟨areaIndex (1,2,4),true,(328683/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[214, 208, 14],⟨areaIndex (1,3,8),true,(153519/500000)⟩⟩, .regular ⟨.polynomial 18,[204, 201, 14],⟨areaIndex (2,4,5),true,(9739/31250)⟩⟩,
   .regular ⟨.polynomial 19,[196, 16, 25],⟨areaIndex (3,5,7),true,(325233/1000000)⟩⟩, .regular ⟨.polynomial 2,[219, 211, 217, 7, 10],⟨areaIndex (1,4,7),true,(142851/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(142851/1000000)⟩, ⟨areaIndex (3,5,7),true,(325233/1000000)⟩, ⟨areaIndex (2,4,5),true,(9739/31250)⟩,
   ⟨areaIndex (1,3,8),true,(153519/500000)⟩, ⟨areaIndex (1,2,4),true,(328683/1000000)⟩, ⟨areaIndex (0,3,5),true,(331227/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(90111/125000)⟩, ⟨areaIndex (1,3,5),true,(142209/200000)⟩, ⟨areaIndex (1,4,8),true,(76189/500000)⟩,
   ⟨areaIndex (0,5,8),true,(145227/1000000)⟩, ⟨areaIndex (3,4,7),false,(511603/1000000)⟩, ⟨areaIndex (1,3,8),false,(275507/500000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 3,[22, 198, 3, 6, 184],⟨areaIndex (2,3,8),true,(235611/1000000)⟩⟩, .regular ⟨.polynomial 23,[221, 195, 1, 33, 11],⟨areaIndex (1,4,8),true,(19051/125000)⟩⟩,
   .regular ⟨.polynomial 25,[9, 208, 200, 6, 5, 4, 21],⟨areaIndex (1,5,8),true,(279469/1000000)⟩⟩, .regular ⟨.polynomial 26,[4, 209, 21, 5, 201, 210, 22],⟨areaIndex (5,7,8),true,(111299/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[3, 210, 36],⟨areaIndex (2,3,4),true,(422631/1000000)⟩⟩, .regular ⟨.polynomial 28,[209, 207, 1],⟨areaIndex (2,5,8),true,(297299/1000000)⟩⟩,
   .support 30 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [228, 17] ⟨areaIndex (1,2,3),true,(128723/1000000)⟩, .regular ⟨.polynomial 12,[13],⟨areaIndex (3,4,5),false,(34889/125000)⟩⟩,
   .regular ⟨.polynomial 13,[3],⟨areaIndex (2,4,5),false,(577369/1000000)⟩⟩, .regular ⟨.polynomial 13,[11],⟨areaIndex (2,3,4),false,(21511/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[200, 221, 235, 22, 238, 13, 206],⟨areaIndex (3,7,8),true,(121039/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[24, 213, 223, 234, 226, 13, 206],⟨areaIndex (4,5,7),true,(25131/200000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(25131/200000)⟩, ⟨areaIndex (3,7,8),true,(121039/1000000)⟩, ⟨areaIndex (2,3,4),false,(21511/31250)⟩,
   ⟨areaIndex (2,4,5),false,(577369/1000000)⟩, ⟨areaIndex (3,4,5),false,(34889/125000)⟩, ⟨areaIndex (1,2,3),true,(128723/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(297299/1000000)⟩, ⟨areaIndex (2,3,4),true,(422631/1000000)⟩, ⟨areaIndex (5,7,8),true,(111299/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(279469/1000000)⟩, ⟨areaIndex (1,4,8),true,(19051/125000)⟩, ⟨areaIndex (2,3,8),true,(235611/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[196, 210, 9, 15, 5, 18],⟨areaIndex (2,3,8),true,(235627/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[24, 2, 225, 231, 247, 18, 22],⟨areaIndex (0,5,7),true,(71011/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,1,4, true⟩,[25, 3, 226, 232, 234, 12],⟨areaIndex (1,4,7),true,(17857/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[5, 47, 221, 2, 204, 203],⟨areaIndex (1,2,8),false,(164711/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[183, 214, 10, 3, 9, 200],⟨areaIndex (1,3,8),false,(550883/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[8, 5, 221, 224, 7, 9],⟨areaIndex (3,4,7),false,(511557/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[0, 212, 7, 50, 23, 244, 4],⟨areaIndex (0,5,8),true,(145319/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,4, true⟩,[1, 213, 8, 51, 239, 4],⟨areaIndex (1,4,8),true,(152423/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[232, 16],⟨areaIndex (1,3,5),true,(711149/1000000)⟩⟩, .regular ⟨.polynomial 14,[223, 10],⟨areaIndex (2,3,5),true,(720889/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[250, 3, 220],⟨areaIndex (0,3,5),true,(331319/1000000)⟩⟩, .regular ⟨.polynomial 16,[246, 8, 230],⟨areaIndex (1,2,4),true,(41107/125000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(41107/125000)⟩, ⟨areaIndex (0,3,5),true,(331319/1000000)⟩, ⟨areaIndex (2,3,5),true,(720889/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(711149/1000000)⟩, ⟨areaIndex (1,4,8),true,(152423/1000000)⟩, ⟨areaIndex (0,5,8),true,(145319/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(511557/1000000)⟩, ⟨areaIndex (1,3,8),false,(550883/1000000)⟩, ⟨areaIndex (1,2,8),false,(164711/250000)⟩,
   ⟨areaIndex (1,4,7),true,(17857/125000)⟩, ⟨areaIndex (0,5,7),true,(71011/500000)⟩, ⟨areaIndex (2,3,8),true,(235627/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 17,[242, 236, 13],⟨areaIndex (1,3,8),true,(307039/1000000)⟩⟩, .regular ⟨.polynomial 18,[232, 229, 13],⟨areaIndex (2,4,5),true,(62331/200000)⟩⟩,
   .regular ⟨.polynomial 19,[224, 15, 22],⟨areaIndex (3,5,7),true,(162669/500000)⟩⟩, .regular ⟨.polynomial 2,[247, 239, 245, 7, 10],⟨areaIndex (1,4,7),true,(142893/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[21, 226, 3, 6, 212],⟨areaIndex (2,3,8),true,(58907/250000)⟩⟩, .regular ⟨.polynomial 23,[249, 223, 1, 61, 11],⟨areaIndex (1,4,8),true,(15243/100000)⟩⟩,
   .regular ⟨.polynomial 25,[9, 236, 228, 6, 5, 4, 20],⟨areaIndex (1,5,8),true,(279523/1000000)⟩⟩, .regular ⟨.polynomial 26,[4, 237, 20, 5, 229, 238, 21],⟨areaIndex (5,7,8),true,(2783/25000)⟩⟩,
   .regular ⟨.polynomial 10,[3, 238, 64],⟨areaIndex (2,3,4),true,(52831/125000)⟩⟩, .regular ⟨.polynomial 28,[237, 235, 1],⟨areaIndex (2,5,8),true,(7433/25000)⟩⟩,
   .regular ⟨.polynomial 29,[232, 23, 2],⟨areaIndex (3,5,7),true,(325359/1000000)⟩⟩, .support 30 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [257, 18] ⟨areaIndex (1,2,3),true,(128759/1000000)⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(128759/1000000)⟩, ⟨areaIndex (3,5,7),true,(325359/1000000)⟩, ⟨areaIndex (2,5,8),true,(7433/25000)⟩,
   ⟨areaIndex (2,3,4),true,(52831/125000)⟩, ⟨areaIndex (5,7,8),true,(2783/25000)⟩, ⟨areaIndex (1,5,8),true,(279523/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(15243/100000)⟩, ⟨areaIndex (2,3,8),true,(58907/250000)⟩, ⟨areaIndex (1,4,7),true,(142893/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(162669/500000)⟩, ⟨areaIndex (2,4,5),true,(62331/200000)⟩, ⟨areaIndex (1,3,8),true,(307039/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 12,[14],⟨areaIndex (3,4,5),false,(279111/1000000)⟩⟩, .regular ⟨.polynomial 13,[4],⟨areaIndex (2,4,5),false,(72169/125000)⟩⟩,
   .regular ⟨.polynomial 13,[12],⟨areaIndex (2,3,4),false,(137669/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[23, 241, 251, 262, 254, 13, 234],⟨areaIndex (4,5,7),true,(15707/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[224, 238, 9, 15, 4, 18],⟨areaIndex (2,3,8),true,(235631/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[24, 30, 253, 259, 275, 18, 22],⟨areaIndex (0,5,7),true,(28413/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,1,4, true⟩,[25, 31, 254, 260, 262, 12],⟨areaIndex (1,4,7),true,(71447/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[210, 241, 9, 2, 7, 227],⟨areaIndex (1,3,8),false,(550857/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[6, 4, 248, 251, 5, 7],⟨areaIndex (3,4,7),false,(511547/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[0, 239, 34, 77, 22, 271, 3],⟨areaIndex (0,5,8),true,(2271/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,4, true⟩,[1, 240, 35, 78, 266, 3],⟨areaIndex (1,4,8),true,(152433/1000000)⟩⟩, .regular ⟨.polynomial 31,[259, 15],⟨areaIndex (1,3,5),true,(71117/100000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,3,5),true,(71117/100000)⟩, ⟨areaIndex (1,4,8),true,(152433/1000000)⟩, ⟨areaIndex (0,5,8),true,(2271/15625)⟩,
   ⟨areaIndex (3,4,7),false,(511547/1000000)⟩, ⟨areaIndex (1,3,8),false,(550857/1000000)⟩, ⟨areaIndex (1,4,7),true,(71447/500000)⟩,
   ⟨areaIndex (0,5,7),true,(28413/200000)⟩, ⟨areaIndex (2,3,8),true,(235631/1000000)⟩, ⟨areaIndex (4,5,7),true,(15707/125000)⟩,
   ⟨areaIndex (2,3,4),false,(137669/200000)⟩, ⟨areaIndex (2,4,5),false,(72169/125000)⟩, ⟨areaIndex (3,4,5),false,(279111/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 15,[276, 2, 246],⟨areaIndex (0,3,5),true,(20709/62500)⟩⟩, .regular ⟨.polynomial 16,[272, 6, 256],⟨areaIndex (1,2,4),true,(164447/500000)⟩⟩,
   .regular ⟨.polynomial 32,[9, 256, 82],⟨areaIndex (2,3,4),true,(422651/1000000)⟩⟩, .regular ⟨.polynomial 18,[258, 255, 11],⟨areaIndex (2,4,5),true,(38957/125000)⟩⟩,
   .regular ⟨.polynomial 2,[272, 264, 270, 5, 8],⟨areaIndex (1,4,7),true,(142901/1000000)⟩⟩, .regular ⟨.polynomial 25,[5, 259, 251, 3, 28, 1, 14],⟨areaIndex (1,5,8),true,(139767/500000)⟩⟩,
   .regular ⟨.polynomial 26,[19, 260, 43, 2, 252, 261, 15],⟨areaIndex (5,7,8),true,(27831/250000)⟩⟩, .regular ⟨.polynomial 28,[259, 257, 0],⟨areaIndex (2,5,8),true,(74331/250000)⟩⟩,
   .regular ⟨.polynomial 29,[254, 45, 1],⟨areaIndex (3,5,7),true,(325363/1000000)⟩⟩, .support 30 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [279, 13] ⟨areaIndex (1,2,3),true,(64383/500000)⟩,
   .regular ⟨.polynomial 13,[7],⟨areaIndex (2,4,5),false,(577349/1000000)⟩⟩, .regular ⟨.polynomial 13,[7],⟨areaIndex (2,3,4),false,(86043/125000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(86043/125000)⟩, ⟨areaIndex (2,4,5),false,(577349/1000000)⟩, ⟨areaIndex (1,2,3),true,(64383/500000)⟩,
   ⟨areaIndex (3,5,7),true,(325363/1000000)⟩, ⟨areaIndex (2,5,8),true,(74331/250000)⟩, ⟨areaIndex (5,7,8),true,(27831/250000)⟩,
   ⟨areaIndex (1,5,8),true,(139767/500000)⟩, ⟨areaIndex (1,4,7),true,(142901/1000000)⟩, ⟨areaIndex (2,4,5),true,(38957/125000)⟩,
   ⟨areaIndex (2,3,4),true,(422651/1000000)⟩, ⟨areaIndex (1,2,4),true,(164447/500000)⟩, ⟨areaIndex (0,3,5),true,(20709/62500)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[244, 258, 6, 35, 2, 38],⟨areaIndex (2,3,8),true,(14727/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[17, 50, 273, 279, 295, 12, 15],⟨areaIndex (0,5,7),true,(35519/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[229, 260, 6, 1, 4, 246],⟨areaIndex (1,3,8),false,(137713/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[4, 23, 267, 270, 3, 26],⟨areaIndex (3,4,7),false,(255773/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[0, 258, 53, 96, 15, 290, 2],⟨areaIndex (0,5,8),true,(145351/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,4, true⟩,[1, 259, 54, 97, 285, 12],⟨areaIndex (1,4,8),true,(30487/200000)⟩⟩,
   .regular ⟨.polynomial 15,[294, 1, 264],⟨areaIndex (0,3,5),true,(331351/1000000)⟩⟩, .regular ⟨.polynomial 32,[6, 273, 99],⟨areaIndex (2,3,4),true,(105663/250000)⟩⟩,
   .regular ⟨.polynomial 2,[288, 280, 286, 2, 5],⟨areaIndex (1,4,7),true,(142903/1000000)⟩⟩, .regular ⟨.polynomial 26,[12, 275, 58, 17, 267, 276, 9],⟨areaIndex (5,7,8),true,(4453/40000)⟩⟩,
   .regular ⟨.polynomial 33,[293, 1, 277],⟨areaIndex (1,2,4),true,(328903/1000000)⟩⟩, .regular ⟨.polynomial 13,[3],⟨areaIndex (2,4,5),false,(144337/250000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(144337/250000)⟩, ⟨areaIndex (1,2,4),true,(328903/1000000)⟩, ⟨areaIndex (5,7,8),true,(4453/40000)⟩,
   ⟨areaIndex (1,4,7),true,(142903/1000000)⟩, ⟨areaIndex (2,3,4),true,(105663/250000)⟩, ⟨areaIndex (0,3,5),true,(331351/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(30487/200000)⟩, ⟨areaIndex (0,5,8),true,(145351/1000000)⟩, ⟨areaIndex (3,4,7),false,(255773/500000)⟩,
   ⟨areaIndex (1,3,8),false,(137713/250000)⟩, ⟨areaIndex (0,5,7),true,(35519/250000)⟩, ⟨areaIndex (2,3,8),true,(14727/62500)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[9, 61, 284, 290, 306, 5, 7],⟨areaIndex (0,5,7),true,(142079/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[1, 33, 277, 280, 13, 36],⟨areaIndex (3,4,7),false,(102309/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[0, 268, 63, 106, 7, 300, 1],⟨areaIndex (0,5,8),true,(145353/1000000)⟩⟩, .regular ⟨.polynomial 31,[287, 5],⟨areaIndex (1,3,5),true,(28447/40000)⟩⟩,
   .regular ⟨.polynomial 15,[304, 1, 274],⟨areaIndex (0,3,5),true,(331353/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(331353/1000000)⟩, ⟨areaIndex (1,3,5),true,(28447/40000)⟩, ⟨areaIndex (0,5,8),true,(145353/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(102309/200000)⟩, ⟨areaIndex (0,5,7),true,(142079/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(331353/1000000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(328903/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(28447/40000)⟩, ⟨areaIndex (1,4,7),true,(142903/1000000)⟩, ⟨areaIndex (1,4,8),true,(30487/200000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩]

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
  have hsub : exported.all (state21.contains) = true := by decide +kernel
  intro e he
  exact hb22 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpppmpppStage1
