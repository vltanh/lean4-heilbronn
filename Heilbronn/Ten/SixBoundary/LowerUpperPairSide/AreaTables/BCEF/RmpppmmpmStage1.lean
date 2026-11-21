module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_EF/rmpppmmpm-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpppmmpmStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(208777/250000)), ((21139/200000),(112801/200000)), ((423267/1000000),(881577/1000000)), ((83193/200000),(907/1000)), ((21139/200000),(574629/1000000)), ((83193/200000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((231947/1000000),(375893/500000)), ((119863/1000000),(655623/1000000)), ((137607/500000),(907/1000)), ((101793/200000),(907/1000)), ((71/100),(1)), ((119863/1000000),(592207/1000000))]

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
   Bracket.fact (2,4,7) true, Bracket.fact (2,4,8) false, Bracket.fact (3,5,8) false,
   Bracket.fact (0,7,9) true, Bracket.fact (4,8,9) false, Bracket.fact (1,7,9) false,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (0,2,8) true,
   Bracket.fact (4,7,9) true, Bracket.fact (0,8,9) false, Bracket.fact (0,2,7) true,
   Bracket.fact (5,7,9) true, Bracket.fact (3,5,7) true, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,4,9),false,(347/500)⟩, ⟨areaIndex (3,4,5),false,(116807/200000)⟩, ⟨areaIndex (2,3,4),false,(216192701/250000000)⟩,
   ⟨areaIndex (1,4,9),false,(178861/200000)⟩, ⟨areaIndex (1,4,5),false,(574629/1000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (1,3,4),false,(178861/200000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (0,3,4),false,(84884049911/100000000000)⟩,
   ⟨areaIndex (0,2,9),false,(347/500)⟩, ⟨areaIndex (0,2,3),false,(224621583421/250000000000)⟩, ⟨areaIndex (0,1,9),false,(161886915761/200000000000)⟩,
   ⟨areaIndex (0,1,3),false,(43782772373/50000000000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(279/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(83193/200000)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,8,9),true,(279/1000)⟩,
   ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,4,9),true,(279/1000)⟩,
   ⟨areaIndex (1,3,9),true,(93/1000)⟩, ⟨areaIndex (1,3,8),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(83193/200000)⟩, ⟨areaIndex (1,3,4),true,(347/500)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(279/1000)⟩,
   ⟨areaIndex (0,2,9),true,(279/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(21139/200000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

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
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (216192701/250000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (574629/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (387941/500000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cap_seed hs (0,2,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.acs_ceiling
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (224621583421/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (161886915761/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (43782772373/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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

def relation2 : Relation := .plucker ⟨3,1,2,4,9⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨3,2,4,5,8⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨4,0,1,3,5⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨4,1,3,8,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨5,0,1,3,4⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨8,1,3,4,9⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .six 0 7 1 3 4 5

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 0 7 1 3 4 9

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 2 7 1 3 4 9

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 7 9 0 1 3 4

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .affine (0,1,3,7)

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (1,3,4,8)

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (2,3,4,8)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (3,4,8,9)

def clause16 : Clause := [(relation16.index facts false).getD []]

def terms17 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause17 : Clause := [(terms17.index facts).getD []]

theorem clause17_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause17).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms17 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms17,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms18 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause18 : Clause := [(terms18.index facts).getD []]

theorem clause18_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause18).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms18 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms18,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms19 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,4)]), ((-1),[(1,7,8)]), ((-1),[(4,7,8)])]

def clause19 : Clause := [(terms19.index facts).getD []]

theorem clause19_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause19).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms19 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 4 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms19,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation20 : Relation := .fan (0,2,9) 7

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .fan (1,2,4) 7

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .fan (1,2,8) 7

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .fan (1,3,8) 7

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .fan (1,4,9) 7

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .fan (2,3,4) 8

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .fan (2,4,5) 7

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .fan (2,5,9) 7

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .fan (3,4,9) 8

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .plucker ⟨3,1,4,8,9⟩

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .six 2 5 0 3 4 7

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .six 4 7 2 3 5 9

def clause31 : Clause := [(relation31.index facts true).getD []]

def terms32 : SignedPoly := [((-1),[(1,2,8),(2,5,8)]), ((-1023/1000),[(1,2,8)]), ((1023/1000),[(1,2,5)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 2) (b := 1) (c := 0) (d := 5) (e := 8) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation33 : Relation := .plucker ⟨3,1,2,4,8⟩

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .six 2 5 1 3 4 9

def clause34 : Clause := [(relation34.index facts true).getD []]

def terms35 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation36 : Relation := .plucker ⟨1,3,4,7,8⟩

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .affine (1,2,4,7)

def clause37 : Clause := [(relation37.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37]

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
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   clause17_holds S hs,
   clause18_holds S hs,
   clause19_holds S hs,
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   clause32_holds S hs,
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   clause35_holds S hs,
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[6, 34, 19],⟨areaIndex (1,4,8),false,(104461/200000)⟩⟩, .regular ⟨.polynomial 1,[41, 34, 39, 38, 4],⟨areaIndex (1,2,3),true,(101183/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[0, 20, 39, 28, 4],⟨areaIndex (1,3,9),true,(107279/1000000)⟩⟩, .regular ⟨.polynomial 3,[31, 20, 30, 22, 4],⟨areaIndex (2,3,8),true,(13833/125000)⟩⟩,
   .regular ⟨.polynomial 4,[31, 22, 30, 24, 6],⟨areaIndex (3,5,9),true,(82103/500000)⟩⟩, .regular ⟨.polynomial 5,[58, 25, 49, 42, 13],⟨areaIndex (1,4,5),true,(4431/40000)⟩⟩,
   .regular ⟨.polynomial 6,[43, 20, 38, 25, 6],⟨areaIndex (1,4,8),true,(130387/1000000)⟩⟩, .regular ⟨.polynomial 7,[59, 27, 51, 43, 11],⟨areaIndex (0,3,5),true,(4499/40000)⟩⟩,
   .regular ⟨.polynomial 8,[42, 22, 37, 27, 7],⟨areaIndex (3,8,9),true,(19871/200000)⟩⟩, .regular ⟨.polynomial 9,[46, 51, 29, 60, 3, 55, 14],⟨areaIndex (0,4,7),true,(101791/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[47, 51, 28, 61, 7, 0, 13],⟨areaIndex (0,3,7),true,(56697/500000)⟩⟩, .regular ⟨.polynomial 11,[48, 32, 29, 50, 8, 35, 14],⟨areaIndex (2,3,7),true,(112339/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(112339/1000000)⟩, ⟨areaIndex (0,3,7),true,(56697/500000)⟩, ⟨areaIndex (0,4,7),true,(101791/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(19871/200000)⟩, ⟨areaIndex (0,3,5),true,(4499/40000)⟩, ⟨areaIndex (1,4,8),true,(130387/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(4431/40000)⟩, ⟨areaIndex (3,5,9),true,(82103/500000)⟩, ⟨areaIndex (2,3,8),true,(13833/125000)⟩,
   ⟨areaIndex (1,3,9),true,(107279/1000000)⟩, ⟨areaIndex (1,2,3),true,(101183/1000000)⟩, ⟨areaIndex (1,4,8),false,(104461/200000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[49, 53, 59, 42, 65, 28, 24],⟨areaIndex (4,7,9),true,(28641/250000)⟩⟩, .regular ⟨.polynomial 13,[64, 2, 48],⟨areaIndex (0,1,3),true,(149697/500000)⟩⟩,
   .regular ⟨.polynomial 14,[20, 7, 33],⟨areaIndex (1,3,8),false,(335459/500000)⟩⟩, .regular ⟨.polynomial 15,[11, 38, 34],⟨areaIndex (2,3,4),true,(37083/125000)⟩⟩,
   .regular ⟨.polynomial 16,[35, 7, 30],⟨areaIndex (3,4,9),true,(57071/200000)⟩⟩, .regular ⟨.polynomial 17,[37],⟨areaIndex (2,3,5),false,(721/1000)⟩⟩,
   .regular ⟨.polynomial 18,[2],⟨areaIndex (2,4,5),false,(87917/125000)⟩⟩, .regular ⟨.polynomial 18,[44],⟨areaIndex (2,3,4),false,(721/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[32, 55, 9, 71, 68, 58, 46],⟨areaIndex (2,7,9),true,(56377/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[32, 51, 62, 72, 68, 58, 4],⟨areaIndex (3,4,7),true,(327411/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[33, 52, 63, 73, 67, 56, 13],⟨areaIndex (3,7,8),true,(1151/10000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,4,8, true⟩,[34, 53, 64, 74, 66, 16, 37],⟨areaIndex (4,7,8),true,(19459/200000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(19459/200000)⟩, ⟨areaIndex (3,7,8),true,(1151/10000)⟩, ⟨areaIndex (3,4,7),true,(327411/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(56377/500000)⟩, ⟨areaIndex (2,3,4),false,(721/1000)⟩, ⟨areaIndex (2,4,5),false,(87917/125000)⟩,
   ⟨areaIndex (2,3,5),false,(721/1000)⟩, ⟨areaIndex (3,4,9),true,(57071/200000)⟩, ⟨areaIndex (2,3,4),true,(37083/125000)⟩,
   ⟨areaIndex (1,3,8),false,(335459/500000)⟩, ⟨areaIndex (0,1,3),true,(149697/500000)⟩, ⟨areaIndex (4,7,9),true,(28641/250000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[34, 12, 13, 73, 68, 49, 44],⟨areaIndex (4,5,7),true,(67863/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[34, 4, 66, 74, 17, 52, 20],⟨areaIndex (3,5,7),true,(40019/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,3,9, true⟩,[32, 45, 19, 60, 23, 9],⟨areaIndex (3,8,9),true,(100179/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,4, true⟩,[12, 4, 58, 62, 80, 74, 70],⟨areaIndex (0,4,7),true,(378/3125)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,1,4, true⟩,[13, 5, 59, 63, 65, 21],⟨areaIndex (1,4,7),true,(114273/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[11, 3, 51, 17, 83, 15, 81],⟨areaIndex (0,1,7),true,(59811/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, false⟩,[31, 45, 47, 49, 14, 57],⟨areaIndex (2,3,8),true,(28369/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[32, 46, 48, 50, 13, 12],⟨areaIndex (2,5,8),false,(301689/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,1,3, true⟩,[32, 46, 5, 51, 38, 29],⟨areaIndex (1,3,8),false,(128049/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[33, 47, 6, 52, 21, 57, 12],⟨areaIndex (2,7,8),true,(49119/500000)⟩⟩,
   .regular ⟨.polynomial 19,[65, 10],⟨areaIndex (1,3,4),true,(139429/200000)⟩⟩, .regular ⟨.polynomial 20,[84, 76, 14],⟨areaIndex (0,2,9),true,(149377/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(149377/500000)⟩, ⟨areaIndex (1,3,4),true,(139429/200000)⟩, ⟨areaIndex (2,7,8),true,(49119/500000)⟩,
   ⟨areaIndex (1,3,8),false,(128049/200000)⟩, ⟨areaIndex (2,5,8),false,(301689/500000)⟩, ⟨areaIndex (2,3,8),true,(28369/250000)⟩,
   ⟨areaIndex (0,1,7),true,(59811/500000)⟩, ⟨areaIndex (1,4,7),true,(114273/1000000)⟩, ⟨areaIndex (0,4,7),true,(378/3125)⟩,
   ⟨areaIndex (3,8,9),true,(100179/1000000)⟩, ⟨areaIndex (3,5,7),true,(40019/250000)⟩, ⟨areaIndex (4,5,7),true,(67863/500000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 21,[75, 7, 60],⟨areaIndex (1,2,4),true,(300273/1000000)⟩⟩, .regular ⟨.polynomial 22,[76, 68, 3],⟨areaIndex (1,2,8),true,(142119/500000)⟩⟩,
   .regular ⟨.polynomial 23,[73, 69, 15],⟨areaIndex (1,3,8),true,(3011/10000)⟩⟩, .regular ⟨.polynomial 24,[10, 69, 26],⟨areaIndex (1,4,9),true,(321837/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[9, 63, 59],⟨areaIndex (2,3,4),true,(74869/250000)⟩⟩, .regular ⟨.polynomial 26,[65, 63, 16],⟨areaIndex (2,4,5),true,(160863/500000)⟩⟩,
   .regular ⟨.polynomial 27,[64, 21, 55],⟨areaIndex (2,5,9),true,(149377/500000)⟩⟩, .regular ⟨.polynomial 28,[62, 16, 57],⟨areaIndex (3,4,9),true,(286179/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[7, 41, 82, 9, 47],⟨areaIndex (1,2,3),true,(108517/1000000)⟩⟩, .regular ⟨.polynomial 2,[0, 1, 10, 71, 25],⟨areaIndex (1,3,9),true,(26599/200000)⟩⟩,
   .regular ⟨.polynomial 29,[7, 2, 0, 65, 52],⟨areaIndex (3,8,9),true,(55091/500000)⟩⟩, .regular ⟨.polynomial 3,[6, 64, 74, 66, 48],⟨areaIndex (2,3,8),true,(28481/250000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(28481/250000)⟩, ⟨areaIndex (3,8,9),true,(55091/500000)⟩, ⟨areaIndex (1,3,9),true,(26599/200000)⟩,
   ⟨areaIndex (1,2,3),true,(108517/1000000)⟩, ⟨areaIndex (3,4,9),true,(286179/1000000)⟩, ⟨areaIndex (2,5,9),true,(149377/500000)⟩,
   ⟨areaIndex (2,4,5),true,(160863/500000)⟩, ⟨areaIndex (2,3,4),true,(74869/250000)⟩, ⟨areaIndex (1,4,9),true,(321837/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(3011/10000)⟩, ⟨areaIndex (1,2,8),true,(142119/500000)⟩, ⟨areaIndex (1,2,4),true,(300273/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 4,[75, 4, 74, 68, 28],⟨areaIndex (3,5,9),true,(50273/250000)⟩⟩, .regular ⟨.polynomial 6,[14, 63, 9, 68, 49],⟨areaIndex (1,4,8),true,(136549/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[15, 91, 6, 20, 4, 22, 53],⟨areaIndex (0,3,7),true,(32191/250000)⟩⟩, .regular ⟨.polynomial 30,[98, 73, 29, 101, 0, 9, 33],⟨areaIndex (0,4,7),true,(33919/250000)⟩⟩,
   .regular ⟨.polynomial 11,[17, 31, 8, 91, 6, 76, 55],⟨areaIndex (2,3,7),true,(65743/500000)⟩⟩, .regular ⟨.polynomial 31,[4, 77, 10, 31, 79, 28, 35],⟨areaIndex (4,7,9),true,(179111/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[24, 3, 89],⟨areaIndex (0,1,3),true,(170693/500000)⟩⟩, .regular ⟨.polynomial 15,[7, 78, 74],⟨areaIndex (2,3,4),true,(74981/250000)⟩⟩,
   .regular ⟨.polynomial 16,[75, 9, 70],⟨areaIndex (3,4,9),true,(148091/500000)⟩⟩, .support 32 ⟨areaIndex (1,2,8), areaIndex (2,5,8), areaIndex (1,2,5), (1023/1000)⟩ [19, 25] ⟨areaIndex (1,2,5),true,(11659/100000)⟩,
   .regular ⟨.polynomial 18,[16],⟨areaIndex (2,3,4),false,(339137/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[71, 94, 8, 29, 23, 97, 85],⟨areaIndex (2,7,9),true,(28713/250000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(28713/250000)⟩, ⟨areaIndex (2,3,4),false,(339137/500000)⟩, ⟨areaIndex (1,2,5),true,(11659/100000)⟩,
   ⟨areaIndex (3,4,9),true,(148091/500000)⟩, ⟨areaIndex (2,3,4),true,(74981/250000)⟩, ⟨areaIndex (0,1,3),true,(170693/500000)⟩,
   ⟨areaIndex (4,7,9),true,(179111/1000000)⟩, ⟨areaIndex (2,3,7),true,(65743/500000)⟩, ⟨areaIndex (0,4,7),true,(33919/250000)⟩,
   ⟨areaIndex (0,3,7),true,(32191/250000)⟩, ⟨areaIndex (1,4,8),true,(136549/1000000)⟩, ⟨areaIndex (3,5,9),true,(50273/250000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[71, 90, 101, 30, 107, 25, 3],⟨areaIndex (3,4,7),true,(164791/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[72, 91, 102, 31, 106, 22, 14],⟨areaIndex (3,7,8),true,(14931/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,4,8, true⟩,[73, 92, 103, 32, 105, 12, 76],⟨areaIndex (4,7,8),true,(98003/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[73, 10, 12, 112, 107, 21, 83],⟨areaIndex (4,5,7),true,(145031/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[73, 4, 105, 113, 56, 91, 15],⟨areaIndex (3,5,7),true,(165019/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,3,9, true⟩,[71, 84, 15, 26, 19, 8],⟨areaIndex (3,8,9),true,(2271/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,1,4, true⟩,[33, 4, 97, 101, 31, 16],⟨areaIndex (1,4,7),true,(121099/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[8, 86, 90, 19, 22, 73],⟨areaIndex (1,3,8),false,(126837/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[50, 3, 90, 15, 122, 13, 120],⟨areaIndex (0,1,7),true,(62519/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, false⟩,[70, 84, 86, 88, 13, 96],⟨areaIndex (2,3,8),true,(28499/250000)⟩⟩,
   .regular ⟨.polynomial 19,[101, 7],⟨areaIndex (1,3,4),true,(697853/1000000)⟩⟩, .regular ⟨.polynomial 20,[120, 112, 11],⟨areaIndex (0,2,9),true,(75213/250000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(75213/250000)⟩, ⟨areaIndex (1,3,4),true,(697853/1000000)⟩, ⟨areaIndex (2,3,8),true,(28499/250000)⟩,
   ⟨areaIndex (0,1,7),true,(62519/500000)⟩, ⟨areaIndex (1,3,8),false,(126837/200000)⟩, ⟨areaIndex (1,4,7),true,(121099/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(2271/20000)⟩, ⟨areaIndex (3,5,7),true,(165019/1000000)⟩, ⟨areaIndex (4,5,7),true,(145031/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(98003/1000000)⟩, ⟨areaIndex (3,7,8),true,(14931/125000)⟩, ⟨areaIndex (3,4,7),true,(164791/500000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 21,[111, 5, 96],⟨areaIndex (1,2,4),true,(307099/1000000)⟩⟩, .regular ⟨.polynomial 23,[108, 104, 11],⟨areaIndex (1,3,8),true,(38181/125000)⟩⟩,
   .regular ⟨.polynomial 24,[7, 104, 20],⟨areaIndex (1,4,9),true,(39321/100000)⟩⟩, .regular ⟨.polynomial 25,[5, 98, 94],⟨areaIndex (2,3,4),true,(74999/250000)⟩⟩,
   .regular ⟨.polynomial 26,[100, 98, 12],⟨areaIndex (2,4,5),true,(331031/1000000)⟩⟩, .regular ⟨.polynomial 27,[99, 17, 90],⟨areaIndex (2,5,9),true,(75213/250000)⟩⟩,
   .regular ⟨.polynomial 28,[97, 12, 92],⟨areaIndex (3,4,9),true,(5991/20000)⟩⟩, .regular ⟨.polynomial 1,[6, 33, 117, 8, 82],⟨areaIndex (1,2,3),true,(739/6250)⟩⟩,
   .regular ⟨.polynomial 33,[0, 99, 6, 4, 86],⟨areaIndex (2,3,8),true,(57379/500000)⟩⟩, .regular ⟨.polynomial 2,[1, 2, 10, 107, 22],⟨areaIndex (1,3,9),true,(147903/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[8, 3, 0, 101, 88],⟨areaIndex (3,8,9),true,(117691/1000000)⟩⟩, .regular ⟨.polynomial 4,[110, 4, 109, 103, 24],⟨areaIndex (3,5,9),true,(221959/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(221959/1000000)⟩, ⟨areaIndex (3,8,9),true,(117691/1000000)⟩, ⟨areaIndex (1,3,9),true,(147903/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(57379/500000)⟩, ⟨areaIndex (1,2,3),true,(739/6250)⟩, ⟨areaIndex (3,4,9),true,(5991/20000)⟩,
   ⟨areaIndex (2,5,9),true,(75213/250000)⟩, ⟨areaIndex (2,4,5),true,(331031/1000000)⟩, ⟨areaIndex (2,3,4),true,(74999/250000)⟩,
   ⟨areaIndex (1,4,9),true,(39321/100000)⟩, ⟨areaIndex (1,3,8),true,(38181/125000)⟩, ⟨areaIndex (1,2,4),true,(307099/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 6,[13, 98, 9, 103, 84],⟨areaIndex (1,4,8),true,(4569/31250)⟩⟩, .regular ⟨.polynomial 10,[14, 126, 6, 16, 3, 33, 88],⟨areaIndex (0,3,7),true,(136891/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[133, 108, 25, 136, 0, 9, 68],⟨areaIndex (0,4,7),true,(141349/1000000)⟩⟩, .regular ⟨.polynomial 34,[16, 9, 8, 29, 5, 10, 69],⟨areaIndex (1,4,9),true,(203769/500000)⟩⟩,
   .regular ⟨.polynomial 11,[17, 28, 9, 127, 6, 112, 91],⟨areaIndex (2,3,7),true,(136153/1000000)⟩⟩, .regular ⟨.polynomial 13,[20, 3, 124],⟨areaIndex (0,1,3),true,(354929/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[9, 113, 109],⟨areaIndex (2,3,4),true,(150379/500000)⟩⟩, .regular ⟨.polynomial 16,[110, 8, 105],⟨areaIndex (3,4,9),true,(303691/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[12],⟨areaIndex (1,2,5),true,(739/6250)⟩⟩, .regular ⟨.polynomial 18,[16],⟨areaIndex (2,3,4),false,(668969/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[106, 129, 8, 25, 22, 132, 120],⟨areaIndex (2,7,9),true,(4603/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[106, 125, 136, 26, 142, 24, 3],⟨areaIndex (3,4,7),true,(165469/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(165469/500000)⟩, ⟨areaIndex (2,7,9),true,(4603/40000)⟩, ⟨areaIndex (2,3,4),false,(668969/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(739/6250)⟩, ⟨areaIndex (3,4,9),true,(303691/1000000)⟩, ⟨areaIndex (2,3,4),true,(150379/500000)⟩,
   ⟨areaIndex (0,1,3),true,(354929/1000000)⟩, ⟨areaIndex (2,3,7),true,(136153/1000000)⟩, ⟨areaIndex (1,4,9),true,(203769/500000)⟩,
   ⟨areaIndex (0,4,7),true,(141349/1000000)⟩, ⟨areaIndex (0,3,7),true,(136891/1000000)⟩, ⟨areaIndex (1,4,8),true,(4569/31250)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[107, 126, 137, 27, 141, 22, 13],⟨areaIndex (3,7,8),true,(121223/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,4,8, true⟩,[108, 127, 138, 28, 140, 12, 111],⟨areaIndex (4,7,8),true,(99113/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[108, 9, 12, 147, 142, 21, 118],⟨areaIndex (4,5,7),true,(74259/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[108, 4, 140, 148, 91, 126, 15],⟨areaIndex (3,5,7),true,(33563/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,2,3, false⟩,[106, 119, 15, 26, 20, 9],⟨areaIndex (2,3,8),true,(115019/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,3,9, true⟩,[107, 120, 16, 27, 19, 9],⟨areaIndex (3,8,9),true,(23821/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,1,4, true⟩,[34, 5, 133, 137, 31, 17],⟨areaIndex (1,4,7),true,(123777/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[9, 122, 126, 2, 23, 109],⟨areaIndex (1,3,8),false,(125843/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[86, 4, 126, 15, 158, 14, 156],⟨areaIndex (0,1,7),true,(25357/200000)⟩⟩, .regular ⟨.polynomial 19,[136, 7],⟨areaIndex (1,3,4),true,(698963/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[155, 147, 11],⟨areaIndex (0,2,9),true,(12043/40000)⟩⟩, .regular ⟨.polynomial 21,[146, 4, 131],⟨areaIndex (1,2,4),true,(309777/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(309777/1000000)⟩, ⟨areaIndex (0,2,9),true,(12043/40000)⟩, ⟨areaIndex (1,3,4),true,(698963/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(25357/200000)⟩, ⟨areaIndex (1,3,8),false,(125843/200000)⟩, ⟨areaIndex (1,4,7),true,(123777/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(23821/200000)⟩, ⟨areaIndex (2,3,8),true,(115019/1000000)⟩, ⟨areaIndex (3,5,7),true,(33563/200000)⟩,
   ⟨areaIndex (4,5,7),true,(74259/500000)⟩, ⟨areaIndex (4,7,8),true,(99113/1000000)⟩, ⟨areaIndex (3,7,8),true,(121223/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 23,[143, 139, 11],⟨areaIndex (1,3,8),true,(307223/1000000)⟩⟩, .regular ⟨.polynomial 25,[8, 132, 128],⟨areaIndex (2,3,4),true,(301019/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[134, 132, 11],⟨areaIndex (2,4,5),true,(167259/500000)⟩⟩, .regular ⟨.polynomial 27,[133, 16, 124],⟨areaIndex (2,5,9),true,(12043/40000)⟩⟩,
   .regular ⟨.polynomial 28,[131, 10, 126],⟨areaIndex (3,4,9),true,(61021/200000)⟩⟩, .regular ⟨.polynomial 1,[5, 31, 151, 7, 116],⟨areaIndex (1,2,3),true,(61959/500000)⟩⟩,
   .regular ⟨.polynomial 33,[0, 133, 5, 4, 120],⟨areaIndex (2,3,8),true,(14537/125000)⟩⟩, .regular ⟨.polynomial 2,[1, 2, 9, 141, 21],⟨areaIndex (1,3,9),true,(76843/500000)⟩⟩,
   .regular ⟨.polynomial 29,[7, 3, 0, 135, 122],⟨areaIndex (3,8,9),true,(24159/200000)⟩⟩, .regular ⟨.polynomial 4,[144, 4, 143, 137, 23],⟨areaIndex (3,5,9),true,(457/2000)⟩⟩,
   .regular ⟨.polynomial 6,[12, 132, 30, 137, 118],⟨areaIndex (1,4,8),true,(148277/1000000)⟩⟩, .regular ⟨.polynomial 10,[13, 160, 6, 14, 3, 32, 122],⟨areaIndex (0,3,7),true,(140231/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(140231/1000000)⟩, ⟨areaIndex (1,4,8),true,(148277/1000000)⟩, ⟨areaIndex (3,5,9),true,(457/2000)⟩,
   ⟨areaIndex (3,8,9),true,(24159/200000)⟩, ⟨areaIndex (1,3,9),true,(76843/500000)⟩, ⟨areaIndex (2,3,8),true,(14537/125000)⟩,
   ⟨areaIndex (1,2,3),true,(61959/500000)⟩, ⟨areaIndex (3,4,9),true,(61021/200000)⟩, ⟨areaIndex (2,5,9),true,(12043/40000)⟩,
   ⟨areaIndex (2,4,5),true,(167259/500000)⟩, ⟨areaIndex (2,3,4),true,(301019/1000000)⟩, ⟨areaIndex (1,3,8),true,(307223/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 30,[167, 142, 24, 170, 0, 9, 102],⟨areaIndex (0,4,7),true,(17967/125000)⟩⟩, .regular ⟨.polynomial 34,[15, 9, 8, 28, 5, 10, 103],⟨areaIndex (1,4,9),true,(413213/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[16, 27, 9, 161, 6, 146, 125],⟨areaIndex (2,3,7),true,(137649/1000000)⟩⟩, .regular ⟨.polynomial 13,[18, 3, 158],⟨areaIndex (0,1,3),true,(22501/62500)⟩⟩,
   .regular ⟨.polynomial 15,[9, 147, 143],⟨areaIndex (2,3,4),true,(37787/125000)⟩⟩, .regular ⟨.polynomial 16,[144, 8, 139],⟨areaIndex (3,4,9),true,(61359/200000)⟩⟩,
   .regular ⟨.polynomial 35,[12],⟨areaIndex (1,2,5),true,(61959/500000)⟩⟩, .regular ⟨.polynomial 18,[16],⟨areaIndex (2,3,4),false,(332741/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[140, 163, 8, 23, 21, 166, 154],⟨areaIndex (2,7,9),true,(57549/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[140, 159, 170, 24, 176, 23, 3],⟨areaIndex (3,4,7),true,(66321/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[141, 160, 171, 25, 175, 21, 13],⟨areaIndex (3,7,8),true,(60983/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,4,8, true⟩,[142, 161, 172, 26, 174, 12, 145],⟨areaIndex (4,7,8),true,(99351/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(99351/1000000)⟩, ⟨areaIndex (3,7,8),true,(60983/500000)⟩, ⟨areaIndex (3,4,7),true,(66321/200000)⟩,
   ⟨areaIndex (2,7,9),true,(57549/500000)⟩, ⟨areaIndex (2,3,4),false,(332741/500000)⟩, ⟨areaIndex (1,2,5),true,(61959/500000)⟩,
   ⟨areaIndex (3,4,9),true,(61359/200000)⟩, ⟨areaIndex (2,3,4),true,(37787/125000)⟩, ⟨areaIndex (0,1,3),true,(22501/62500)⟩,
   ⟨areaIndex (2,3,7),true,(137649/1000000)⟩, ⟨areaIndex (1,4,9),true,(413213/1000000)⟩, ⟨areaIndex (0,4,7),true,(17967/125000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[142, 9, 12, 181, 176, 21, 152],⟨areaIndex (4,5,7),true,(149947/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[142, 4, 174, 182, 125, 160, 15],⟨areaIndex (3,5,7),true,(42173/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,2,3, false⟩,[140, 153, 15, 25, 20, 9],⟨areaIndex (2,3,8),true,(58367/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,3,9, true⟩,[141, 154, 16, 26, 19, 9],⟨areaIndex (3,8,9),true,(3793/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,1,4, true⟩,[32, 5, 167, 171, 30, 17],⟨areaIndex (1,4,7),true,(15653/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[9, 156, 160, 2, 23, 143],⟨areaIndex (1,3,8),false,(627033/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[120, 4, 160, 15, 192, 14, 190],⟨areaIndex (0,1,7),true,(127441/1000000)⟩⟩, .regular ⟨.polynomial 19,[170, 7],⟨areaIndex (1,3,4),true,(699201/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[189, 181, 11],⟨areaIndex (0,2,9),true,(150549/500000)⟩⟩, .regular ⟨.polynomial 21,[180, 4, 165],⟨areaIndex (1,2,4),true,(38903/125000)⟩⟩,
   .regular ⟨.polynomial 23,[177, 173, 11],⟨areaIndex (1,3,8),true,(153983/500000)⟩⟩, .regular ⟨.polynomial 25,[8, 166, 162],⟨areaIndex (2,3,4),true,(151367/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(151367/500000)⟩, ⟨areaIndex (1,3,8),true,(153983/500000)⟩, ⟨areaIndex (1,2,4),true,(38903/125000)⟩,
   ⟨areaIndex (0,2,9),true,(150549/500000)⟩, ⟨areaIndex (1,3,4),true,(699201/1000000)⟩, ⟨areaIndex (0,1,7),true,(127441/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(627033/1000000)⟩, ⟨areaIndex (1,4,7),true,(15653/125000)⟩, ⟨areaIndex (3,8,9),true,(3793/31250)⟩,
   ⟨areaIndex (2,3,8),true,(58367/500000)⟩, ⟨areaIndex (3,5,7),true,(42173/250000)⟩, ⟨areaIndex (4,5,7),true,(149947/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 26,[168, 166, 11],⟨areaIndex (2,4,5),true,(335947/1000000)⟩⟩, .regular ⟨.polynomial 27,[167, 16, 158],⟨areaIndex (2,5,9),true,(150549/500000)⟩⟩,
   .regular ⟨.polynomial 28,[165, 10, 160],⟨areaIndex (3,4,9),true,(19211/62500)⟩⟩, .regular ⟨.polynomial 1,[5, 31, 185, 7, 150],⟨areaIndex (1,2,3),true,(63097/500000)⟩⟩,
   .regular ⟨.polynomial 33,[0, 167, 5, 4, 154],⟨areaIndex (2,3,8),true,(117373/1000000)⟩⟩, .regular ⟨.polynomial 2,[1, 2, 9, 175, 21],⟨areaIndex (1,3,9),true,(155999/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[7, 3, 0, 169, 156],⟨areaIndex (3,8,9),true,(122071/1000000)⟩⟩, .regular ⟨.polynomial 4,[178, 4, 177, 171, 23],⟨areaIndex (3,5,9),true,(231117/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[12, 166, 30, 171, 152],⟨areaIndex (1,4,8),true,(149069/1000000)⟩⟩, .regular ⟨.polynomial 10,[13, 194, 6, 14, 3, 32, 156],⟨areaIndex (0,3,7),true,(28317/200000)⟩⟩,
   .regular ⟨.polynomial 30,[201, 176, 24, 204, 0, 9, 136],⟨areaIndex (0,4,7),true,(144731/1000000)⟩⟩, .regular ⟨.polynomial 34,[15, 9, 8, 28, 5, 10, 137],⟨areaIndex (1,4,9),true,(41751/100000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(41751/100000)⟩, ⟨areaIndex (0,4,7),true,(144731/1000000)⟩, ⟨areaIndex (0,3,7),true,(28317/200000)⟩,
   ⟨areaIndex (1,4,8),true,(149069/1000000)⟩, ⟨areaIndex (3,5,9),true,(231117/1000000)⟩, ⟨areaIndex (3,8,9),true,(122071/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(155999/1000000)⟩, ⟨areaIndex (2,3,8),true,(117373/1000000)⟩, ⟨areaIndex (1,2,3),true,(63097/500000)⟩,
   ⟨areaIndex (3,4,9),true,(19211/62500)⟩, ⟨areaIndex (2,5,9),true,(150549/500000)⟩, ⟨areaIndex (2,4,5),true,(335947/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 11,[16, 27, 9, 195, 6, 180, 159],⟨areaIndex (2,3,7),true,(69087/500000)⟩⟩, .regular ⟨.polynomial 13,[18, 3, 192],⟨areaIndex (0,1,3),true,(181013/500000)⟩⟩,
   .regular ⟨.polynomial 15,[9, 181, 177],⟨areaIndex (2,3,4),true,(303373/1000000)⟩⟩, .regular ⟨.polynomial 16,[178, 8, 173],⟨areaIndex (3,4,9),true,(308071/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[12],⟨areaIndex (1,2,5),true,(63097/500000)⟩⟩, .regular ⟨.polynomial 18,[16],⟨areaIndex (2,3,4),false,(664053/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[174, 197, 8, 23, 21, 200, 188],⟨areaIndex (2,7,9),true,(115101/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[174, 193, 204, 24, 210, 23, 3],⟨areaIndex (3,4,7),true,(20741/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[175, 194, 205, 25, 209, 21, 13],⟨areaIndex (3,7,8),true,(4891/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,4,8, true⟩,[176, 195, 206, 26, 208, 12, 179],⟨areaIndex (4,7,8),true,(49721/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[176, 9, 12, 215, 210, 21, 186],⟨areaIndex (4,5,7),true,(18817/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[176, 4, 208, 216, 159, 194, 15],⟨areaIndex (3,5,7),true,(169043/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(169043/1000000)⟩, ⟨areaIndex (4,5,7),true,(18817/125000)⟩, ⟨areaIndex (4,7,8),true,(49721/500000)⟩,
   ⟨areaIndex (3,7,8),true,(4891/40000)⟩, ⟨areaIndex (3,4,7),true,(20741/62500)⟩, ⟨areaIndex (2,7,9),true,(115101/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(664053/1000000)⟩, ⟨areaIndex (1,2,5),true,(63097/500000)⟩, ⟨areaIndex (3,4,9),true,(308071/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(303373/1000000)⟩, ⟨areaIndex (0,1,3),true,(181013/500000)⟩, ⟨areaIndex (2,3,7),true,(69087/500000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 8,2,3, false⟩,[174, 187, 15, 25, 20, 9],⟨areaIndex (2,3,8),true,(117593/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,3,9, true⟩,[175, 188, 16, 26, 19, 9],⟨areaIndex (3,8,9),true,(12231/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,1,4, true⟩,[32, 5, 201, 205, 30, 17],⟨areaIndex (1,4,7),true,(125813/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[9, 190, 194, 2, 23, 177],⟨areaIndex (1,3,8),false,(626139/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[154, 4, 194, 15, 226, 14, 224],⟨areaIndex (0,1,7),true,(1277/10000)⟩⟩, .regular ⟨.polynomial 19,[204, 7],⟨areaIndex (1,3,4),true,(174823/250000)⟩⟩,
   .regular ⟨.polynomial 21,[213, 3, 198],⟨areaIndex (1,2,4),true,(311813/1000000)⟩⟩, .regular ⟨.polynomial 23,[210, 206, 10],⟨areaIndex (1,3,8),true,(12331/40000)⟩⟩,
   .regular ⟨.polynomial 25,[7, 199, 195],⟨areaIndex (2,3,4),true,(303593/1000000)⟩⟩, .regular ⟨.polynomial 26,[201, 199, 10],⟨areaIndex (2,4,5),true,(42067/125000)⟩⟩,
   .regular ⟨.polynomial 27,[200, 15, 191],⟨areaIndex (2,5,9),true,(301101/1000000)⟩⟩, .regular ⟨.polynomial 28,[198, 9, 193],⟨areaIndex (3,4,9),true,(30831/100000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (3,4,9),true,(30831/100000)⟩, ⟨areaIndex (2,5,9),true,(301101/1000000)⟩, ⟨areaIndex (2,4,5),true,(42067/125000)⟩,
   ⟨areaIndex (2,3,4),true,(303593/1000000)⟩, ⟨areaIndex (1,3,8),true,(12331/40000)⟩, ⟨areaIndex (1,2,4),true,(311813/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(174823/250000)⟩, ⟨areaIndex (0,1,7),true,(1277/10000)⟩, ⟨areaIndex (1,3,8),false,(626139/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(125813/1000000)⟩, ⟨areaIndex (3,8,9),true,(12231/100000)⟩, ⟨areaIndex (2,3,8),true,(117593/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 1,[5, 30, 218, 6, 183],⟨areaIndex (1,2,3),true,(127111/1000000)⟩⟩, .regular ⟨.polynomial 33,[0, 200, 5, 4, 187],⟨areaIndex (2,3,8),true,(117869/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[1, 2, 8, 208, 20],⟨areaIndex (1,3,9),true,(3139/20000)⟩⟩, .regular ⟨.polynomial 29,[7, 3, 0, 202, 189],⟨areaIndex (3,8,9),true,(61299/500000)⟩⟩,
   .regular ⟨.polynomial 4,[211, 4, 210, 204, 22],⟨areaIndex (3,5,9),true,(1161/5000)⟩⟩, .regular ⟨.polynomial 6,[11, 199, 29, 204, 185],⟨areaIndex (1,4,8),true,(149657/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[12, 227, 6, 13, 3, 31, 189],⟨areaIndex (0,3,7),true,(2221/15625)⟩⟩, .regular ⟨.polynomial 30,[234, 209, 23, 237, 0, 9, 169],⟨areaIndex (0,4,7),true,(7257/50000)⟩⟩,
   .regular ⟨.polynomial 34,[14, 9, 8, 27, 5, 10, 170],⟨areaIndex (1,4,9),true,(52407/125000)⟩⟩, .regular ⟨.polynomial 11,[15, 26, 9, 228, 6, 213, 192],⟨areaIndex (2,3,7),true,(8649/62500)⟩⟩,
   .regular ⟨.polynomial 13,[17, 3, 225],⟨areaIndex (0,1,3),true,(90711/250000)⟩⟩, .regular ⟨.polynomial 15,[9, 214, 210],⟨areaIndex (2,3,4),true,(303869/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(303869/1000000)⟩, ⟨areaIndex (0,1,3),true,(90711/250000)⟩, ⟨areaIndex (2,3,7),true,(8649/62500)⟩,
   ⟨areaIndex (1,4,9),true,(52407/125000)⟩, ⟨areaIndex (0,4,7),true,(7257/50000)⟩, ⟨areaIndex (0,3,7),true,(2221/15625)⟩,
   ⟨areaIndex (1,4,8),true,(149657/1000000)⟩, ⟨areaIndex (3,5,9),true,(1161/5000)⟩, ⟨areaIndex (3,8,9),true,(61299/500000)⟩,
   ⟨areaIndex (1,3,9),true,(3139/20000)⟩, ⟨areaIndex (2,3,8),true,(117869/1000000)⟩, ⟨areaIndex (1,2,3),true,(127111/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 16,[211, 8, 206],⟨areaIndex (3,4,9),true,(154299/500000)⟩⟩, .regular ⟨.polynomial 35,[12],⟨areaIndex (1,2,5),true,(127111/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[16],⟨areaIndex (2,3,4),false,(82933/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[206, 225, 236, 22, 242, 21, 2],⟨areaIndex (3,4,7),true,(165979/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[207, 226, 237, 23, 241, 20, 12],⟨areaIndex (3,7,8),true,(122403/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,4,8, true⟩,[208, 227, 238, 24, 240, 11, 211],⟨areaIndex (4,7,8),true,(99509/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[208, 8, 11, 247, 242, 20, 218],⟨areaIndex (4,5,7),true,(7539/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[208, 36, 240, 248, 191, 226, 14],⟨areaIndex (3,5,7),true,(42297/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,2,3, false⟩,[206, 219, 14, 24, 19, 8],⟨areaIndex (2,3,8),true,(29491/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,3,9, true⟩,[207, 220, 15, 25, 18, 8],⟨areaIndex (3,8,9),true,(122697/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,1,4, true⟩,[30, 5, 233, 237, 28, 16],⟨areaIndex (1,4,7),true,(126093/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[8, 222, 226, 2, 22, 209],⟨areaIndex (1,3,8),false,(156443/250000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,3,8),false,(156443/250000)⟩, ⟨areaIndex (1,4,7),true,(126093/1000000)⟩, ⟨areaIndex (3,8,9),true,(122697/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(29491/250000)⟩, ⟨areaIndex (3,5,7),true,(42297/250000)⟩, ⟨areaIndex (4,5,7),true,(7539/50000)⟩,
   ⟨areaIndex (4,7,8),true,(99509/1000000)⟩, ⟨areaIndex (3,7,8),true,(122403/1000000)⟩, ⟨areaIndex (3,4,7),true,(165979/500000)⟩,
   ⟨areaIndex (2,3,4),false,(82933/125000)⟩, ⟨areaIndex (1,2,5),true,(127111/1000000)⟩, ⟨areaIndex (3,4,9),true,(154299/500000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[186, 4, 226, 14, 258, 13, 256],⟨areaIndex (0,1,7),true,(63903/500000)⟩⟩, .regular ⟨.polynomial 19,[236, 7],⟨areaIndex (1,3,4),true,(699359/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[245, 3, 230],⟨areaIndex (1,2,4),true,(312093/1000000)⟩⟩, .regular ⟨.polynomial 23,[242, 238, 10],⟨areaIndex (1,3,8),true,(308403/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[7, 231, 227],⟨areaIndex (2,3,4),true,(75991/250000)⟩⟩, .regular ⟨.polynomial 26,[233, 231, 10],⟨areaIndex (2,4,5),true,(16839/50000)⟩⟩,
   .regular ⟨.polynomial 28,[229, 8, 224],⟨areaIndex (3,4,9),true,(308697/1000000)⟩⟩, .regular ⟨.polynomial 1,[4, 28, 249, 5, 214],⟨areaIndex (1,2,3),true,(127499/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[0, 231, 4, 3, 218],⟨areaIndex (2,3,8),true,(118081/1000000)⟩⟩, .regular ⟨.polynomial 2,[1, 2, 7, 239, 18],⟨areaIndex (1,3,9),true,(78677/500000)⟩⟩,
   .regular ⟨.polynomial 29,[6, 3, 0, 233, 220],⟨areaIndex (3,8,9),true,(61409/500000)⟩⟩, .regular ⟨.polynomial 4,[242, 4, 241, 235, 20],⟨areaIndex (3,5,9),true,(29081/125000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(29081/125000)⟩, ⟨areaIndex (3,8,9),true,(61409/500000)⟩, ⟨areaIndex (1,3,9),true,(78677/500000)⟩,
   ⟨areaIndex (2,3,8),true,(118081/1000000)⟩, ⟨areaIndex (1,2,3),true,(127499/1000000)⟩, ⟨areaIndex (3,4,9),true,(308697/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(16839/50000)⟩, ⟨areaIndex (2,3,4),true,(75991/250000)⟩, ⟨areaIndex (1,3,8),true,(308403/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(312093/1000000)⟩, ⟨areaIndex (1,3,4),true,(699359/1000000)⟩, ⟨areaIndex (0,1,7),true,(63903/500000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 6,[10, 230, 27, 235, 216],⟨areaIndex (1,4,8),true,(1499/10000)⟩⟩, .regular ⟨.polynomial 10,[11, 258, 6, 12, 3, 29, 220],⟨areaIndex (0,3,7),true,(142381/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[265, 240, 22, 268, 0, 8, 200],⟨areaIndex (0,4,7),true,(4541/31250)⟩⟩, .regular ⟨.polynomial 34,[13, 40, 8, 25, 5, 9, 201],⟨areaIndex (1,4,9),true,(209993/500000)⟩⟩,
   .regular ⟨.polynomial 11,[14, 57, 9, 259, 6, 244, 223],⟨areaIndex (2,3,7),true,(5539/40000)⟩⟩, .regular ⟨.polynomial 13,[16, 3, 256],⟨areaIndex (0,1,3),true,(363187/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[9, 245, 241],⟨areaIndex (2,3,4),true,(304081/1000000)⟩⟩, .regular ⟨.polynomial 16,[242, 8, 237],⟨areaIndex (3,4,9),true,(154409/500000)⟩⟩,
   .regular ⟨.polynomial 35,[12],⟨areaIndex (1,2,5),true,(127499/1000000)⟩⟩, .regular ⟨.polynomial 18,[15],⟨areaIndex (2,3,4),false,(33161/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[237, 256, 267, 21, 271, 18, 11],⟨areaIndex (3,7,8),true,(15307/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,4,8, true⟩,[238, 257, 268, 22, 270, 10, 241],⟨areaIndex (4,7,8),true,(99537/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(99537/1000000)⟩, ⟨areaIndex (3,7,8),true,(15307/125000)⟩, ⟨areaIndex (2,3,4),false,(33161/50000)⟩,
   ⟨areaIndex (1,2,5),true,(127499/1000000)⟩, ⟨areaIndex (3,4,9),true,(154409/500000)⟩, ⟨areaIndex (2,3,4),true,(304081/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(363187/1000000)⟩, ⟨areaIndex (2,3,7),true,(5539/40000)⟩, ⟨areaIndex (1,4,9),true,(209993/500000)⟩,
   ⟨areaIndex (0,4,7),true,(4541/31250)⟩, ⟨areaIndex (0,3,7),true,(142381/1000000)⟩, ⟨areaIndex (1,4,8),true,(1499/10000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[238, 7, 10, 277, 272, 18, 248],⟨areaIndex (4,5,7),true,(150883/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[238, 66, 270, 278, 221, 256, 13],⟨areaIndex (3,5,7),true,(5289/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,2,3, false⟩,[236, 249, 13, 22, 18, 7],⟨areaIndex (2,3,8),true,(118121/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,3,9, true⟩,[237, 250, 14, 23, 17, 7],⟨areaIndex (3,8,9),true,(6143/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,1,4, true⟩,[28, 5, 263, 267, 26, 15],⟨areaIndex (1,4,7),true,(126213/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[7, 252, 256, 2, 21, 239],⟨areaIndex (1,3,8),false,(625619/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[216, 4, 256, 13, 288, 12, 286],⟨areaIndex (0,1,7),true,(2557/20000)⟩⟩, .regular ⟨.polynomial 19,[266, 7],⟨areaIndex (1,3,4),true,(699387/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[275, 3, 260],⟨areaIndex (1,2,4),true,(312213/1000000)⟩⟩, .regular ⟨.polynomial 23,[272, 268, 10],⟨areaIndex (1,3,8),true,(38557/125000)⟩⟩,
   .regular ⟨.polynomial 25,[7, 261, 257],⟨areaIndex (2,3,4),true,(304121/1000000)⟩⟩, .regular ⟨.polynomial 26,[263, 261, 10],⟨areaIndex (2,4,5),true,(336883/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(336883/1000000)⟩, ⟨areaIndex (2,3,4),true,(304121/1000000)⟩, ⟨areaIndex (1,3,8),true,(38557/125000)⟩,
   ⟨areaIndex (1,2,4),true,(312213/1000000)⟩, ⟨areaIndex (1,3,4),true,(699387/1000000)⟩, ⟨areaIndex (0,1,7),true,(2557/20000)⟩,
   ⟨areaIndex (1,3,8),false,(625619/1000000)⟩, ⟨areaIndex (1,4,7),true,(126213/1000000)⟩, ⟨areaIndex (3,8,9),true,(6143/50000)⟩,
   ⟨areaIndex (2,3,8),true,(118121/1000000)⟩, ⟨areaIndex (3,5,7),true,(5289/31250)⟩, ⟨areaIndex (4,5,7),true,(150883/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 28,[259, 8, 254],⟨areaIndex (3,4,9),true,(15443/50000)⟩⟩, .regular ⟨.polynomial 1,[4, 27, 279, 5, 244],⟨areaIndex (1,2,3),true,(7979/62500)⟩⟩,
   .regular ⟨.polynomial 33,[0, 261, 4, 3, 248],⟨areaIndex (2,3,8),true,(11817/100000)⟩⟩, .regular ⟨.polynomial 2,[1, 2, 7, 269, 17],⟨areaIndex (1,3,9),true,(39381/250000)⟩⟩,
   .regular ⟨.polynomial 29,[6, 3, 0, 263, 250],⟨areaIndex (3,8,9),true,(12291/100000)⟩⟩, .regular ⟨.polynomial 4,[272, 4, 271, 265, 19],⟨areaIndex (3,5,9),true,(58209/250000)⟩⟩,
   .regular ⟨.polynomial 6,[10, 260, 26, 265, 246],⟨areaIndex (1,4,8),true,(75001/500000)⟩⟩, .regular ⟨.polynomial 10,[11, 288, 6, 12, 3, 28, 250],⟨areaIndex (0,3,7),true,(1781/12500)⟩⟩,
   .regular ⟨.polynomial 34,[12, 69, 7, 23, 4, 8, 230],⟨areaIndex (1,4,9),true,(210147/500000)⟩⟩, .regular ⟨.polynomial 11,[13, 86, 8, 288, 5, 273, 252],⟨areaIndex (2,3,7),true,(69257/500000)⟩⟩,
   .regular ⟨.polynomial 13,[15, 2, 285],⟨areaIndex (0,1,3),true,(36333/100000)⟩⟩, .regular ⟨.polynomial 15,[8, 274, 270],⟨areaIndex (2,3,4),true,(30417/100000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(30417/100000)⟩, ⟨areaIndex (0,1,3),true,(36333/100000)⟩, ⟨areaIndex (2,3,7),true,(69257/500000)⟩,
   ⟨areaIndex (1,4,9),true,(210147/500000)⟩, ⟨areaIndex (0,3,7),true,(1781/12500)⟩, ⟨areaIndex (1,4,8),true,(75001/500000)⟩,
   ⟨areaIndex (3,5,9),true,(58209/250000)⟩, ⟨areaIndex (3,8,9),true,(12291/100000)⟩, ⟨areaIndex (1,3,9),true,(39381/250000)⟩,
   ⟨areaIndex (2,3,8),true,(11817/100000)⟩, ⟨areaIndex (1,2,3),true,(7979/62500)⟩, ⟨areaIndex (3,4,9),true,(15443/50000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 16,[271, 7, 266],⟨areaIndex (3,4,9),true,(30891/100000)⟩⟩, .regular ⟨.polynomial 35,[11],⟨areaIndex (1,2,5),true,(7979/62500)⟩⟩,
   .regular ⟨.polynomial 18,[14],⟨areaIndex (2,3,4),false,(663117/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[266, 285, 296, 20, 300, 17, 10],⟨areaIndex (3,7,8),true,(122479/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,4,8, true⟩,[267, 286, 297, 21, 299, 9, 270],⟨areaIndex (4,7,8),true,(99549/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[267, 7, 9, 306, 301, 17, 277],⟨areaIndex (4,5,7),true,(75463/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[267, 95, 299, 307, 250, 285, 12],⟨areaIndex (3,5,7),true,(169273/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,3, false⟩,[265, 278, 12, 21, 17, 7],⟨areaIndex (2,3,8),true,(118187/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,3,9, true⟩,[266, 279, 13, 22, 16, 7],⟨areaIndex (3,8,9),true,(122927/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,1,4, true⟩,[27, 5, 292, 296, 25, 14],⟨areaIndex (1,4,7),true,(15783/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[7, 281, 285, 2, 20, 268],⟨areaIndex (1,3,8),false,(312777/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[245, 4, 285, 13, 317, 12, 315],⟨areaIndex (0,1,7),true,(127869/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(127869/1000000)⟩, ⟨areaIndex (1,3,8),false,(312777/500000)⟩, ⟨areaIndex (1,4,7),true,(15783/125000)⟩,
   ⟨areaIndex (3,8,9),true,(122927/1000000)⟩, ⟨areaIndex (2,3,8),true,(118187/1000000)⟩, ⟨areaIndex (3,5,7),true,(169273/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(75463/500000)⟩, ⟨areaIndex (4,7,8),true,(99549/1000000)⟩, ⟨areaIndex (3,7,8),true,(122479/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(663117/1000000)⟩, ⟨areaIndex (1,2,5),true,(7979/62500)⟩, ⟨areaIndex (3,4,9),true,(30891/100000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 8,1,4, true⟩,[264, 278, 3, 283, 28, 15],⟨areaIndex (1,4,8),true,(150043/1000000)⟩⟩, .regular ⟨.polynomial 19,[296, 8],⟨areaIndex (1,3,4),true,(699399/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[305, 4, 290],⟨areaIndex (1,2,4),true,(39033/125000)⟩⟩, .regular ⟨.polynomial 23,[302, 298, 11],⟨areaIndex (1,3,8),true,(308479/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[8, 291, 287],⟨areaIndex (2,3,4),true,(304187/1000000)⟩⟩, .regular ⟨.polynomial 26,[293, 291, 11],⟨areaIndex (2,4,5),true,(168463/500000)⟩⟩,
   .regular ⟨.polynomial 28,[289, 9, 284],⟨areaIndex (3,4,9),true,(308927/1000000)⟩⟩, .regular ⟨.polynomial 1,[4, 27, 309, 5, 274],⟨areaIndex (1,2,3),true,(63867/500000)⟩⟩,
   .regular ⟨.polynomial 36,[6, 303, 307, 7, 9],⟨areaIndex (1,4,7),true,(25257/200000)⟩⟩, .regular ⟨.polynomial 33,[1, 292, 5, 4, 279],⟨areaIndex (2,3,8),true,(1847/15625)⟩⟩,
   .regular ⟨.polynomial 2,[2, 3, 8, 300, 19],⟨areaIndex (1,3,9),true,(39399/250000)⟩⟩, .regular ⟨.polynomial 29,[7, 4, 0, 294, 281],⟨areaIndex (3,8,9),true,(122949/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(122949/1000000)⟩, ⟨areaIndex (1,3,9),true,(39399/250000)⟩, ⟨areaIndex (2,3,8),true,(1847/15625)⟩,
   ⟨areaIndex (1,4,7),true,(25257/200000)⟩, ⟨areaIndex (1,2,3),true,(63867/500000)⟩, ⟨areaIndex (3,4,9),true,(308927/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(168463/500000)⟩, ⟨areaIndex (2,3,4),true,(304187/1000000)⟩, ⟨areaIndex (1,3,8),true,(308479/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(39033/125000)⟩, ⟨areaIndex (1,3,4),true,(699399/1000000)⟩, ⟨areaIndex (1,4,8),true,(150043/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 6,[10, 290, 27, 295, 276],⟨areaIndex (1,4,8),true,(30009/200000)⟩⟩, .regular ⟨.polynomial 34,[11, 98, 6, 23, 2, 7, 259],⟨areaIndex (1,4,9),true,(16817/40000)⟩⟩,
   .regular ⟨.polynomial 11,[12, 115, 7, 317, 3, 302, 281],⟨areaIndex (2,3,7),true,(13853/100000)⟩⟩, .regular ⟨.polynomial 37,[318, 6, 303],⟨areaIndex (1,2,4),true,(62457/200000)⟩⟩,
   .regular ⟨.polynomial 15,[6, 303, 299],⟨areaIndex (2,3,4),true,(19013/62500)⟩⟩, .regular ⟨.polynomial 16,[300, 5, 295],⟨areaIndex (3,4,9),true,(308949/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[12],⟨areaIndex (2,3,4),false,(331537/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[294, 313, 324, 19, 328, 15, 7],⟨areaIndex (3,7,8),true,(15311/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,4,8, true⟩,[295, 314, 325, 20, 327, 7, 298],⟨areaIndex (4,7,8),true,(49777/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,3, false⟩,[291, 304, 8, 17, 13, 4],⟨areaIndex (2,3,8),true,(23643/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,3,9, true⟩,[292, 305, 9, 18, 11, 4],⟨areaIndex (3,8,9),true,(30739/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[4, 306, 310, 1, 15, 293],⟨areaIndex (1,3,8),false,(625527/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,3,8),false,(625527/1000000)⟩, ⟨areaIndex (3,8,9),true,(30739/250000)⟩, ⟨areaIndex (2,3,8),true,(23643/200000)⟩,
   ⟨areaIndex (4,7,8),true,(49777/500000)⟩, ⟨areaIndex (3,7,8),true,(15311/125000)⟩, ⟨areaIndex (2,3,4),false,(331537/500000)⟩,
   ⟨areaIndex (3,4,9),true,(308949/1000000)⟩, ⟨areaIndex (2,3,4),true,(19013/62500)⟩, ⟨areaIndex (1,2,4),true,(62457/200000)⟩,
   ⟨areaIndex (2,3,7),true,(13853/100000)⟩, ⟨areaIndex (1,4,9),true,(16817/40000)⟩, ⟨areaIndex (1,4,8),true,(30009/200000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 8,1,4, true⟩,[288, 302, 1, 307, 22, 10],⟨areaIndex (1,4,8),true,(75031/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[289, 303, 2, 308, 10, 313, 126],⟨areaIndex (2,7,8),true,(51031/500000)⟩⟩,
   .regular ⟨.polynomial 19,[321, 5],⟨areaIndex (1,3,4),true,(174851/250000)⟩⟩, .regular ⟨.polynomial 22,[330, 322, 1],⟨areaIndex (1,2,8),true,(144031/500000)⟩⟩,
   .regular ⟨.polynomial 23,[327, 323, 8],⟨areaIndex (1,3,8),true,(38561/125000)⟩⟩, .regular ⟨.polynomial 28,[312, 6, 307],⟨areaIndex (3,4,9),true,(77239/250000)⟩⟩,
   .regular ⟨.polynomial 1,[14, 19, 332, 3, 297],⟨areaIndex (1,2,3),true,(127763/1000000)⟩⟩, .regular ⟨.polynomial 36,[4, 326, 330, 6, 7],⟨areaIndex (1,4,7),true,(63147/500000)⟩⟩,
   .regular ⟨.polynomial 2,[1, 2, 5, 322, 13],⟨areaIndex (1,3,9),true,(78813/500000)⟩⟩, .regular ⟨.polynomial 29,[4, 3, 0, 316, 303],⟨areaIndex (3,8,9),true,(24593/200000)⟩⟩,
   .regular ⟨.polynomial 6,[7, 312, 20, 317, 298],⟨areaIndex (1,4,8),true,(150063/1000000)⟩⟩, .regular ⟨.polynomial 11,[8, 136, 5, 338, 2, 323, 302],⟨areaIndex (2,3,7),true,(17317/125000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(17317/125000)⟩, ⟨areaIndex (1,4,8),true,(150063/1000000)⟩, ⟨areaIndex (3,8,9),true,(24593/200000)⟩,
   ⟨areaIndex (1,3,9),true,(78813/500000)⟩, ⟨areaIndex (1,4,7),true,(63147/500000)⟩, ⟨areaIndex (1,2,3),true,(127763/1000000)⟩,
   ⟨areaIndex (3,4,9),true,(77239/250000)⟩, ⟨areaIndex (1,3,8),true,(38561/125000)⟩, ⟨areaIndex (1,2,8),true,(144031/500000)⟩,
   ⟨areaIndex (1,3,4),true,(174851/250000)⟩, ⟨areaIndex (2,7,8),true,(51031/500000)⟩, ⟨areaIndex (1,4,8),true,(75031/500000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 16,[319, 2, 314],⟨areaIndex (3,4,9),true,(61793/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,3,9, true⟩,[307, 320, 2, 8, 4, 0],⟨areaIndex (3,8,9),true,(15371/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[302, 316, 0, 321, 2, 326, 139],⟨areaIndex (2,7,8),true,(102063/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(102063/1000000)⟩, ⟨areaIndex (3,8,9),true,(15371/125000)⟩, ⟨areaIndex (3,4,9),true,(61793/200000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,2,8),true,(144031/500000)⟩, ⟨areaIndex (1,3,4),true,(174851/250000)⟩,
   ⟨areaIndex (1,4,7),true,(63147/500000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(102063/1000000)⟩, ⟨areaIndex (3,4,9),true,(61793/200000)⟩]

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
  have hsub : exported.all (state25.contains) = true := by decide +kernel
  intro e he
  exact hb26 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpppmmpmStage1
