module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_EF/rmppmpmmp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmppmpmmpStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(313791/500000)), ((21139/200000),(292259/1000000)), ((110019/250000),(881577/1000000)), ((83193/200000),(907/1000)), ((21139/200000),(292259/1000000)), ((303021/500000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((325701/1000000),(761339/1000000)), ((151047/1000000),(24807/40000)), ((431539/1000000),(32503/40000)), ((463523/1000000),(429951/500000)), ((308297/500000),(1)), ((119863/1000000),(740911/1000000))]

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
   Bracket.fact (2,4,7) false, Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) false,
   Bracket.fact (4,8,9) false, Bracket.fact (5,7,9) true, Bracket.fact (1,7,9) false,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (0,2,8) true,
   Bracket.fact (0,2,7) true, Bracket.fact (0,8,9) false, Bracket.fact (3,5,7) true,
   Bracket.fact (2,4,8) false, Bracket.fact (4,7,9) true, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,4,9),false,(347/500)⟩, ⟨areaIndex (2,5,9),false,(221495287309/250000000000)⟩, ⟨areaIndex (2,4,9),false,(807670561091/1000000000000)⟩,
   ⟨areaIndex (2,3,4),false,(863207567/1000000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,3,4),false,(178861/200000)⟩,
   ⟨areaIndex (1,2,8),false,(166795620891/250000000000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩,
   ⟨areaIndex (0,8,9),false,(740039/1000000)⟩, ⟨areaIndex (0,1,4),false,(292259/1000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,5,9),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(279/1000)⟩, ⟨areaIndex (3,4,9),true,(279/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(279/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(279/1000)⟩, ⟨areaIndex (2,4,8),true,(279/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(21139/200000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(347/500)⟩, ⟨areaIndex (1,8,9),true,(279/1000)⟩,
   ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(21139/200000)⟩, ⟨areaIndex (1,3,8),true,(279/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,3,4),true,(707741/1000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(279/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),true,(147817/1000000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,2,4),true,(115112251629/500000000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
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
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (221495287309/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (807670561091/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (863207567/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,2,8) true false
      [((1),[2, 11]), ((-1),[1, 11])] (166795620891/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,8,9) false false
      [((-1),[10, 13]), ((1),[0, 10]), ((1),[11, 12]), ((-1),[0, 12])] (740039/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (292259/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (21139/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (21139/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (707741/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,2,4) true true
      [((-1),[2]), ((1),[1])] (147817/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (115112251629/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def terms0 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,4)]), ((-1),[(1,7,8)]), ((-1),[(4,7,8)])]

def clause0 : Clause := [(terms0.index facts).getD []]

theorem clause0_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause0).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms0 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 4 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms0,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation1 : Relation := .fan (1,3,4) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (2,3,4) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨2,1,3,4,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨3,1,2,4,9⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨4,1,2,3,8⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨7,2,3,4,8⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨8,1,3,4,9⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .six 1 7 2 3 4 8

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 2 4 0 3 5 8

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 2 7 1 3 4 5

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 2 7 1 3 4 8

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .affine (0,3,5,8)

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (1,3,4,8)

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (2,5,7,8)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (3,4,8,9)

def clause16 : Clause := [(relation16.index facts false).getD []]

def terms17 : SignedPoly := [((1),[(1,2,8),(1,3,8)]), ((-1023/1000),[(1,2,8)]), ((1023/1000),[(1,2,3)])]

def clause17 : Clause := [(terms17.index facts).getD []]

theorem clause17_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause17).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms17 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 2) (c := 9) (d := 3) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms17,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms18 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause18 : Clause := [(terms18.index facts).getD []]

theorem clause18_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause18).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms18 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms18,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms19 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause19 : Clause := [(terms19.index facts).getD []]

theorem clause19_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause19).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms19 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms19,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms20 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((-1),[(1,7,8)]), ((-1),[(5,7,8)])]

def clause20 : Clause := [(terms20.index facts).getD []]

theorem clause20_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause20).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms20 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms20,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation21 : Relation := .fan (0,3,5) 8

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .fan (1,2,8) 7

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .fan (2,4,8) 7

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .fan (3,4,9) 8

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .fan (3,5,7) 8

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .plucker ⟨3,1,2,4,8⟩

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .plucker ⟨3,1,4,8,9⟩

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .plucker ⟨3,2,4,5,8⟩

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .six 2 3 4 5 7 9

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .six 3 5 1 2 4 8

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .affine (2,4,7,9)

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .affine (3,4,7,8)

def clause33 : Clause := [(relation33.index facts true).getD []]

def terms34 : SignedPoly := [((-1),[(1,2,8),(2,4,8)]), ((-1023/1000),[(1,2,8)]), ((1023/1000),[(1,2,4)])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms34 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 2) (b := 1) (c := 0) (d := 4) (e := 8) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms34,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation35 : Relation := .fan (2,4,9) 7

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .six 1 7 2 3 4 9

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .affine (1,4,7,9)

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .plucker ⟨4,1,5,8,9⟩

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .fan (3,4,7) 8

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .affine (2,3,4,8)

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .fan (0,3,9) 7

def clause41 : Clause := [(relation41.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   clause17_holds S hs,
   clause18_holds S hs,
   clause19_holds S hs,
   clause20_holds S hs,
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   clause34_holds S hs,
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[5, 33],⟨areaIndex (4,7,8),false,(58891/200000)⟩⟩, .regular ⟨.polynomial 1,[6, 36, 22],⟨areaIndex (1,4,8),false,(104461/200000)⟩⟩,
   .regular ⟨.polynomial 2,[5, 28, 23],⟨areaIndex (2,3,8),false,(61401/125000)⟩⟩, .regular ⟨.polynomial 3,[54, 48, 53, 52, 13],⟨areaIndex (0,2,5),true,(102853/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[46, 33, 43, 35, 6],⟨areaIndex (1,2,3),true,(96931/1000000)⟩⟩, .regular ⟨.polynomial 5,[0, 25, 43, 34, 8],⟨areaIndex (1,3,9),true,(107579/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[48, 27, 44, 32, 9],⟨areaIndex (1,4,8),true,(61169/250000)⟩⟩, .regular ⟨.polynomial 7,[34, 24, 31, 29, 6],⟨areaIndex (2,3,7),true,(117491/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[43, 22, 40, 29, 6],⟨areaIndex (3,8,9),true,(19871/200000)⟩⟩, .regular ⟨.polynomial 9,[40, 42, 30, 50, 35, 45, 6],⟨areaIndex (1,4,7),true,(6307/31250)⟩⟩,
   .regular ⟨.polynomial 10,[58, 36, 28, 59, 56, 38, 13],⟨areaIndex (0,5,8),true,(126367/1000000)⟩⟩, .regular ⟨.polynomial 11,[34, 52, 45, 3, 48, 38, 16],⟨areaIndex (2,5,7),true,(95727/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(95727/1000000)⟩, ⟨areaIndex (0,5,8),true,(126367/1000000)⟩, ⟨areaIndex (1,4,7),true,(6307/31250)⟩,
   ⟨areaIndex (3,8,9),true,(19871/200000)⟩, ⟨areaIndex (2,3,7),true,(117491/1000000)⟩, ⟨areaIndex (1,4,8),true,(61169/250000)⟩,
   ⟨areaIndex (1,3,9),true,(107579/1000000)⟩, ⟨areaIndex (1,2,3),true,(96931/1000000)⟩, ⟨areaIndex (0,2,5),true,(102853/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(61401/125000)⟩, ⟨areaIndex (1,4,8),false,(104461/200000)⟩, ⟨areaIndex (4,7,8),false,(58891/200000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[50, 36, 33, 53, 47, 39, 10],⟨areaIndex (2,3,7),true,(38451/200000)⟩⟩, .regular ⟨.polynomial 13,[59, 2, 31],⟨areaIndex (0,3,5),true,(312367/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[19, 7, 35],⟨areaIndex (1,3,8),false,(556629/1000000)⟩⟩, .regular ⟨.polynomial 15,[3, 39, 28],⟨areaIndex (2,5,8),true,(281727/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[37, 7, 30],⟨areaIndex (3,4,9),true,(57071/200000)⟩⟩, .support 17 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [57, 2] ⟨areaIndex (1,2,3),true,(15899/125000)⟩,
   .regular ⟨.polynomial 18,[0],⟨areaIndex (1,2,5),true,(15899/125000)⟩⟩, .regular ⟨.polynomial 19,[42],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[29, 31, 63, 64, 71, 60, 59],⟨areaIndex (1,2,7),true,(58187/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[27, 45, 54, 0, 55, 49, 37],⟨areaIndex (4,5,7),true,(96539/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[27, 44, 12, 58, 61, 51, 47],⟨areaIndex (2,7,9),true,(56171/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,3, false⟩,[28, 44, 16, 58, 5, 54],⟨areaIndex (2,3,8),true,(28717/125000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(28717/125000)⟩, ⟨areaIndex (2,7,9),true,(56171/500000)⟩, ⟨areaIndex (4,5,7),true,(96539/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(58187/500000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(15899/125000)⟩,
   ⟨areaIndex (1,2,3),true,(15899/125000)⟩, ⟨areaIndex (3,4,9),true,(57071/200000)⟩, ⟨areaIndex (2,5,8),true,(281727/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(556629/1000000)⟩, ⟨areaIndex (0,3,5),true,(312367/1000000)⟩, ⟨areaIndex (2,3,7),true,(38451/200000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 8,2,4, false⟩,[29, 45, 17, 59, 66, 27],⟨areaIndex (2,4,8),false,(122193/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,3,9, true⟩,[30, 46, 18, 60, 19, 8],⟨areaIndex (3,8,9),true,(10021/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[29, 48, 53, 13, 56, 54],⟨areaIndex (2,5,7),true,(9831/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[30, 48, 53, 3, 23, 13, 72],⟨areaIndex (0,5,8),true,(164963/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[31, 49, 54, 4, 36, 35],⟨areaIndex (1,2,8),false,(26633/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[32, 50, 55, 5, 11, 34],⟨areaIndex (1,3,8),false,(495201/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, false⟩,[10, 48, 14, 6, 61, 53],⟨areaIndex (3,4,8),true,(23679/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,4,8, true⟩,[32, 43, 8, 4, 57, 47, 45],⟨areaIndex (4,7,8),true,(28131/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[32, 46, 6, 1, 51, 10, 44],⟨areaIndex (5,7,8),true,(29609/250000)⟩⟩, .regular ⟨.polynomial 0,[66, 1],⟨areaIndex (1,3,4),true,(356187/500000)⟩⟩,
   .regular ⟨.polynomial 20,[67, 1],⟨areaIndex (1,3,5),true,(359143/500000)⟩⟩, .regular ⟨.polynomial 21,[81, 7, 53],⟨areaIndex (0,3,5),true,(350963/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(350963/1000000)⟩, ⟨areaIndex (1,3,5),true,(359143/500000)⟩, ⟨areaIndex (1,3,4),true,(356187/500000)⟩,
   ⟨areaIndex (5,7,8),true,(29609/250000)⟩, ⟨areaIndex (4,7,8),true,(28131/250000)⟩, ⟨areaIndex (3,4,8),true,(23679/250000)⟩,
   ⟨areaIndex (1,3,8),false,(495201/1000000)⟩, ⟨areaIndex (1,2,8),false,(26633/40000)⟩, ⟨areaIndex (0,5,8),true,(164963/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(9831/100000)⟩, ⟨areaIndex (3,8,9),true,(10021/100000)⟩, ⟨areaIndex (2,4,8),false,(122193/250000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 22,[15, 69, 60],⟨areaIndex (1,2,8),true,(151187/500000)⟩⟩, .regular ⟨.polynomial 1,[42, 72, 6],⟨areaIndex (1,4,8),false,(520589/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[41, 64, 7],⟨areaIndex (2,3,8),false,(122373/250000)⟩⟩, .regular ⟨.polynomial 23,[66, 63, 7],⟨areaIndex (2,4,8),true,(74631/250000)⟩⟩,
   .regular ⟨.polynomial 24,[9, 14, 54],⟨areaIndex (3,4,9),true,(143963/500000)⟩⟩, .regular ⟨.polynomial 25,[59, 58, 8],⟨areaIndex (3,5,7),true,(76109/250000)⟩⟩,
   .regular ⟨.polynomial 26,[24, 11, 77, 73, 47],⟨areaIndex (2,3,8),true,(11499/50000)⟩⟩, .regular ⟨.polynomial 5,[25, 2, 9, 72, 46],⟨areaIndex (1,3,9),true,(59587/500000)⟩⟩,
   .regular ⟨.polynomial 27,[79, 3, 0, 13, 49],⟨areaIndex (3,8,9),true,(102447/1000000)⟩⟩, .regular ⟨.polynomial 28,[76, 63, 2, 68, 25],⟨areaIndex (3,4,8),true,(94741/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[96, 76, 10, 27, 50],⟨areaIndex (0,2,5),true,(22053/200000)⟩⟩, .regular ⟨.polynomial 9,[78, 80, 1, 26, 7, 83, 8],⟨areaIndex (1,4,7),true,(26387/125000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(26387/125000)⟩, ⟨areaIndex (0,2,5),true,(22053/200000)⟩, ⟨areaIndex (3,4,8),true,(94741/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(102447/1000000)⟩, ⟨areaIndex (1,3,9),true,(59587/500000)⟩, ⟨areaIndex (2,3,8),true,(11499/50000)⟩,
   ⟨areaIndex (3,5,7),true,(76109/250000)⟩, ⟨areaIndex (3,4,9),true,(143963/500000)⟩, ⟨areaIndex (2,4,8),true,(74631/250000)⟩,
   ⟨areaIndex (2,3,8),false,(122373/250000)⟩, ⟨areaIndex (1,4,8),false,(520589/1000000)⟩, ⟨areaIndex (1,2,8),true,(151187/500000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 30,[26, 77, 60, 79, 63, 35, 28],⟨areaIndex (4,7,9),true,(100771/1000000)⟩⟩, .regular ⟨.polynomial 11,[72, 28, 83, 36, 14, 76, 54],⟨areaIndex (2,5,7),true,(109519/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[16, 74, 4, 29, 85, 77, 12],⟨areaIndex (2,3,7),true,(198281/1000000)⟩⟩, .regular ⟨.polynomial 31,[93, 69, 11, 16, 14, 74, 31],⟨areaIndex (1,4,8),true,(70643/250000)⟩⟩,
   .regular ⟨.polynomial 32,[79, 29, 3],⟨areaIndex (2,4,9),true,(306113/1000000)⟩⟩, .regular ⟨.polynomial 15,[3, 77, 20],⟨areaIndex (2,5,8),true,(64191/200000)⟩⟩,
   .regular ⟨.polynomial 33,[8, 71, 22],⟨areaIndex (3,4,7),true,(60053/200000)⟩⟩, .regular ⟨.polynomial 16,[9, 10, 69],⟨areaIndex (3,4,9),true,(72547/250000)⟩⟩,
   .support 34 ⟨areaIndex (1,2,8), areaIndex (2,4,8), areaIndex (1,2,4), (1023/1000)⟩ [19, 31] ⟨areaIndex (1,2,4),true,(9869/62500)⟩, .support 17 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [20, 27] ⟨areaIndex (1,2,3),true,(39001/250000)⟩,
   .regular ⟨.polynomial 18,[0],⟨areaIndex (1,2,5),true,(39001/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[68, 70, 102, 103, 110, 22, 98],⟨areaIndex (1,2,7),true,(119311/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(119311/1000000)⟩, ⟨areaIndex (1,2,5),true,(39001/250000)⟩, ⟨areaIndex (1,2,3),true,(39001/250000)⟩,
   ⟨areaIndex (1,2,4),true,(9869/62500)⟩, ⟨areaIndex (3,4,9),true,(72547/250000)⟩, ⟨areaIndex (3,4,7),true,(60053/200000)⟩,
   ⟨areaIndex (2,5,8),true,(64191/200000)⟩, ⟨areaIndex (2,4,9),true,(306113/1000000)⟩, ⟨areaIndex (1,4,8),true,(70643/250000)⟩,
   ⟨areaIndex (2,3,7),true,(198281/1000000)⟩, ⟨areaIndex (2,5,7),true,(109519/1000000)⟩, ⟨areaIndex (4,7,9),true,(100771/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[31, 84, 93, 0, 94, 88, 76],⟨areaIndex (4,5,7),true,(48273/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[66, 6, 13, 97, 100, 90, 8],⟨areaIndex (2,7,9),true,(115161/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,2,3, false⟩,[67, 16, 10, 97, 4, 93],⟨areaIndex (2,3,8),true,(58259/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,4, false⟩,[68, 17, 11, 98, 6, 66],⟨areaIndex (2,4,8),false,(97147/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,3,9, true⟩,[69, 18, 12, 99, 20, 8],⟨areaIndex (3,8,9),true,(25789/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[68, 19, 25, 2, 18, 29, 110],⟨areaIndex (0,5,8),true,(92053/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[69, 20, 26, 3, 74, 73],⟨areaIndex (1,2,8),false,(662409/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[70, 21, 27, 4, 9, 72],⟨areaIndex (1,3,8),false,(469751/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, false⟩,[48, 86, 14, 5, 99, 91],⟨areaIndex (3,4,8),true,(47527/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,4,8, true⟩,[70, 81, 7, 19, 29, 85, 83],⟨areaIndex (4,7,8),true,(114573/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[70, 84, 5, 1, 28, 9, 82],⟨areaIndex (5,7,8),true,(6093/50000)⟩⟩, .regular ⟨.polynomial 0,[104, 1],⟨areaIndex (1,3,4),true,(714423/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(714423/1000000)⟩, ⟨areaIndex (5,7,8),true,(6093/50000)⟩, ⟨areaIndex (4,7,8),true,(114573/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(47527/500000)⟩, ⟨areaIndex (1,3,8),false,(469751/1000000)⟩, ⟨areaIndex (1,2,8),false,(662409/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(92053/500000)⟩, ⟨areaIndex (3,8,9),true,(25789/250000)⟩, ⟨areaIndex (2,4,8),false,(97147/200000)⟩,
   ⟨areaIndex (2,3,8),true,(58259/250000)⟩, ⟨areaIndex (2,7,9),true,(115161/1000000)⟩, ⟨areaIndex (4,5,7),true,(48273/500000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 20,[105, 1],⟨areaIndex (1,3,5),true,(72171/100000)⟩⟩, .regular ⟨.polynomial 21,[119, 7, 91],⟨areaIndex (0,3,5),true,(185053/500000)⟩⟩,
   .regular ⟨.polynomial 22,[14, 107, 98],⟨areaIndex (1,2,8),true,(305311/1000000)⟩⟩, .regular ⟨.polynomial 1,[80, 110, 6],⟨areaIndex (1,4,8),false,(520251/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[79, 36, 7],⟨areaIndex (2,3,8),false,(46963/100000)⟩⟩, .regular ⟨.polynomial 23,[104, 101, 7],⟨areaIndex (2,4,8),true,(300573/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[105, 16, 29],⟨areaIndex (2,4,9),true,(77233/250000)⟩⟩, .regular ⟨.polynomial 24,[10, 14, 93],⟨areaIndex (3,4,9),true,(29121/100000)⟩⟩,
   .regular ⟨.polynomial 25,[98, 97, 9],⟨areaIndex (3,5,7),true,(15393/50000)⟩⟩, .regular ⟨.polynomial 26,[23, 12, 116, 112, 86],⟨areaIndex (2,3,8),true,(233091/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[24, 2, 10, 111, 85],⟨areaIndex (1,3,9),true,(129599/1000000)⟩⟩, .regular ⟨.polynomial 27,[118, 3, 0, 14, 88],⟨areaIndex (3,8,9),true,(6539/62500)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(6539/62500)⟩, ⟨areaIndex (1,3,9),true,(129599/1000000)⟩, ⟨areaIndex (2,3,8),true,(233091/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(15393/50000)⟩, ⟨areaIndex (3,4,9),true,(29121/100000)⟩, ⟨areaIndex (2,4,9),true,(77233/250000)⟩,
   ⟨areaIndex (2,4,8),true,(300573/1000000)⟩, ⟨areaIndex (2,3,8),false,(46963/100000)⟩, ⟨areaIndex (1,4,8),false,(520251/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(305311/1000000)⟩, ⟨areaIndex (0,3,5),true,(185053/500000)⟩, ⟨areaIndex (1,3,5),true,(72171/100000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 28,[115, 102, 2, 107, 64],⟨areaIndex (3,4,8),true,(4753/50000)⟩⟩, .regular ⟨.polynomial 29,[135, 115, 11, 26, 89],⟨areaIndex (0,2,5),true,(123493/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[117, 119, 1, 26, 8, 122, 9],⟨areaIndex (1,4,7),true,(221103/1000000)⟩⟩, .regular ⟨.polynomial 36,[7, 27, 8, 123, 116, 0, 90],⟨areaIndex (1,7,9),true,(19471/200000)⟩⟩,
   .regular ⟨.polynomial 30,[27, 117, 100, 119, 103, 37, 68],⟨areaIndex (4,7,9),true,(10139/100000)⟩⟩, .regular ⟨.polynomial 11,[112, 29, 123, 38, 16, 116, 94],⟨areaIndex (2,5,7),true,(110893/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[18, 114, 5, 30, 125, 117, 14],⟨areaIndex (2,3,7),true,(24923/125000)⟩⟩, .regular ⟨.polynomial 31,[34, 109, 13, 18, 16, 114, 71],⟨areaIndex (1,4,8),true,(57333/200000)⟩⟩,
   .regular ⟨.polynomial 37,[5, 4, 3],⟨areaIndex (1,4,9),true,(52481/125000)⟩⟩, .regular ⟨.polynomial 32,[120, 31, 4],⟨areaIndex (2,4,9),true,(309551/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[4, 118, 23],⟨areaIndex (2,5,8),true,(325753/1000000)⟩⟩, .regular ⟨.polynomial 33,[10, 112, 25],⟨areaIndex (3,4,7),true,(302633/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(302633/1000000)⟩, ⟨areaIndex (2,5,8),true,(325753/1000000)⟩, ⟨areaIndex (2,4,9),true,(309551/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(52481/125000)⟩, ⟨areaIndex (1,4,8),true,(57333/200000)⟩, ⟨areaIndex (2,3,7),true,(24923/125000)⟩,
   ⟨areaIndex (2,5,7),true,(110893/1000000)⟩, ⟨areaIndex (4,7,9),true,(10139/100000)⟩, ⟨areaIndex (1,7,9),true,(19471/200000)⟩,
   ⟨areaIndex (1,4,7),true,(221103/1000000)⟩, ⟨areaIndex (0,2,5),true,(123493/1000000)⟩, ⟨areaIndex (3,4,8),true,(4753/50000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 16,[11, 12, 110],⟨areaIndex (3,4,9),true,(73171/250000)⟩⟩, .support 34 ⟨areaIndex (1,2,8), areaIndex (2,4,8), areaIndex (1,2,4), (1023/1000)⟩ [22, 33] ⟨areaIndex (1,2,4),true,(20043/125000)⟩,
   .support 17 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [23, 30] ⟨areaIndex (1,2,3),true,(33023/200000)⟩, .regular ⟨.polynomial 18,[0],⟨areaIndex (1,2,5),true,(33023/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[109, 111, 143, 144, 151, 25, 139],⟨areaIndex (1,2,7),true,(374/3125)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[34, 125, 134, 0, 135, 129, 117],⟨areaIndex (4,5,7),true,(24141/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[107, 6, 15, 138, 141, 131, 8],⟨areaIndex (2,7,9),true,(115519/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,3, false⟩,[108, 18, 11, 138, 4, 134],⟨areaIndex (2,3,8),true,(11703/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,2,4, false⟩,[109, 19, 12, 139, 6, 107],⟨areaIndex (2,4,8),false,(485111/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,3,9, true⟩,[110, 20, 13, 140, 22, 8],⟨areaIndex (3,8,9),true,(21017/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[109, 21, 28, 2, 20, 32, 151],⟨areaIndex (0,5,8),true,(192847/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[110, 22, 29, 3, 115, 114],⟨areaIndex (1,2,8),false,(661927/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,2,8),false,(661927/1000000)⟩, ⟨areaIndex (0,5,8),true,(192847/1000000)⟩, ⟨areaIndex (3,8,9),true,(21017/200000)⟩,
   ⟨areaIndex (2,4,8),false,(485111/1000000)⟩, ⟨areaIndex (2,3,8),true,(11703/50000)⟩, ⟨areaIndex (2,7,9),true,(115519/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(24141/250000)⟩, ⟨areaIndex (1,2,7),true,(374/3125)⟩, ⟨areaIndex (1,2,5),true,(33023/200000)⟩,
   ⟨areaIndex (1,2,3),true,(33023/200000)⟩, ⟨areaIndex (1,2,4),true,(20043/125000)⟩, ⟨areaIndex (3,4,9),true,(73171/250000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[111, 23, 30, 4, 9, 113],⟨areaIndex (1,3,8),false,(116559/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, false⟩,[89, 127, 14, 5, 140, 132],⟨areaIndex (3,4,8),true,(95159/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,4,8, true⟩,[111, 122, 7, 20, 32, 126, 124],⟨areaIndex (4,7,8),true,(28697/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[111, 125, 5, 1, 30, 9, 123],⟨areaIndex (5,7,8),true,(30583/250000)⟩⟩,
   .regular ⟨.polynomial 0,[145, 1],⟨areaIndex (1,3,4),true,(357319/500000)⟩⟩, .regular ⟨.polynomial 20,[146, 1],⟨areaIndex (1,3,5),true,(361091/500000)⟩⟩,
   .regular ⟨.polynomial 21,[160, 7, 132],⟨areaIndex (0,3,5),true,(378847/1000000)⟩⟩, .regular ⟨.polynomial 22,[14, 148, 139],⟨areaIndex (1,2,8),true,(3821/12500)⟩⟩,
   .regular ⟨.polynomial 1,[121, 151, 6],⟨areaIndex (1,4,8),false,(260073/500000)⟩⟩, .regular ⟨.polynomial 2,[120, 39, 7],⟨areaIndex (2,3,8),false,(116869/250000)⟩⟩,
   .regular ⟨.polynomial 23,[145, 142, 7],⟨areaIndex (2,4,8),true,(75197/250000)⟩⟩, .regular ⟨.polynomial 35,[146, 16, 30],⟨areaIndex (2,4,9),true,(309909/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(309909/1000000)⟩, ⟨areaIndex (2,4,8),true,(75197/250000)⟩, ⟨areaIndex (2,3,8),false,(116869/250000)⟩,
   ⟨areaIndex (1,4,8),false,(260073/500000)⟩, ⟨areaIndex (1,2,8),true,(3821/12500)⟩, ⟨areaIndex (0,3,5),true,(378847/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(361091/500000)⟩, ⟨areaIndex (1,3,4),true,(357319/500000)⟩, ⟨areaIndex (5,7,8),true,(30583/250000)⟩,
   ⟨areaIndex (4,7,8),true,(28697/250000)⟩, ⟨areaIndex (3,4,8),true,(95159/1000000)⟩, ⟨areaIndex (1,3,8),false,(116559/250000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 24,[10, 14, 134],⟨areaIndex (3,4,9),true,(73311/250000)⟩⟩, .regular ⟨.polynomial 25,[139, 138, 9],⟨areaIndex (3,5,7),true,(77083/250000)⟩⟩,
   .regular ⟨.polynomial 26,[23, 12, 157, 153, 127],⟨areaIndex (2,3,8),true,(234079/1000000)⟩⟩, .regular ⟨.polynomial 5,[24, 2, 10, 152, 126],⟨areaIndex (1,3,9),true,(26617/200000)⟩⟩,
   .regular ⟨.polynomial 27,[159, 3, 0, 14, 129],⟨areaIndex (3,8,9),true,(21129/200000)⟩⟩, .regular ⟨.polynomial 28,[156, 143, 2, 148, 105],⟨areaIndex (3,4,8),true,(95161/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[160, 140, 33, 142, 9],⟨areaIndex (4,5,9),true,(23491/250000)⟩⟩, .regular ⟨.polynomial 29,[177, 157, 12, 27, 131],⟨areaIndex (0,2,5),true,(128357/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[159, 161, 2, 27, 9, 164, 10],⟨areaIndex (1,4,7),true,(111133/500000)⟩⟩, .regular ⟨.polynomial 36,[8, 28, 9, 165, 158, 0, 132],⟨areaIndex (1,7,9),true,(12249/125000)⟩⟩,
   .regular ⟨.polynomial 30,[28, 159, 142, 161, 3, 39, 110],⟨areaIndex (4,7,9),true,(101717/1000000)⟩⟩, .regular ⟨.polynomial 11,[154, 30, 165, 40, 17, 158, 136],⟨areaIndex (2,5,7),true,(11111/100000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(11111/100000)⟩, ⟨areaIndex (4,7,9),true,(101717/1000000)⟩, ⟨areaIndex (1,7,9),true,(12249/125000)⟩,
   ⟨areaIndex (1,4,7),true,(111133/500000)⟩, ⟨areaIndex (0,2,5),true,(128357/1000000)⟩, ⟨areaIndex (4,5,9),true,(23491/250000)⟩,
   ⟨areaIndex (3,4,8),true,(95161/1000000)⟩, ⟨areaIndex (3,8,9),true,(21129/200000)⟩, ⟨areaIndex (1,3,9),true,(26617/200000)⟩,
   ⟨areaIndex (2,3,8),true,(234079/1000000)⟩, ⟨areaIndex (3,5,7),true,(77083/250000)⟩, ⟨areaIndex (3,4,9),true,(73311/250000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 12,[19, 156, 6, 31, 167, 159, 15],⟨areaIndex (2,3,7),true,(199553/1000000)⟩⟩, .regular ⟨.polynomial 31,[35, 151, 14, 19, 17, 156, 113],⟨areaIndex (1,4,8),true,(287281/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[5, 4, 3],⟨areaIndex (1,4,9),true,(16879/40000)⟩⟩, .regular ⟨.polynomial 32,[162, 32, 4],⟨areaIndex (2,4,9),true,(77559/250000)⟩⟩,
   .regular ⟨.polynomial 15,[4, 160, 24],⟨areaIndex (2,5,8),true,(163221/500000)⟩⟩, .regular ⟨.polynomial 33,[11, 154, 26],⟨areaIndex (3,4,7),true,(302949/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[12, 13, 152],⟨areaIndex (3,4,9),true,(146903/500000)⟩⟩, .support 34 ⟨areaIndex (1,2,8), areaIndex (2,4,8), areaIndex (1,2,4), (1023/1000)⟩ [23, 34] ⟨areaIndex (1,2,4),true,(6429/40000)⟩,
   .support 17 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [24, 31] ⟨areaIndex (1,2,3),true,(33273/200000)⟩, .regular ⟨.polynomial 18,[0],⟨areaIndex (1,2,5),true,(33273/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[151, 153, 185, 186, 193, 26, 181],⟨areaIndex (1,2,7),true,(119727/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[35, 167, 176, 0, 177, 171, 159],⟨areaIndex (4,5,7),true,(96567/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(96567/1000000)⟩, ⟨areaIndex (1,2,7),true,(119727/1000000)⟩, ⟨areaIndex (1,2,5),true,(33273/200000)⟩,
   ⟨areaIndex (1,2,3),true,(33273/200000)⟩, ⟨areaIndex (1,2,4),true,(6429/40000)⟩, ⟨areaIndex (3,4,9),true,(146903/500000)⟩,
   ⟨areaIndex (3,4,7),true,(302949/1000000)⟩, ⟨areaIndex (2,5,8),true,(163221/500000)⟩, ⟨areaIndex (2,4,9),true,(77559/250000)⟩,
   ⟨areaIndex (1,4,9),true,(16879/40000)⟩, ⟨areaIndex (1,4,8),true,(287281/1000000)⟩, ⟨areaIndex (2,3,7),true,(199553/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[149, 6, 15, 180, 183, 173, 8],⟨areaIndex (2,7,9),true,(11559/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,3, false⟩,[150, 19, 11, 180, 4, 176],⟨areaIndex (2,3,8),true,(58553/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,2,4, false⟩,[151, 20, 12, 181, 6, 149],⟨areaIndex (2,4,8),false,(96991/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,3,9, true⟩,[152, 21, 13, 182, 23, 8],⟨areaIndex (3,8,9),true,(105821/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[151, 22, 29, 2, 20, 33, 193],⟨areaIndex (0,5,8),true,(98251/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[152, 23, 30, 3, 8, 154],⟨areaIndex (1,3,8),false,(58219/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, false⟩,[130, 168, 13, 4, 181, 173],⟨areaIndex (3,4,8),true,(47587/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,4,8, true⟩,[152, 163, 6, 19, 32, 167, 165],⟨areaIndex (4,7,8),true,(114811/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[152, 166, 4, 1, 30, 8, 164],⟨areaIndex (5,7,8),true,(122399/1000000)⟩⟩, .regular ⟨.polynomial 0,[186, 1],⟨areaIndex (1,3,4),true,(714661/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[187, 1],⟨areaIndex (1,3,5),true,(722249/1000000)⟩⟩, .regular ⟨.polynomial 21,[201, 6, 173],⟨areaIndex (0,3,5),true,(191251/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(191251/500000)⟩, ⟨areaIndex (1,3,5),true,(722249/1000000)⟩, ⟨areaIndex (1,3,4),true,(714661/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(122399/1000000)⟩, ⟨areaIndex (4,7,8),true,(114811/1000000)⟩, ⟨areaIndex (3,4,8),true,(47587/500000)⟩,
   ⟨areaIndex (1,3,8),false,(58219/125000)⟩, ⟨areaIndex (0,5,8),true,(98251/500000)⟩, ⟨areaIndex (3,8,9),true,(105821/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(96991/200000)⟩, ⟨areaIndex (2,3,8),true,(58553/250000)⟩, ⟨areaIndex (2,7,9),true,(11559/100000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 22,[13, 189, 180],⟨areaIndex (1,2,8),true,(305727/1000000)⟩⟩, .regular ⟨.polynomial 1,[162, 192, 6],⟨areaIndex (1,4,8),false,(520131/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[161, 39, 7],⟨areaIndex (2,3,8),false,(233623/500000)⟩⟩, .regular ⟨.polynomial 23,[186, 183, 7],⟨areaIndex (2,4,8),true,(300811/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[187, 15, 29],⟨areaIndex (2,4,9),true,(310307/1000000)⟩⟩, .regular ⟨.polynomial 24,[10, 13, 175],⟨areaIndex (3,4,9),true,(58799/200000)⟩⟩,
   .regular ⟨.polynomial 25,[180, 179, 9],⟨areaIndex (3,5,7),true,(308399/1000000)⟩⟩, .regular ⟨.polynomial 26,[22, 12, 198, 194, 168],⟨areaIndex (2,3,8),true,(117107/500000)⟩⟩,
   .regular ⟨.polynomial 5,[23, 2, 10, 193, 167],⟨areaIndex (1,3,9),true,(133657/1000000)⟩⟩, .regular ⟨.polynomial 27,[200, 3, 0, 14, 170],⟨areaIndex (3,8,9),true,(52971/500000)⟩⟩,
   .regular ⟨.polynomial 28,[197, 184, 2, 189, 146],⟨areaIndex (3,4,8),true,(3807/40000)⟩⟩, .regular ⟨.polynomial 38,[201, 181, 32, 183, 9],⟨areaIndex (4,5,9),true,(94347/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(94347/1000000)⟩, ⟨areaIndex (3,4,8),true,(3807/40000)⟩, ⟨areaIndex (3,8,9),true,(52971/500000)⟩,
   ⟨areaIndex (1,3,9),true,(133657/1000000)⟩, ⟨areaIndex (2,3,8),true,(117107/500000)⟩, ⟨areaIndex (3,5,7),true,(308399/1000000)⟩,
   ⟨areaIndex (3,4,9),true,(58799/200000)⟩, ⟨areaIndex (2,4,9),true,(310307/1000000)⟩, ⟨areaIndex (2,4,8),true,(300811/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(233623/500000)⟩, ⟨areaIndex (1,4,8),false,(520131/1000000)⟩, ⟨areaIndex (1,2,8),true,(305727/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 29,[218, 198, 12, 26, 172],⟨areaIndex (0,2,5),true,(129449/1000000)⟩⟩, .regular ⟨.polynomial 9,[200, 202, 2, 26, 9, 205, 10],⟨areaIndex (1,4,7),true,(222393/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[8, 27, 9, 206, 199, 0, 173],⟨areaIndex (1,7,9),true,(98169/1000000)⟩⟩, .regular ⟨.polynomial 30,[27, 200, 183, 202, 3, 38, 151],⟨areaIndex (4,7,9),true,(101819/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[195, 29, 206, 39, 17, 199, 177],⟨areaIndex (2,5,7),true,(55571/500000)⟩⟩, .regular ⟨.polynomial 12,[19, 197, 6, 30, 208, 200, 15],⟨areaIndex (2,3,7),true,(7983/40000)⟩⟩,
   .regular ⟨.polynomial 31,[34, 192, 14, 19, 17, 197, 154],⟨areaIndex (1,4,8),true,(57473/200000)⟩⟩, .regular ⟨.polynomial 37,[5, 4, 3],⟨areaIndex (1,4,9),true,(422381/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[203, 31, 4],⟨areaIndex (2,4,9),true,(310409/1000000)⟩⟩, .regular ⟨.polynomial 15,[4, 201, 24],⟨areaIndex (2,5,8),true,(326541/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[11, 195, 26],⟨areaIndex (3,4,7),true,(151493/500000)⟩⟩, .regular ⟨.polynomial 16,[12, 13, 193],⟨areaIndex (3,4,9),true,(294117/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (3,4,9),true,(294117/1000000)⟩, ⟨areaIndex (3,4,7),true,(151493/500000)⟩, ⟨areaIndex (2,5,8),true,(326541/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(310409/1000000)⟩, ⟨areaIndex (1,4,9),true,(422381/1000000)⟩, ⟨areaIndex (1,4,8),true,(57473/200000)⟩,
   ⟨areaIndex (2,3,7),true,(7983/40000)⟩, ⟨areaIndex (2,5,7),true,(55571/500000)⟩, ⟨areaIndex (4,7,9),true,(101819/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(98169/1000000)⟩, ⟨areaIndex (1,4,7),true,(222393/1000000)⟩, ⟨areaIndex (0,2,5),true,(129449/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.support 34 ⟨areaIndex (1,2,8), areaIndex (2,4,8), areaIndex (1,2,4), (1023/1000)⟩ [23, 33] ⟨areaIndex (1,2,4),true,(40199/250000)⟩, .support 17 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [24, 31] ⟨areaIndex (1,2,3),true,(33307/200000)⟩,
   .regular ⟨.polynomial 18,[0],⟨areaIndex (1,2,5),true,(33307/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[192, 194, 226, 227, 234, 26, 222],⟨areaIndex (1,2,7),true,(119733/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[189, 5, 14, 220, 223, 213, 7],⟨areaIndex (2,7,9),true,(14451/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,3, false⟩,[190, 18, 10, 220, 3, 216],⟨areaIndex (2,3,8),true,(234233/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,2,4, false⟩,[191, 19, 11, 221, 5, 189],⟨areaIndex (2,4,8),false,(121233/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,3,9, true⟩,[192, 20, 12, 222, 22, 7],⟨areaIndex (3,8,9),true,(105981/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[191, 21, 28, 2, 19, 32, 233],⟨areaIndex (0,5,8),true,(12369/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[192, 22, 29, 3, 7, 194],⟨areaIndex (1,3,8),false,(116423/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, false⟩,[170, 208, 12, 4, 221, 213],⟨areaIndex (3,4,8),true,(95177/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,4,8, true⟩,[192, 203, 6, 18, 31, 207, 205],⟨areaIndex (4,7,8),true,(114813/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(114813/1000000)⟩, ⟨areaIndex (3,4,8),true,(95177/1000000)⟩, ⟨areaIndex (1,3,8),false,(116423/250000)⟩,
   ⟨areaIndex (0,5,8),true,(12369/62500)⟩, ⟨areaIndex (3,8,9),true,(105981/1000000)⟩, ⟨areaIndex (2,4,8),false,(121233/250000)⟩,
   ⟨areaIndex (2,3,8),true,(234233/1000000)⟩, ⟨areaIndex (2,7,9),true,(14451/125000)⟩, ⟨areaIndex (1,2,7),true,(119733/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(33307/200000)⟩, ⟨areaIndex (1,2,3),true,(33307/200000)⟩, ⟨areaIndex (1,2,4),true,(40199/250000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[192, 206, 4, 1, 29, 48, 204],⟨areaIndex (5,7,8),true,(122409/1000000)⟩⟩, .regular ⟨.polynomial 0,[226, 1],⟨areaIndex (1,3,4),true,(714663/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[227, 1],⟨areaIndex (1,3,5),true,(722259/1000000)⟩⟩, .regular ⟨.polynomial 21,[241, 6, 213],⟨areaIndex (0,3,5),true,(11997/31250)⟩⟩,
   .regular ⟨.polynomial 22,[12, 229, 220],⟨areaIndex (1,2,8),true,(305733/1000000)⟩⟩, .regular ⟨.polynomial 1,[202, 232, 6],⟨areaIndex (1,4,8),false,(8127/15625)⟩⟩,
   .regular ⟨.polynomial 2,[201, 38, 7],⟨areaIndex (2,3,8),false,(23361/50000)⟩⟩, .regular ⟨.polynomial 23,[226, 223, 7],⟨areaIndex (2,4,8),true,(300813/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[227, 15, 28],⟨areaIndex (2,4,9),true,(310427/1000000)⟩⟩, .regular ⟨.polynomial 39,[10, 218, 9],⟨areaIndex (3,4,7),true,(30299/100000)⟩⟩,
   .regular ⟨.polynomial 24,[11, 14, 216],⟨areaIndex (3,4,9),true,(147079/500000)⟩⟩, .regular ⟨.polynomial 25,[221, 220, 10],⟨areaIndex (3,5,7),true,(308409/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(308409/1000000)⟩, ⟨areaIndex (3,4,9),true,(147079/500000)⟩, ⟨areaIndex (3,4,7),true,(30299/100000)⟩,
   ⟨areaIndex (2,4,9),true,(310427/1000000)⟩, ⟨areaIndex (2,4,8),true,(300813/1000000)⟩, ⟨areaIndex (2,3,8),false,(23361/50000)⟩,
   ⟨areaIndex (1,4,8),false,(8127/15625)⟩, ⟨areaIndex (1,2,8),true,(305733/1000000)⟩, ⟨areaIndex (0,3,5),true,(11997/31250)⟩,
   ⟨areaIndex (1,3,5),true,(722259/1000000)⟩, ⟨areaIndex (1,3,4),true,(714663/1000000)⟩, ⟨areaIndex (5,7,8),true,(122409/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 5,[22, 1, 10, 233, 207],⟨areaIndex (1,3,9),true,(66873/500000)⟩⟩, .regular ⟨.polynomial 27,[240, 2, 0, 14, 210],⟨areaIndex (3,8,9),true,(106003/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[240, 220, 30, 222, 8],⟨areaIndex (4,5,9),true,(94421/1000000)⟩⟩, .regular ⟨.polynomial 29,[257, 237, 11, 24, 211],⟨areaIndex (0,2,5),true,(519/4000)⟩⟩,
   .regular ⟨.polynomial 9,[239, 241, 17, 24, 8, 244, 9],⟨areaIndex (1,4,7),true,(222407/1000000)⟩⟩, .regular ⟨.polynomial 36,[6, 25, 8, 245, 238, 0, 212],⟨areaIndex (1,7,9),true,(3069/31250)⟩⟩,
   .regular ⟨.polynomial 30,[66, 239, 222, 241, 3, 36, 190],⟨areaIndex (4,7,9),true,(101837/1000000)⟩⟩, .regular ⟨.polynomial 12,[17, 235, 20, 27, 246, 238, 13],⟨areaIndex (2,3,7),true,(99789/500000)⟩⟩,
   .regular ⟨.polynomial 31,[31, 230, 12, 17, 15, 235, 192],⟨areaIndex (1,4,8),true,(143689/500000)⟩⟩, .regular ⟨.polynomial 37,[4, 3, 2],⟨areaIndex (1,4,9),true,(105613/250000)⟩⟩,
   .regular ⟨.polynomial 40,[217, 14, 23],⟨areaIndex (2,3,8),false,(233609/500000)⟩⟩, .regular ⟨.polynomial 32,[242, 30, 4],⟨areaIndex (2,4,9),true,(62089/200000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(62089/200000)⟩, ⟨areaIndex (2,3,8),false,(233609/500000)⟩, ⟨areaIndex (1,4,9),true,(105613/250000)⟩,
   ⟨areaIndex (1,4,8),true,(143689/500000)⟩, ⟨areaIndex (2,3,7),true,(99789/500000)⟩, ⟨areaIndex (4,7,9),true,(101837/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(3069/31250)⟩, ⟨areaIndex (1,4,7),true,(222407/1000000)⟩, ⟨areaIndex (0,2,5),true,(519/4000)⟩,
   ⟨areaIndex (4,5,9),true,(94421/1000000)⟩, ⟨areaIndex (3,8,9),true,(106003/1000000)⟩, ⟨areaIndex (1,3,9),true,(66873/500000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 16,[25, 10, 230],⟨areaIndex (3,4,9),true,(14709/50000)⟩⟩, .support 34 ⟨areaIndex (1,2,8), areaIndex (2,4,8), areaIndex (1,2,4), (1023/1000)⟩ [20, 30] ⟨areaIndex (1,2,4),true,(80403/500000)⟩,
   .support 17 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [21, 28] ⟨areaIndex (1,2,3),true,(41639/250000)⟩, .regular ⟨.polynomial 18,[0],⟨areaIndex (1,2,5),true,(41639/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[225, 18, 11, 256, 259, 249, 4],⟨areaIndex (2,7,9),true,(28903/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,3, false⟩,[226, 30, 8, 256, 2, 252],⟨areaIndex (2,3,8),true,(46847/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,2,4, false⟩,[227, 31, 9, 257, 4, 225],⟨areaIndex (2,4,8),false,(7577/15625)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,3,9, true⟩,[228, 32, 10, 258, 18, 6],⟨areaIndex (3,8,9),true,(10601/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[227, 33, 24, 2, 16, 28, 269],⟨areaIndex (0,5,8),true,(198427/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[228, 34, 25, 3, 6, 230],⟨areaIndex (1,3,8),false,(93137/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[226, 240, 2, 35, 22, 82, 238],⟨areaIndex (5,7,8),true,(12241/100000)⟩⟩, .regular ⟨.polynomial 20,[260, 0],⟨areaIndex (1,3,5),true,(36113/50000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,3,5),true,(36113/50000)⟩, ⟨areaIndex (5,7,8),true,(12241/100000)⟩, ⟨areaIndex (1,3,8),false,(93137/200000)⟩,
   ⟨areaIndex (0,5,8),true,(198427/1000000)⟩, ⟨areaIndex (3,8,9),true,(10601/100000)⟩, ⟨areaIndex (2,4,8),false,(7577/15625)⟩,
   ⟨areaIndex (2,3,8),true,(46847/200000)⟩, ⟨areaIndex (2,7,9),true,(28903/250000)⟩, ⟨areaIndex (1,2,5),true,(41639/250000)⟩,
   ⟨areaIndex (1,2,3),true,(41639/250000)⟩, ⟨areaIndex (1,2,4),true,(80403/500000)⟩, ⟨areaIndex (3,4,9),true,(14709/50000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 21,[274, 3, 246],⟨areaIndex (0,3,5),true,(384427/1000000)⟩⟩, .regular ⟨.polynomial 35,[256, 8, 18],⟨areaIndex (2,4,9),true,(310449/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[39, 6, 244],⟨areaIndex (3,4,9),true,(294187/1000000)⟩⟩, .regular ⟨.polynomial 25,[249, 248, 4],⟨areaIndex (3,5,7),true,(30841/100000)⟩⟩,
   .regular ⟨.polynomial 5,[13, 1, 38, 261, 235],⟨areaIndex (1,3,9),true,(133759/1000000)⟩⟩, .regular ⟨.polynomial 27,[268, 2, 0, 42, 238],⟨areaIndex (3,8,9),true,(53007/500000)⟩⟩,
   .regular ⟨.polynomial 38,[268, 248, 20, 250, 36],⟨areaIndex (4,5,9),true,(94433/1000000)⟩⟩, .regular ⟨.polynomial 29,[285, 265, 6, 15, 239],⟨areaIndex (0,2,5),true,(64923/500000)⟩⟩,
   .regular ⟨.polynomial 9,[267, 269, 45, 52, 36, 272, 21],⟨areaIndex (1,4,7),true,(27801/125000)⟩⟩, .regular ⟨.polynomial 36,[6, 53, 7, 273, 266, 0, 240],⟨areaIndex (1,7,9),true,(49107/500000)⟩⟩,
   .regular ⟨.polynomial 30,[94, 267, 250, 269, 3, 26, 218],⟨areaIndex (4,7,9),true,(1273/12500)⟩⟩, .regular ⟨.polynomial 31,[21, 257, 39, 11, 42, 262, 219],⟨areaIndex (1,4,8),true,(287379/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(287379/1000000)⟩, ⟨areaIndex (4,7,9),true,(1273/12500)⟩, ⟨areaIndex (1,7,9),true,(49107/500000)⟩,
   ⟨areaIndex (1,4,7),true,(27801/125000)⟩, ⟨areaIndex (0,2,5),true,(64923/500000)⟩, ⟨areaIndex (4,5,9),true,(94433/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(53007/500000)⟩, ⟨areaIndex (1,3,9),true,(133759/1000000)⟩, ⟨areaIndex (3,5,7),true,(30841/100000)⟩,
   ⟨areaIndex (3,4,9),true,(294187/1000000)⟩, ⟨areaIndex (2,4,9),true,(310449/1000000)⟩, ⟨areaIndex (0,3,5),true,(384427/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 37,[3, 2, 1],⟨areaIndex (1,4,9),true,(211231/500000)⟩⟩, .regular ⟨.polynomial 32,[268, 20, 2],⟨areaIndex (2,4,9),true,(77613/250000)⟩⟩,
   .regular ⟨.polynomial 16,[51, 8, 256],⟨areaIndex (3,4,9),true,(294191/1000000)⟩⟩, .support 34 ⟨areaIndex (1,2,8), areaIndex (2,4,8), areaIndex (1,2,4), (1023/1000)⟩ [46, 20] ⟨areaIndex (1,2,4),true,(160807/1000000)⟩,
   .support 17 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [47, 18] ⟨areaIndex (1,2,3),true,(83279/500000)⟩, .regular ⟨.polynomial 18,[0],⟨areaIndex (1,2,5),true,(83279/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[251, 44, 9, 282, 285, 275, 4],⟨areaIndex (2,7,9),true,(115613/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,3, false⟩,[252, 56, 7, 282, 2, 278],⟨areaIndex (2,3,8),true,(58559/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,3,9, true⟩,[253, 57, 8, 283, 15, 5],⟨areaIndex (3,8,9),true,(21203/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[252, 58, 49, 1, 13, 20, 294],⟨areaIndex (0,5,8),true,(198619/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,3,9, true⟩,[27, 58, 274, 277, 279, 7, 1],⟨areaIndex (3,7,9),true,(419/3125)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[251, 265, 2, 60, 19, 107, 263],⟨areaIndex (5,7,8),true,(122411/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(122411/1000000)⟩, ⟨areaIndex (3,7,9),true,(419/3125)⟩, ⟨areaIndex (0,5,8),true,(198619/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(21203/200000)⟩, ⟨areaIndex (2,3,8),true,(58559/250000)⟩, ⟨areaIndex (2,7,9),true,(115613/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(83279/500000)⟩, ⟨areaIndex (1,2,3),true,(83279/500000)⟩, ⟨areaIndex (1,2,4),true,(160807/1000000)⟩,
   ⟨areaIndex (3,4,9),true,(294191/1000000)⟩, ⟨areaIndex (2,4,9),true,(77613/250000)⟩, ⟨areaIndex (1,4,9),true,(211231/500000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 20,[285, 0],⟨areaIndex (1,3,5),true,(722261/1000000)⟩⟩, .regular ⟨.polynomial 21,[299, 3, 271],⟨areaIndex (0,3,5),true,(384619/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[301, 297, 3],⟨areaIndex (0,3,9),true,(4001/12500)⟩⟩, .regular ⟨.polynomial 38,[289, 269, 14, 271, 57],⟨areaIndex (4,5,9),true,(18887/200000)⟩⟩,
   .regular ⟨.polynomial 29,[306, 286, 2, 10, 260],⟨areaIndex (0,2,5),true,(3247/25000)⟩⟩, .regular ⟨.polynomial 30,[113, 286, 269, 288, 1, 45, 237],⟨areaIndex (4,7,9),true,(101841/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[14, 276, 58, 5, 61, 281, 238],⟨areaIndex (1,4,8),true,(14369/50000)⟩⟩, .regular ⟨.polynomial 32,[286, 12, 1],⟨areaIndex (2,4,9),true,(155227/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[265, 69, 1, 295, 299, 289, 0],⟨areaIndex (2,8,9),true,(4021/25000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[264, 70, 61, 13, 4, 7, 306],⟨areaIndex (0,5,8),true,(19869/100000)⟩⟩,
   .regular ⟨.polynomial 21,[308, 0, 280],⟨areaIndex (0,3,5),true,(38469/100000)⟩⟩, .regular ⟨.polynomial 29,[313, 293, 0, 17, 267],⟨areaIndex (0,2,5),true,(129891/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(129891/1000000)⟩, ⟨areaIndex (0,3,5),true,(38469/100000)⟩, ⟨areaIndex (0,5,8),true,(19869/100000)⟩,
   ⟨areaIndex (2,8,9),true,(4021/25000)⟩, ⟨areaIndex (2,4,9),true,(155227/500000)⟩, ⟨areaIndex (1,4,8),true,(14369/50000)⟩,
   ⟨areaIndex (4,7,9),true,(101841/1000000)⟩, ⟨areaIndex (0,2,5),true,(3247/25000)⟩, ⟨areaIndex (4,5,9),true,(18887/200000)⟩,
   ⟨areaIndex (0,3,9),true,(4001/12500)⟩, ⟨areaIndex (0,3,5),true,(384619/1000000)⟩, ⟨areaIndex (1,3,5),true,(722261/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[267, 73, 64, 16, 0, 1, 309],⟨areaIndex (0,5,8),true,(49679/250000)⟩⟩, .regular ⟨.polynomial 21,[311, 0, 283],⟨areaIndex (0,3,5),true,(96179/250000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(96179/250000)⟩, ⟨areaIndex (0,5,8),true,(49679/250000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(96179/250000)⟩, ⟨areaIndex (0,3,9),true,(4001/12500)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,2,7),true,(119733/1000000)⟩, ⟨areaIndex (1,2,8),true,(305733/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(722261/1000000)⟩, ⟨areaIndex (1,3,8),true,(279/1000)⟩, ⟨areaIndex (1,4,7),true,(27801/125000)⟩,
   ⟨areaIndex (1,4,8),false,(8127/15625)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (2,3,4),true,(347/500)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(300813/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(4021/25000)⟩, ⟨areaIndex (3,4,8),true,(95177/1000000)⟩]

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
  have hsub : exported.all (state22.contains) = true := by decide +kernel
  intro e he
  exact hb23 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmppmpmmpStage0
