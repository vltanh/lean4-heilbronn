module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_EF/rmpmpmpmppp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmpmpmpppStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(40501/62500)), ((21139/200000),(201211/500000)), ((253549/500000),(881577/1000000)), ((606061/1000000),(907/1000)), ((21139/200000),(818837/1000000)), ((606061/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((209057/500000),(387611/500000)), ((212863/1000000),(1797/3125)), ((1083/4000),(18121/20000)), ((466719/1000000),(440911/500000)), ((828413/1000000),(1)), ((119863/1000000),(108351/200000))]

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
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (1,3,7) false,
   Bracket.fact (2,4,7) true, Bracket.fact (2,4,8) false, Bracket.fact (3,5,8) true,
   Bracket.fact (0,7,9) false, Bracket.fact (4,8,9) true, Bracket.fact (5,7,9) true,
   Bracket.fact (5,8,9) true, Bracket.fact (3,5,7) true, Bracket.fact (1,8,9) false,
   Bracket.fact (1,3,8) true, Bracket.fact (0,2,8) true, Bracket.fact (1,7,9) false,
   Bracket.fact (0,2,7) true, Bracket.fact (4,7,9) true, Bracket.fact (0,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,7,9),false,(331645893/1000000000)⟩, ⟨areaIndex (2,5,9),false,(76762487699/100000000000)⟩, ⟨areaIndex (2,3,5),false,(476419943/500000000)⟩,
   ⟨areaIndex (1,5,9),false,(38062631789/40000000000)⟩, ⟨areaIndex (1,4,9),false,(178861/200000)⟩, ⟨areaIndex (1,2,9),false,(42033795291/100000000000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,5,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩,
   ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,1,2),false,(15711998441/31250000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(279/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,9),true,(279/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,9),true,(347/500)⟩, ⟨areaIndex (2,5,8),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,8),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (1,8,9),true,(279/1000)⟩,
   ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,5,9),true,(347/500)⟩,
   ⟨areaIndex (1,4,9),true,(347/500)⟩, ⟨areaIndex (1,3,8),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(606061/1000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (0,8,9),true,(279/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(347/500)⟩,
   ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,2,8),true,(279/1000)⟩,
   ⟨areaIndex (0,1,9),true,(99296067419/1000000000000)⟩, ⟨areaIndex (0,1,8),true,(93/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(21139/200000)⟩, ⟨areaIndex (0,1,3),true,(17125169761/100000000000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,7,9) false false
      [((-1),[8, 13]), ((1),[2, 13]), ((1),[9, 12]), ((-1),[2, 9])] (331645893/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (76762487699/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (476419943/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (38062631789/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,2,9) true false
      [((1),[2, 13]), ((-1),[1, 13])] (42033795291/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (1,2,3) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.1
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,2) true false
      [((-1),[0, 1]), ((1),[0, 2])] (15711998441/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (606061/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,9) true true
      [((-1),[1, 13]), ((1),[0, 1]), ((-1),[0, 12])] (99296067419/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (17125169761/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def terms0 : SignedPoly := [((-10137/20000),[]), ((-1),[(2,5,9)]), ((1),[(2,7,8)]), ((1),[(7,8,9)])]

def clause0 : Clause := [(terms0.index facts).getD []]

theorem clause0_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause0).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms0 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 9 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms0,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation1 : Relation := .fan (0,5,9) 7

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .fan (0,5,9) 8

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .fan (1,5,9) 8

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .fan (2,5,9) 8

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨2,3,5,8,9⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨2,5,7,8,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨5,2,3,4,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨5,2,3,8,9⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨7,0,2,8,9⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨7,1,2,8,9⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨7,2,4,5,9⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨8,0,2,5,9⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .plucker ⟨8,2,3,7,9⟩

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .plucker ⟨8,3,4,7,9⟩

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .plucker ⟨9,0,1,2,5⟩

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .plucker ⟨9,0,1,4,7⟩

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .plucker ⟨9,0,2,5,8⟩

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .plucker ⟨9,1,2,5,8⟩

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 0 7 2 5 8 9

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 1 3 0 5 7 9

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 1 3 2 5 7 8

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .six 1 3 2 7 8 9

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .six 1 7 2 5 8 9

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .six 2 7 0 5 8 9

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .six 2 7 1 3 5 8

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .six 2 7 1 5 8 9

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .six 7 8 0 1 4 9

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (0,2,7,8)

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .affine (0,5,8,9)

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .affine (0,7,8,9)

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .affine (1,2,5,9)

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .affine (1,2,7,8)

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .affine (1,7,8,9)

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .affine (2,4,5,7)

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .affine (2,5,7,8)

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .affine (2,5,8,9)

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .affine (3,4,7,8)

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .affine (3,5,7,8)

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .affine (5,7,8,9)

def clause39 : Clause := [(relation39.index facts false).getD []]

def terms40 : SignedPoly := [((1),[(0,5,9),(2,5,9)]), ((105741/100000),[(0,5,9)]), ((105741/100000),[(0,2,5)])]

def clause40 : Clause := [(terms40.index facts).getD []]

theorem clause40_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause40).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms40 ?_ (by decide +kernel)
  have hc := (pentagon_occupancy_of_signs S.domain hs 5 0 1 2 9 7 8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)).2
  norm_num [terms40,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms41 : SignedPoly := [((-1),[(2,7,9),(1,2,9)]), ((1023/1000),[(2,7,9)]), ((-1023/1000),[(1,7,9)])]

def clause41 : Clause := [(terms41.index facts).getD []]

theorem clause41_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause41).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms41 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 9) (b := 7) (c := 0) (d := 1) (e := 2) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms41,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms42 : SignedPoly := [((1),[(2,7,9),(0,7,9)]), ((1023/1000),[(2,7,9)]), ((1023/1000),[(0,2,9)])]

def clause42 : Clause := [(terms42.index facts).getD []]

theorem clause42_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause42).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms42 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 9) (b := 2) (c := 1) (d := 0) (e := 7) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms42,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms43 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause43 : Clause := [(terms43.index facts).getD []]

theorem clause43_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause43).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms43 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms43,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms44 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause44 : Clause := [(terms44.index facts).getD []]

theorem clause44_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause44).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms44 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms44,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms45 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause45 : Clause := [(terms45.index facts).getD []]

theorem clause45_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause45).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms45 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms45,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms46 : SignedPoly := [((-10137/20000),[]), ((-1),[(0,4,9)]), ((-1),[(0,7,8)]), ((-1),[(4,7,8)])]

def clause46 : Clause := [(terms46.index facts).getD []]

theorem clause46_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause46).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms46 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 9 4 0 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms46,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms47 : SignedPoly := [((-10137/20000),[]), ((-1),[(0,5,9)]), ((-1),[(0,7,8)]), ((-1),[(5,7,8)])]

def clause47 : Clause := [(terms47.index facts).getD []]

theorem clause47_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause47).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms47 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 9 5 0 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms47,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms48 : SignedPoly := [((-10137/20000),[]), ((-1),[(1,5,9)]), ((-1),[(1,7,8)]), ((-1),[(5,7,8)])]

def clause48 : Clause := [(terms48.index facts).getD []]

theorem clause48_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause48).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms48 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 9 5 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms48,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation49 : Relation := .fan (0,2,8) 7

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .fan (0,8,9) 7

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .fan (1,2,8) 7

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .fan (1,8,9) 7

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .fan (3,4,7) 8

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .fan (4,7,9) 8

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .fan (5,7,9) 8

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .plucker ⟨0,5,7,8,9⟩

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .plucker ⟨5,1,2,8,9⟩

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .plucker ⟨7,0,1,5,8⟩

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .plucker ⟨7,0,1,5,9⟩

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .plucker ⟨7,1,4,8,9⟩

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .plucker ⟨8,0,1,3,7⟩

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .plucker ⟨8,0,4,7,9⟩

def clause63 : Clause := [(relation63.index facts false).getD []]

def relation64 : Relation := .plucker ⟨8,1,2,5,7⟩

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .plucker ⟨8,1,2,5,9⟩

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .plucker ⟨9,0,4,5,8⟩

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .six 0 8 1 3 4 7

def clause67 : Clause := [(relation67.index facts false).getD []]

def relation68 : Relation := .six 1 3 0 5 7 8

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .six 2 7 4 5 8 9

def clause69 : Clause := [(relation69.index facts false).getD []]

def relation70 : Relation := .six 5 8 1 3 4 9

def clause70 : Clause := [(relation70.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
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
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   clause40_holds S hs,
   clause41_holds S hs,
   clause42_holds S hs,
   clause43_holds S hs,
   clause44_holds S hs,
   clause45_holds S hs,
   clause46_holds S hs,
   clause47_holds S hs,
   clause48_holds S hs,
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[1, 23],⟨areaIndex (7,8,9),false,(6711/40000)⟩⟩, .regular ⟨.polynomial 1,[8, 43, 14],⟨areaIndex (0,5,7),false,(508137/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[9, 43, 14],⟨areaIndex (0,5,8),false,(508137/1000000)⟩⟩, .regular ⟨.polynomial 3,[6, 35, 15],⟨areaIndex (1,5,8),false,(289783/500000)⟩⟩,
   .regular ⟨.polynomial 4,[5, 26, 16],⟨areaIndex (2,5,8),false,(4653/8000)⟩⟩, .regular ⟨.polynomial 4,[6, 30, 17],⟨areaIndex (2,8,9),false,(633/1600)⟩⟩,
   .regular ⟨.polynomial 5,[36, 30, 35, 31, 8],⟨areaIndex (2,8,9),true,(94967/1000000)⟩⟩, .regular ⟨.polynomial 6,[33, 0, 31, 30, 2],⟨areaIndex (2,7,9),true,(126153/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[36, 27, 32, 29, 10],⟨areaIndex (4,5,9),true,(94967/1000000)⟩⟩, .regular ⟨.polynomial 8,[40, 21, 34, 28, 10],⟨areaIndex (3,5,8),true,(117881/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[53, 2, 52, 33, 9],⟨areaIndex (0,2,7),true,(121479/1000000)⟩⟩, .regular ⟨.polynomial 10,[45, 3, 44, 34, 10],⟨areaIndex (1,2,7),true,(121479/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(121479/1000000)⟩, ⟨areaIndex (0,2,7),true,(121479/1000000)⟩, ⟨areaIndex (3,5,8),true,(117881/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(94967/1000000)⟩, ⟨areaIndex (2,7,9),true,(126153/1000000)⟩, ⟨areaIndex (2,8,9),true,(94967/1000000)⟩,
   ⟨areaIndex (2,8,9),false,(633/1600)⟩, ⟨areaIndex (2,5,8),false,(4653/8000)⟩, ⟨areaIndex (1,5,8),false,(289783/500000)⟩,
   ⟨areaIndex (0,5,8),false,(508137/1000000)⟩, ⟨areaIndex (0,5,7),false,(508137/1000000)⟩, ⟨areaIndex (7,8,9),false,(6711/40000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[39, 25, 38, 27, 12],⟨areaIndex (4,5,7),true,(78237/500000)⟩⟩, .regular ⟨.polynomial 12,[60, 25, 54, 38, 10],⟨areaIndex (2,8,9),true,(51063/250000)⟩⟩,
   .regular ⟨.polynomial 13,[37, 31, 0, 32, 13],⟨areaIndex (2,3,8),true,(16477/100000)⟩⟩, .regular ⟨.polynomial 14,[33, 29, 32, 31, 14],⟨areaIndex (3,4,8),true,(51551/500000)⟩⟩,
   .regular ⟨.polynomial 15,[64, 40, 60, 56, 19],⟨areaIndex (0,2,9),true,(70123/500000)⟩⟩, .regular ⟨.polynomial 16,[65, 32, 59, 53, 25],⟨areaIndex (1,7,9),true,(13101/125000)⟩⟩,
   .regular ⟨.polynomial 17,[1, 30, 59, 42, 25],⟨areaIndex (2,8,9),true,(117407/500000)⟩⟩, .regular ⟨.polynomial 18,[22, 13, 59, 31, 43],⟨areaIndex (1,8,9),false,(66249/125000)⟩⟩,
   .regular ⟨.polynomial 19,[45, 62, 32, 9, 44, 63, 14],⟨areaIndex (0,5,7),true,(804/3125)⟩⟩, .regular ⟨.polynomial 20,[34, 74, 63, 60, 65, 59, 19],⟨areaIndex (1,3,9),true,(331967/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[48, 59, 45, 61, 47, 60, 28],⟨areaIndex (5,7,8),true,(26213/200000)⟩⟩, .regular ⟨.polynomial 22,[46, 1, 4, 61, 15, 60, 22],⟨areaIndex (1,2,3),true,(192051/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(192051/500000)⟩, ⟨areaIndex (5,7,8),true,(26213/200000)⟩, ⟨areaIndex (1,3,9),true,(331967/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(804/3125)⟩, ⟨areaIndex (1,8,9),false,(66249/125000)⟩, ⟨areaIndex (2,8,9),true,(117407/500000)⟩,
   ⟨areaIndex (1,7,9),true,(13101/125000)⟩, ⟨areaIndex (0,2,9),true,(70123/500000)⟩, ⟨areaIndex (3,4,8),true,(51551/500000)⟩,
   ⟨areaIndex (2,3,8),true,(16477/100000)⟩, ⟨areaIndex (2,8,9),true,(51063/250000)⟩, ⟨areaIndex (4,5,7),true,(78237/500000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[49, 6, 36, 12, 48, 58, 18],⟨areaIndex (1,5,7),true,(265607/1000000)⟩⟩, .regular ⟨.polynomial 24,[37, 14, 66, 51, 69, 48, 25],⟨areaIndex (0,5,8),true,(306913/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[38, 15, 67, 52, 70, 49, 23],⟨areaIndex (2,7,9),true,(200313/1000000)⟩⟩, .regular ⟨.polynomial 25,[66, 50, 17, 15, 64, 53, 23],⟨areaIndex (2,3,7),true,(136883/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[40, 16, 60, 54, 63, 51, 28],⟨areaIndex (1,5,8),true,(306913/1000000)⟩⟩, .regular ⟨.polynomial 27,[81, 40, 74, 63, 77, 45, 33],⟨areaIndex (0,7,8),true,(93487/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[19, 0, 53],⟨areaIndex (0,2,8),true,(153983/500000)⟩⟩, .regular ⟨.polynomial 29,[5, 38, 43],⟨areaIndex (0,8,9),false,(15007/31250)⟩⟩,
   .regular ⟨.polynomial 30,[2, 74, 43],⟨areaIndex (0,8,9),true,(279487/1000000)⟩⟩, .regular ⟨.polynomial 30,[3, 1, 44],⟨areaIndex (0,7,9),false,(293737/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[39, 37, 58],⟨areaIndex (1,2,5),false,(42369/62500)⟩⟩, .regular ⟨.polynomial 32,[23, 69, 58],⟨areaIndex (1,2,8),true,(307479/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(307479/1000000)⟩, ⟨areaIndex (1,2,5),false,(42369/62500)⟩, ⟨areaIndex (0,7,9),false,(293737/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(279487/1000000)⟩, ⟨areaIndex (0,8,9),false,(15007/31250)⟩, ⟨areaIndex (0,2,8),true,(153983/500000)⟩,
   ⟨areaIndex (0,7,8),true,(93487/1000000)⟩, ⟨areaIndex (1,5,8),true,(306913/1000000)⟩, ⟨areaIndex (2,3,7),true,(136883/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(200313/1000000)⟩, ⟨areaIndex (0,5,8),true,(306913/1000000)⟩, ⟨areaIndex (1,5,7),true,(265607/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 33,[70, 18, 47],⟨areaIndex (1,8,9),true,(36351/125000)⟩⟩, .regular ⟨.polynomial 34,[64, 63, 24],⟨areaIndex (2,4,5),true,(171237/500000)⟩⟩,
   .regular ⟨.polynomial 35,[64, 61, 15],⟨areaIndex (2,5,8),true,(63413/200000)⟩⟩, .regular ⟨.polynomial 36,[0, 40, 51],⟨areaIndex (2,8,9),false,(8939/25000)⟩⟩,
   .regular ⟨.polynomial 37,[24, 58, 56],⟨areaIndex (3,4,7),true,(144551/500000)⟩⟩, .regular ⟨.polynomial 38,[31, 59, 18],⟨areaIndex (3,5,7),true,(170973/500000)⟩⟩,
   .regular ⟨.polynomial 39,[19, 54, 53],⟨areaIndex (5,7,9),true,(63413/200000)⟩⟩, .support 40 ⟨areaIndex (0,5,9), areaIndex (2,5,9), areaIndex (0,2,5), (105741/100000)⟩ [87, 44] ⟨areaIndex (0,2,5),true,(190191/1000000)⟩,
   .support 41 ⟨areaIndex (2,7,9), areaIndex (1,2,9), areaIndex (1,7,9), (1023/1000)⟩ [17, 49] ⟨areaIndex (1,7,9),true,(59003/500000)⟩, .support 42 ⟨areaIndex (2,7,9), areaIndex (0,7,9), areaIndex (0,2,9), (1023/1000)⟩ [18, 11] ⟨areaIndex (0,2,9),true,(35699/250000)⟩,
   .regular ⟨.polynomial 43,[22],⟨areaIndex (1,2,5),true,(192051/500000)⟩⟩, .regular ⟨.polynomial 43,[12],⟨areaIndex (1,2,3),false,(42369/62500)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,2,3),false,(42369/62500)⟩, ⟨areaIndex (1,2,5),true,(192051/500000)⟩, ⟨areaIndex (0,2,9),true,(35699/250000)⟩,
   ⟨areaIndex (1,7,9),true,(59003/500000)⟩, ⟨areaIndex (0,2,5),true,(190191/1000000)⟩, ⟨areaIndex (5,7,9),true,(63413/200000)⟩,
   ⟨areaIndex (3,5,7),true,(170973/500000)⟩, ⟨areaIndex (3,4,7),true,(144551/500000)⟩, ⟨areaIndex (2,8,9),false,(8939/25000)⟩,
   ⟨areaIndex (2,5,8),true,(63413/200000)⟩, ⟨areaIndex (2,4,5),true,(171237/500000)⟩, ⟨areaIndex (1,8,9),true,(36351/125000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 44,[69],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 45,[11],⟨areaIndex (2,3,4),false,(328763/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[59, 40, 24, 96, 100, 88, 25],⟨areaIndex (1,7,8),true,(55619/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,0,5, false⟩,[58, 8, 93, 30, 58],⟨areaIndex (0,5,7),false,(58759/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,1,2, true⟩,[59, 64, 19, 26, 62, 17, 57],⟨areaIndex (1,2,8),false,(35599/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,2,9, false⟩,[60, 65, 20, 27, 7, 77],⟨areaIndex (2,8,9),true,(235467/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,4,9, true⟩,[61, 66, 21, 28, 99, 45],⟨areaIndex (4,8,9),true,(1617/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[23, 66, 97, 25, 109, 19, 95],⟨areaIndex (1,2,7),true,(26907/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[8, 28, 94, 0, 105, 25, 102],⟨areaIndex (0,7,8),true,(12249/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,8,9, true⟩,[4, 80, 6, 1, 20, 3],⟨areaIndex (7,8,9),true,(23367/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 8,2,5, false⟩,[61, 70, 21, 29, 11, 59],⟨areaIndex (2,5,8),false,(420469/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,2,9, true⟩,[39, 1, 14, 8, 64, 19],⟨areaIndex (2,7,9),false,(318137/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,7,9),false,(318137/1000000)⟩, ⟨areaIndex (2,5,8),false,(420469/1000000)⟩, ⟨areaIndex (7,8,9),true,(23367/250000)⟩,
   ⟨areaIndex (0,7,8),true,(12249/100000)⟩, ⟨areaIndex (1,2,7),true,(26907/200000)⟩, ⟨areaIndex (4,8,9),true,(1617/15625)⟩,
   ⟨areaIndex (2,8,9),true,(235467/1000000)⟩, ⟨areaIndex (1,2,8),false,(35599/62500)⟩, ⟨areaIndex (0,5,7),false,(58759/125000)⟩,
   ⟨areaIndex (1,7,8),true,(55619/500000)⟩, ⟨areaIndex (2,3,4),false,(328763/500000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[11, 18, 86, 32, 114, 113, 111],⟨areaIndex (0,1,7),true,(101023/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[12, 51, 22, 46, 115, 114, 112],⟨areaIndex (0,1,8),true,(60177/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[3, 39, 85, 88, 15, 26],⟨areaIndex (1,2,7),true,(38241/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,9, false⟩,[4, 40, 86, 89, 87, 9],⟨areaIndex (2,7,9),true,(10279/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,5,9, false⟩,[65, 21, 0, 90, 65],⟨areaIndex (5,7,9),false,(93809/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,0,5, true⟩,[66, 77, 11, 26, 21, 109],⟨areaIndex (0,5,8),true,(4839/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,0,7, true⟩,[67, 78, 12, 27, 55, 14, 108],⟨areaIndex (0,7,8),false,(165829/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,0,9, true⟩,[68, 79, 13, 28, 21, 74],⟨areaIndex (0,8,9),false,(98167/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,1,2, true⟩,[69, 80, 14, 29, 33, 73],⟨areaIndex (1,2,8),false,(122347/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,1,9, true⟩,[70, 81, 15, 30, 109, 72],⟨areaIndex (1,8,9),false,(431973/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,7,9), 8,3,4, false⟩,[5, 12, 82, 47, 91, 29, 90],⟨areaIndex (3,4,8),true,(65941/500000)⟩⟩, .regular ⟨.polynomial 46,[14, 87],⟨areaIndex (0,4,9),true,(36117/50000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(36117/50000)⟩, ⟨areaIndex (3,4,8),true,(65941/500000)⟩, ⟨areaIndex (1,8,9),false,(431973/1000000)⟩,
   ⟨areaIndex (1,2,8),false,(122347/250000)⟩, ⟨areaIndex (0,8,9),false,(98167/250000)⟩, ⟨areaIndex (0,7,8),false,(165829/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(4839/15625)⟩, ⟨areaIndex (5,7,9),false,(93809/200000)⟩, ⟨areaIndex (2,7,9),true,(10279/50000)⟩,
   ⟨areaIndex (1,2,7),true,(38241/250000)⟩, ⟨areaIndex (0,1,8),true,(60177/500000)⟩, ⟨areaIndex (0,1,7),true,(101023/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 47,[15, 49],⟨areaIndex (0,5,9),true,(152081/200000)⟩⟩, .regular ⟨.polynomial 48,[22, 50],⟨areaIndex (1,5,9),true,(749153/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[63, 17, 97],⟨areaIndex (0,2,8),true,(336969/1000000)⟩⟩, .regular ⟨.polynomial 50,[18, 117, 17],⟨areaIndex (0,8,9),true,(154479/500000)⟩⟩,
   .regular ⟨.polynomial 51,[13, 25, 99],⟨areaIndex (1,2,8),true,(178601/500000)⟩⟩, .regular ⟨.polynomial 52,[26, 32, 19],⟨areaIndex (1,8,9),true,(40339/125000)⟩⟩,
   .regular ⟨.polynomial 53,[7, 96, 94],⟨areaIndex (3,4,7),true,(158941/500000)⟩⟩, .regular ⟨.polynomial 54,[95, 24, 21],⟨areaIndex (4,7,9),true,(72489/250000)⟩⟩,
   .regular ⟨.polynomial 55,[57, 92, 22],⟨areaIndex (5,7,9),true,(317533/1000000)⟩⟩, .regular ⟨.polynomial 56,[15, 123, 8, 24, 13],⟨areaIndex (0,5,7),true,(310551/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[113, 102, 111, 103, 32],⟨areaIndex (3,5,9),true,(6957/62500)⟩⟩, .regular ⟨.polynomial 58,[36, 95, 9, 44, 84],⟨areaIndex (1,5,8),true,(35597/100000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(35597/100000)⟩, ⟨areaIndex (3,5,9),true,(6957/62500)⟩, ⟨areaIndex (0,5,7),true,(310551/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(317533/1000000)⟩, ⟨areaIndex (4,7,9),true,(72489/250000)⟩, ⟨areaIndex (3,4,7),true,(158941/500000)⟩,
   ⟨areaIndex (1,8,9),true,(40339/125000)⟩, ⟨areaIndex (1,2,8),true,(178601/500000)⟩, ⟨areaIndex (0,8,9),true,(154479/500000)⟩,
   ⟨areaIndex (0,2,8),true,(336969/1000000)⟩, ⟨areaIndex (1,5,9),true,(749153/1000000)⟩, ⟨areaIndex (0,5,9),true,(152081/200000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 7,[46, 1, 108, 105, 35],⟨areaIndex (4,5,9),true,(11319/100000)⟩⟩, .regular ⟨.polynomial 59,[24, 62, 3, 34, 18],⟨areaIndex (1,5,7),true,(144081/500000)⟩⟩,
   .regular ⟨.polynomial 60,[25, 5, 128, 0, 34],⟨areaIndex (1,7,9),true,(125251/1000000)⟩⟩, .regular ⟨.polynomial 9,[30, 23, 129, 110, 86],⟨areaIndex (0,2,7),true,(100821/500000)⟩⟩,
   .regular ⟨.polynomial 10,[37, 24, 1, 111, 87],⟨areaIndex (1,2,7),true,(205731/1000000)⟩⟩, .regular ⟨.polynomial 61,[38, 9, 2, 105, 88],⟨areaIndex (1,4,7),true,(130837/500000)⟩⟩,
   .regular ⟨.polynomial 62,[28, 108, 136, 39, 23],⟨areaIndex (1,3,8),true,(129881/1000000)⟩⟩, .regular ⟨.polynomial 12,[16, 103, 15, 52, 51],⟨areaIndex (0,5,8),true,(361611/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[35, 37, 16, 108, 91],⟨areaIndex (0,4,8),true,(123407/500000)⟩⟩, .regular ⟨.polynomial 64,[9, 116, 42, 54, 24],⟨areaIndex (5,7,8),true,(27943/200000)⟩⟩,
   .regular ⟨.polynomial 65,[17, 106, 16, 55, 54],⟨areaIndex (1,5,8),true,(37907/100000)⟩⟩, .regular ⟨.polynomial 66,[23, 107, 19, 10, 102],⟨areaIndex (4,8,9),true,(116059/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(116059/1000000)⟩, ⟨areaIndex (1,5,8),true,(37907/100000)⟩, ⟨areaIndex (5,7,8),true,(27943/200000)⟩,
   ⟨areaIndex (0,4,8),true,(123407/500000)⟩, ⟨areaIndex (0,5,8),true,(361611/1000000)⟩, ⟨areaIndex (1,3,8),true,(129881/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(130837/500000)⟩, ⟨areaIndex (1,2,7),true,(205731/1000000)⟩, ⟨areaIndex (0,2,7),true,(100821/500000)⟩,
   ⟨areaIndex (1,7,9),true,(125251/1000000)⟩, ⟨areaIndex (1,5,7),true,(144081/500000)⟩, ⟨areaIndex (4,5,9),true,(11319/100000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 19,[57, 138, 108, 8, 120, 39, 44],⟨areaIndex (2,8,9),true,(141731/500000)⟩⟩, .regular ⟨.polynomial 19,[58, 139, 109, 9, 121, 40, 57],⟨areaIndex (0,5,7),true,(186329/500000)⟩⟩,
   .regular ⟨.polynomial 67,[19, 36, 8, 144, 136, 5, 31],⟨areaIndex (1,3,4),true,(515879/1000000)⟩⟩, .regular ⟨.polynomial 68,[1, 8, 5, 152, 7, 137, 32],⟨areaIndex (1,3,5),true,(159739/250000)⟩⟩,
   .regular ⟨.polynomial 20,[19, 153, 142, 0, 27, 138, 48],⟨areaIndex (1,3,9),true,(98133/250000)⟩⟩, .regular ⟨.polynomial 21,[127, 10, 124, 1, 62, 139, 53],⟨areaIndex (5,7,8),true,(37243/250000)⟩⟩,
   .regular ⟨.polynomial 22,[125, 1, 5, 140, 38, 11, 54],⟨areaIndex (7,8,9),true,(1057/8000)⟩⟩, .regular ⟨.polynomial 23,[64, 16, 115, 14, 127, 52, 63],⟨areaIndex (1,5,7),true,(380481/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[116, 16, 28, 130, 31, 127, 44],⟨areaIndex (0,5,8),true,(92887/250000)⟩⟩, .regular ⟨.polynomial 69,[117, 132, 9, 131, 20, 128, 45],⟨areaIndex (4,5,8),true,(47101/500000)⟩⟩,
   .regular ⟨.polynomial 70,[7, 118, 126, 11, 5, 0, 110],⟨areaIndex (3,5,8),true,(67207/500000)⟩⟩, .regular ⟨.polynomial 39,[5, 119, 4],⟨areaIndex (5,7,9),true,(374097/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(374097/1000000)⟩, ⟨areaIndex (3,5,8),true,(67207/500000)⟩, ⟨areaIndex (4,5,8),true,(47101/500000)⟩,
   ⟨areaIndex (0,5,8),true,(92887/250000)⟩, ⟨areaIndex (1,5,7),true,(380481/1000000)⟩, ⟨areaIndex (7,8,9),true,(1057/8000)⟩,
   ⟨areaIndex (5,7,8),true,(37243/250000)⟩, ⟨areaIndex (1,3,9),true,(98133/250000)⟩, ⟨areaIndex (1,3,5),true,(159739/250000)⟩,
   ⟨areaIndex (1,3,4),true,(515879/1000000)⟩, ⟨areaIndex (0,5,7),true,(186329/500000)⟩, ⟨areaIndex (2,8,9),true,(141731/500000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[117, 1, 3, 154, 47, 146, 4],⟨areaIndex (1,7,8),true,(62301/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,1,8, false⟩,[116, 1, 151, 11, 47, 14, 39],⟨areaIndex (1,7,8),false,(111511/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,7,8),false,(111511/1000000)⟩, ⟨areaIndex (1,7,8),true,(62301/500000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

theorem excluded (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : False := by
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
  exact false_of_endpoints (l := 1) (u := 0)
    (index := areaIndex (1,7,8)) (low := (62301/500000))
    (high := (111511/1000000)) hb10
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmpmpmpppStage0
