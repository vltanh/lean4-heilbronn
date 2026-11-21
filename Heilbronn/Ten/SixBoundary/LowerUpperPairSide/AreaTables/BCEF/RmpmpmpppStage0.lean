module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_EF/rmpmpmppp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmpmpppStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(7689/10000)), ((21139/200000),(201211/500000)), ((226167/500000),(881577/1000000)), ((606061/1000000),(907/1000)), ((21139/200000),(881577/1000000)), ((606061/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((20401/62500),(788577/1000000)), ((119863/1000000),(117717/200000)), ((117341/500000),(907/1000)), ((370533/1000000),(907/1000)), ((125449/200000),(1)), ((119863/1000000),(737189/1000000))]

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
   Bracket.fact (0,7,9) true, Bracket.fact (1,7,9) true, Bracket.fact (3,5,7) true,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (4,7,9) true,
   Bracket.fact (0,2,8) true, Bracket.fact (0,2,7) true, Bracket.fact (5,7,9) true,
   Bracket.fact (0,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(440560824563/500000000000)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (2,3,5),false,(478966469/500000000)⟩,
   ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,2,9),false,(285985837849/500000000000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩,
   ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,2,9),false,(347/500)⟩, ⟨areaIndex (0,2,3),false,(8906457837/10000000000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,8),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,3,8),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(606061/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(279/1000)⟩, ⟨areaIndex (1,2,8),true,(279/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,8,9),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩,
   ⟨areaIndex (0,3,4),true,(279/1000)⟩, ⟨areaIndex (0,2,8),true,(279/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩,
   ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(279/1000)⟩, ⟨areaIndex (0,2,3),true,(84946721533/250000000000)⟩,
   ⟨areaIndex (0,1,8),true,(93/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(21139/200000)⟩, ⟨areaIndex (0,1,3),true,(17125169761/100000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (440560824563/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (478966469/500000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,2,9) true false
      [((1),[2, 13]), ((-1),[1, 13])] (285985837849/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (1,2,3) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.1
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (8906457837/10000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (606061/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (84946721533/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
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

def relation0 : Relation := .plucker ⟨2,0,1,3,5⟩

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨3,0,2,5,8⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .six 1 3 0 2 4 7

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .six 1 3 2 4 5 7

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .six 1 3 2 5 7 8

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .six 1 7 0 2 3 5

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .six 1 7 2 3 5 9

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .six 3 5 1 2 4 8

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .affine (0,2,4,7)

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .affine (1,2,3,7)

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .affine (1,3,4,8)

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .affine (2,3,4,8)

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (2,4,5,7)

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (2,5,7,8)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (3,5,7,8)

def clause16 : Clause := [(relation16.index facts true).getD []]

def terms17 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause17 : Clause := [(terms17.index facts).getD []]

theorem clause17_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause17).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms17 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms17,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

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

def terms20 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause20 : Clause := [(terms20.index facts).getD []]

theorem clause20_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause20).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms20 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms20,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation21 : Relation := .fan (0,2,4) 7

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .fan (0,2,8) 7

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .fan (0,3,5) 8

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .fan (2,3,4) 8

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .fan (3,5,7) 8

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .plucker ⟨3,1,5,7,9⟩

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .plucker ⟨3,2,5,7,8⟩

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .plucker ⟨5,1,2,3,7⟩

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .six 2 4 0 3 5 8

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .six 2 5 1 3 7 9

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .six 3 5 0 2 4 8

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .six 4 8 1 3 5 7

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .affine (0,3,4,8)

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .affine (0,3,5,8)

def clause35 : Clause := [(relation35.index facts true).getD []]

def terms36 : SignedPoly := [((1),[(0,2,8),(0,2,9)]), ((-1023/1000),[(0,2,8)]), ((-1023/1000),[(0,8,9)])]

def clause36 : Clause := [(terms36.index facts).getD []]

theorem clause36_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause36).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms36 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 0) (b := 8) (c := 3) (d := 9) (e := 2) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms36,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation37 : Relation := .fan (1,2,3) 7

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .fan (3,4,7) 8

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .six 2 5 1 3 4 7

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .six 4 8 1 2 3 5

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .affine (1,2,4,7)

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .fan (1,2,4) 7

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .plucker ⟨2,1,4,5,7⟩

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .affine (1,2,7,8)

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .affine (1,2,7,9)

def clause45 : Clause := [(relation45.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   clause17_holds S hs,
   clause18_holds S hs,
   clause19_holds S hs,
   clause20_holds S hs,
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   clause36_holds S hs,
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[53, 27, 45, 37, 8],⟨areaIndex (1,2,5),true,(101599/1000000)⟩⟩, .regular ⟨.polynomial 1,[29, 23, 28, 25, 2],⟨areaIndex (2,3,7),true,(25661/250000)⟩⟩,
   .regular ⟨.polynomial 2,[49, 17, 42, 29, 8],⟨areaIndex (2,3,8),true,(21847/200000)⟩⟩, .regular ⟨.polynomial 3,[53, 30, 44, 2, 6],⟨areaIndex (0,2,5),true,(9381/100000)⟩⟩,
   .regular ⟨.polynomial 4,[50, 35, 28, 56, 48, 37, 9],⟨areaIndex (0,4,7),true,(97723/1000000)⟩⟩, .regular ⟨.polynomial 5,[30, 36, 27, 38, 29, 37, 10],⟨areaIndex (4,5,7),true,(15599/100000)⟩⟩,
   .regular ⟨.polynomial 6,[28, 36, 26, 38, 27, 37, 11],⟨areaIndex (5,7,8),true,(26213/200000)⟩⟩, .regular ⟨.polynomial 7,[34, 56, 48, 42, 3, 38, 15],⟨areaIndex (1,5,7),true,(55697/500000)⟩⟩,
   .regular ⟨.polynomial 8,[35, 37, 22, 43, 34, 0, 8],⟨areaIndex (1,3,7),true,(94823/1000000)⟩⟩, .regular ⟨.polynomial 9,[45, 24, 32, 41, 43, 27, 11],⟨areaIndex (1,4,8),true,(113011/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[54, 5, 34],⟨areaIndex (0,2,4),true,(283723/1000000)⟩⟩, .regular ⟨.polynomial 11,[46, 2, 9],⟨areaIndex (1,2,3),true,(290467/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(290467/1000000)⟩, ⟨areaIndex (0,2,4),true,(283723/1000000)⟩, ⟨areaIndex (1,4,8),true,(113011/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(94823/1000000)⟩, ⟨areaIndex (1,5,7),true,(55697/500000)⟩, ⟨areaIndex (5,7,8),true,(26213/200000)⟩,
   ⟨areaIndex (4,5,7),true,(15599/100000)⟩, ⟨areaIndex (0,4,7),true,(97723/1000000)⟩, ⟨areaIndex (0,2,5),true,(9381/100000)⟩,
   ⟨areaIndex (2,3,8),true,(21847/200000)⟩, ⟨areaIndex (2,3,7),true,(25661/250000)⟩, ⟨areaIndex (1,2,5),true,(101599/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[42, 2, 29],⟨areaIndex (1,3,4),true,(299011/1000000)⟩⟩, .regular ⟨.polynomial 13,[10, 36, 30],⟨areaIndex (2,3,4),true,(59047/200000)⟩⟩,
   .regular ⟨.polynomial 14,[38, 36, 8],⟨areaIndex (2,4,5),true,(34199/100000)⟩⟩, .regular ⟨.polynomial 15,[37, 35, 8],⟨areaIndex (2,5,8),true,(63413/200000)⟩⟩,
   .regular ⟨.polynomial 16,[31, 29, 9],⟨areaIndex (3,5,7),true,(63413/200000)⟩⟩, .regular ⟨.polynomial 17,[5],⟨areaIndex (1,2,5),true,(290467/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[36],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 18,[46],⟨areaIndex (3,4,5),false,(153/500)⟩⟩,
   .regular ⟨.polynomial 19,[6],⟨areaIndex (2,4,5),false,(140953/200000)⟩⟩, .regular ⟨.polynomial 19,[6],⟨areaIndex (2,3,4),false,(65801/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[27, 20, 13, 57, 73, 11, 64],⟨areaIndex (0,4,7),true,(153243/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,5, true⟩,[28, 21, 14, 58, 73, 19, 64],⟨areaIndex (0,5,7),true,(23607/200000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(23607/200000)⟩, ⟨areaIndex (0,4,7),true,(153243/1000000)⟩, ⟨areaIndex (2,3,4),false,(65801/100000)⟩,
   ⟨areaIndex (2,4,5),false,(140953/200000)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (1,2,5),true,(290467/1000000)⟩, ⟨areaIndex (3,5,7),true,(63413/200000)⟩, ⟨areaIndex (2,5,8),true,(63413/200000)⟩,
   ⟨areaIndex (2,4,5),true,(34199/100000)⟩, ⟨areaIndex (2,3,4),true,(59047/200000)⟩, ⟨areaIndex (1,3,4),true,(299011/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,9), 7,0,8, true⟩,[28, 43, 53, 59, 72, 67, 62],⟨areaIndex (0,7,8),true,(61621/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[29, 44, 54, 60, 55, 22, 36],⟨areaIndex (3,7,8),true,(95639/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[7, 9, 48, 24, 79, 78, 76],⟨areaIndex (0,1,7),true,(101023/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[8, 42, 11, 24, 80, 79, 77],⟨areaIndex (0,1,8),true,(60177/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[7, 22, 50, 52, 14, 55],⟨areaIndex (2,3,7),true,(65269/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[8, 23, 51, 53, 7, 9],⟨areaIndex (3,4,7),false,(524729/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[9, 24, 52, 54, 11, 48],⟨areaIndex (3,5,7),false,(131071/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[1, 40, 5, 48, 72, 70, 7],⟨areaIndex (0,5,8),true,(65201/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[1, 25, 6, 47, 59, 3],⟨areaIndex (2,3,8),true,(119803/1000000)⟩⟩, .regular ⟨.polynomial 20,[53, 7],⟨areaIndex (2,3,5),true,(695489/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[78, 11, 58],⟨areaIndex (0,2,4),true,(339243/1000000)⟩⟩, .regular ⟨.polynomial 22,[79, 10, 55],⟨areaIndex (0,2,8),true,(154621/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(154621/500000)⟩, ⟨areaIndex (0,2,4),true,(339243/1000000)⟩, ⟨areaIndex (2,3,5),true,(695489/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(119803/1000000)⟩, ⟨areaIndex (0,5,8),true,(65201/500000)⟩, ⟨areaIndex (3,5,7),false,(131071/200000)⟩,
   ⟨areaIndex (3,4,7),false,(524729/1000000)⟩, ⟨areaIndex (2,3,7),true,(65269/500000)⟩, ⟨areaIndex (0,1,8),true,(60177/500000)⟩,
   ⟨areaIndex (0,1,7),true,(101023/1000000)⟩, ⟨areaIndex (3,7,8),true,(95639/1000000)⟩, ⟨areaIndex (0,7,8),true,(61621/500000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 23,[76, 4, 51],⟨areaIndex (0,3,5),true,(158201/500000)⟩⟩, .regular ⟨.polynomial 24,[4, 60, 54],⟨areaIndex (2,3,4),true,(305803/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[53, 12, 31],⟨areaIndex (3,5,7),true,(39963/125000)⟩⟩, .regular ⟨.polynomial 1,[1, 61, 5, 63, 18],⟨areaIndex (2,3,7),true,(132129/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[72, 52, 31, 54, 9],⟨areaIndex (1,3,9),true,(4973/50000)⟩⟩, .regular ⟨.polynomial 27,[7, 57, 67, 59, 19],⟨areaIndex (3,5,9),true,(111441/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[8, 16, 2, 57, 11],⟨areaIndex (2,3,8),true,(60123/500000)⟩⟩, .regular ⟨.polynomial 3,[93, 9, 6, 25, 46],⟨areaIndex (0,2,5),true,(158139/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[26, 5, 76, 66, 25],⟨areaIndex (1,5,7),true,(10283/62500)⟩⟩, .regular ⟨.polynomial 5,[30, 36, 67, 32, 69, 77, 50],⟨areaIndex (4,5,7),true,(168011/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[68, 76, 66, 78, 30, 37, 51],⟨areaIndex (5,7,8),true,(136999/1000000)⟩⟩, .regular ⟨.polynomial 30,[10, 70, 62, 12, 87, 32, 25],⟨areaIndex (0,5,8),true,(141/1000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(141/1000)⟩, ⟨areaIndex (5,7,8),true,(136999/1000000)⟩, ⟨areaIndex (4,5,7),true,(168011/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(10283/62500)⟩, ⟨areaIndex (0,2,5),true,(158139/1000000)⟩, ⟨areaIndex (2,3,8),true,(60123/500000)⟩,
   ⟨areaIndex (3,5,9),true,(111441/1000000)⟩, ⟨areaIndex (1,3,9),true,(4973/50000)⟩, ⟨areaIndex (2,3,7),true,(132129/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(39963/125000)⟩, ⟨areaIndex (2,3,4),true,(305803/1000000)⟩, ⟨areaIndex (0,3,5),true,(158201/500000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 31,[60, 30, 77, 14, 7, 70, 48],⟨areaIndex (1,3,7),true,(57281/500000)⟩⟩, .regular ⟨.polynomial 32,[14, 64, 72, 12, 13, 67, 30],⟨areaIndex (0,4,8),true,(19787/200000)⟩⟩,
   .regular ⟨.polynomial 33,[82, 59, 5, 67, 1, 60, 19],⟨areaIndex (1,4,8),true,(125609/1000000)⟩⟩, .regular ⟨.polynomial 34,[91, 1, 68],⟨areaIndex (0,3,4),true,(56987/200000)⟩⟩,
   .regular ⟨.polynomial 35,[92, 4, 67],⟨areaIndex (0,3,5),true,(327/1000)⟩⟩, .regular ⟨.polynomial 11,[88, 4, 13],⟨areaIndex (1,2,3),true,(339691/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[84, 3, 71],⟨areaIndex (1,3,4),true,(311609/1000000)⟩⟩, .regular ⟨.polynomial 13,[12, 78, 72],⟨areaIndex (2,3,4),true,(153123/500000)⟩⟩,
   .regular ⟨.polynomial 14,[80, 78, 10],⟨areaIndex (2,4,5),true,(354011/1000000)⟩⟩, .regular ⟨.polynomial 15,[79, 77, 10],⟨areaIndex (2,5,8),true,(322999/1000000)⟩⟩,
   .support 36 ⟨areaIndex (0,2,8), areaIndex (0,2,9), areaIndex (0,8,9), (1023/1000)⟩ [22, 65] ⟨areaIndex (0,8,9),true,(99453/1000000)⟩, .regular ⟨.polynomial 17,[5],⟨areaIndex (1,2,5),true,(339691/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(339691/1000000)⟩, ⟨areaIndex (0,8,9),true,(99453/1000000)⟩, ⟨areaIndex (2,5,8),true,(322999/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(354011/1000000)⟩, ⟨areaIndex (2,3,4),true,(153123/500000)⟩, ⟨areaIndex (1,3,4),true,(311609/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(339691/1000000)⟩, ⟨areaIndex (0,3,5),true,(327/1000)⟩, ⟨areaIndex (0,3,4),true,(56987/200000)⟩,
   ⟨areaIndex (1,4,8),true,(125609/1000000)⟩, ⟨areaIndex (0,4,8),true,(19787/200000)⟩, ⟨areaIndex (1,3,7),true,(57281/500000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 18,[26],⟨areaIndex (3,4,5),false,(304511/1000000)⟩⟩, .regular ⟨.polynomial 19,[5],⟨areaIndex (2,4,5),false,(346877/500000)⟩⟩,
   .regular ⟨.polynomial 19,[5],⟨areaIndex (2,3,4),false,(645989/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[68, 23, 14, 98, 114, 28, 11],⟨areaIndex (0,4,7),true,(168267/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,5, true⟩,[69, 24, 15, 99, 114, 20, 11],⟨areaIndex (0,5,7),true,(13511/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,0,8, true⟩,[69, 84, 94, 100, 37, 29, 6],⟨areaIndex (0,7,8),true,(68481/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[70, 85, 95, 101, 96, 23, 77],⟨areaIndex (3,7,8),true,(9743/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[48, 82, 9, 24, 120, 119, 117],⟨areaIndex (0,1,8),true,(60433/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[6, 22, 90, 92, 12, 34],⟨areaIndex (2,3,7),true,(26857/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[7, 23, 91, 93, 6, 8],⟨areaIndex (3,4,7),false,(32101/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[8, 24, 92, 94, 51, 88],⟨areaIndex (3,5,7),false,(651361/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[9, 25, 93, 95, 97, 87, 29],⟨areaIndex (3,7,9),true,(5967/62500)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(5967/62500)⟩, ⟨areaIndex (3,5,7),false,(651361/1000000)⟩, ⟨areaIndex (3,4,7),false,(32101/62500)⟩,
   ⟨areaIndex (2,3,7),true,(26857/200000)⟩, ⟨areaIndex (0,1,8),true,(60433/500000)⟩, ⟨areaIndex (3,7,8),true,(9743/100000)⟩,
   ⟨areaIndex (0,7,8),true,(68481/500000)⟩, ⟨areaIndex (0,5,7),true,(13511/100000)⟩, ⟨areaIndex (0,4,7),true,(168267/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(645989/1000000)⟩, ⟨areaIndex (2,4,5),false,(346877/500000)⟩, ⟨areaIndex (3,4,5),false,(304511/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[2, 81, 5, 89, 19, 111, 7],⟨areaIndex (0,5,8),true,(71497/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[2, 26, 6, 88, 39, 4],⟨areaIndex (2,3,8),true,(123203/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[94, 7],⟨areaIndex (2,3,5),true,(2179/3125)⟩⟩, .regular ⟨.polynomial 21,[119, 11, 99],⟨areaIndex (0,2,4),true,(354267/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[120, 10, 96],⟨areaIndex (0,2,8),true,(161481/500000)⟩⟩, .regular ⟨.polynomial 23,[117, 4, 92],⟨areaIndex (0,3,5),true,(164497/500000)⟩⟩,
   .regular ⟨.polynomial 37,[113, 29, 9],⟨areaIndex (1,2,3),true,(341847/1000000)⟩⟩, .regular ⟨.polynomial 24,[5, 102, 96],⟨areaIndex (2,3,4),true,(309203/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[97, 13, 89],⟨areaIndex (3,4,7),true,(28343/100000)⟩⟩, .regular ⟨.polynomial 1,[1, 103, 6, 105, 19],⟨areaIndex (2,3,7),true,(67461/500000)⟩⟩,
   .regular ⟨.polynomial 26,[114, 10, 33, 40, 11],⟨areaIndex (1,3,9),true,(6777/62500)⟩⟩, .regular ⟨.polynomial 27,[8, 99, 109, 101, 20],⟨areaIndex (3,5,9),true,(28443/250000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(28443/250000)⟩, ⟨areaIndex (1,3,9),true,(6777/62500)⟩, ⟨areaIndex (2,3,7),true,(67461/500000)⟩,
   ⟨areaIndex (3,4,7),true,(28343/100000)⟩, ⟨areaIndex (2,3,4),true,(309203/1000000)⟩, ⟨areaIndex (1,2,3),true,(341847/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(164497/500000)⟩, ⟨areaIndex (0,2,8),true,(161481/500000)⟩, ⟨areaIndex (0,2,4),true,(354267/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(2179/3125)⟩, ⟨areaIndex (2,3,8),true,(123203/1000000)⟩, ⟨areaIndex (0,5,8),true,(71497/500000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 28,[9, 17, 2, 99, 13],⟨areaIndex (2,3,8),true,(61781/500000)⟩⟩, .regular ⟨.polynomial 5,[28, 36, 107, 30, 109, 117, 90],⟨areaIndex (4,5,7),true,(181411/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[108, 116, 106, 118, 28, 37, 91],⟨areaIndex (5,7,8),true,(146997/1000000)⟩⟩, .regular ⟨.polynomial 30,[9, 110, 102, 11, 127, 30, 24],⟨areaIndex (0,5,8),true,(149331/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[33, 110, 7, 28, 39, 31, 69],⟨areaIndex (1,4,7),true,(5713/31250)⟩⟩, .regular ⟨.polynomial 31,[17, 29, 118, 14, 6, 111, 89],⟨areaIndex (1,3,7),true,(121847/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[14, 105, 113, 12, 13, 108, 71],⟨areaIndex (0,4,8),true,(103173/1000000)⟩⟩, .regular ⟨.polynomial 40,[12, 101, 123, 114, 31, 108, 72],⟨areaIndex (1,4,8),true,(5281/40000)⟩⟩,
   .regular ⟨.polynomial 34,[132, 1, 109],⟨areaIndex (0,3,4),true,(289173/1000000)⟩⟩, .regular ⟨.polynomial 35,[133, 5, 108],⟨areaIndex (0,3,5),true,(335331/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[129, 4, 12],⟨areaIndex (1,2,3),true,(349769/1000000)⟩⟩, .regular ⟨.polynomial 41,[130, 6, 119],⟨areaIndex (1,2,4),true,(23051/62500)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(23051/62500)⟩, ⟨areaIndex (1,2,3),true,(349769/1000000)⟩, ⟨areaIndex (0,3,5),true,(335331/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(289173/1000000)⟩, ⟨areaIndex (1,4,8),true,(5281/40000)⟩, ⟨areaIndex (0,4,8),true,(103173/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(121847/1000000)⟩, ⟨areaIndex (1,4,7),true,(5713/31250)⟩, ⟨areaIndex (0,5,8),true,(149331/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(146997/1000000)⟩, ⟨areaIndex (4,5,7),true,(181411/1000000)⟩, ⟨areaIndex (2,3,8),true,(61781/500000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 12,[126, 4, 113],⟨areaIndex (1,3,4),true,(12721/40000)⟩⟩, .regular ⟨.polynomial 13,[12, 120, 114],⟨areaIndex (2,3,4),true,(154781/500000)⟩⟩,
   .regular ⟨.polynomial 14,[122, 120, 12],⟨areaIndex (2,4,5),true,(367411/1000000)⟩⟩, .regular ⟨.polynomial 15,[121, 119, 12],⟨areaIndex (2,5,8),true,(332997/1000000)⟩⟩,
   .support 36 ⟨areaIndex (0,2,8), areaIndex (0,2,9), areaIndex (0,8,9), (1023/1000)⟩ [23, 107] ⟨areaIndex (0,8,9),true,(20773/200000)⟩, .regular ⟨.polynomial 17,[6],⟨areaIndex (1,2,5),true,(349769/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[4],⟨areaIndex (2,4,5),false,(345219/500000)⟩⟩, .regular ⟨.polynomial 19,[4],⟨areaIndex (2,3,4),false,(632589/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[109, 22, 14, 139, 155, 28, 11],⟨areaIndex (0,4,7),true,(43481/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,0,8, true⟩,[109, 124, 134, 140, 37, 28, 4],⟨areaIndex (0,7,8),true,(142253/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[110, 125, 135, 141, 136, 21, 117],⟨areaIndex (3,7,8),true,(97969/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[88, 122, 7, 22, 160, 159, 157],⟨areaIndex (0,1,8),true,(121729/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(121729/1000000)⟩, ⟨areaIndex (3,7,8),true,(97969/1000000)⟩, ⟨areaIndex (0,7,8),true,(142253/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(43481/250000)⟩, ⟨areaIndex (2,3,4),false,(632589/1000000)⟩, ⟨areaIndex (2,4,5),false,(345219/500000)⟩,
   ⟨areaIndex (1,2,5),true,(349769/1000000)⟩, ⟨areaIndex (0,8,9),true,(20773/200000)⟩, ⟨areaIndex (2,5,8),true,(332997/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(367411/1000000)⟩, ⟨areaIndex (2,3,4),true,(154781/500000)⟩, ⟨areaIndex (1,3,4),true,(12721/40000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[5, 22, 130, 132, 12, 6],⟨areaIndex (1,2,7),true,(96791/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[6, 23, 131, 133, 11, 34],⟨areaIndex (2,3,7),true,(67809/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[7, 24, 132, 134, 91, 128],⟨areaIndex (3,5,7),false,(650133/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[8, 25, 133, 135, 137, 127, 27],⟨areaIndex (3,7,9),true,(95797/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[1, 25, 5, 127, 37, 2],⟨areaIndex (2,3,8),true,(124473/1000000)⟩⟩, .regular ⟨.polynomial 20,[133, 6],⟨areaIndex (2,3,5),true,(697819/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[158, 9, 138],⟨areaIndex (0,2,4),true,(89981/250000)⟩⟩, .regular ⟨.polynomial 22,[159, 9, 135],⟨areaIndex (0,2,8),true,(328253/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[7, 26, 6],⟨areaIndex (1,2,3),true,(22141/62500)⟩⟩, .regular ⟨.polynomial 42,[8, 28, 141],⟨areaIndex (1,2,4),true,(372607/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[5, 141, 135],⟨areaIndex (2,3,4),true,(310473/1000000)⟩⟩, .regular ⟨.polynomial 38,[136, 12, 128],⟨areaIndex (3,4,7),true,(283969/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(283969/1000000)⟩, ⟨areaIndex (2,3,4),true,(310473/1000000)⟩, ⟨areaIndex (1,2,4),true,(372607/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(22141/62500)⟩, ⟨areaIndex (0,2,8),true,(328253/1000000)⟩, ⟨areaIndex (0,2,4),true,(89981/250000)⟩,
   ⟨areaIndex (2,3,5),true,(697819/1000000)⟩, ⟨areaIndex (2,3,8),true,(124473/1000000)⟩, ⟨areaIndex (3,7,9),true,(95797/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(650133/1000000)⟩, ⟨areaIndex (2,3,7),true,(67809/500000)⟩, ⟨areaIndex (1,2,7),true,(96791/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 43,[2, 142, 18, 144, 17],⟨areaIndex (1,2,7),true,(97301/1000000)⟩⟩, .regular ⟨.polynomial 1,[2, 143, 7, 145, 18],⟨areaIndex (2,3,7),true,(67907/500000)⟩⟩,
   .regular ⟨.polynomial 26,[154, 10, 32, 38, 11],⟨areaIndex (1,3,9),true,(177/1600)⟩⟩, .regular ⟨.polynomial 27,[9, 139, 149, 141, 19],⟨areaIndex (3,5,9),true,(58131/500000)⟩⟩,
   .regular ⟨.polynomial 28,[10, 17, 2, 139, 13],⟨areaIndex (2,3,8),true,(62291/500000)⟩⟩, .regular ⟨.polynomial 5,[26, 35, 147, 28, 149, 157, 130],⟨areaIndex (4,5,7),true,(188339/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[148, 156, 146, 158, 26, 36, 131],⟨areaIndex (5,7,8),true,(152143/1000000)⟩⟩, .regular ⟨.polynomial 30,[33, 150, 142, 12, 167, 28, 23],⟨areaIndex (0,5,8),true,(156227/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[31, 150, 8, 26, 38, 29, 109],⟨areaIndex (1,4,7),true,(95737/500000)⟩⟩, .regular ⟨.polynomial 31,[17, 27, 158, 15, 6, 151, 129],⟨areaIndex (1,3,7),true,(30839/250000)⟩⟩,
   .regular ⟨.polynomial 32,[15, 145, 153, 36, 14, 148, 111],⟨areaIndex (0,4,8),true,(52473/500000)⟩⟩, .regular ⟨.polynomial 40,[14, 141, 163, 154, 29, 148, 112],⟨areaIndex (1,4,8),true,(13433/100000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(13433/100000)⟩, ⟨areaIndex (0,4,8),true,(52473/500000)⟩, ⟨areaIndex (1,3,7),true,(30839/250000)⟩,
   ⟨areaIndex (1,4,7),true,(95737/500000)⟩, ⟨areaIndex (0,5,8),true,(156227/1000000)⟩, ⟨areaIndex (5,7,8),true,(152143/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(188339/1000000)⟩, ⟨areaIndex (2,3,8),true,(62291/500000)⟩, ⟨areaIndex (3,5,9),true,(58131/500000)⟩,
   ⟨areaIndex (1,3,9),true,(177/1600)⟩, ⟨areaIndex (2,3,7),true,(67907/500000)⟩, ⟨areaIndex (1,2,7),true,(97301/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 34,[172, 1, 149],⟨areaIndex (0,3,4),true,(145473/500000)⟩⟩, .regular ⟨.polynomial 35,[173, 5, 148],⟨areaIndex (0,3,5),true,(342227/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[13, 4, 12],⟨areaIndex (1,2,3),true,(356471/1000000)⟩⟩, .regular ⟨.polynomial 41,[14, 6, 159],⟨areaIndex (1,2,4),true,(15271/40000)⟩⟩,
   .regular ⟨.polynomial 12,[166, 4, 153],⟨areaIndex (1,3,4),true,(32033/100000)⟩⟩, .regular ⟨.polynomial 13,[12, 160, 154],⟨areaIndex (2,3,4),true,(155291/500000)⟩⟩,
   .regular ⟨.polynomial 14,[162, 160, 12],⟨areaIndex (2,4,5),true,(374339/1000000)⟩⟩, .regular ⟨.polynomial 15,[161, 159, 12],⟨areaIndex (2,5,8),true,(338143/1000000)⟩⟩,
   .support 36 ⟨areaIndex (0,2,8), areaIndex (0,2,9), areaIndex (0,8,9), (1023/1000)⟩ [24, 147] ⟨areaIndex (0,8,9),true,(105567/1000000)⟩, .regular ⟨.polynomial 17,[6],⟨areaIndex (1,2,5),true,(356471/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[4],⟨areaIndex (2,4,5),false,(344709/500000)⟩⟩, .regular ⟨.polynomial 19,[4],⟨areaIndex (2,3,4),false,(625661/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(625661/1000000)⟩, ⟨areaIndex (2,4,5),false,(344709/500000)⟩, ⟨areaIndex (1,2,5),true,(356471/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(105567/1000000)⟩, ⟨areaIndex (2,5,8),true,(338143/1000000)⟩, ⟨areaIndex (2,4,5),true,(374339/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(155291/500000)⟩, ⟨areaIndex (1,3,4),true,(32033/100000)⟩, ⟨areaIndex (1,2,4),true,(15271/40000)⟩,
   ⟨areaIndex (1,2,3),true,(356471/1000000)⟩, ⟨areaIndex (0,3,5),true,(342227/1000000)⟩, ⟨areaIndex (0,3,4),true,(145473/500000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[149, 22, 14, 23, 195, 29, 11],⟨areaIndex (0,4,7),true,(22107/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,0,8, true⟩,[149, 164, 174, 24, 37, 29, 4],⟨areaIndex (0,7,8),true,(72201/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[150, 165, 175, 25, 176, 21, 157],⟨areaIndex (3,7,8),true,(19627/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[128, 162, 7, 22, 200, 199, 197],⟨areaIndex (0,1,8),true,(122173/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[5, 22, 170, 172, 12, 6],⟨areaIndex (1,2,7),true,(49793/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[6, 23, 171, 173, 11, 35],⟨areaIndex (2,3,7),true,(136029/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[7, 24, 172, 174, 131, 168],⟨areaIndex (3,5,7),false,(649753/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[8, 25, 173, 175, 177, 167, 27],⟨areaIndex (3,7,9),true,(96137/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[1, 25, 5, 167, 38, 2],⟨areaIndex (2,3,8),true,(1951/15625)⟩⟩, .regular ⟨.polynomial 20,[173, 6],⟨areaIndex (2,3,5),true,(139597/200000)⟩⟩,
   .regular ⟨.polynomial 21,[198, 9, 178],⟨areaIndex (0,2,4),true,(45357/125000)⟩⟩, .regular ⟨.polynomial 22,[199, 9, 175],⟨areaIndex (0,2,8),true,(165201/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(165201/500000)⟩, ⟨areaIndex (0,2,4),true,(45357/125000)⟩, ⟨areaIndex (2,3,5),true,(139597/200000)⟩,
   ⟨areaIndex (2,3,8),true,(1951/15625)⟩, ⟨areaIndex (3,7,9),true,(96137/1000000)⟩, ⟨areaIndex (3,5,7),false,(649753/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(136029/1000000)⟩, ⟨areaIndex (1,2,7),true,(49793/500000)⟩, ⟨areaIndex (0,1,8),true,(122173/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(19627/200000)⟩, ⟨areaIndex (0,7,8),true,(72201/500000)⟩, ⟨areaIndex (0,4,7),true,(22107/125000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 37,[7, 26, 6],⟨areaIndex (1,2,3),true,(358971/1000000)⟩⟩, .regular ⟨.polynomial 42,[8, 28, 181],⟨areaIndex (1,2,4),true,(19203/50000)⟩⟩,
   .regular ⟨.polynomial 24,[5, 181, 175],⟨areaIndex (2,3,4),true,(19429/62500)⟩⟩, .regular ⟨.polynomial 38,[176, 12, 168],⟨areaIndex (3,4,7),true,(56827/200000)⟩⟩,
   .regular ⟨.polynomial 43,[2, 182, 18, 184, 17],⟨areaIndex (1,2,7),true,(49947/500000)⟩⟩, .regular ⟨.polynomial 1,[2, 183, 7, 185, 18],⟨areaIndex (2,3,7),true,(13609/100000)⟩⟩,
   .regular ⟨.polynomial 26,[194, 10, 32, 38, 11],⟨areaIndex (1,3,9),true,(1746/15625)⟩⟩, .regular ⟨.polynomial 27,[9, 179, 189, 181, 19],⟨areaIndex (3,5,9),true,(58787/500000)⟩⟩,
   .regular ⟨.polynomial 28,[10, 17, 2, 179, 13],⟨areaIndex (2,3,8),true,(62449/500000)⟩⟩, .regular ⟨.polynomial 5,[26, 35, 187, 28, 189, 197, 170],⟨areaIndex (4,5,7),true,(190679/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[188, 196, 186, 198, 26, 36, 171],⟨areaIndex (5,7,8),true,(153781/1000000)⟩⟩, .regular ⟨.polynomial 30,[33, 190, 182, 12, 207, 28, 23],⟨areaIndex (0,5,8),true,(2507/15625)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(2507/15625)⟩, ⟨areaIndex (5,7,8),true,(153781/1000000)⟩, ⟨areaIndex (4,5,7),true,(190679/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(62449/500000)⟩, ⟨areaIndex (3,5,9),true,(58787/500000)⟩, ⟨areaIndex (1,3,9),true,(1746/15625)⟩,
   ⟨areaIndex (2,3,7),true,(13609/100000)⟩, ⟨areaIndex (1,2,7),true,(49947/500000)⟩, ⟨areaIndex (3,4,7),true,(56827/200000)⟩,
   ⟨areaIndex (2,3,4),true,(19429/62500)⟩, ⟨areaIndex (1,2,4),true,(19203/50000)⟩, ⟨areaIndex (1,2,3),true,(358971/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 39,[31, 190, 8, 26, 38, 29, 149],⟨areaIndex (1,4,7),true,(48857/250000)⟩⟩, .regular ⟨.polynomial 31,[17, 27, 198, 15, 6, 191, 169],⟨areaIndex (1,3,7),true,(62179/500000)⟩⟩,
   .regular ⟨.polynomial 32,[15, 185, 193, 36, 14, 188, 151],⟨areaIndex (0,4,8),true,(53087/500000)⟩⟩, .regular ⟨.polynomial 40,[14, 181, 203, 194, 29, 188, 152],⟨areaIndex (1,4,8),true,(135501/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[212, 1, 189],⟨areaIndex (0,3,4),true,(146087/500000)⟩⟩, .regular ⟨.polynomial 35,[213, 5, 188],⟨areaIndex (0,3,5),true,(21653/62500)⟩⟩,
   .regular ⟨.polynomial 11,[13, 4, 12],⟨areaIndex (1,2,3),true,(180171/500000)⟩⟩, .regular ⟨.polynomial 41,[14, 6, 199],⟨areaIndex (1,2,4),true,(194161/500000)⟩⟩,
   .regular ⟨.polynomial 12,[206, 4, 193],⟨areaIndex (1,3,4),true,(321501/1000000)⟩⟩, .regular ⟨.polynomial 13,[12, 200, 194],⟨areaIndex (2,3,4),true,(155449/500000)⟩⟩,
   .regular ⟨.polynomial 14,[202, 200, 12],⟨areaIndex (2,4,5),true,(376679/1000000)⟩⟩, .regular ⟨.polynomial 15,[201, 199, 12],⟨areaIndex (2,5,8),true,(339781/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(339781/1000000)⟩, ⟨areaIndex (2,4,5),true,(376679/1000000)⟩, ⟨areaIndex (2,3,4),true,(155449/500000)⟩,
   ⟨areaIndex (1,3,4),true,(321501/1000000)⟩, ⟨areaIndex (1,2,4),true,(194161/500000)⟩, ⟨areaIndex (1,2,3),true,(180171/500000)⟩,
   ⟨areaIndex (0,3,5),true,(21653/62500)⟩, ⟨areaIndex (0,3,4),true,(146087/500000)⟩, ⟨areaIndex (1,4,8),true,(135501/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(53087/500000)⟩, ⟨areaIndex (1,3,7),true,(62179/500000)⟩, ⟨areaIndex (1,4,7),true,(48857/250000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.support 36 ⟨areaIndex (0,2,8), areaIndex (0,2,9), areaIndex (0,8,9), (1023/1000)⟩ [24, 187] ⟨areaIndex (0,8,9),true,(53129/500000)⟩, .regular ⟨.polynomial 17,[6],⟨areaIndex (1,2,5),true,(180171/500000)⟩⟩,
   .regular ⟨.polynomial 19,[4],⟨areaIndex (2,4,5),false,(344551/500000)⟩⟩, .regular ⟨.polynomial 19,[4],⟨areaIndex (2,3,4),false,(623321/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[189, 22, 14, 23, 235, 29, 11],⟨areaIndex (0,4,7),true,(178617/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,0,8, true⟩,[189, 204, 214, 24, 37, 29, 4],⟨areaIndex (0,7,8),true,(14529/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[190, 205, 215, 25, 216, 21, 197],⟨areaIndex (3,7,8),true,(49093/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[168, 202, 7, 22, 240, 239, 237],⟨areaIndex (0,1,8),true,(61157/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[5, 22, 210, 212, 12, 6],⟨areaIndex (1,2,7),true,(50519/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[6, 23, 211, 213, 11, 35],⟨areaIndex (2,3,7),true,(136157/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[7, 24, 212, 214, 171, 208],⟨areaIndex (3,5,7),false,(129927/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[8, 25, 213, 215, 217, 207, 27],⟨areaIndex (3,7,9),true,(24079/250000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(24079/250000)⟩, ⟨areaIndex (3,5,7),false,(129927/200000)⟩, ⟨areaIndex (2,3,7),true,(136157/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(50519/500000)⟩, ⟨areaIndex (0,1,8),true,(61157/500000)⟩, ⟨areaIndex (3,7,8),true,(49093/500000)⟩,
   ⟨areaIndex (0,7,8),true,(14529/100000)⟩, ⟨areaIndex (0,4,7),true,(178617/1000000)⟩, ⟨areaIndex (2,3,4),false,(623321/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(344551/500000)⟩, ⟨areaIndex (1,2,5),true,(180171/500000)⟩, ⟨areaIndex (0,8,9),true,(53129/500000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[1, 25, 5, 207, 38, 2],⟨areaIndex (2,3,8),true,(24997/200000)⟩⟩, .regular ⟨.polynomial 20,[213, 6],⟨areaIndex (2,3,5),true,(174509/250000)⟩⟩,
   .regular ⟨.polynomial 21,[238, 9, 218],⟨areaIndex (0,2,4),true,(364617/1000000)⟩⟩, .regular ⟨.polynomial 22,[239, 9, 215],⟨areaIndex (0,2,8),true,(33129/100000)⟩⟩,
   .regular ⟨.polynomial 37,[7, 26, 6],⟨areaIndex (1,2,3),true,(361553/1000000)⟩⟩, .regular ⟨.polynomial 42,[8, 28, 221],⟨areaIndex (1,2,4),true,(194733/500000)⟩⟩,
   .regular ⟨.polynomial 24,[5, 221, 215],⟨areaIndex (2,3,4),true,(62197/200000)⟩⟩, .regular ⟨.polynomial 38,[216, 12, 208],⟨areaIndex (3,4,7),true,(142093/500000)⟩⟩,
   .regular ⟨.polynomial 43,[2, 222, 18, 224, 17],⟨areaIndex (1,2,7),true,(12649/125000)⟩⟩, .regular ⟨.polynomial 1,[2, 223, 7, 225, 18],⟨areaIndex (2,3,7),true,(5447/40000)⟩⟩,
   .regular ⟨.polynomial 26,[234, 10, 32, 38, 11],⟨areaIndex (1,3,9),true,(56181/500000)⟩⟩, .regular ⟨.polynomial 27,[9, 219, 229, 221, 19],⟨areaIndex (3,5,9),true,(118023/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(118023/1000000)⟩, ⟨areaIndex (1,3,9),true,(56181/500000)⟩, ⟨areaIndex (2,3,7),true,(5447/40000)⟩,
   ⟨areaIndex (1,2,7),true,(12649/125000)⟩, ⟨areaIndex (3,4,7),true,(142093/500000)⟩, ⟨areaIndex (2,3,4),true,(62197/200000)⟩,
   ⟨areaIndex (1,2,4),true,(194733/500000)⟩, ⟨areaIndex (1,2,3),true,(361553/1000000)⟩, ⟨areaIndex (0,2,8),true,(33129/100000)⟩,
   ⟨areaIndex (0,2,4),true,(364617/1000000)⟩, ⟨areaIndex (2,3,5),true,(174509/250000)⟩, ⟨areaIndex (2,3,8),true,(24997/200000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 28,[10, 17, 2, 219, 13],⟨areaIndex (2,3,8),true,(24999/200000)⟩⟩, .regular ⟨.polynomial 5,[26, 35, 227, 28, 229, 237, 210],⟨areaIndex (4,5,7),true,(38359/200000)⟩⟩,
   .regular ⟨.polynomial 6,[228, 236, 226, 238, 26, 36, 211],⟨areaIndex (5,7,8),true,(154563/1000000)⟩⟩, .regular ⟨.polynomial 30,[33, 230, 222, 12, 247, 28, 23],⟨areaIndex (0,5,8),true,(40573/250000)⟩⟩,
   .regular ⟨.polynomial 39,[31, 230, 8, 26, 38, 29, 189],⟨areaIndex (1,4,7),true,(39503/200000)⟩⟩, .regular ⟨.polynomial 31,[17, 27, 238, 15, 6, 231, 209],⟨areaIndex (1,3,7),true,(31231/250000)⟩⟩,
   .regular ⟨.polynomial 32,[15, 225, 233, 36, 14, 228, 191],⟨areaIndex (0,4,8),true,(53439/500000)⟩⟩, .regular ⟨.polynomial 40,[14, 221, 243, 234, 29, 228, 192],⟨areaIndex (1,4,8),true,(136163/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[252, 1, 229],⟨areaIndex (0,3,4),true,(146439/500000)⟩⟩, .regular ⟨.polynomial 35,[253, 5, 228],⟨areaIndex (0,3,5),true,(87073/250000)⟩⟩,
   .regular ⟨.polynomial 11,[13, 4, 12],⟨areaIndex (1,2,3),true,(362291/1000000)⟩⟩, .regular ⟨.polynomial 41,[14, 6, 239],⟨areaIndex (1,2,4),true,(391707/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(391707/1000000)⟩, ⟨areaIndex (1,2,3),true,(362291/1000000)⟩, ⟨areaIndex (0,3,5),true,(87073/250000)⟩,
   ⟨areaIndex (0,3,4),true,(146439/500000)⟩, ⟨areaIndex (1,4,8),true,(136163/1000000)⟩, ⟨areaIndex (0,4,8),true,(53439/500000)⟩,
   ⟨areaIndex (1,3,7),true,(31231/250000)⟩, ⟨areaIndex (1,4,7),true,(39503/200000)⟩, ⟨areaIndex (0,5,8),true,(40573/250000)⟩,
   ⟨areaIndex (5,7,8),true,(154563/1000000)⟩, ⟨areaIndex (4,5,7),true,(38359/200000)⟩, ⟨areaIndex (2,3,8),true,(24999/200000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 12,[246, 4, 233],⟨areaIndex (1,3,4),true,(322163/1000000)⟩⟩, .regular ⟨.polynomial 13,[12, 240, 234],⟨areaIndex (2,3,4),true,(62199/200000)⟩⟩,
   .regular ⟨.polynomial 14,[242, 240, 12],⟨areaIndex (2,4,5),true,(75559/200000)⟩⟩, .regular ⟨.polynomial 15,[241, 239, 12],⟨areaIndex (2,5,8),true,(340563/1000000)⟩⟩,
   .support 36 ⟨areaIndex (0,2,8), areaIndex (0,2,9), areaIndex (0,8,9), (1023/1000)⟩ [24, 227] ⟨areaIndex (0,8,9),true,(106543/1000000)⟩, .regular ⟨.polynomial 17,[6],⟨areaIndex (1,2,5),true,(362291/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[4],⟨areaIndex (2,4,5),false,(137801/200000)⟩⟩, .regular ⟨.polynomial 19,[4],⟨areaIndex (2,3,4),false,(124441/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[229, 22, 14, 23, 275, 29, 11],⟨areaIndex (0,4,7),true,(35919/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,0,8, true⟩,[229, 244, 254, 24, 37, 29, 4],⟨areaIndex (0,7,8),true,(2913/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[230, 245, 255, 25, 256, 21, 237],⟨areaIndex (3,7,8),true,(49101/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[208, 242, 7, 22, 280, 279, 277],⟨areaIndex (0,1,8),true,(61191/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(61191/500000)⟩, ⟨areaIndex (3,7,8),true,(49101/500000)⟩, ⟨areaIndex (0,7,8),true,(2913/20000)⟩,
   ⟨areaIndex (0,4,7),true,(35919/200000)⟩, ⟨areaIndex (2,3,4),false,(124441/200000)⟩, ⟨areaIndex (2,4,5),false,(137801/200000)⟩,
   ⟨areaIndex (1,2,5),true,(362291/1000000)⟩, ⟨areaIndex (0,8,9),true,(106543/1000000)⟩, ⟨areaIndex (2,5,8),true,(340563/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(75559/200000)⟩, ⟨areaIndex (2,3,4),true,(62199/200000)⟩, ⟨areaIndex (1,3,4),true,(322163/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[5, 22, 250, 252, 12, 6],⟨areaIndex (1,2,7),true,(25443/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[6, 23, 251, 253, 11, 35],⟨areaIndex (2,3,7),true,(34049/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[7, 24, 252, 254, 211, 248],⟨areaIndex (3,5,7),false,(649599/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[8, 25, 253, 255, 257, 247, 27],⟨areaIndex (3,7,9),true,(96377/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[1, 25, 5, 247, 38, 2],⟨areaIndex (2,3,8),true,(62511/500000)⟩⟩, .regular ⟨.polynomial 20,[253, 6],⟨areaIndex (2,3,5),true,(174513/250000)⟩⟩,
   .regular ⟨.polynomial 21,[278, 9, 258],⟨areaIndex (0,2,4),true,(73119/200000)⟩⟩, .regular ⟨.polynomial 22,[279, 9, 255],⟨areaIndex (0,2,8),true,(6633/20000)⟩⟩,
   .regular ⟨.polynomial 37,[7, 26, 6],⟨areaIndex (1,2,3),true,(90723/250000)⟩⟩, .regular ⟨.polynomial 42,[8, 28, 261],⟨areaIndex (1,2,4),true,(392287/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[5, 261, 255],⟨areaIndex (2,3,4),true,(155511/500000)⟩⟩, .regular ⟨.polynomial 38,[256, 12, 248],⟨areaIndex (3,4,7),true,(142101/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(142101/500000)⟩, ⟨areaIndex (2,3,4),true,(155511/500000)⟩, ⟨areaIndex (1,2,4),true,(392287/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(90723/250000)⟩, ⟨areaIndex (0,2,8),true,(6633/20000)⟩, ⟨areaIndex (0,2,4),true,(73119/200000)⟩,
   ⟨areaIndex (2,3,5),true,(174513/250000)⟩, ⟨areaIndex (2,3,8),true,(62511/500000)⟩, ⟨areaIndex (3,7,9),true,(96377/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(649599/1000000)⟩, ⟨areaIndex (2,3,7),true,(34049/250000)⟩, ⟨areaIndex (1,2,7),true,(25443/250000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 43,[2, 262, 18, 264, 17],⟨areaIndex (1,2,7),true,(2037/20000)⟩⟩, .regular ⟨.polynomial 1,[2, 263, 7, 265, 18],⟨areaIndex (2,3,7),true,(68101/500000)⟩⟩,
   .regular ⟨.polynomial 26,[274, 10, 32, 38, 11],⟨areaIndex (1,3,9),true,(56307/500000)⟩⟩, .regular ⟨.polynomial 27,[9, 259, 269, 261, 19],⟨areaIndex (3,5,9),true,(118237/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[10, 17, 2, 259, 13],⟨areaIndex (2,3,8),true,(62513/500000)⟩⟩, .regular ⟨.polynomial 5,[26, 35, 267, 28, 269, 277, 250],⟨areaIndex (4,5,7),true,(24049/125000)⟩⟩,
   .regular ⟨.polynomial 6,[268, 276, 266, 278, 26, 36, 251],⟨areaIndex (5,7,8),true,(154981/1000000)⟩⟩, .regular ⟨.polynomial 30,[33, 270, 262, 12, 287, 28, 23],⟨areaIndex (0,5,8),true,(163171/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[31, 270, 8, 26, 38, 29, 229],⟨areaIndex (1,4,7),true,(198589/1000000)⟩⟩, .regular ⟨.polynomial 31,[17, 27, 278, 15, 6, 271, 249],⟨areaIndex (1,3,7),true,(12519/100000)⟩⟩,
   .regular ⟨.polynomial 32,[15, 265, 273, 36, 14, 268, 231],⟨areaIndex (0,4,8),true,(21441/200000)⟩⟩, .regular ⟨.polynomial 40,[14, 261, 283, 274, 29, 268, 232],⟨areaIndex (1,4,8),true,(273/2000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(273/2000)⟩, ⟨areaIndex (0,4,8),true,(21441/200000)⟩, ⟨areaIndex (1,3,7),true,(12519/100000)⟩,
   ⟨areaIndex (1,4,7),true,(198589/1000000)⟩, ⟨areaIndex (0,5,8),true,(163171/1000000)⟩, ⟨areaIndex (5,7,8),true,(154981/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(24049/125000)⟩, ⟨areaIndex (2,3,8),true,(62513/500000)⟩, ⟨areaIndex (3,5,9),true,(118237/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(56307/500000)⟩, ⟨areaIndex (2,3,7),true,(68101/500000)⟩, ⟨areaIndex (1,2,7),true,(2037/20000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 34,[292, 1, 269],⟨areaIndex (0,3,4),true,(58641/200000)⟩⟩, .regular ⟨.polynomial 35,[293, 5, 268],⟨areaIndex (0,3,5),true,(349171/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[13, 4, 12],⟨areaIndex (1,2,3),true,(181621/500000)⟩⟩, .regular ⟨.polynomial 41,[14, 6, 279],⟨areaIndex (1,2,4),true,(393439/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[286, 4, 273],⟨areaIndex (1,3,4),true,(129/400)⟩⟩, .regular ⟨.polynomial 13,[12, 280, 274],⟨areaIndex (2,3,4),true,(155513/500000)⟩⟩,
   .regular ⟨.polynomial 14,[282, 280, 12],⟨areaIndex (2,4,5),true,(47299/125000)⟩⟩, .regular ⟨.polynomial 15,[281, 279, 12],⟨areaIndex (2,5,8),true,(340981/1000000)⟩⟩,
   .support 36 ⟨areaIndex (0,2,8), areaIndex (0,2,9), areaIndex (0,8,9), (1023/1000)⟩ [24, 267] ⟨areaIndex (0,8,9),true,(106659/1000000)⟩, .regular ⟨.polynomial 17,[6],⟨areaIndex (1,2,5),true,(181621/500000)⟩⟩,
   .regular ⟨.polynomial 19,[4],⟨areaIndex (2,4,5),false,(344487/500000)⟩⟩, .regular ⟨.polynomial 19,[4],⟨areaIndex (2,3,4),false,(77701/125000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(77701/125000)⟩, ⟨areaIndex (2,4,5),false,(344487/500000)⟩, ⟨areaIndex (1,2,5),true,(181621/500000)⟩,
   ⟨areaIndex (0,8,9),true,(106659/1000000)⟩, ⟨areaIndex (2,5,8),true,(340981/1000000)⟩, ⟨areaIndex (2,4,5),true,(47299/125000)⟩,
   ⟨areaIndex (2,3,4),true,(155513/500000)⟩, ⟨areaIndex (1,3,4),true,(129/400)⟩, ⟨areaIndex (1,2,4),true,(393439/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(181621/500000)⟩, ⟨areaIndex (0,3,5),true,(349171/1000000)⟩, ⟨areaIndex (0,3,4),true,(58641/200000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[269, 22, 14, 23, 315, 29, 11],⟨areaIndex (0,4,7),true,(2814/15625)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,0,8, true⟩,[269, 284, 294, 24, 37, 29, 4],⟨areaIndex (0,7,8),true,(72899/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[270, 285, 295, 25, 296, 21, 277],⟨areaIndex (3,7,8),true,(98207/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[248, 282, 7, 22, 320, 319, 317],⟨areaIndex (0,1,8),true,(61209/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[5, 22, 290, 292, 12, 6],⟨areaIndex (1,2,7),true,(102139/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[6, 23, 291, 293, 11, 35],⟨areaIndex (2,3,7),true,(8513/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[7, 24, 292, 294, 251, 288],⟨areaIndex (3,5,7),false,(649587/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[8, 25, 293, 295, 297, 287, 27],⟨areaIndex (3,7,9),true,(48203/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[1, 25, 5, 287, 38, 2],⟨areaIndex (2,3,8),true,(62517/500000)⟩⟩, .regular ⟨.polynomial 20,[293, 6],⟨areaIndex (2,3,5),true,(698057/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[318, 9, 298],⟨areaIndex (0,2,4),true,(22881/62500)⟩⟩, .regular ⟨.polynomial 22,[319, 9, 295],⟨areaIndex (0,2,8),true,(165899/500000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(165899/500000)⟩, ⟨areaIndex (0,2,4),true,(22881/62500)⟩, ⟨areaIndex (2,3,5),true,(698057/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(62517/500000)⟩, ⟨areaIndex (3,7,9),true,(48203/500000)⟩, ⟨areaIndex (3,5,7),false,(649587/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(8513/62500)⟩, ⟨areaIndex (1,2,7),true,(102139/1000000)⟩, ⟨areaIndex (0,1,8),true,(61209/500000)⟩,
   ⟨areaIndex (3,7,8),true,(98207/1000000)⟩, ⟨areaIndex (0,7,8),true,(72899/500000)⟩, ⟨areaIndex (0,4,7),true,(2814/15625)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 37,[7, 26, 6],⟨areaIndex (1,2,3),true,(363537/1000000)⟩⟩, .regular ⟨.polynomial 42,[8, 28, 301],⟨areaIndex (1,2,4),true,(6152/15625)⟩⟩,
   .regular ⟨.polynomial 24,[5, 301, 295],⟨areaIndex (2,3,4),true,(155517/500000)⟩⟩, .regular ⟨.polynomial 38,[296, 12, 288],⟨areaIndex (3,4,7),true,(284207/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[2, 302, 18, 304, 17],⟨areaIndex (1,2,7),true,(51089/500000)⟩⟩, .regular ⟨.polynomial 1,[2, 303, 7, 305, 18],⟨areaIndex (2,3,7),true,(13621/100000)⟩⟩,
   .regular ⟨.polynomial 26,[314, 10, 32, 38, 11],⟨areaIndex (1,3,9),true,(112733/1000000)⟩⟩, .regular ⟨.polynomial 27,[9, 299, 309, 301, 19],⟨areaIndex (3,5,9),true,(118351/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[10, 17, 2, 299, 13],⟨areaIndex (2,3,8),true,(25007/200000)⟩⟩, .regular ⟨.polynomial 5,[26, 35, 307, 28, 309, 317, 290],⟨areaIndex (4,5,7),true,(19269/100000)⟩⟩,
   .regular ⟨.polynomial 6,[308, 316, 306, 318, 26, 36, 291],⟨areaIndex (5,7,8),true,(155187/1000000)⟩⟩, .regular ⟨.polynomial 30,[33, 310, 302, 12, 327, 28, 23],⟨areaIndex (0,5,8),true,(20453/125000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(20453/125000)⟩, ⟨areaIndex (5,7,8),true,(155187/1000000)⟩, ⟨areaIndex (4,5,7),true,(19269/100000)⟩,
   ⟨areaIndex (2,3,8),true,(25007/200000)⟩, ⟨areaIndex (3,5,9),true,(118351/1000000)⟩, ⟨areaIndex (1,3,9),true,(112733/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(13621/100000)⟩, ⟨areaIndex (1,2,7),true,(51089/500000)⟩, ⟨areaIndex (3,4,7),true,(284207/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(155517/500000)⟩, ⟨areaIndex (1,2,4),true,(6152/15625)⟩, ⟨areaIndex (1,2,3),true,(363537/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 39,[31, 310, 8, 26, 38, 29, 269],⟨areaIndex (1,4,7),true,(199117/1000000)⟩⟩, .regular ⟨.polynomial 31,[17, 27, 318, 15, 6, 311, 289],⟨areaIndex (1,3,7),true,(3133/25000)⟩⟩,
   .regular ⟨.polynomial 32,[15, 305, 313, 36, 14, 308, 271],⟨areaIndex (0,4,8),true,(107361/1000000)⟩⟩, .regular ⟨.polynomial 40,[14, 301, 323, 314, 29, 308, 272],⟨areaIndex (1,4,8),true,(136663/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[332, 1, 309],⟨areaIndex (0,3,4),true,(293361/1000000)⟩⟩, .regular ⟨.polynomial 35,[333, 5, 308],⟨areaIndex (0,3,5),true,(43703/125000)⟩⟩,
   .regular ⟨.polynomial 11,[13, 4, 12],⟨areaIndex (1,2,3),true,(90927/250000)⟩⟩, .regular ⟨.polynomial 41,[14, 6, 319],⟨areaIndex (1,2,4),true,(78859/200000)⟩⟩,
   .regular ⟨.polynomial 12,[326, 4, 313],⟨areaIndex (1,3,4),true,(322663/1000000)⟩⟩, .regular ⟨.polynomial 13,[12, 320, 314],⟨areaIndex (2,3,4),true,(62207/200000)⟩⟩,
   .regular ⟨.polynomial 14,[322, 320, 12],⟨areaIndex (2,4,5),true,(37869/100000)⟩⟩, .regular ⟨.polynomial 15,[321, 319, 12],⟨areaIndex (2,5,8),true,(341187/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(341187/1000000)⟩, ⟨areaIndex (2,4,5),true,(37869/100000)⟩, ⟨areaIndex (2,3,4),true,(62207/200000)⟩,
   ⟨areaIndex (1,3,4),true,(322663/1000000)⟩, ⟨areaIndex (1,2,4),true,(78859/200000)⟩, ⟨areaIndex (1,2,3),true,(90927/250000)⟩,
   ⟨areaIndex (0,3,5),true,(43703/125000)⟩, ⟨areaIndex (0,3,4),true,(293361/1000000)⟩, ⟨areaIndex (1,4,8),true,(136663/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(107361/1000000)⟩, ⟨areaIndex (1,3,7),true,(3133/25000)⟩, ⟨areaIndex (1,4,7),true,(199117/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 16,[315, 33, 13],⟨areaIndex (3,5,7),true,(173197/500000)⟩⟩, .support 36 ⟨areaIndex (0,2,8), areaIndex (0,2,9), areaIndex (0,8,9), (1023/1000)⟩ [25, 308] ⟨areaIndex (0,8,9),true,(106707/1000000)⟩,
   .regular ⟨.polynomial 17,[7],⟨areaIndex (1,2,5),true,(90927/250000)⟩⟩, .regular ⟨.polynomial 19,[5],⟨areaIndex (2,4,5),false,(137793/200000)⟩⟩,
   .regular ⟨.polynomial 19,[5],⟨areaIndex (2,3,4),false,(62131/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[310, 23, 15, 24, 356, 30, 12],⟨areaIndex (0,4,7),true,(180347/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,0,8, true⟩,[310, 325, 335, 25, 38, 30, 4],⟨areaIndex (0,7,8),true,(7293/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[311, 326, 336, 26, 337, 22, 318],⟨areaIndex (3,7,8),true,(3069/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[289, 7, 330, 26, 5, 340],⟨areaIndex (1,5,7),true,(201047/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[5, 23, 331, 333, 13, 6],⟨areaIndex (1,2,7),true,(102319/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[6, 24, 332, 334, 12, 36],⟨areaIndex (2,3,7),true,(34053/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[7, 25, 333, 335, 292, 329],⟨areaIndex (3,5,7),false,(40599/62500)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(40599/62500)⟩, ⟨areaIndex (2,3,7),true,(34053/250000)⟩, ⟨areaIndex (1,2,7),true,(102319/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(201047/1000000)⟩, ⟨areaIndex (3,7,8),true,(3069/31250)⟩, ⟨areaIndex (0,7,8),true,(7293/50000)⟩,
   ⟨areaIndex (0,4,7),true,(180347/1000000)⟩, ⟨areaIndex (2,3,4),false,(62131/100000)⟩, ⟨areaIndex (2,4,5),false,(137793/200000)⟩,
   ⟨areaIndex (1,2,5),true,(90927/250000)⟩, ⟨areaIndex (0,8,9),true,(106707/1000000)⟩, ⟨areaIndex (3,5,7),true,(173197/500000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[8, 26, 334, 336, 338, 328, 28],⟨areaIndex (3,7,9),true,(48211/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[1, 26, 5, 328, 39, 2],⟨areaIndex (2,3,8),true,(125037/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[334, 6],⟨areaIndex (2,3,5),true,(349029/500000)⟩⟩, .regular ⟨.polynomial 21,[359, 9, 339],⟨areaIndex (0,2,4),true,(366347/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[360, 9, 336],⟨areaIndex (0,2,8),true,(16593/50000)⟩⟩, .regular ⟨.polynomial 37,[7, 27, 6],⟨areaIndex (1,2,3),true,(363851/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[8, 29, 342],⟨areaIndex (1,2,4),true,(98609/250000)⟩⟩, .regular ⟨.polynomial 24,[5, 342, 336],⟨areaIndex (2,3,4),true,(311037/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[337, 12, 329],⟨areaIndex (3,4,7),true,(17763/62500)⟩⟩, .regular ⟨.polynomial 43,[2, 343, 18, 345, 17],⟨areaIndex (1,2,7),true,(51169/500000)⟩⟩,
   .regular ⟨.polynomial 26,[354, 9, 32, 38, 10],⟨areaIndex (1,3,9),true,(56397/500000)⟩⟩, .regular ⟨.polynomial 27,[8, 339, 349, 341, 18],⟨areaIndex (3,5,9),true,(14801/125000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(14801/125000)⟩, ⟨areaIndex (1,3,9),true,(56397/500000)⟩, ⟨areaIndex (1,2,7),true,(51169/500000)⟩,
   ⟨areaIndex (3,4,7),true,(17763/62500)⟩, ⟨areaIndex (2,3,4),true,(311037/1000000)⟩, ⟨areaIndex (1,2,4),true,(98609/250000)⟩,
   ⟨areaIndex (1,2,3),true,(363851/1000000)⟩, ⟨areaIndex (0,2,8),true,(16593/50000)⟩, ⟨areaIndex (0,2,4),true,(366347/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(349029/500000)⟩, ⟨areaIndex (2,3,8),true,(125037/1000000)⟩, ⟨areaIndex (3,7,9),true,(48211/500000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 5,[25, 34, 346, 27, 348, 356, 329],⟨areaIndex (4,5,7),true,(48209/250000)⟩⟩, .regular ⟨.polynomial 6,[347, 355, 345, 357, 25, 35, 330],⟨areaIndex (5,7,8),true,(19411/125000)⟩⟩,
   .regular ⟨.polynomial 30,[32, 349, 341, 10, 366, 27, 21],⟨areaIndex (0,5,8),true,(40963/250000)⟩⟩, .regular ⟨.polynomial 39,[30, 349, 6, 24, 37, 28, 308],⟨areaIndex (1,4,7),true,(319/1600)⟩⟩,
   .regular ⟨.polynomial 31,[15, 25, 357, 13, 5, 350, 328],⟨areaIndex (1,3,7),true,(15673/125000)⟩⟩, .regular ⟨.polynomial 32,[13, 344, 352, 35, 12, 347, 310],⟨areaIndex (0,4,8),true,(1343/12500)⟩⟩,
   .regular ⟨.polynomial 40,[12, 340, 362, 353, 27, 347, 311],⟨areaIndex (1,4,8),true,(136743/1000000)⟩⟩, .regular ⟨.polynomial 34,[371, 1, 348],⟨areaIndex (0,3,4),true,(917/3125)⟩⟩,
   .regular ⟨.polynomial 35,[372, 5, 347],⟨areaIndex (0,3,5),true,(87463/250000)⟩⟩, .regular ⟨.polynomial 11,[11, 4, 22],⟨areaIndex (1,2,3),true,(181967/500000)⟩⟩,
   .regular ⟨.polynomial 41,[12, 6, 358],⟨areaIndex (1,2,4),true,(394713/1000000)⟩⟩, .regular ⟨.polynomial 12,[365, 4, 352],⟨areaIndex (1,3,4),true,(322743/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(322743/1000000)⟩, ⟨areaIndex (1,2,4),true,(394713/1000000)⟩, ⟨areaIndex (1,2,3),true,(181967/500000)⟩,
   ⟨areaIndex (0,3,5),true,(87463/250000)⟩, ⟨areaIndex (0,3,4),true,(917/3125)⟩, ⟨areaIndex (1,4,8),true,(136743/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(1343/12500)⟩, ⟨areaIndex (1,3,7),true,(15673/125000)⟩, ⟨areaIndex (1,4,7),true,(319/1600)⟩,
   ⟨areaIndex (0,5,8),true,(40963/250000)⟩, ⟨areaIndex (5,7,8),true,(19411/125000)⟩, ⟨areaIndex (4,5,7),true,(48209/250000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 14,[360, 358, 11],⟨areaIndex (2,4,5),true,(94709/250000)⟩⟩, .regular ⟨.polynomial 15,[359, 357, 11],⟨areaIndex (2,5,8),true,(42661/125000)⟩⟩,
   .regular ⟨.polynomial 17,[4],⟨areaIndex (1,2,5),true,(181967/500000)⟩⟩, .regular ⟨.polynomial 19,[19],⟨areaIndex (2,4,5),false,(688963/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[3],⟨areaIndex (2,3,4),false,(155291/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[347, 356, 14, 381, 314, 12, 32],⟨areaIndex (1,7,8),true,(116127/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[347, 31, 13, 20, 393, 26, 10],⟨areaIndex (0,4,7),true,(180471/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[347, 362, 372, 21, 373, 29, 354],⟨areaIndex (3,7,8),true,(98209/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[4, 19, 366, 368, 9, 5],⟨areaIndex (1,2,7),true,(51203/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[5, 20, 367, 369, 25, 30],⟨areaIndex (2,3,7),true,(136213/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[6, 21, 368, 370, 327, 364],⟨areaIndex (3,5,7),false,(649583/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[7, 22, 369, 371, 373, 363, 23],⟨areaIndex (3,7,9),true,(96429/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(96429/1000000)⟩, ⟨areaIndex (3,5,7),false,(649583/1000000)⟩, ⟨areaIndex (2,3,7),true,(136213/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(51203/500000)⟩, ⟨areaIndex (3,7,8),true,(98209/1000000)⟩, ⟨areaIndex (0,4,7),true,(180471/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(116127/1000000)⟩, ⟨areaIndex (2,3,4),false,(155291/250000)⟩, ⟨areaIndex (2,4,5),false,(688963/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(181967/500000)⟩, ⟨areaIndex (2,5,8),true,(42661/125000)⟩, ⟨areaIndex (2,4,5),true,(94709/250000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[1, 22, 4, 363, 33, 2],⟨areaIndex (2,3,8),true,(125039/1000000)⟩⟩, .regular ⟨.polynomial 20,[369, 5],⟨areaIndex (2,3,5),true,(698059/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[394, 7, 374],⟨areaIndex (0,2,4),true,(366471/1000000)⟩⟩, .regular ⟨.polynomial 37,[6, 22, 5],⟨areaIndex (1,2,3),true,(364003/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[7, 24, 376],⟨areaIndex (1,2,4),true,(394781/1000000)⟩⟩, .regular ⟨.polynomial 24,[4, 376, 370],⟨areaIndex (2,3,4),true,(311039/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[371, 10, 363],⟨areaIndex (3,4,7),true,(284209/1000000)⟩⟩, .regular ⟨.polynomial 43,[2, 377, 16, 379, 15],⟨areaIndex (1,2,7),true,(20483/200000)⟩⟩,
   .regular ⟨.polynomial 26,[388, 8, 27, 32, 9],⟨areaIndex (1,3,9),true,(112823/1000000)⟩⟩, .regular ⟨.polynomial 5,[20, 28, 379, 21, 381, 389, 362],⟨areaIndex (4,5,7),true,(48227/250000)⟩⟩,
   .regular ⟨.polynomial 6,[380, 388, 378, 390, 20, 29, 363],⟨areaIndex (5,7,8),true,(77669/500000)⟩⟩, .regular ⟨.polynomial 30,[26, 382, 374, 8, 399, 22, 18],⟨areaIndex (0,5,8),true,(81983/500000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(81983/500000)⟩, ⟨areaIndex (5,7,8),true,(77669/500000)⟩, ⟨areaIndex (4,5,7),true,(48227/250000)⟩,
   ⟨areaIndex (1,3,9),true,(112823/1000000)⟩, ⟨areaIndex (1,2,7),true,(20483/200000)⟩, ⟨areaIndex (3,4,7),true,(284209/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(311039/1000000)⟩, ⟨areaIndex (1,2,4),true,(394781/1000000)⟩, ⟨areaIndex (1,2,3),true,(364003/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(366471/1000000)⟩, ⟨areaIndex (2,3,5),true,(698059/1000000)⟩, ⟨areaIndex (2,3,8),true,(125039/1000000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 39,[24, 382, 5, 21, 31, 23, 341],⟨areaIndex (1,4,7),true,(99751/500000)⟩⟩, .regular ⟨.polynomial 31,[13, 22, 390, 11, 4, 383, 361],⟨areaIndex (1,3,7),true,(62707/500000)⟩⟩,
   .regular ⟨.polynomial 40,[10, 372, 394, 385, 23, 379, 343],⟨areaIndex (1,4,8),true,(68391/500000)⟩⟩, .regular ⟨.polynomial 35,[403, 3, 378],⟨areaIndex (0,3,5),true,(174983/500000)⟩⟩,
   .regular ⟨.polynomial 11,[8, 2, 18],⟨areaIndex (1,2,3),true,(182021/500000)⟩⟩, .regular ⟨.polynomial 41,[9, 4, 389],⟨areaIndex (1,2,4),true,(394917/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[10, 24, 386],⟨areaIndex (1,2,8),true,(155771/500000)⟩⟩, .regular ⟨.polynomial 45,[11, 396, 386],⟨areaIndex (1,2,9),true,(57683/200000)⟩⟩,
   .regular ⟨.polynomial 15,[390, 388, 9],⟨areaIndex (2,5,8),true,(170669/500000)⟩⟩, .regular ⟨.polynomial 17,[4],⟨areaIndex (1,2,5),true,(182021/500000)⟩⟩,
   .regular ⟨.polynomial 19,[16],⟨areaIndex (2,4,5),false,(688961/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[352, 386, 2, 22, 1, 403],⟨areaIndex (1,5,8),true,(26541/100000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(26541/100000)⟩, ⟨areaIndex (2,4,5),false,(688961/1000000)⟩, ⟨areaIndex (1,2,5),true,(182021/500000)⟩,
   ⟨areaIndex (2,5,8),true,(170669/500000)⟩, ⟨areaIndex (1,2,9),true,(57683/200000)⟩, ⟨areaIndex (1,2,8),true,(155771/500000)⟩,
   ⟨areaIndex (1,2,4),true,(394917/1000000)⟩, ⟨areaIndex (1,2,3),true,(182021/500000)⟩, ⟨areaIndex (0,3,5),true,(174983/500000)⟩,
   ⟨areaIndex (1,4,8),true,(68391/500000)⟩, ⟨areaIndex (1,3,7),true,(62707/500000)⟩, ⟨areaIndex (1,4,7),true,(99751/500000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[1, 14, 394, 396, 6, 2],⟨areaIndex (1,2,7),true,(6403/62500)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(6403/62500)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(174983/500000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(182021/500000)⟩, ⟨areaIndex (1,2,7),true,(6403/62500)⟩,
   ⟨areaIndex (1,2,8),true,(155771/500000)⟩, ⟨areaIndex (1,2,9),true,(57683/200000)⟩, ⟨areaIndex (1,3,7),true,(62707/500000)⟩,
   ⟨areaIndex (1,4,8),true,(68391/500000)⟩, ⟨areaIndex (1,5,8),true,(26541/100000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,4),true,(311039/1000000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩]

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
  have hsub : exported.all (state31.contains) = true := by decide +kernel
  intro e he
  exact hb32 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmpmpppStage0
