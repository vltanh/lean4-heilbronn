module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_EF/rmpmpmmpp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmpmmppStage0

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
   Bracket.fact (2,4,7) true, Bracket.fact (2,4,8) false, Bracket.fact (3,5,8) false,
   Bracket.fact (0,7,9) true, Bracket.fact (1,7,9) true, Bracket.fact (3,5,7) true,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (4,7,9) true,
   Bracket.fact (0,2,8) true, Bracket.fact (0,2,7) true, Bracket.fact (5,7,9) true,
   Bracket.fact (0,8,9) false, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(393939/1000000)⟩, ⟨areaIndex (2,5,9),false,(440560824563/500000000000)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(478966469/500000000)⟩, ⟨areaIndex (2,3,4),false,(862067573/1000000000)⟩, ⟨areaIndex (1,4,9),false,(178861/200000)⟩,
   ⟨areaIndex (1,3,4),false,(178861/200000)⟩, ⟨areaIndex (1,2,9),false,(285985837849/500000000000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (0,2,3),false,(8906457837/10000000000)⟩,
   ⟨areaIndex (0,1,3),false,(4122372391/5000000000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(279/1000)⟩,
   ⟨areaIndex (3,4,5),true,(279/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,8),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(606061/1000000)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩,
   ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(21139/200000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(606061/1000000)⟩, ⟨areaIndex (1,3,4),true,(279/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩,
   ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (393939/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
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
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (862067573/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[2, 13]), ((-1),[1, 13])] (285985837849/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (8906457837/10000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (4122372391/5000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (606061/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (21139/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (606061/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (2,3,4) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (2,3,5) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨3,1,4,5,7⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨3,1,4,5,8⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨3,2,4,5,8⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨3,2,5,8,9⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨3,4,5,7,8⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .six 0 2 1 3 5 7

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 1 3 2 4 5 7

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 1 3 2 5 7 8

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 4 8 1 3 5 7

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 7 9 1 2 3 5

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (1,2,3,7)

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (1,3,4,8)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (2,3,4,8)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (2,4,5,7)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (2,5,7,8)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (2,5,7,9)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (3,4,7,8)

def clause20 : Clause := [(relation20.index facts true).getD []]

def terms21 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause21 : Clause := [(terms21.index facts).getD []]

theorem clause21_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause21).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms21 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms21,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms22 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms23 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation24 : Relation := .fan (1,2,3) 7

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .fan (2,4,5) 7

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .fan (3,4,7) 8

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .plucker ⟨2,1,3,5,7⟩

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .plucker ⟨2,4,5,7,9⟩

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .plucker ⟨3,1,2,4,5⟩

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .plucker ⟨3,1,2,5,9⟩

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .plucker ⟨3,1,4,5,9⟩

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .plucker ⟨3,1,5,7,9⟩

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .plucker ⟨5,2,3,8,9⟩

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .six 1 7 2 3 5 9

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .six 2 5 1 3 4 7

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .six 2 5 1 3 7 9

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .affine (1,2,4,7)

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .affine (1,3,5,7)

def clause39 : Clause := [(relation39.index facts false).getD []]

def terms40 : SignedPoly := [((1),[(1,3,8),(1,7,8)]), ((-1023/1000),[(1,3,8)]), ((-1023/1000),[(3,7,8)])]

def clause40 : Clause := [(terms40.index facts).getD []]

theorem clause40_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause40).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms40 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 8) (b := 3) (c := 9) (d := 7) (e := 1) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms40,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation41 : Relation := .fan (2,5,8) 7

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .fan (2,5,9) 7

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .fan (3,4,5) 8

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .plucker ⟨4,2,3,5,8⟩

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .affine (3,4,5,8)

def clause45 : Clause := [(relation45.index facts true).getD []]

def terms46 : SignedPoly := [((-1),[(4,5,7),(1,4,7)]), ((-1023/1000),[(4,5,7)]), ((1023/1000),[(1,4,5)])]

def clause46 : Clause := [(terms46.index facts).getD []]

theorem clause46_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause46).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms46 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 4) (b := 5) (c := 0) (d := 1) (e := 7) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms46,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation47 : Relation := .fan (1,2,4) 7

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .fan (1,2,8) 7

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .plucker ⟨2,1,4,5,7⟩

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .plucker ⟨3,1,5,8,9⟩

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .plucker ⟨5,1,2,3,9⟩

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .six 1 8 2 3 5 9

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .six 1 9 2 5 7 8

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .six 3 5 1 4 7 9

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .fan (1,3,4) 8

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .plucker ⟨1,3,4,7,9⟩

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .plucker ⟨7,1,3,4,9⟩

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .plucker ⟨7,2,3,4,5⟩

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .six 2 5 1 3 4 9

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .six 2 5 1 3 7 8

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .affine (1,4,7,9)

def clause61 : Clause := [(relation61.index facts false).getD []]

def relation62 : Relation := .plucker ⟨1,0,2,4,5⟩

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .plucker ⟨4,0,1,2,5⟩

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .six 1 4 2 3 5 9

def clause64 : Clause := [(relation64.index facts false).getD []]

def relation65 : Relation := .six 4 7 2 3 5 9

def clause65 : Clause := [(relation65.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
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
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   clause21_holds S hs,
   clause22_holds S hs,
   clause23_holds S hs,
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   clause40_holds S hs,
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   clause46_holds S hs,
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[4, 26, 19],⟨areaIndex (2,3,8),false,(169017/250000)⟩⟩, .regular ⟨.polynomial 1,[4, 31, 26],⟨areaIndex (3,5,7),false,(771933/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[46, 38, 45, 41, 14],⟨areaIndex (1,2,5),true,(49917/500000)⟩⟩, .regular ⟨.polynomial 3,[35, 28, 34, 30, 5],⟨areaIndex (2,3,7),true,(93367/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[40, 24, 39, 25, 10],⟨areaIndex (3,5,7),true,(27261/125000)⟩⟩, .regular ⟨.polynomial 5,[42, 22, 41, 24, 5],⟨areaIndex (1,3,8),true,(104471/500000)⟩⟩,
   .regular ⟨.polynomial 6,[38, 23, 37, 25, 6],⟨areaIndex (2,3,8),true,(104471/500000)⟩⟩, .regular ⟨.polynomial 7,[38, 22, 36, 24, 6],⟨areaIndex (3,5,9),true,(48081/500000)⟩⟩,
   .regular ⟨.polynomial 8,[28, 25, 27, 3, 8],⟨areaIndex (3,7,8),true,(117351/1000000)⟩⟩, .regular ⟨.polynomial 9,[45, 50, 4, 53, 44, 51, 20],⟨areaIndex (1,5,7),true,(95767/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[38, 45, 35, 47, 37, 46, 19],⟨areaIndex (4,5,7),true,(15599/100000)⟩⟩, .regular ⟨.polynomial 11,[36, 5, 34, 47, 35, 46, 20],⟨areaIndex (5,7,8),true,(73301/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(73301/500000)⟩, ⟨areaIndex (4,5,7),true,(15599/100000)⟩, ⟨areaIndex (1,5,7),true,(95767/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(117351/1000000)⟩, ⟨areaIndex (3,5,9),true,(48081/500000)⟩, ⟨areaIndex (2,3,8),true,(104471/500000)⟩,
   ⟨areaIndex (1,3,8),true,(104471/500000)⟩, ⟨areaIndex (3,5,7),true,(27261/125000)⟩, ⟨areaIndex (2,3,7),true,(93367/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(49917/500000)⟩, ⟨areaIndex (3,5,7),false,(771933/1000000)⟩, ⟨areaIndex (2,3,8),false,(169017/250000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[48, 25, 2, 31, 47, 26, 10],⟨areaIndex (1,4,8),true,(47879/500000)⟩⟩, .regular ⟨.polynomial 13,[44, 46, 49, 35, 10, 29, 22],⟨areaIndex (5,7,9),true,(175809/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[52, 49, 10],⟨areaIndex (1,2,3),true,(279367/1000000)⟩⟩, .regular ⟨.polynomial 15,[9, 2, 34],⟨areaIndex (1,3,4),true,(3977/10000)⟩⟩,
   .regular ⟨.polynomial 16,[9, 42, 35],⟨areaIndex (2,3,4),true,(197471/500000)⟩⟩, .regular ⟨.polynomial 17,[44, 42, 6],⟨areaIndex (2,4,5),true,(34199/100000)⟩⟩,
   .regular ⟨.polynomial 18,[43, 41, 6],⟨areaIndex (2,5,8),true,(166301/500000)⟩⟩, .regular ⟨.polynomial 19,[44, 41, 5],⟨areaIndex (2,5,9),true,(361809/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[39, 11, 33],⟨areaIndex (3,4,7),true,(303351/1000000)⟩⟩, .regular ⟨.polynomial 21,[6],⟨areaIndex (1,2,5),true,(279367/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[43],⟨areaIndex (2,3,5),false,(721/1000)⟩⟩, .regular ⟨.polynomial 23,[6],⟨areaIndex (2,4,5),false,(302529/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(302529/500000)⟩, ⟨areaIndex (2,3,5),false,(721/1000)⟩, ⟨areaIndex (1,2,5),true,(279367/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(303351/1000000)⟩, ⟨areaIndex (2,5,9),true,(361809/1000000)⟩, ⟨areaIndex (2,5,8),true,(166301/500000)⟩,
   ⟨areaIndex (2,4,5),true,(34199/100000)⟩, ⟨areaIndex (2,3,4),true,(197471/500000)⟩, ⟨areaIndex (1,3,4),true,(3977/10000)⟩,
   ⟨areaIndex (1,2,3),true,(279367/1000000)⟩, ⟨areaIndex (5,7,9),true,(175809/1000000)⟩, ⟨areaIndex (1,4,8),true,(47879/500000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[6],⟨areaIndex (2,3,4),false,(65801/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[34, 21, 60, 63, 59, 7, 46],⟨areaIndex (4,5,7),true,(160583/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,3,5, false⟩,[33, 48, 59, 64, 62, 57, 18],⟨areaIndex (3,5,7),true,(32747/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[2, 46, 53, 20, 2],⟨areaIndex (2,3,8),false,(47201/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,2,5, false⟩,[3, 47, 54, 21, 5, 4],⟨areaIndex (2,5,8),false,(291141/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[6, 2, 54, 25, 7, 65],⟨areaIndex (1,5,7),true,(89841/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,1,3, false⟩,[6, 4, 55, 57, 39, 14, 66],⟨areaIndex (1,3,7),false,(326377/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,1,4, false⟩,[7, 5, 56, 58, 39, 65],⟨areaIndex (1,4,7),false,(130281/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[8, 6, 57, 59, 15, 63],⟨areaIndex (2,3,7),true,(76929/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[9, 7, 58, 60, 8, 33],⟨areaIndex (3,4,7),false,(516283/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[10, 8, 59, 61, 11, 55],⟨areaIndex (3,5,7),false,(18259/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[6, 23, 58, 60, 64, 27, 50],⟨areaIndex (3,7,9),true,(18701/200000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(18701/200000)⟩, ⟨areaIndex (3,5,7),false,(18259/40000)⟩, ⟨areaIndex (3,4,7),false,(516283/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(76929/500000)⟩, ⟨areaIndex (1,4,7),false,(130281/250000)⟩, ⟨areaIndex (1,3,7),false,(326377/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(89841/500000)⟩, ⟨areaIndex (2,5,8),false,(291141/500000)⟩, ⟨areaIndex (2,3,8),false,(47201/100000)⟩,
   ⟨areaIndex (3,5,7),true,(32747/125000)⟩, ⟨areaIndex (4,5,7),true,(160583/1000000)⟩, ⟨areaIndex (2,3,4),false,(65801/100000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,2,3, false⟩,[36, 50, 53, 55, 19, 67],⟨areaIndex (2,3,8),true,(236313/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[37, 51, 54, 56, 14, 13],⟨areaIndex (2,5,8),false,(261709/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,3,7, true⟩,[38, 52, 55, 57, 17, 11],⟨areaIndex (3,7,8),true,(6673/50000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,5, true⟩,[5, 52, 0, 58, 75, 73, 9],⟨areaIndex (1,5,8),true,(41831/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,7, true⟩,[6, 53, 1, 59, 9, 8],⟨areaIndex (1,7,8),false,(98043/250000)⟩⟩, .regular ⟨.polynomial 24,[79, 76, 8],⟨areaIndex (1,2,3),true,(169929/500000)⟩⟩,
   .regular ⟨.polynomial 0,[5, 68, 61],⟨areaIndex (2,3,4),true,(422313/1000000)⟩⟩, .regular ⟨.polynomial 25,[70, 68, 17],⟨areaIndex (2,4,5),true,(346583/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[63, 5, 57],⟨areaIndex (3,4,7),true,(15973/50000)⟩⟩, .regular ⟨.polynomial 27,[3, 70, 23, 12, 22],⟨areaIndex (1,2,7),true,(103453/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[3, 71, 77, 73, 22],⟨areaIndex (2,3,7),true,(31613/200000)⟩⟩, .regular ⟨.polynomial 28,[4, 27, 76, 3, 24],⟨areaIndex (2,4,9),true,(64157/250000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(64157/250000)⟩, ⟨areaIndex (2,3,7),true,(31613/200000)⟩, ⟨areaIndex (1,2,7),true,(103453/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(15973/50000)⟩, ⟨areaIndex (2,4,5),true,(346583/1000000)⟩, ⟨areaIndex (2,3,4),true,(422313/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(169929/500000)⟩, ⟨areaIndex (1,7,8),false,(98043/250000)⟩, ⟨areaIndex (1,5,8),true,(41831/200000)⟩,
   ⟨areaIndex (3,7,8),true,(6673/50000)⟩, ⟨areaIndex (2,5,8),false,(261709/500000)⟩, ⟨areaIndex (2,3,8),true,(236313/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 29,[75, 28, 0, 73, 24],⟨areaIndex (2,7,9),true,(5941/62500)⟩⟩, .regular ⟨.polynomial 30,[7, 70, 85, 6, 26],⟨areaIndex (1,3,4),true,(486501/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[8, 42, 86, 79, 27],⟨areaIndex (1,3,9),true,(61751/500000)⟩⟩, .regular ⟨.polynomial 5,[1, 68, 87, 70, 51],⟨areaIndex (1,3,8),true,(32241/125000)⟩⟩,
   .regular ⟨.polynomial 32,[88, 70, 1, 73, 58],⟨areaIndex (3,5,9),true,(50777/500000)⟩⟩, .regular ⟨.polynomial 33,[89, 17, 88, 0, 18],⟨areaIndex (1,3,9),true,(36209/250000)⟩⟩,
   .regular ⟨.polynomial 6,[11, 71, 85, 73, 54],⟨areaIndex (2,3,8),true,(9711/40000)⟩⟩, .regular ⟨.polynomial 7,[86, 70, 84, 72, 27],⟨areaIndex (3,5,9),true,(27547/200000)⟩⟩,
   .regular ⟨.polynomial 34,[37, 0, 36, 73, 33],⟨areaIndex (5,8,9),true,(55103/500000)⟩⟩, .regular ⟨.polynomial 10,[13, 92, 82, 7, 84, 93, 66],⟨areaIndex (4,5,7),true,(192853/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[83, 6, 81, 94, 39, 93, 67],⟨areaIndex (5,7,8),true,(3207/20000)⟩⟩, .regular ⟨.polynomial 35,[90, 92, 3, 13, 88, 29, 60],⟨areaIndex (1,3,7),true,(3097/31250)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(3097/31250)⟩, ⟨areaIndex (5,7,8),true,(3207/20000)⟩, ⟨areaIndex (4,5,7),true,(192853/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(55103/500000)⟩, ⟨areaIndex (3,5,9),true,(27547/200000)⟩, ⟨areaIndex (2,3,8),true,(9711/40000)⟩,
   ⟨areaIndex (1,3,9),true,(36209/250000)⟩, ⟨areaIndex (3,5,9),true,(50777/500000)⟩, ⟨areaIndex (1,3,8),true,(32241/125000)⟩,
   ⟨areaIndex (1,3,9),true,(61751/500000)⟩, ⟨areaIndex (1,3,4),true,(486501/1000000)⟩, ⟨areaIndex (2,7,9),true,(5941/62500)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 36,[10, 85, 15, 38, 0, 16, 37],⟨areaIndex (1,4,7),true,(234173/1000000)⟩⟩, .regular ⟨.polynomial 37,[25, 39, 94, 92, 7, 86, 62],⟨areaIndex (1,3,7),true,(108901/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[98, 75, 32, 81, 0, 76, 27],⟨areaIndex (1,4,8),true,(18227/100000)⟩⟩, .regular ⟨.polynomial 13,[94, 96, 99, 14, 41, 27, 72],⟨areaIndex (5,7,9),true,(100933/500000)⟩⟩,
   .regular ⟨.polynomial 14,[18, 2, 17],⟨areaIndex (1,2,3),true,(370419/1000000)⟩⟩, .regular ⟨.polynomial 38,[19, 4, 92],⟨areaIndex (1,2,4),true,(215313/500000)⟩⟩,
   .regular ⟨.polynomial 15,[14, 3, 85],⟨areaIndex (1,3,4),true,(266599/500000)⟩⟩, .regular ⟨.polynomial 39,[103, 5, 32],⟨areaIndex (1,5,7),true,(258487/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[13, 94, 87],⟨areaIndex (2,3,4),true,(17151/40000)⟩⟩, .regular ⟨.polynomial 17,[96, 94, 11],⟨areaIndex (2,4,5),true,(378853/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[95, 93, 11],⟨areaIndex (2,5,8),true,(6927/20000)⟩⟩, .regular ⟨.polynomial 19,[96, 22, 7],⟨areaIndex (2,5,9),true,(194961/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(194961/500000)⟩, ⟨areaIndex (2,5,8),true,(6927/20000)⟩, ⟨areaIndex (2,4,5),true,(378853/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(17151/40000)⟩, ⟨areaIndex (1,5,7),true,(258487/1000000)⟩, ⟨areaIndex (1,3,4),true,(266599/500000)⟩,
   ⟨areaIndex (1,2,4),true,(215313/500000)⟩, ⟨areaIndex (1,2,3),true,(370419/1000000)⟩, ⟨areaIndex (5,7,9),true,(100933/500000)⟩,
   ⟨areaIndex (1,4,8),true,(18227/100000)⟩, ⟨areaIndex (1,3,7),true,(108901/1000000)⟩, ⟨areaIndex (1,4,7),true,(234173/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.support 40 ⟨areaIndex (1,3,8), areaIndex (1,7,8), areaIndex (3,7,8), (1023/1000)⟩ [20, 31] ⟨areaIndex (3,7,8),true,(3181/20000)⟩, .regular ⟨.polynomial 21,[8],⟨areaIndex (1,2,5),true,(370419/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[5],⟨areaIndex (2,4,5),false,(22849/40000)⟩⟩, .regular ⟨.polynomial 23,[5],⟨areaIndex (2,3,4),false,(621147/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,5,8, true⟩,[83, 27, 109, 30, 36, 5, 19],⟨areaIndex (5,7,8),true,(82523/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[1, 96, 103, 22, 86, 85],⟨areaIndex (1,2,8),false,(129491/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[2, 97, 104, 23, 2],⟨areaIndex (2,3,8),false,(435147/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,4,5, false⟩,[3, 98, 105, 24, 9, 100],⟨areaIndex (4,5,8),true,(19699/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[5, 22, 105, 107, 14, 6],⟨areaIndex (1,2,7),true,(8151/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,1,3, false⟩,[6, 23, 106, 108, 90, 14, 117],⟨areaIndex (1,3,7),false,(282543/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,1,4, false⟩,[7, 24, 107, 109, 90, 116],⟨areaIndex (1,4,7),false,(101207/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[8, 25, 108, 110, 14, 114],⟨areaIndex (2,3,7),true,(168479/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(168479/1000000)⟩, ⟨areaIndex (1,4,7),false,(101207/200000)⟩, ⟨areaIndex (1,3,7),false,(282543/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(8151/62500)⟩, ⟨areaIndex (4,5,8),true,(19699/200000)⟩, ⟨areaIndex (2,3,8),false,(435147/1000000)⟩,
   ⟨areaIndex (1,2,8),false,(129491/200000)⟩, ⟨areaIndex (5,7,8),true,(82523/500000)⟩, ⟨areaIndex (2,3,4),false,(621147/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(22849/40000)⟩, ⟨areaIndex (1,2,5),true,(370419/1000000)⟩, ⟨areaIndex (3,7,8),true,(3181/20000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,2,9, false⟩,[9, 26, 109, 111, 36, 12],⟨areaIndex (2,7,9),true,(105263/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[10, 27, 110, 112, 9, 85],⟨areaIndex (3,4,7),false,(483029/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[11, 28, 111, 113, 63, 107],⟨areaIndex (3,5,7),false,(55101/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[49, 10, 110, 112, 116, 31, 102],⟨areaIndex (3,7,9),true,(25237/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,1,7, false⟩,[88, 8, 105, 107, 26, 27, 20],⟨areaIndex (1,7,8),true,(43447/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, false⟩,[89, 9, 106, 108, 20, 120],⟨areaIndex (2,3,8),true,(244301/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,5, true⟩,[4, 103, 17, 109, 126, 124, 22],⟨areaIndex (1,5,8),true,(4629/20000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,7, true⟩,[5, 104, 18, 110, 9, 8],⟨areaIndex (1,7,8),false,(45697/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,3,7, false⟩,[6, 105, 19, 111, 6],⟨areaIndex (3,7,8),false,(297029/1000000)⟩⟩, .regular ⟨.polynomial 24,[12, 31, 9],⟨areaIndex (1,2,3),true,(101949/250000)⟩⟩,
   .regular ⟨.polynomial 0,[4, 120, 113],⟨areaIndex (2,3,4),true,(430301/1000000)⟩⟩, .regular ⟨.polynomial 41,[120, 118, 18],⟨areaIndex (2,5,8),true,(175523/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(175523/500000)⟩, ⟨areaIndex (2,3,4),true,(430301/1000000)⟩, ⟨areaIndex (1,2,3),true,(101949/250000)⟩,
   ⟨areaIndex (3,7,8),false,(297029/1000000)⟩, ⟨areaIndex (1,7,8),false,(45697/125000)⟩, ⟨areaIndex (1,5,8),true,(4629/20000)⟩,
   ⟨areaIndex (2,3,8),true,(244301/1000000)⟩, ⟨areaIndex (1,7,8),true,(43447/250000)⟩, ⟨areaIndex (3,7,9),true,(25237/250000)⟩,
   ⟨areaIndex (3,5,7),false,(55101/125000)⟩, ⟨areaIndex (3,4,7),false,(483029/1000000)⟩, ⟨areaIndex (2,7,9),true,(105263/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 42,[121, 11, 32],⟨areaIndex (2,5,9),true,(400129/1000000)⟩⟩, .regular ⟨.polynomial 43,[116, 114, 17],⟨areaIndex (3,4,5),true,(56899/200000)⟩⟩,
   .regular ⟨.polynomial 26,[117, 25, 111],⟨areaIndex (3,4,7),true,(6901/20000)⟩⟩, .regular ⟨.polynomial 27,[5, 124, 25, 15, 76],⟨areaIndex (1,2,7),true,(139157/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[5, 125, 131, 127, 25],⟨areaIndex (2,3,7),true,(21091/125000)⟩⟩, .regular ⟨.polynomial 28,[6, 4, 130, 31, 78],⟨areaIndex (2,4,9),true,(71917/250000)⟩⟩,
   .regular ⟨.polynomial 29,[129, 5, 0, 127, 27],⟨areaIndex (2,7,9),true,(55989/500000)⟩⟩, .regular ⟨.polynomial 4,[139, 4, 41, 5, 16],⟨areaIndex (1,3,4),true,(34043/62500)⟩⟩,
   .regular ⟨.polynomial 5,[0, 121, 140, 123, 104],⟨areaIndex (1,3,8),true,(54333/200000)⟩⟩, .regular ⟨.polynomial 33,[141, 17, 43, 49, 18],⟨areaIndex (1,3,9),true,(172819/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[11, 123, 137, 125, 106],⟨areaIndex (2,3,8),true,(244661/1000000)⟩⟩, .regular ⟨.polynomial 7,[138, 122, 136, 124, 28],⟨areaIndex (3,5,9),true,(149403/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(149403/1000000)⟩, ⟨areaIndex (2,3,8),true,(244661/1000000)⟩, ⟨areaIndex (1,3,9),true,(172819/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(54333/200000)⟩, ⟨areaIndex (1,3,4),true,(34043/62500)⟩, ⟨areaIndex (2,7,9),true,(55989/500000)⟩,
   ⟨areaIndex (2,4,9),true,(71917/250000)⟩, ⟨areaIndex (2,3,7),true,(21091/125000)⟩, ⟨areaIndex (1,2,7),true,(139157/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(6901/20000)⟩, ⟨areaIndex (3,4,5),true,(56899/200000)⟩, ⟨areaIndex (2,5,9),true,(400129/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 44,[38, 127, 134, 10, 32],⟨areaIndex (4,5,8),true,(49659/500000)⟩⟩, .regular ⟨.polynomial 34,[13, 1, 12, 126, 86],⟨areaIndex (5,8,9),true,(62177/500000)⟩⟩,
   .regular ⟨.polynomial 10,[40, 48, 135, 6, 137, 146, 119],⟨areaIndex (4,5,7),true,(42731/200000)⟩⟩, .regular ⟨.polynomial 11,[136, 6, 134, 147, 15, 49, 120],⟨areaIndex (5,7,8),true,(34541/200000)⟩⟩,
   .regular ⟨.polynomial 35,[143, 145, 4, 12, 141, 44, 113],⟨areaIndex (1,3,7),true,(57423/500000)⟩⟩, .regular ⟨.polynomial 36,[9, 138, 14, 39, 0, 43, 90],⟨areaIndex (1,4,7),true,(76969/250000)⟩⟩,
   .regular ⟨.polynomial 37,[26, 40, 147, 145, 8, 139, 115],⟨areaIndex (1,3,7),true,(62323/500000)⟩⟩, .regular ⟨.polynomial 12,[151, 128, 47, 134, 0, 6, 28],⟨areaIndex (1,4,8),true,(105241/500000)⟩⟩,
   .regular ⟨.polynomial 13,[147, 149, 152, 13, 42, 28, 125],⟨areaIndex (5,7,9),true,(46577/200000)⟩⟩, .regular ⟨.polynomial 14,[17, 2, 16],⟨areaIndex (1,2,3),true,(432531/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[18, 4, 145],⟨areaIndex (1,2,4),true,(540033/1000000)⟩⟩, .regular ⟨.polynomial 15,[14, 3, 138],⟨areaIndex (1,3,4),true,(575147/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(575147/1000000)⟩, ⟨areaIndex (1,2,4),true,(540033/1000000)⟩, ⟨areaIndex (1,2,3),true,(432531/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(46577/200000)⟩, ⟨areaIndex (1,4,8),true,(105241/500000)⟩, ⟨areaIndex (1,3,7),true,(62323/500000)⟩,
   ⟨areaIndex (1,4,7),true,(76969/250000)⟩, ⟨areaIndex (1,3,7),true,(57423/500000)⟩, ⟨areaIndex (5,7,8),true,(34541/200000)⟩,
   ⟨areaIndex (4,5,7),true,(42731/200000)⟩, ⟨areaIndex (5,8,9),true,(62177/500000)⟩, ⟨areaIndex (4,5,8),true,(49659/500000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 39,[156, 5, 33],⟨areaIndex (1,5,7),true,(289899/1000000)⟩⟩, .regular ⟨.polynomial 16,[14, 147, 140],⟨areaIndex (2,3,4),true,(430661/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[149, 147, 11],⟨areaIndex (2,4,5),true,(79931/200000)⟩⟩, .regular ⟨.polynomial 18,[148, 146, 11],⟨areaIndex (2,5,8),true,(71741/200000)⟩⟩,
   .regular ⟨.polynomial 19,[149, 21, 7],⟨areaIndex (2,5,9),true,(437863/1000000)⟩⟩, .regular ⟨.polynomial 45,[144, 142, 16],⟨areaIndex (3,4,5),true,(142659/500000)⟩⟩,
   .support 46 ⟨areaIndex (4,5,7), areaIndex (1,4,7), areaIndex (1,4,5), (1023/1000)⟩ [15, 43] ⟨areaIndex (1,4,5),true,(1687/15625)⟩, .support 40 ⟨areaIndex (1,3,8), areaIndex (1,7,8), areaIndex (3,7,8), (1023/1000)⟩ [22, 35] ⟨areaIndex (3,7,8),true,(174583/1000000)⟩,
   .support 40 ⟨areaIndex (1,3,8), areaIndex (1,7,8), areaIndex (3,7,8), (1023/1000)⟩ [35, 36] ⟨areaIndex (1,3,8),false,(462199/1000000)⟩, .regular ⟨.polynomial 21,[11],⟨areaIndex (1,2,5),true,(432531/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[4],⟨areaIndex (2,3,5),false,(357341/500000)⟩⟩, .regular ⟨.polynomial 23,[9],⟨areaIndex (2,4,5),false,(569339/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(569339/1000000)⟩, ⟨areaIndex (2,3,5),false,(357341/500000)⟩, ⟨areaIndex (1,2,5),true,(432531/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(462199/1000000)⟩, ⟨areaIndex (3,7,8),true,(174583/1000000)⟩, ⟨areaIndex (1,4,5),true,(1687/15625)⟩,
   ⟨areaIndex (3,4,5),true,(142659/500000)⟩, ⟨areaIndex (2,5,9),true,(437863/1000000)⟩, ⟨areaIndex (2,5,8),true,(71741/200000)⟩,
   ⟨areaIndex (2,4,5),true,(79931/200000)⟩, ⟨areaIndex (2,3,4),true,(430661/1000000)⟩, ⟨areaIndex (1,5,7),true,(289899/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 23,[9],⟨areaIndex (2,3,4),false,(120069/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[55, 156, 44, 33, 27, 162, 148],⟨areaIndex (3,7,9),true,(20893/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,5,8, true⟩,[141, 31, 167, 34, 43, 10, 24],⟨areaIndex (5,7,8),true,(7337/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[2, 154, 161, 28, 144, 143],⟨areaIndex (1,2,8),false,(128601/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,4,5, false⟩,[3, 155, 162, 29, 13, 10],⟨areaIndex (4,5,8),true,(106109/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[5, 26, 162, 164, 18, 7],⟨areaIndex (1,2,7),true,(31773/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,1,3, false⟩,[6, 27, 163, 165, 147, 18, 174],⟨areaIndex (1,3,7),false,(274327/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,1,4, false⟩,[7, 28, 164, 166, 147, 12],⟨areaIndex (1,4,7),false,(50477/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,9, false⟩,[8, 29, 165, 167, 38, 15],⟨areaIndex (2,7,9),true,(118513/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[9, 30, 166, 168, 8, 141],⟨areaIndex (3,4,7),false,(93713/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[10, 31, 167, 169, 11, 16],⟨areaIndex (3,5,7),false,(217297/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,7, false⟩,[143, 6, 160, 162, 28, 29, 22],⟨areaIndex (1,7,8),true,(103457/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(103457/500000)⟩, ⟨areaIndex (3,5,7),false,(217297/500000)⟩, ⟨areaIndex (3,4,7),false,(93713/200000)⟩,
   ⟨areaIndex (2,7,9),true,(118513/1000000)⟩, ⟨areaIndex (1,4,7),false,(50477/100000)⟩, ⟨areaIndex (1,3,7),false,(274327/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(31773/200000)⟩, ⟨areaIndex (4,5,8),true,(106109/1000000)⟩, ⟨areaIndex (1,2,8),false,(128601/200000)⟩,
   ⟨areaIndex (5,7,8),true,(7337/40000)⟩, ⟨areaIndex (3,7,9),true,(20893/200000)⟩, ⟨areaIndex (2,3,4),false,(120069/200000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,2,3, false⟩,[144, 7, 161, 163, 22, 175],⟨areaIndex (2,3,8),true,(122373/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,5, true⟩,[3, 158, 17, 164, 181, 18, 24],⟨areaIndex (1,5,8),true,(121469/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,7, true⟩,[4, 159, 18, 165, 7, 6],⟨areaIndex (1,7,8),false,(358847/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,3,7, false⟩,[5, 160, 19, 166, 5],⟨areaIndex (3,7,8),false,(56513/200000)⟩⟩,
   .regular ⟨.polynomial 47,[10, 34, 175],⟨areaIndex (1,2,4),true,(559741/1000000)⟩⟩, .regular ⟨.polynomial 48,[11, 5, 172],⟨areaIndex (1,2,8),true,(458779/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[5, 176, 169],⟨areaIndex (2,3,4),true,(215373/500000)⟩⟩, .regular ⟨.polynomial 41,[176, 174, 16],⟨areaIndex (2,5,8),true,(14777/40000)⟩⟩,
   .regular ⟨.polynomial 42,[177, 11, 35],⟨areaIndex (2,5,9),true,(222199/500000)⟩⟩, .regular ⟨.polynomial 43,[172, 170, 16],⟨areaIndex (3,4,5),true,(292109/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[173, 26, 167],⟨areaIndex (3,4,7),true,(360583/1000000)⟩⟩, .regular ⟨.polynomial 49,[6, 180, 25, 182, 23],⟨areaIndex (1,2,7),true,(40521/250000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(40521/250000)⟩, ⟨areaIndex (3,4,7),true,(360583/1000000)⟩, ⟨areaIndex (3,4,5),true,(292109/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(222199/500000)⟩, ⟨areaIndex (2,5,8),true,(14777/40000)⟩, ⟨areaIndex (2,3,4),true,(215373/500000)⟩,
   ⟨areaIndex (1,2,8),true,(458779/1000000)⟩, ⟨areaIndex (1,2,4),true,(559741/1000000)⟩, ⟨areaIndex (3,7,8),false,(56513/200000)⟩,
   ⟨areaIndex (1,7,8),false,(358847/1000000)⟩, ⟨areaIndex (1,5,8),true,(121469/500000)⟩, ⟨areaIndex (2,3,8),true,(122373/500000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 3,[5, 181, 187, 183, 24],⟨areaIndex (2,3,7),true,(169359/1000000)⟩⟩, .regular ⟨.polynomial 28,[6, 4, 186, 34, 26],⟨areaIndex (2,4,9),true,(319849/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[185, 5, 0, 183, 26],⟨areaIndex (2,7,9),true,(124837/1000000)⟩⟩, .regular ⟨.polynomial 4,[195, 4, 44, 5, 16],⟨areaIndex (1,3,4),true,(586629/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[0, 177, 196, 179, 160],⟨areaIndex (1,3,8),true,(140783/500000)⟩⟩, .regular ⟨.polynomial 33,[197, 27, 46, 53, 18],⟨areaIndex (1,3,9),true,(188531/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[198, 177, 0, 179, 33],⟨areaIndex (3,5,9),true,(159881/1000000)⟩⟩, .regular ⟨.polynomial 6,[12, 180, 194, 182, 163],⟨areaIndex (2,3,8),true,(122383/500000)⟩⟩,
   .regular ⟨.polynomial 44,[41, 183, 190, 10, 31],⟨areaIndex (4,5,8),true,(107161/1000000)⟩⟩, .regular ⟨.polynomial 51,[35, 2, 201, 12, 34],⟨areaIndex (1,5,9),true,(473617/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[14, 3, 13, 183, 35],⟨areaIndex (5,8,9),true,(17559/125000)⟩⟩, .regular ⟨.polynomial 10,[44, 52, 192, 7, 194, 203, 176],⟨areaIndex (4,5,7),true,(231607/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(231607/1000000)⟩, ⟨areaIndex (5,8,9),true,(17559/125000)⟩, ⟨areaIndex (1,5,9),true,(473617/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(107161/1000000)⟩, ⟨areaIndex (2,3,8),true,(122383/500000)⟩, ⟨areaIndex (3,5,9),true,(159881/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(188531/1000000)⟩, ⟨areaIndex (1,3,8),true,(140783/500000)⟩, ⟨areaIndex (1,3,4),true,(586629/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(124837/1000000)⟩, ⟨areaIndex (2,4,9),true,(319849/1000000)⟩, ⟨areaIndex (2,3,7),true,(169359/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 52,[5, 18, 15, 7, 197, 22, 37],⟨areaIndex (1,8,9),true,(309327/1000000)⟩⟩, .regular ⟨.polynomial 53,[194, 0, 192, 3, 17, 202, 176],⟨areaIndex (5,7,8),true,(187369/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[10, 195, 15, 40, 55, 47, 39],⟨areaIndex (1,4,7),true,(364267/1000000)⟩⟩, .regular ⟨.polynomial 37,[37, 41, 204, 202, 9, 196, 172],⟨areaIndex (1,3,7),true,(135147/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[177, 29, 1, 9, 205, 18, 208],⟨areaIndex (4,7,9),false,(500369/1000000)⟩⟩, .regular ⟨.polynomial 12,[209, 186, 52, 192, 1, 8, 30],⟨areaIndex (1,4,8),true,(225053/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[205, 207, 210, 15, 44, 40, 183],⟨areaIndex (5,7,9),true,(255341/1000000)⟩⟩, .regular ⟨.polynomial 14,[19, 3, 18],⟨areaIndex (1,2,3),true,(46659/100000)⟩⟩,
   .regular ⟨.polynomial 38,[20, 5, 203],⟨areaIndex (1,2,4),true,(619351/1000000)⟩⟩, .regular ⟨.polynomial 15,[16, 3, 196],⟨areaIndex (1,3,4),true,(599619/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[214, 6, 35],⟨areaIndex (1,5,7),true,(153307/500000)⟩⟩, .regular ⟨.polynomial 16,[15, 205, 198],⟨areaIndex (2,3,4),true,(215383/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(215383/500000)⟩, ⟨areaIndex (1,5,7),true,(153307/500000)⟩, ⟨areaIndex (1,3,4),true,(599619/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(619351/1000000)⟩, ⟨areaIndex (1,2,3),true,(46659/100000)⟩, ⟨areaIndex (5,7,9),true,(255341/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(225053/1000000)⟩, ⟨areaIndex (4,7,9),false,(500369/1000000)⟩, ⟨areaIndex (1,3,7),true,(135147/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(364267/1000000)⟩, ⟨areaIndex (5,7,8),true,(187369/1000000)⟩, ⟨areaIndex (1,8,9),true,(309327/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 17,[207, 205, 12],⟨areaIndex (2,4,5),true,(417607/1000000)⟩⟩, .regular ⟨.polynomial 18,[206, 204, 11],⟨areaIndex (2,5,8),true,(373369/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[207, 23, 7],⟨areaIndex (2,5,9),true,(236589/500000)⟩⟩, .regular ⟨.polynomial 45,[202, 200, 18],⟨areaIndex (3,4,5),true,(293161/1000000)⟩⟩,
   .support 46 ⟨areaIndex (4,5,7), areaIndex (1,4,7), areaIndex (1,4,5), (1023/1000)⟩ [16, 44] ⟨areaIndex (1,4,5),true,(117327/1000000)⟩, .support 40 ⟨areaIndex (1,3,8), areaIndex (1,7,8), areaIndex (3,7,8), (1023/1000)⟩ [24, 38] ⟨areaIndex (3,7,8),true,(91399/500000)⟩,
   .support 40 ⟨areaIndex (1,3,8), areaIndex (1,7,8), areaIndex (3,7,8), (1023/1000)⟩ [38, 39] ⟨areaIndex (1,3,8),false,(217619/500000)⟩, .regular ⟨.polynomial 21,[11],⟨areaIndex (1,2,5),true,(46659/100000)⟩⟩,
   .regular ⟨.polynomial 22,[4],⟨areaIndex (2,3,5),false,(706839/1000000)⟩⟩, .regular ⟨.polynomial 23,[9],⟨areaIndex (2,4,5),false,(284617/500000)⟩⟩,
   .regular ⟨.polynomial 23,[9],⟨areaIndex (2,3,4),false,(582393/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[55, 214, 47, 35, 29, 220, 206],⟨areaIndex (3,7,9),true,(1669/15625)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(1669/15625)⟩, ⟨areaIndex (2,3,4),false,(582393/1000000)⟩, ⟨areaIndex (2,4,5),false,(284617/500000)⟩,
   ⟨areaIndex (2,3,5),false,(706839/1000000)⟩, ⟨areaIndex (1,2,5),true,(46659/100000)⟩, ⟨areaIndex (1,3,8),false,(217619/500000)⟩,
   ⟨areaIndex (3,7,8),true,(91399/500000)⟩, ⟨areaIndex (1,4,5),true,(117327/1000000)⟩, ⟨areaIndex (3,4,5),true,(293161/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(236589/500000)⟩, ⟨areaIndex (2,5,8),true,(373369/1000000)⟩, ⟨areaIndex (2,4,5),true,(417607/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,9), 7,3,5, false⟩,[199, 33, 225, 36, 228, 223, 29],⟨areaIndex (3,5,7),true,(329809/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,5,8, true⟩,[200, 34, 226, 37, 47, 11, 26],⟨areaIndex (5,7,8),true,(200703/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[3, 213, 220, 30, 203, 202],⟨areaIndex (1,2,8),false,(63891/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[4, 214, 221, 31, 7, 231, 10],⟨areaIndex (1,5,8),true,(251143/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,4,5, false⟩,[5, 215, 222, 32, 15, 12],⟨areaIndex (4,5,8),true,(113499/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,4,5, false⟩,[8, 4, 222, 40, 16, 13],⟨areaIndex (4,5,7),true,(9337/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[8, 0, 223, 225, 21, 10],⟨areaIndex (1,2,7),true,(88709/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,1,4, false⟩,[9, 1, 224, 226, 207, 14],⟨areaIndex (1,4,7),false,(503191/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,1,8, false⟩,[10, 2, 225, 227, 5, 26, 4],⟨areaIndex (1,7,8),false,(44043/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,9, false⟩,[11, 3, 226, 228, 43, 18],⟨areaIndex (2,7,9),true,(64781/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[12, 4, 227, 229, 11, 202],⟨areaIndex (3,4,7),false,(228227/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[13, 5, 228, 230, 14, 19],⟨areaIndex (3,5,7),false,(21399/50000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(21399/50000)⟩, ⟨areaIndex (3,4,7),false,(228227/500000)⟩, ⟨areaIndex (2,7,9),true,(64781/500000)⟩,
   ⟨areaIndex (1,7,8),false,(44043/125000)⟩, ⟨areaIndex (1,4,7),false,(503191/1000000)⟩, ⟨areaIndex (1,2,7),true,(88709/500000)⟩,
   ⟨areaIndex (4,5,7),true,(9337/40000)⟩, ⟨areaIndex (4,5,8),true,(113499/1000000)⟩, ⟨areaIndex (1,5,8),true,(251143/1000000)⟩,
   ⟨areaIndex (1,2,8),false,(63891/100000)⟩, ⟨areaIndex (5,7,8),true,(200703/1000000)⟩, ⟨areaIndex (3,5,7),true,(329809/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[14, 6, 229, 231, 14],⟨areaIndex (4,5,7),false,(191617/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,3, false⟩,[205, 8, 222, 224, 27, 241],⟨areaIndex (1,3,8),true,(284633/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, false⟩,[206, 9, 223, 225, 26, 237],⟨areaIndex (2,3,8),true,(244771/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,3,7, false⟩,[4, 220, 21, 226, 4],⟨areaIndex (3,7,8),false,(135227/500000)⟩⟩,
   .regular ⟨.polynomial 47,[9, 37, 235],⟨areaIndex (1,2,4),true,(126937/200000)⟩⟩, .regular ⟨.polynomial 55,[3, 35, 228],⟨areaIndex (1,3,4),true,(301343/500000)⟩⟩,
   .regular ⟨.polynomial 0,[3, 236, 229],⟨areaIndex (2,3,4),true,(430771/1000000)⟩⟩, .regular ⟨.polynomial 25,[238, 236, 13],⟨areaIndex (2,4,5),true,(16777/40000)⟩⟩,
   .regular ⟨.polynomial 41,[237, 235, 18],⟨areaIndex (2,5,8),true,(386703/1000000)⟩⟩, .regular ⟨.polynomial 42,[238, 11, 38],⟨areaIndex (2,5,9),true,(477903/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[233, 231, 17],⟨areaIndex (3,4,5),true,(299499/1000000)⟩⟩, .regular ⟨.polynomial 26,[234, 29, 228],⟨areaIndex (3,4,7),true,(184399/500000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(184399/500000)⟩, ⟨areaIndex (3,4,5),true,(299499/1000000)⟩, ⟨areaIndex (2,5,9),true,(477903/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(386703/1000000)⟩, ⟨areaIndex (2,4,5),true,(16777/40000)⟩, ⟨areaIndex (2,3,4),true,(430771/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(301343/500000)⟩, ⟨areaIndex (1,2,4),true,(126937/200000)⟩, ⟨areaIndex (3,7,8),false,(135227/500000)⟩,
   ⟨areaIndex (2,3,8),true,(244771/1000000)⟩, ⟨areaIndex (1,3,8),true,(284633/1000000)⟩, ⟨areaIndex (4,5,7),false,(191617/500000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 56,[6, 249, 54, 45, 221],⟨areaIndex (1,3,7),true,(69733/500000)⟩⟩, .regular ⟨.polynomial 49,[8, 242, 29, 244, 27],⟨areaIndex (1,2,7),true,(179923/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[7, 4, 247, 6, 29],⟨areaIndex (2,4,9),true,(173217/500000)⟩⟩, .regular ⟨.polynomial 29,[246, 5, 0, 244, 29],⟨areaIndex (2,7,9),true,(67339/500000)⟩⟩,
   .regular ⟨.polynomial 4,[256, 4, 3, 5, 16],⟨areaIndex (1,3,4),true,(619851/1000000)⟩⟩, .regular ⟨.polynomial 5,[0, 238, 257, 240, 221],⟨areaIndex (1,3,8),true,(289409/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[258, 30, 5, 59, 18],⟨areaIndex (1,3,9),true,(101681/500000)⟩⟩, .regular ⟨.polynomial 50,[259, 238, 0, 240, 36],⟨areaIndex (3,5,9),true,(86477/500000)⟩⟩,
   .regular ⟨.polynomial 6,[13, 241, 255, 243, 224],⟨areaIndex (2,3,8),true,(61193/250000)⟩⟩, .regular ⟨.polynomial 44,[13, 244, 251, 10, 34],⟨areaIndex (4,5,8),true,(57401/500000)⟩⟩,
   .regular ⟨.polynomial 57,[55, 34, 259, 10, 53],⟨areaIndex (1,3,7),true,(146307/1000000)⟩⟩, .regular ⟨.polynomial 58,[254, 34, 252, 11, 22],⟨areaIndex (2,3,7),true,(42383/250000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(42383/250000)⟩, ⟨areaIndex (1,3,7),true,(146307/1000000)⟩, ⟨areaIndex (4,5,8),true,(57401/500000)⟩,
   ⟨areaIndex (2,3,8),true,(61193/250000)⟩, ⟨areaIndex (3,5,9),true,(86477/500000)⟩, ⟨areaIndex (1,3,9),true,(101681/500000)⟩,
   ⟨areaIndex (1,3,8),true,(289409/1000000)⟩, ⟨areaIndex (1,3,4),true,(619851/1000000)⟩, ⟨areaIndex (2,7,9),true,(67339/500000)⟩,
   ⟨areaIndex (2,4,9),true,(173217/500000)⟩, ⟨areaIndex (1,2,7),true,(179923/1000000)⟩, ⟨areaIndex (1,3,7),true,(69733/500000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 10,[16, 1, 253, 7, 255, 264, 237],⟨areaIndex (4,5,7),true,(252701/1000000)⟩⟩, .regular ⟨.polynomial 36,[29, 40, 8, 254, 2, 17, 13],⟨areaIndex (1,2,5),false,(320859/500000)⟩⟩,
   .regular ⟨.polynomial 36,[9, 255, 14, 42, 3, 18, 41],⟨areaIndex (1,4,7),true,(411817/1000000)⟩⟩, .regular ⟨.polynomial 59,[236, 42, 249, 43, 8, 19, 10],⟨areaIndex (2,5,9),false,(406099/500000)⟩⟩,
   .regular ⟨.polynomial 60,[5, 19, 46, 44, 10, 257, 43],⟨areaIndex (1,7,8),true,(238787/1000000)⟩⟩, .regular ⟨.polynomial 37,[41, 45, 266, 264, 10, 258, 1],⟨areaIndex (1,3,7),true,(30809/200000)⟩⟩,
   .regular ⟨.polynomial 54,[239, 30, 3, 10, 267, 19, 270],⟨areaIndex (4,7,9),false,(468049/1000000)⟩⟩, .regular ⟨.polynomial 12,[271, 248, 56, 254, 1, 9, 31],⟨areaIndex (1,4,8),true,(47929/200000)⟩⟩,
   .regular ⟨.polynomial 14,[18, 2, 8],⟨areaIndex (1,2,3),true,(1007/2000)⟩⟩, .regular ⟨.polynomial 38,[19, 6, 264],⟨areaIndex (1,2,4),true,(34237/50000)⟩⟩,
   .regular ⟨.polynomial 38,[246, 20, 265],⟨areaIndex (1,4,7),false,(502959/1000000)⟩⟩, .regular ⟨.polynomial 15,[17, 3, 258],⟨areaIndex (1,3,4),true,(311027/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(311027/500000)⟩, ⟨areaIndex (1,4,7),false,(502959/1000000)⟩, ⟨areaIndex (1,2,4),true,(34237/50000)⟩,
   ⟨areaIndex (1,2,3),true,(1007/2000)⟩, ⟨areaIndex (1,4,8),true,(47929/200000)⟩, ⟨areaIndex (4,7,9),false,(468049/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(30809/200000)⟩, ⟨areaIndex (1,7,8),true,(238787/1000000)⟩, ⟨areaIndex (2,5,9),false,(406099/500000)⟩,
   ⟨areaIndex (1,4,7),true,(411817/1000000)⟩, ⟨areaIndex (1,2,5),false,(320859/500000)⟩, ⟨areaIndex (4,5,7),true,(252701/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 39,[276, 6, 36],⟨areaIndex (1,5,7),true,(166063/500000)⟩⟩, .regular ⟨.polynomial 61,[2, 274, 6],⟨areaIndex (1,4,9),false,(109751/125000)⟩⟩,
   .regular ⟨.polynomial 16,[17, 268, 261],⟨areaIndex (2,3,4),true,(107693/250000)⟩⟩, .regular ⟨.polynomial 17,[270, 268, 14],⟨areaIndex (2,4,5),true,(438701/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[263, 261, 18],⟨areaIndex (3,4,5),true,(150401/500000)⟩⟩, .support 46 ⟨areaIndex (4,5,7), areaIndex (1,4,7), areaIndex (1,4,5), (1023/1000)⟩ [16, 6] ⟨areaIndex (1,4,5),true,(6423/50000)⟩,
   .support 40 ⟨areaIndex (1,3,8), areaIndex (1,7,8), areaIndex (3,7,8), (1023/1000)⟩ [24, 45] ⟨areaIndex (3,7,8),true,(18973/100000)⟩, .support 40 ⟨areaIndex (1,3,8), areaIndex (1,7,8), areaIndex (3,7,8), (1023/1000)⟩ [39, 46] ⟨areaIndex (1,3,8),false,(6446/15625)⟩,
   .regular ⟨.polynomial 21,[11],⟨areaIndex (1,2,5),true,(1007/2000)⟩⟩, .regular ⟨.polynomial 21,[19],⟨areaIndex (1,2,3),false,(320859/500000)⟩⟩,
   .regular ⟨.polynomial 22,[5],⟨areaIndex (2,3,5),false,(349599/500000)⟩⟩, .regular ⟨.polynomial 23,[8],⟨areaIndex (2,4,5),false,(142307/250000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(142307/250000)⟩, ⟨areaIndex (2,3,5),false,(349599/500000)⟩, ⟨areaIndex (1,2,3),false,(320859/500000)⟩,
   ⟨areaIndex (1,2,5),true,(1007/2000)⟩, ⟨areaIndex (1,3,8),false,(6446/15625)⟩, ⟨areaIndex (3,7,8),true,(18973/100000)⟩,
   ⟨areaIndex (1,4,5),true,(6423/50000)⟩, ⟨areaIndex (3,4,5),true,(150401/500000)⟩, ⟨areaIndex (2,4,5),true,(438701/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(107693/250000)⟩, ⟨areaIndex (1,4,9),false,(109751/125000)⟩, ⟨areaIndex (1,5,7),true,(166063/500000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 23,[8],⟨areaIndex (2,3,4),false,(561299/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[58, 276, 20, 35, 30, 282, 268],⟨areaIndex (3,7,9),true,(13633/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,3,5, false⟩,[261, 34, 287, 36, 290, 285, 30],⟨areaIndex (3,5,7),true,(69071/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,4,5, false⟩,[2, 274, 281, 30, 11, 10],⟨areaIndex (4,5,8),true,(61263/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,4,5, false⟩,[5, 1, 281, 28, 12, 11],⟨areaIndex (4,5,7),true,(256697/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[5, 0, 282, 284, 19, 8],⟨areaIndex (1,2,7),true,(194133/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[6, 1, 283, 285, 7, 13],⟨areaIndex (3,5,7),false,(84317/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,3, false⟩,[259, 3, 276, 278, 19, 295],⟨areaIndex (1,3,8),true,(289929/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[2, 29, 287],⟨areaIndex (1,2,4),true,(13979/20000)⟩⟩, .regular ⟨.polynomial 47,[269, 3, 288],⟨areaIndex (1,4,7),false,(488749/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[2, 26, 281],⟨areaIndex (1,3,4),true,(311287/500000)⟩⟩, .regular ⟨.polynomial 1,[35, 288, 8],⟨areaIndex (2,3,5),true,(607887/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(607887/1000000)⟩, ⟨areaIndex (1,3,4),true,(311287/500000)⟩, ⟨areaIndex (1,4,7),false,(488749/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(13979/20000)⟩, ⟨areaIndex (1,3,8),true,(289929/1000000)⟩, ⟨areaIndex (3,5,7),false,(84317/200000)⟩,
   ⟨areaIndex (1,2,7),true,(194133/1000000)⟩, ⟨areaIndex (4,5,7),true,(256697/1000000)⟩, ⟨areaIndex (4,5,8),true,(61263/500000)⟩,
   ⟨areaIndex (3,5,7),true,(69071/200000)⟩, ⟨areaIndex (3,7,9),true,(13633/125000)⟩, ⟨areaIndex (2,3,4),false,(561299/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 25,[291, 289, 7],⟨areaIndex (2,4,5),true,(442697/1000000)⟩⟩, .regular ⟨.polynomial 43,[284, 282, 9],⟨areaIndex (3,4,5),true,(154263/500000)⟩⟩,
   .regular ⟨.polynomial 26,[285, 19, 279],⟨areaIndex (3,4,7),true,(37573/100000)⟩⟩, .regular ⟨.polynomial 62,[311, 21, 310, 6, 37],⟨areaIndex (0,1,4),true,(119911/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[5, 301, 45, 37, 26],⟨areaIndex (1,3,7),true,(10083/62500)⟩⟩, .regular ⟨.polynomial 49,[8, 294, 20, 296, 17],⟨areaIndex (1,2,7),true,(39291/200000)⟩⟩,
   .regular ⟨.polynomial 4,[306, 3, 1, 4, 11],⟨areaIndex (1,3,4),true,(164551/250000)⟩⟩, .regular ⟨.polynomial 33,[307, 17, 2, 47, 12],⟨areaIndex (1,3,9),true,(55743/250000)⟩⟩,
   .regular ⟨.polynomial 50,[308, 287, 0, 289, 24],⟨areaIndex (3,5,9),true,(186889/1000000)⟩⟩, .regular ⟨.polynomial 63,[5, 8, 313, 12, 283],⟨areaIndex (1,4,5),true,(133949/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[43, 20, 307, 7, 39],⟨areaIndex (1,3,7),true,(170617/1000000)⟩⟩, .regular ⟨.polynomial 10,[10, 0, 300, 4, 302, 311, 25],⟨areaIndex (4,5,7),true,(300923/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(300923/1000000)⟩, ⟨areaIndex (1,3,7),true,(170617/1000000)⟩, ⟨areaIndex (1,4,5),true,(133949/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(186889/1000000)⟩, ⟨areaIndex (1,3,9),true,(55743/250000)⟩, ⟨areaIndex (1,3,4),true,(164551/250000)⟩,
   ⟨areaIndex (1,2,7),true,(39291/200000)⟩, ⟨areaIndex (1,3,7),true,(10083/62500)⟩, ⟨areaIndex (0,1,4),true,(119911/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(37573/100000)⟩, ⟨areaIndex (3,4,5),true,(154263/500000)⟩, ⟨areaIndex (2,4,5),true,(442697/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 64,[25, 34, 3, 15, 305, 2, 5],⟨areaIndex (2,5,9),false,(178827/250000)⟩⟩, .regular ⟨.polynomial 35,[13, 310, 4, 7, 306, 36, 0],⟨areaIndex (1,3,7),true,(86771/500000)⟩⟩,
   .regular ⟨.polynomial 36,[7, 303, 11, 29, 0, 13, 27],⟨areaIndex (1,4,7),true,(58499/125000)⟩⟩, .regular ⟨.polynomial 36,[8, 304, 12, 30, 1, 14, 17],⟨areaIndex (2,3,5),true,(10461/15625)⟩⟩,
   .regular ⟨.polynomial 36,[18, 29, 9, 305, 13, 31, 15],⟨areaIndex (1,3,7),false,(8253/40000)⟩⟩, .regular ⟨.polynomial 37,[27, 32, 314, 1, 9, 306, 0],⟨areaIndex (2,5,9),true,(66843/100000)⟩⟩,
   .regular ⟨.polynomial 54,[40, 23, 3, 9, 315, 16, 318],⟨areaIndex (4,7,9),false,(419099/1000000)⟩⟩, .regular ⟨.polynomial 65,[10, 310, 1, 16, 312, 7, 0],⟨areaIndex (2,3,5),true,(707507/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(707507/1000000)⟩, ⟨areaIndex (4,7,9),false,(419099/1000000)⟩, ⟨areaIndex (2,5,9),true,(66843/100000)⟩,
   ⟨areaIndex (1,3,7),false,(8253/40000)⟩, ⟨areaIndex (2,3,5),true,(10461/15625)⟩, ⟨areaIndex (1,4,7),true,(58499/125000)⟩,
   ⟨areaIndex (1,3,7),true,(86771/500000)⟩, ⟨areaIndex (2,5,9),false,(178827/250000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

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
  exact false_of_endpoints (l := 0) (u := 33)
    (index := areaIndex (2,3,5)) (low := (707507/1000000))
    (high := (349599/500000)) hb24
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmpmmppStage0
