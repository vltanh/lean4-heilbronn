module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage CS_HA/rmppmm-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSHA.RmppmmStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((2004/15625),(597291/1000000)), ((53341/500000),(201211/500000)), ((95331/200000),(415473/500000)), ((606731/1000000),(907/1000)), ((20003/62500),(82131/100000)), ((121231/200000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((95749/200000),(415297/500000)), ((51627/250000),(315447/500000)), ((53341/500000),(141137/250000)), ((177361/500000),(13136/15625)), ((823031/1000000),(1)), ((179013/500000),(729297/1000000))]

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
   Bracket.fact (1,7,8) true, Bracket.fact (2,7,8) true, Bracket.fact (7,8,9) false,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) false,
   Bracket.fact (5,7,9) true, Bracket.fact (5,8,9) true, Bracket.fact (0,2,7) true,
   Bracket.fact (0,2,8) true, Bracket.fact (4,7,9) true, Bracket.fact (3,5,7) true,
   Bracket.fact (4,8,9) true, Bracket.fact (3,5,8) true, Bracket.fact (1,5,7) false,
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true,
   Bracket.fact (0,4,8) true, Bracket.fact (1,3,7) false, Bracket.fact (2,4,7) false,
   Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false, Bracket.fact (0,8,9) false,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (1,4,8) true,
   Bracket.fact (2,4,8) true]

def seeds : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(174193612307/200000000000)⟩, ⟨areaIndex (2,5,7),false,(65465777957/100000000000)⟩, ⟨areaIndex (2,4,9),false,(637558015279/1000000000000)⟩,
   ⟨areaIndex (2,3,5),false,(191134217/200000000)⟩, ⟨areaIndex (2,3,4),false,(665387549/1000000000)⟩, ⟨areaIndex (1,3,5),false,(495039287/500000000)⟩,
   ⟨areaIndex (1,2,3),false,(82113431/125000000)⟩, ⟨areaIndex (0,4,5),false,(1118706351/1562500000)⟩, ⟨areaIndex (0,3,5),false,(13621/15625)⟩,
   ⟨areaIndex (0,1,4),false,(81577504051/125000000000)⟩, ⟨areaIndex (0,1,3),false,(360962357599/500000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(347/500)⟩,
   ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(20003/62500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(9472132013/15625000000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(279/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(14834190121/100000000000)⟩,
   ⟨areaIndex (0,2,4),true,(383115048363/1000000000000)⟩, ⟨areaIndex (0,2,3),true,(2850588009/8000000000)⟩, ⟨areaIndex (0,1,8),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(1047245857/7812500000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (174193612307/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,7) false false
      [((1),[2, 9]), ((1),[5, 8]), ((-1),[2, 5])] (65465777957/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (637558015279/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (191134217/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (665387549/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (495039287/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,3) true false
      [((1),[2, 3]), ((-1),[1, 3])] (82113431/125000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (1118706351/1562500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (13621/15625) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (81577504051/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (360962357599/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (20003/62500) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (9472132013/15625000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (14834190121/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (383115048363/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (2850588009/8000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (1047245857/7812500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (2,5,9) 8

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨2,0,3,5,7⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨2,3,5,7,9⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨5,2,3,4,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨5,2,7,8,9⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨9,2,3,4,5⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨9,2,5,7,8⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 0 4 1 2 3 7

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 0 4 2 5 7 8

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 0 8 1 2 3 5

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 3 5 0 2 4 8

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .affine (2,4,5,8)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (2,5,7,8)

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .affine (2,7,8,9)

def clause18 : Clause := [(relation18.index facts false).getD []]

def terms19 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause19 : Clause := [(terms19.index facts).getD []]

theorem clause19_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause19).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms19 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms19,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms20 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause20 : Clause := [(terms20.index facts).getD []]

theorem clause20_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause20).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms20 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms20,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms21 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause21 : Clause := [(terms21.index facts).getD []]

theorem clause21_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause21).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms21 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms21,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms22 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(3,7,8)]), ((1),[(5,7,8)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 3 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation23 : Relation := .fan (1,2,3) 7

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .fan (2,3,4) 7

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .fan (2,5,7) 8

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .plucker ⟨2,1,3,5,7⟩

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .six 2 3 5 7 8 9

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .six 4 8 0 2 3 5

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (1,2,3,7)

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .fan (2,8,9) 7

def clause30 : Clause := [(relation30.index facts false).getD []]

def terms31 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause31 : Clause := [(terms31.index facts).getD []]

theorem clause31_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause31).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms31 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms31,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation32 : Relation := .plucker ⟨4,0,2,3,5⟩

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .six 2 5 0 3 4 8

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .affine (0,3,5,8)

def clause34 : Clause := [(relation34.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   clause19_holds S hs,
   clause20_holds S hs,
   clause21_holds S hs,
   clause22_holds S hs,
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   clause31_holds S hs,
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[0, 21, 12],⟨areaIndex (2,8,9),false,(684969/1000000)⟩⟩, .regular ⟨.polynomial 1,[45, 36, 43, 40, 10],⟨areaIndex (0,2,5),true,(94353/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[46, 32, 44, 34, 12],⟨areaIndex (1,2,5),true,(22807/200000)⟩⟩, .regular ⟨.polynomial 3,[43, 25, 1, 29, 6],⟨areaIndex (0,2,7),true,(113207/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[30, 24, 29, 26, 7],⟨areaIndex (2,7,9),true,(47343/500000)⟩⟩, .regular ⟨.polynomial 5,[35, 31, 34, 32, 11],⟨areaIndex (3,5,7),true,(92037/500000)⟩⟩,
   .regular ⟨.polynomial 6,[33, 23, 31, 25, 10],⟨areaIndex (3,5,9),true,(109997/1000000)⟩⟩, .regular ⟨.polynomial 7,[31, 0, 27, 26, 10],⟨areaIndex (4,5,9),true,(104373/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[35, 22, 29, 2, 9],⟨areaIndex (3,5,8),true,(62369/500000)⟩⟩, .regular ⟨.polynomial 9,[30, 22, 29, 23, 10],⟨areaIndex (5,8,9),true,(559/5000)⟩⟩,
   .regular ⟨.polynomial 10,[35, 2, 30, 27, 12],⟨areaIndex (3,5,9),true,(116457/1000000)⟩⟩, .regular ⟨.polynomial 11,[31, 22, 6, 1, 10],⟨areaIndex (5,7,9),true,(1371/12500)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(1371/12500)⟩, ⟨areaIndex (3,5,9),true,(116457/1000000)⟩, ⟨areaIndex (5,8,9),true,(559/5000)⟩,
   ⟨areaIndex (3,5,8),true,(62369/500000)⟩, ⟨areaIndex (4,5,9),true,(104373/1000000)⟩, ⟨areaIndex (3,5,9),true,(109997/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(92037/500000)⟩, ⟨areaIndex (2,7,9),true,(47343/500000)⟩, ⟨areaIndex (0,2,7),true,(113207/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(22807/200000)⟩, ⟨areaIndex (0,2,5),true,(94353/1000000)⟩, ⟨areaIndex (2,8,9),false,(684969/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[38, 55, 41, 51, 43, 50, 18],⟨areaIndex (0,4,7),true,(94217/1000000)⟩⟩, .regular ⟨.polynomial 13,[35, 47, 27, 52, 34, 0, 20],⟨areaIndex (2,7,8),true,(49121/500000)⟩⟩,
   .regular ⟨.polynomial 14,[46, 47, 41, 55, 11, 50, 19],⟨areaIndex (0,2,8),true,(102107/1000000)⟩⟩, .regular ⟨.polynomial 15,[54, 6, 49, 42, 0, 34, 23],⟨areaIndex (2,4,8),true,(559/4000)⟩⟩,
   .regular ⟨.polynomial 16,[0, 37, 31],⟨areaIndex (2,4,5),true,(1303/4000)⟩⟩, .regular ⟨.polynomial 17,[38, 3, 31],⟨areaIndex (2,5,7),true,(142121/500000)⟩⟩,
   .regular ⟨.polynomial 18,[4, 13, 29],⟨areaIndex (2,8,9),true,(35741/125000)⟩⟩, .regular ⟨.polynomial 19,[51],⟨areaIndex (1,2,5),true,(279/1000)⟩⟩,
   .regular ⟨.polynomial 20,[55],⟨areaIndex (0,2,5),true,(279/1000)⟩⟩, .regular ⟨.polynomial 21,[40],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[29, 37, 55, 56, 18, 45, 4],⟨areaIndex (2,7,8),true,(24093/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[30, 38, 56, 57, 60, 41, 17],⟨areaIndex (3,7,8),true,(104829/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(104829/1000000)⟩, ⟨areaIndex (2,7,8),true,(24093/200000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (0,2,5),true,(279/1000)⟩, ⟨areaIndex (1,2,5),true,(279/1000)⟩, ⟨areaIndex (2,8,9),true,(35741/125000)⟩,
   ⟨areaIndex (2,5,7),true,(142121/500000)⟩, ⟨areaIndex (2,4,5),true,(1303/4000)⟩, ⟨areaIndex (2,4,8),true,(559/4000)⟩,
   ⟨areaIndex (0,2,8),true,(102107/1000000)⟩, ⟨areaIndex (2,7,8),true,(49121/500000)⟩, ⟨areaIndex (0,4,7),true,(94217/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[30, 50, 53, 55, 4, 2],⟨areaIndex (2,5,7),false,(610689/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[3, 19, 7, 51, 57, 5],⟨areaIndex (1,2,7),true,(58021/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,9, false⟩,[4, 20, 8, 52, 51, 46],⟨areaIndex (2,7,9),true,(6269/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[2, 41, 4, 48, 55, 46, 45],⟨areaIndex (3,4,8),true,(4853/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[3, 42, 5, 49, 55, 22],⟨areaIndex (3,5,8),true,(133719/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[4, 43, 6, 50, 49, 17],⟨areaIndex (5,8,9),true,(12239/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,2,3, true⟩,[30, 0, 11, 51, 8, 55],⟨areaIndex (2,3,8),false,(672769/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,2,9, true⟩,[31, 1, 12, 52, 31],⟨areaIndex (2,8,9),false,(655579/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[0, 43, 5, 9, 60, 4, 49],⟨areaIndex (3,4,7),true,(123719/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,5, false⟩,[1, 44, 6, 10, 60, 4, 22],⟨areaIndex (3,5,7),true,(201027/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,5,9, true⟩,[2, 45, 7, 11, 54, 4],⟨areaIndex (5,7,9),true,(14647/125000)⟩⟩, .regular ⟨.polynomial 22,[11, 49],⟨areaIndex (2,3,5),true,(704679/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(704679/1000000)⟩, ⟨areaIndex (5,7,9),true,(14647/125000)⟩, ⟨areaIndex (3,5,7),true,(201027/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(123719/1000000)⟩, ⟨areaIndex (2,8,9),false,(655579/1000000)⟩, ⟨areaIndex (2,3,8),false,(672769/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(12239/100000)⟩, ⟨areaIndex (3,5,8),true,(133719/1000000)⟩, ⟨areaIndex (3,4,8),true,(4853/40000)⟩,
   ⟨areaIndex (2,7,9),true,(6269/62500)⟩, ⟨areaIndex (1,2,7),true,(58021/500000)⟩, ⟨areaIndex (2,5,7),false,(610689/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 23,[10, 65, 62],⟨areaIndex (1,2,3),true,(151021/500000)⟩⟩, .regular ⟨.polynomial 24,[63, 60, 4],⟨areaIndex (2,3,4),true,(309719/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[59, 15, 52],⟨areaIndex (2,5,7),true,(61293/200000)⟩⟩, .regular ⟨.polynomial 3,[79, 0, 18, 65, 17],⟨areaIndex (0,2,7),true,(29801/200000)⟩⟩,
   .regular ⟨.polynomial 26,[3, 1, 20, 66, 18],⟨areaIndex (1,2,7),true,(16333/125000)⟩⟩, .regular ⟨.polynomial 4,[67, 61, 66, 2, 19],⟨areaIndex (2,7,9),true,(102583/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[25, 31, 62, 61, 20],⟨areaIndex (4,5,9),true,(22597/200000)⟩⟩, .regular ⟨.polynomial 9,[64, 8, 63, 57, 18],⟨areaIndex (5,8,9),true,(123531/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[69, 1, 64, 61, 46],⟨areaIndex (3,5,9),true,(58857/500000)⟩⟩, .regular ⟨.polynomial 27,[59, 70, 56, 9, 1, 71, 14],⟨areaIndex (5,7,9),true,(127343/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[86, 61, 10, 80, 25, 18, 54],⟨areaIndex (2,4,8),true,(7601/50000)⟩⟩, .regular ⟨.polynomial 29,[6, 76, 73],⟨areaIndex (1,2,3),true,(39583/125000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(39583/125000)⟩, ⟨areaIndex (2,4,8),true,(7601/50000)⟩, ⟨areaIndex (5,7,9),true,(127343/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(58857/500000)⟩, ⟨areaIndex (5,8,9),true,(123531/1000000)⟩, ⟨areaIndex (4,5,9),true,(22597/200000)⟩,
   ⟨areaIndex (2,7,9),true,(102583/1000000)⟩, ⟨areaIndex (1,2,7),true,(16333/125000)⟩, ⟨areaIndex (0,2,7),true,(29801/200000)⟩,
   ⟨areaIndex (2,5,7),true,(61293/200000)⟩, ⟨areaIndex (2,3,4),true,(309719/1000000)⟩, ⟨areaIndex (1,2,3),true,(151021/500000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 16,[1, 69, 63],⟨areaIndex (2,4,5),true,(16901/50000)⟩⟩, .regular ⟨.polynomial 18,[26, 7, 60],⟨areaIndex (2,8,9),true,(19753/62500)⟩⟩,
   .regular ⟨.polynomial 19,[2],⟨areaIndex (1,2,5),true,(39583/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[58, 66, 84, 85, 11, 74, 12],⟨areaIndex (2,7,8),true,(64001/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[59, 67, 85, 86, 89, 19, 18],⟨areaIndex (3,7,8),true,(55511/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[59, 79, 82, 12, 2, 31],⟨areaIndex (2,5,7),false,(605357/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[32, 20, 15, 80, 6, 3],⟨areaIndex (1,2,7),true,(69733/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[1, 69, 3, 76, 17, 74, 22],⟨areaIndex (3,4,8),true,(131013/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[2, 70, 4, 77, 20, 22],⟨areaIndex (3,5,8),true,(69571/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[3, 71, 5, 78, 77, 11],⟨areaIndex (5,8,9),true,(126181/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,2,3, true⟩,[58, 0, 8, 79, 36, 83],⟨areaIndex (2,3,8),false,(334411/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,2,9, true⟩,[59, 1, 9, 80, 59],⟨areaIndex (2,8,9),false,(162947/250000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,8,9),false,(162947/250000)⟩, ⟨areaIndex (2,3,8),false,(334411/500000)⟩, ⟨areaIndex (5,8,9),true,(126181/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(69571/500000)⟩, ⟨areaIndex (3,4,8),true,(131013/1000000)⟩, ⟨areaIndex (1,2,7),true,(69733/500000)⟩,
   ⟨areaIndex (2,5,7),false,(605357/1000000)⟩, ⟨areaIndex (3,7,8),true,(55511/500000)⟩, ⟨areaIndex (2,7,8),true,(64001/500000)⟩,
   ⟨areaIndex (1,2,5),true,(39583/125000)⟩, ⟨areaIndex (2,8,9),true,(19753/62500)⟩, ⟨areaIndex (2,4,5),true,(16901/50000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[0, 71, 18, 8, 22, 4, 77],⟨areaIndex (3,4,7),true,(25981/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,5, false⟩,[1, 72, 19, 9, 25, 4, 16],⟨areaIndex (3,5,7),true,(204837/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[9, 76],⟨areaIndex (2,3,5),true,(88859/125000)⟩⟩, .regular ⟨.polynomial 23,[8, 92, 89],⟨areaIndex (1,2,3),true,(162733/500000)⟩⟩,
   .regular ⟨.polynomial 24,[90, 87, 3],⟨areaIndex (2,3,4),true,(63181/200000)⟩⟩, .regular ⟨.polynomial 25,[86, 13, 79],⟨areaIndex (2,5,7),true,(157001/500000)⟩⟩,
   .regular ⟨.polynomial 3,[106, 0, 45, 92, 44],⟨areaIndex (0,2,7),true,(75983/500000)⟩⟩, .regular ⟨.polynomial 26,[3, 1, 16, 93, 45],⟨areaIndex (1,2,7),true,(29029/200000)⟩⟩,
   .regular ⟨.polynomial 4,[94, 88, 93, 2, 46],⟨areaIndex (2,7,9),true,(25839/250000)⟩⟩, .regular ⟨.polynomial 7,[20, 24, 89, 88, 47],⟨areaIndex (4,5,9),true,(115029/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[95, 0, 90, 87, 72],⟨areaIndex (3,5,9),true,(29503/250000)⟩⟩, .regular ⟨.polynomial 27,[85, 96, 82, 8, 13, 97, 12],⟨areaIndex (5,7,9),true,(32331/250000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(32331/250000)⟩, ⟨areaIndex (3,5,9),true,(29503/250000)⟩, ⟨areaIndex (4,5,9),true,(115029/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(25839/250000)⟩, ⟨areaIndex (1,2,7),true,(29029/200000)⟩, ⟨areaIndex (0,2,7),true,(75983/500000)⟩,
   ⟨areaIndex (2,5,7),true,(157001/500000)⟩, ⟨areaIndex (2,3,4),true,(63181/200000)⟩, ⟨areaIndex (1,2,3),true,(162733/500000)⟩,
   ⟨areaIndex (2,3,5),true,(88859/125000)⟩, ⟨areaIndex (3,5,7),true,(204837/1000000)⟩, ⟨areaIndex (3,4,7),true,(25981/200000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 28,[112, 87, 9, 106, 51, 16, 80],⟨areaIndex (2,4,8),true,(155781/1000000)⟩⟩, .regular ⟨.polynomial 29,[5, 102, 99],⟨areaIndex (1,2,3),true,(66229/200000)⟩⟩,
   .regular ⟨.polynomial 16,[1, 95, 89],⟨areaIndex (2,4,5),true,(341781/1000000)⟩⟩, .regular ⟨.polynomial 18,[23, 6, 86],⟨areaIndex (2,8,9),true,(162179/500000)⟩⟩,
   .regular ⟨.polynomial 19,[2],⟨areaIndex (1,2,5),true,(66229/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[84, 92, 110, 111, 10, 100, 11],⟨areaIndex (2,7,8),true,(25873/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[85, 93, 111, 112, 115, 17, 16],⟨areaIndex (3,7,8),true,(351/3125)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[85, 105, 108, 11, 2, 57],⟨areaIndex (2,5,7),false,(603307/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[58, 18, 14, 106, 6, 3],⟨areaIndex (1,2,7),true,(37149/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[1, 95, 3, 102, 16, 100, 20],⟨areaIndex (3,4,8),true,(133049/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[2, 96, 4, 103, 19, 20],⟨areaIndex (3,5,8),true,(35289/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[3, 97, 5, 104, 103, 11],⟨areaIndex (5,8,9),true,(25383/200000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(25383/200000)⟩, ⟨areaIndex (3,5,8),true,(35289/250000)⟩, ⟨areaIndex (3,4,8),true,(133049/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(37149/250000)⟩, ⟨areaIndex (2,5,7),false,(603307/1000000)⟩, ⟨areaIndex (3,7,8),true,(351/3125)⟩,
   ⟨areaIndex (2,7,8),true,(25873/200000)⟩, ⟨areaIndex (1,2,5),true,(66229/200000)⟩, ⟨areaIndex (2,8,9),true,(162179/500000)⟩,
   ⟨areaIndex (2,4,5),true,(341781/1000000)⟩, ⟨areaIndex (1,2,3),true,(66229/200000)⟩, ⟨areaIndex (2,4,8),true,(155781/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,5), 8,2,3, true⟩,[84, 0, 8, 105, 62, 109],⟨areaIndex (2,3,8),false,(668057/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,2,9, true⟩,[85, 1, 9, 106, 85],⟨areaIndex (2,8,9),false,(325527/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[0, 97, 17, 8, 21, 4, 103],⟨areaIndex (3,4,7),true,(65599/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,5, false⟩,[1, 98, 18, 9, 24, 4, 16],⟨areaIndex (3,5,7),true,(206373/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[9, 102],⟨areaIndex (2,3,5),true,(71217/100000)⟩⟩, .regular ⟨.polynomial 23,[8, 118, 115],⟨areaIndex (1,2,3),true,(83649/250000)⟩⟩,
   .regular ⟨.polynomial 24,[116, 113, 3],⟨areaIndex (2,3,4),true,(158599/500000)⟩⟩, .regular ⟨.polynomial 25,[112, 13, 105],⟨areaIndex (2,5,7),true,(63073/200000)⟩⟩,
   .regular ⟨.polynomial 3,[132, 0, 71, 118, 70],⟨areaIndex (0,2,7),true,(152501/1000000)⟩⟩, .regular ⟨.polynomial 26,[3, 1, 16, 119, 71],⟨areaIndex (1,2,7),true,(150293/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[120, 114, 119, 2, 72],⟨areaIndex (2,7,9),true,(12937/125000)⟩⟩, .regular ⟨.polynomial 7,[20, 24, 115, 114, 73],⟨areaIndex (4,5,9),true,(115629/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(115629/1000000)⟩, ⟨areaIndex (2,7,9),true,(12937/125000)⟩, ⟨areaIndex (1,2,7),true,(150293/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(152501/1000000)⟩, ⟨areaIndex (2,5,7),true,(63073/200000)⟩, ⟨areaIndex (2,3,4),true,(158599/500000)⟩,
   ⟨areaIndex (1,2,3),true,(83649/250000)⟩, ⟨areaIndex (2,3,5),true,(71217/100000)⟩, ⟨areaIndex (3,5,7),true,(206373/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(65599/500000)⟩, ⟨areaIndex (2,8,9),false,(325527/500000)⟩, ⟨areaIndex (2,3,8),false,(668057/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 10,[121, 0, 116, 113, 98],⟨areaIndex (3,5,9),true,(118099/1000000)⟩⟩, .regular ⟨.polynomial 27,[111, 122, 108, 8, 13, 123, 12],⟨areaIndex (5,7,9),true,(25951/200000)⟩⟩,
   .regular ⟨.polynomial 28,[138, 113, 9, 132, 77, 16, 106],⟨areaIndex (2,4,8),true,(156571/1000000)⟩⟩, .regular ⟨.polynomial 29,[5, 128, 125],⟨areaIndex (1,2,3),true,(336293/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[1, 121, 115],⟨areaIndex (2,4,5),true,(342571/1000000)⟩⟩, .regular ⟨.polynomial 18,[23, 6, 112],⟨areaIndex (2,8,9),true,(325861/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[2],⟨areaIndex (1,2,5),true,(336293/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[110, 118, 136, 137, 10, 126, 11],⟨areaIndex (2,7,8),true,(32403/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[111, 119, 137, 138, 141, 17, 16],⟨areaIndex (3,7,8),true,(7043/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[111, 131, 134, 11, 2, 83],⟨areaIndex (2,5,7),false,(301289/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[84, 18, 14, 132, 6, 3],⟨areaIndex (1,2,7),true,(151411/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[1, 121, 3, 128, 16, 126, 20],⟨areaIndex (3,4,8),true,(133497/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(133497/1000000)⟩, ⟨areaIndex (1,2,7),true,(151411/1000000)⟩, ⟨areaIndex (2,5,7),false,(301289/500000)⟩,
   ⟨areaIndex (3,7,8),true,(7043/62500)⟩, ⟨areaIndex (2,7,8),true,(32403/250000)⟩, ⟨areaIndex (1,2,5),true,(336293/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(325861/1000000)⟩, ⟨areaIndex (2,4,5),true,(342571/1000000)⟩, ⟨areaIndex (1,2,3),true,(336293/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(156571/1000000)⟩, ⟨areaIndex (5,7,9),true,(25951/200000)⟩, ⟨areaIndex (3,5,9),true,(118099/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[2, 122, 4, 129, 19, 20],⟨areaIndex (3,5,8),true,(28353/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[3, 123, 5, 130, 129, 11],⟨areaIndex (5,8,9),true,(25427/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,2,3, true⟩,[110, 0, 8, 131, 88, 135],⟨areaIndex (2,3,8),false,(166957/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,2,9, true⟩,[111, 1, 9, 132, 111],⟨areaIndex (2,8,9),false,(325417/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[0, 123, 17, 8, 21, 4, 129],⟨areaIndex (3,4,7),true,(32869/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,5, false⟩,[1, 124, 18, 9, 24, 4, 16],⟨areaIndex (3,5,7),true,(206751/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[9, 128],⟨areaIndex (2,3,5),true,(356269/500000)⟩⟩, .regular ⟨.polynomial 23,[8, 144, 141],⟨areaIndex (1,2,3),true,(337411/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[142, 139, 3],⟨areaIndex (2,3,4),true,(79369/250000)⟩⟩, .regular ⟨.polynomial 25,[138, 13, 131],⟨areaIndex (2,5,7),true,(78903/250000)⟩⟩,
   .regular ⟨.polynomial 3,[158, 0, 97, 144, 96],⟨areaIndex (0,2,7),true,(76299/500000)⟩⟩, .regular ⟨.polynomial 26,[3, 1, 16, 145, 97],⟨areaIndex (1,2,7),true,(37973/250000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(37973/250000)⟩, ⟨areaIndex (0,2,7),true,(76299/500000)⟩, ⟨areaIndex (2,5,7),true,(78903/250000)⟩,
   ⟨areaIndex (2,3,4),true,(79369/250000)⟩, ⟨areaIndex (1,2,3),true,(337411/1000000)⟩, ⟨areaIndex (2,3,5),true,(356269/500000)⟩,
   ⟨areaIndex (3,5,7),true,(206751/1000000)⟩, ⟨areaIndex (3,4,7),true,(32869/250000)⟩, ⟨areaIndex (2,8,9),false,(325417/500000)⟩,
   ⟨areaIndex (2,3,8),false,(166957/250000)⟩, ⟨areaIndex (5,8,9),true,(25427/200000)⟩, ⟨areaIndex (3,5,8),true,(28353/200000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 4,[146, 140, 145, 2, 98],⟨areaIndex (2,7,9),true,(103521/1000000)⟩⟩, .regular ⟨.polynomial 7,[20, 24, 141, 140, 99],⟨areaIndex (4,5,9),true,(23153/200000)⟩⟩,
   .regular ⟨.polynomial 10,[147, 0, 142, 139, 124],⟨areaIndex (3,5,9),true,(118119/1000000)⟩⟩, .regular ⟨.polynomial 27,[137, 148, 134, 8, 13, 149, 12],⟨areaIndex (5,7,9),true,(129881/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[164, 139, 9, 158, 103, 16, 132],⟨areaIndex (2,4,8),true,(78377/500000)⟩⟩, .regular ⟨.polynomial 29,[5, 154, 151],⟨areaIndex (1,2,3),true,(84473/250000)⟩⟩,
   .regular ⟨.polynomial 16,[1, 147, 141],⟨areaIndex (2,4,5),true,(171377/500000)⟩⟩, .regular ⟨.polynomial 18,[23, 6, 138],⟨areaIndex (2,8,9),true,(326133/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[2],⟨areaIndex (1,2,5),true,(84473/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[136, 144, 162, 163, 10, 152, 11],⟨areaIndex (2,7,8),true,(129657/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[137, 145, 163, 164, 167, 17, 16],⟨areaIndex (3,7,8),true,(112773/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[137, 157, 160, 11, 2, 109],⟨areaIndex (2,5,7),false,(37647/62500)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,5,7),false,(37647/62500)⟩, ⟨areaIndex (3,7,8),true,(112773/1000000)⟩, ⟨areaIndex (2,7,8),true,(129657/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(84473/250000)⟩, ⟨areaIndex (2,8,9),true,(326133/1000000)⟩, ⟨areaIndex (2,4,5),true,(171377/500000)⟩,
   ⟨areaIndex (1,2,3),true,(84473/250000)⟩, ⟨areaIndex (2,4,8),true,(78377/500000)⟩, ⟨areaIndex (5,7,9),true,(129881/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(118119/1000000)⟩, ⟨areaIndex (4,5,9),true,(23153/200000)⟩, ⟨areaIndex (2,7,9),true,(103521/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[110, 18, 14, 158, 6, 3],⟨areaIndex (1,2,7),true,(152223/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[1, 147, 3, 154, 16, 152, 20],⟨areaIndex (3,4,8),true,(66799/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[2, 148, 4, 155, 19, 20],⟨areaIndex (3,5,8),true,(141933/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[3, 149, 5, 156, 155, 11],⟨areaIndex (5,8,9),true,(63601/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,2,3, true⟩,[136, 0, 8, 157, 114, 161],⟨areaIndex (2,3,8),false,(333879/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,2,9, true⟩,[137, 1, 9, 158, 137],⟨areaIndex (2,8,9),false,(650767/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[0, 149, 17, 8, 21, 4, 155],⟨areaIndex (3,4,7),true,(131537/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,5, false⟩,[1, 150, 18, 9, 24, 4, 16],⟨areaIndex (3,5,7),true,(103427/500000)⟩⟩,
   .regular ⟨.polynomial 22,[9, 154],⟨areaIndex (2,3,5),true,(712623/1000000)⟩⟩, .regular ⟨.polynomial 23,[8, 170, 167],⟨areaIndex (1,2,3),true,(338223/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[168, 165, 3],⟨areaIndex (2,3,4),true,(317537/1000000)⟩⟩, .regular ⟨.polynomial 25,[164, 13, 157],⟨areaIndex (2,5,7),true,(315657/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(315657/1000000)⟩, ⟨areaIndex (2,3,4),true,(317537/1000000)⟩, ⟨areaIndex (1,2,3),true,(338223/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(712623/1000000)⟩, ⟨areaIndex (3,5,7),true,(103427/500000)⟩, ⟨areaIndex (3,4,7),true,(131537/1000000)⟩,
   ⟨areaIndex (2,8,9),false,(650767/1000000)⟩, ⟨areaIndex (2,3,8),false,(333879/500000)⟩, ⟨areaIndex (5,8,9),true,(63601/500000)⟩,
   ⟨areaIndex (3,5,8),true,(141933/1000000)⟩, ⟨areaIndex (3,4,8),true,(66799/500000)⟩, ⟨areaIndex (1,2,7),true,(152223/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 3,[184, 0, 123, 170, 122],⟨areaIndex (0,2,7),true,(19077/125000)⟩⟩, .regular ⟨.polynomial 26,[3, 1, 16, 171, 123],⟨areaIndex (1,2,7),true,(30471/200000)⟩⟩,
   .regular ⟨.polynomial 4,[172, 166, 171, 2, 124],⟨areaIndex (2,7,9),true,(51763/500000)⟩⟩, .regular ⟨.polynomial 7,[20, 24, 167, 166, 125],⟨areaIndex (4,5,9),true,(28949/250000)⟩⟩,
   .regular ⟨.polynomial 10,[173, 0, 168, 165, 150],⟨areaIndex (3,5,9),true,(29531/250000)⟩⟩, .regular ⟨.polynomial 27,[163, 174, 160, 8, 13, 175, 12],⟨areaIndex (5,7,9),true,(32479/250000)⟩⟩,
   .regular ⟨.polynomial 28,[190, 165, 9, 184, 129, 16, 158],⟨areaIndex (2,4,8),true,(31359/200000)⟩⟩, .regular ⟨.polynomial 29,[5, 180, 177],⟨areaIndex (1,2,3),true,(67671/200000)⟩⟩,
   .regular ⟨.polynomial 16,[1, 173, 167],⟨areaIndex (2,4,5),true,(68559/200000)⟩⟩, .regular ⟨.polynomial 18,[23, 6, 164],⟨areaIndex (2,8,9),true,(326183/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[2],⟨areaIndex (1,2,5),true,(67671/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[162, 170, 188, 189, 10, 178, 11],⟨areaIndex (2,7,8),true,(25933/200000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(25933/200000)⟩, ⟨areaIndex (1,2,5),true,(67671/200000)⟩, ⟨areaIndex (2,8,9),true,(326183/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(68559/200000)⟩, ⟨areaIndex (1,2,3),true,(67671/200000)⟩, ⟨areaIndex (2,4,8),true,(31359/200000)⟩,
   ⟨areaIndex (5,7,9),true,(32479/250000)⟩, ⟨areaIndex (3,5,9),true,(29531/250000)⟩, ⟨areaIndex (4,5,9),true,(28949/250000)⟩,
   ⟨areaIndex (2,7,9),true,(51763/500000)⟩, ⟨areaIndex (1,2,7),true,(30471/200000)⟩, ⟨areaIndex (0,2,7),true,(19077/125000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[163, 171, 189, 190, 193, 17, 16],⟨areaIndex (3,7,8),true,(56397/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[163, 183, 186, 11, 2, 135],⟨areaIndex (2,5,7),false,(301143/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[136, 18, 14, 184, 6, 3],⟨areaIndex (1,2,7),true,(2382/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[1, 173, 3, 180, 16, 178, 20],⟨areaIndex (3,4,8),true,(133621/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[2, 174, 4, 181, 19, 20],⟨areaIndex (3,5,8),true,(141977/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[3, 175, 5, 182, 181, 11],⟨areaIndex (5,8,9),true,(63611/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,2,3, true⟩,[162, 0, 8, 183, 140, 187],⟨areaIndex (2,3,8),false,(333869/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,2,9, true⟩,[163, 1, 9, 184, 163],⟨areaIndex (2,8,9),false,(650747/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[0, 175, 17, 8, 21, 4, 181],⟨areaIndex (3,4,7),true,(131551/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,5, false⟩,[1, 176, 18, 9, 24, 4, 16],⟨areaIndex (3,5,7),true,(1293/6250)⟩⟩,
   .regular ⟨.polynomial 22,[9, 180],⟨areaIndex (2,3,5),true,(178161/250000)⟩⟩, .regular ⟨.polynomial 23,[8, 196, 193],⟨areaIndex (1,2,3),true,(21153/62500)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(21153/62500)⟩, ⟨areaIndex (2,3,5),true,(178161/250000)⟩, ⟨areaIndex (3,5,7),true,(1293/6250)⟩,
   ⟨areaIndex (3,4,7),true,(131551/1000000)⟩, ⟨areaIndex (2,8,9),false,(650747/1000000)⟩, ⟨areaIndex (2,3,8),false,(333869/500000)⟩,
   ⟨areaIndex (5,8,9),true,(63611/500000)⟩, ⟨areaIndex (3,5,8),true,(141977/1000000)⟩, ⟨areaIndex (3,4,8),true,(133621/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(2382/15625)⟩, ⟨areaIndex (2,5,7),false,(301143/500000)⟩, ⟨areaIndex (3,7,8),true,(56397/500000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 24,[194, 191, 3],⟨areaIndex (2,3,4),true,(317551/1000000)⟩⟩, .regular ⟨.polynomial 25,[190, 13, 183],⟨areaIndex (2,5,7),true,(63133/200000)⟩⟩,
   .regular ⟨.polynomial 30,[14, 23, 181],⟨areaIndex (2,8,9),true,(326191/1000000)⟩⟩, .regular ⟨.polynomial 3,[211, 1, 150, 197, 149],⟨areaIndex (0,2,7),true,(152619/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[4, 2, 17, 198, 150],⟨areaIndex (1,2,7),true,(38121/250000)⟩⟩, .regular ⟨.polynomial 7,[20, 24, 193, 192, 151],⟨areaIndex (4,5,9),true,(28951/250000)⟩⟩,
   .regular ⟨.polynomial 10,[199, 0, 194, 191, 176],⟨areaIndex (3,5,9),true,(189/1600)⟩⟩, .regular ⟨.polynomial 27,[189, 200, 186, 8, 13, 201, 12],⟨areaIndex (5,7,9),true,(64963/500000)⟩⟩,
   .regular ⟨.polynomial 29,[3, 205, 202],⟨areaIndex (1,2,3),true,(84621/250000)⟩⟩, .regular ⟨.polynomial 19,[0],⟨areaIndex (1,2,5),true,(84621/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[185, 193, 211, 212, 6, 201, 8],⟨areaIndex (2,7,8),true,(64833/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[186, 194, 212, 213, 216, 14, 13],⟨areaIndex (3,7,8),true,(112799/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(112799/1000000)⟩, ⟨areaIndex (2,7,8),true,(64833/500000)⟩, ⟨areaIndex (1,2,5),true,(84621/250000)⟩,
   ⟨areaIndex (1,2,3),true,(84621/250000)⟩, ⟨areaIndex (5,7,9),true,(64963/500000)⟩, ⟨areaIndex (3,5,9),true,(189/1600)⟩,
   ⟨areaIndex (4,5,9),true,(28951/250000)⟩, ⟨areaIndex (1,2,7),true,(38121/250000)⟩, ⟨areaIndex (0,2,7),true,(152619/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(326191/1000000)⟩, ⟨areaIndex (2,5,7),true,(63133/200000)⟩, ⟨areaIndex (2,3,4),true,(317551/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[186, 206, 209, 7, 2, 158],⟨areaIndex (2,5,7),false,(150567/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[159, 15, 11, 207, 4, 3],⟨areaIndex (1,2,7),true,(152509/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[1, 196, 3, 203, 13, 201, 17],⟨areaIndex (3,4,8),true,(133627/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[2, 197, 4, 204, 16, 17],⟨areaIndex (3,5,8),true,(141989/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[3, 198, 5, 205, 204, 8],⟨areaIndex (5,8,9),true,(127227/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,2,3, true⟩,[185, 0, 14, 206, 163, 210],⟨areaIndex (2,3,8),false,(166933/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,2,9, true⟩,[186, 1, 15, 207, 186],⟨areaIndex (2,8,9),false,(325371/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[0, 198, 40, 8, 18, 4, 204],⟨areaIndex (3,4,7),true,(65777/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,5, false⟩,[1, 199, 41, 9, 21, 4, 13],⟨areaIndex (3,5,7),true,(103443/500000)⟩⟩, .regular ⟨.polynomial 22,[9, 203],⟨areaIndex (2,3,5),true,(712649/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[8, 219, 216],⟨areaIndex (1,2,3),true,(338509/1000000)⟩⟩, .regular ⟨.polynomial 24,[217, 214, 3],⟨areaIndex (2,3,4),true,(158777/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(158777/500000)⟩, ⟨areaIndex (1,2,3),true,(338509/1000000)⟩, ⟨areaIndex (2,3,5),true,(712649/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(103443/500000)⟩, ⟨areaIndex (3,4,7),true,(65777/500000)⟩, ⟨areaIndex (2,8,9),false,(325371/500000)⟩,
   ⟨areaIndex (2,3,8),false,(166933/250000)⟩, ⟨areaIndex (5,8,9),true,(127227/1000000)⟩, ⟨areaIndex (3,5,8),true,(141989/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(133627/1000000)⟩, ⟨areaIndex (1,2,7),true,(152509/1000000)⟩, ⟨areaIndex (2,5,7),false,(150567/250000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 25,[213, 13, 206],⟨areaIndex (2,5,7),true,(157833/500000)⟩⟩, .regular ⟨.polynomial 30,[14, 46, 204],⟨areaIndex (2,8,9),true,(20387/62500)⟩⟩,
   .regular ⟨.polynomial 26,[3, 1, 16, 220, 172],⟨areaIndex (1,2,7),true,(152519/1000000)⟩⟩, .regular ⟨.polynomial 27,[209, 220, 206, 5, 10, 221, 9],⟨areaIndex (5,7,9),true,(16241/125000)⟩⟩,
   .regular ⟨.polynomial 29,[1, 225, 222],⟨areaIndex (1,2,3),true,(338519/1000000)⟩⟩, .regular ⟨.polynomial 19,[0],⟨areaIndex (1,2,5),true,(338519/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[205, 213, 231, 232, 235, 10, 9],⟨areaIndex (3,7,8),true,(141/1250)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[205, 225, 228, 4, 1, 177],⟨areaIndex (2,5,7),false,(602263/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[178, 11, 7, 226, 3, 2],⟨areaIndex (1,2,7),true,(76263/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[1, 215, 22, 222, 9, 220, 13],⟨areaIndex (3,4,8),true,(33407/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[2, 216, 23, 223, 12, 13],⟨areaIndex (3,5,8),true,(17749/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[3, 217, 24, 224, 223, 7],⟨areaIndex (5,8,9),true,(31807/250000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(31807/250000)⟩, ⟨areaIndex (3,5,8),true,(17749/125000)⟩, ⟨areaIndex (3,4,8),true,(33407/250000)⟩,
   ⟨areaIndex (1,2,7),true,(76263/500000)⟩, ⟨areaIndex (2,5,7),false,(602263/1000000)⟩, ⟨areaIndex (3,7,8),true,(141/1250)⟩,
   ⟨areaIndex (1,2,5),true,(338519/1000000)⟩, ⟨areaIndex (1,2,3),true,(338519/1000000)⟩, ⟨areaIndex (5,7,9),true,(16241/125000)⟩,
   ⟨areaIndex (1,2,7),true,(152519/1000000)⟩, ⟨areaIndex (2,8,9),true,(20387/62500)⟩, ⟨areaIndex (2,5,7),true,(157833/500000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,5), 8,2,3, true⟩,[204, 0, 10, 225, 182, 229],⟨areaIndex (2,3,8),false,(667731/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,2,9, true⟩,[205, 1, 11, 226, 205],⟨areaIndex (2,8,9),false,(650741/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[0, 217, 59, 27, 14, 4, 223],⟨areaIndex (3,4,7),true,(26311/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,5, false⟩,[1, 218, 60, 28, 17, 4, 32],⟨areaIndex (3,5,7),true,(206887/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[9, 222],⟨areaIndex (2,3,5),true,(14253/20000)⟩⟩, .regular ⟨.polynomial 23,[8, 238, 235],⟨areaIndex (1,2,3),true,(169263/500000)⟩⟩,
   .regular ⟨.polynomial 24,[236, 233, 3],⟨areaIndex (2,3,4),true,(63511/200000)⟩⟩, .regular ⟨.polynomial 26,[1, 18, 13, 237, 189],⟨areaIndex (1,2,7),true,(9533/62500)⟩⟩,
   .regular ⟨.polynomial 27,[226, 237, 223, 3, 8, 238, 7],⟨areaIndex (5,7,9),true,(129929/1000000)⟩⟩, .regular ⟨.polynomial 29,[1, 242, 239],⟨areaIndex (1,2,3),true,(10579/31250)⟩⟩,
   .regular ⟨.polynomial 19,[0],⟨areaIndex (1,2,5),true,(10579/31250)⟩⟩, .regular ⟨.polynomial 31,[4],⟨areaIndex (2,4,5),false,(136489/200000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(136489/200000)⟩, ⟨areaIndex (1,2,5),true,(10579/31250)⟩, ⟨areaIndex (1,2,3),true,(10579/31250)⟩,
   ⟨areaIndex (5,7,9),true,(129929/1000000)⟩, ⟨areaIndex (1,2,7),true,(9533/62500)⟩, ⟨areaIndex (2,3,4),true,(63511/200000)⟩,
   ⟨areaIndex (1,2,3),true,(169263/500000)⟩, ⟨areaIndex (2,3,5),true,(14253/20000)⟩, ⟨areaIndex (3,5,7),true,(206887/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(26311/200000)⟩, ⟨areaIndex (2,8,9),false,(650741/1000000)⟩, ⟨areaIndex (2,3,8),false,(667731/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[223, 231, 249, 250, 253, 9, 8],⟨areaIndex (3,7,8),true,(112801/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[223, 243, 246, 5, 2, 195],⟨areaIndex (2,5,7),false,(301131/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[196, 10, 25, 244, 4, 3],⟨areaIndex (1,2,7),true,(15253/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[1, 233, 40, 240, 239, 6],⟨areaIndex (5,8,9),true,(127229/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,2,9, true⟩,[220, 0, 26, 241, 220],⟨areaIndex (2,8,9),false,(32537/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,5, false⟩,[0, 232, 74, 42, 12, 18, 46],⟨areaIndex (3,5,7),true,(25861/125000)⟩⟩,
   .regular ⟨.polynomial 22,[5, 236],⟨areaIndex (2,3,5),true,(712651/1000000)⟩⟩, .regular ⟨.polynomial 23,[4, 252, 249],⟨areaIndex (1,2,3),true,(33853/100000)⟩⟩,
   .regular ⟨.polynomial 32,[263, 243, 259, 13, 8],⟨areaIndex (0,3,4),true,(182033/1000000)⟩⟩, .regular ⟨.polynomial 8,[2, 239, 246, 3, 7],⟨areaIndex (3,5,8),true,(141993/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[1, 247, 24, 205, 260, 3, 10],⟨areaIndex (0,3,8),true,(176553/1000000)⟩⟩, .regular ⟨.polynomial 34,[0, 260, 1],⟨areaIndex (0,3,5),true,(205773/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(205773/500000)⟩, ⟨areaIndex (0,3,8),true,(176553/1000000)⟩, ⟨areaIndex (3,5,8),true,(141993/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(182033/1000000)⟩, ⟨areaIndex (1,2,3),true,(33853/100000)⟩, ⟨areaIndex (2,3,5),true,(712651/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(25861/125000)⟩, ⟨areaIndex (2,8,9),false,(32537/50000)⟩, ⟨areaIndex (5,8,9),true,(127229/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(15253/100000)⟩, ⟨areaIndex (2,5,7),false,(301131/500000)⟩, ⟨areaIndex (3,7,8),true,(112801/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 19,[4],⟨areaIndex (1,2,5),true,(33853/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[207, 7, 36, 255, 5, 0],⟨areaIndex (1,2,7),true,(152531/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(152531/1000000)⟩, ⟨areaIndex (1,2,5),true,(33853/100000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(205773/500000)⟩,
   ⟨areaIndex (0,3,8),true,(176553/1000000)⟩, ⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(33853/100000)⟩, ⟨areaIndex (1,2,7),true,(152531/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,4),true,(63511/200000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,5,7),true,(157833/500000)⟩, ⟨areaIndex (2,5,9),true,(347/500)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩]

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
  have hsub : exported.all (state19.contains) = true := by decide +kernel
  intro e he
  exact hb20 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSHA.RmppmmStage1
