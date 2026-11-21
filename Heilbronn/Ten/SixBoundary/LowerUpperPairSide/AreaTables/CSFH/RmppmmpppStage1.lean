module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay


/-! The scalar stage CS_FH/rmppmmppp-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmmpppStage1

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((26099/200000),(302549/500000)), ((106957/1000000),(201211/500000)), ((6153/12500),(204899/250000)), ((60691/100000),(907/1000)), ((429/1250),(377233/500000)), ((60691/100000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((9973/20000),(204899/250000)), ((26099/200000),(72623/125000)), ((129297/1000000),(27819/50000)), ((100693/250000),(13984/15625)), ((406971/500000),(1)), ((391493/1000000),(90213/125000))]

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
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true,
   Bracket.fact (4,7,9) true, Bracket.fact (4,8,9) true, Bracket.fact (0,2,7) true,
   Bracket.fact (1,5,7) false, Bracket.fact (0,2,8) true, Bracket.fact (1,5,8) false,
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (0,4,8) true,
   Bracket.fact (1,3,7) false, Bracket.fact (2,4,7) false, Bracket.fact (3,5,8) true,
   Bracket.fact (0,7,9) true, Bracket.fact (1,7,9) true, Bracket.fact (0,4,7) false,
   Bracket.fact (1,4,7) false, Bracket.fact (3,5,7) true, Bracket.fact (0,8,9) false,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (1,4,8) true,
   Bracket.fact (2,4,8) true, Bracket.fact (5,7,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(1348455589/1562500000)⟩, ⟨areaIndex (2,4,5),false,(7800679517/10000000000)⟩, ⟨areaIndex (2,3,4),false,(8036741/12500000)⟩,
   ⟨areaIndex (1,3,5),false,(990052999/1000000000)⟩, ⟨areaIndex (1,2,9),false,(64289302107/125000000000)⟩, ⟨areaIndex (1,2,3),false,(646363573/1000000000)⟩,
   ⟨areaIndex (0,4,5),false,(65601195933/100000000000)⟩, ⟨areaIndex (0,3,5),false,(173901/200000)⟩, ⟨areaIndex (0,1,3),false,(181647501661/250000000000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(429/1250)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩,
   ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(60691/100000)⟩,
   ⟨areaIndex (1,3,4),true,(69568523/250000000)⟩, ⟨areaIndex (1,2,9),true,(279/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,3,9),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,2,4),true,(2512851213/6250000000)⟩, ⟨areaIndex (0,2,3),true,(912513799/2500000000)⟩, ⟨areaIndex (0,1,8),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(36290183831/200000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (1348455589/1562500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (7800679517/10000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (8036741/12500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (990052999/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,9) true false
      [((1),[2, 13]), ((-1),[1, 13])] (64289302107/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,3) true false
      [((1),[2, 3]), ((-1),[1, 3])] (646363573/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (65601195933/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (173901/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (181647501661/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (429/1250) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (60691/100000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (69568523/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (2512851213/6250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (912513799/2500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (36290183831/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨2,0,3,4,7⟩

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .six 0 8 1 2 3 5

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .six 0 8 2 3 4 5

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .six 2 5 1 3 7 9

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .six 3 4 1 2 7 9

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .six 3 5 0 2 4 8

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .six 4 8 0 1 3 5

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .affine (0,3,5,8)

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .affine (1,2,3,7)

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .affine (2,3,4,7)

def clause12 : Clause := [(relation12.index facts true).getD []]

def terms13 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause13 : Clause := [(terms13.index facts).getD []]

theorem clause13_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause13).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms13 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms13,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms14 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause14 : Clause := [(terms14.index facts).getD []]

theorem clause14_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause14).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms14 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms14,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms15 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause15 : Clause := [(terms15.index facts).getD []]

theorem clause15_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause15).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms15 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms15,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms16 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause16 : Clause := [(terms16.index facts).getD []]

theorem clause16_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause16).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms16 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms16,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms17 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((-1),[(2,7,8)]), ((-1),[(5,7,8)])]

def clause17 : Clause := [(terms17.index facts).getD []]

theorem clause17_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause17).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms17 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms17,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation18 : Relation := .fan (0,4,5) 8

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .fan (2,3,4) 7

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .fan (2,4,5) 8

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .fan (3,5,7) 8

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .plucker ⟨3,1,5,7,9⟩

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .plucker ⟨5,0,4,7,8⟩

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .six 4 8 0 2 3 5

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (0,4,5,8)

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (2,4,5,8)

def clause27 : Clause := [(relation27.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   clause13_holds S hs,
   clause14_holds S hs,
   clause15_holds S hs,
   clause16_holds S hs,
   clause17_holds S hs,
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[41, 26, 39, 30, 8],⟨areaIndex (1,2,5),true,(7087/62500)⟩⟩, .regular ⟨.polynomial 1,[38, 19, 37, 22, 3],⟨areaIndex (0,2,7),true,(55477/500000)⟩⟩,
   .regular ⟨.polynomial 2,[24, 20, 23, 21, 4],⟨areaIndex (2,5,7),true,(150029/1000000)⟩⟩, .regular ⟨.polynomial 3,[25, 17, 23, 19, 5],⟨areaIndex (3,5,9),true,(56919/500000)⟩⟩,
   .regular ⟨.polynomial 4,[34, 35, 26, 42, 3, 39, 7],⟨areaIndex (0,2,8),true,(102049/1000000)⟩⟩, .regular ⟨.polynomial 5,[28, 36, 21, 0, 27, 37, 6],⟨areaIndex (0,3,8),true,(128167/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[18, 5, 30, 28, 31, 3, 6],⟨areaIndex (1,3,7),true,(103173/1000000)⟩⟩, .regular ⟨.polynomial 7,[36, 21, 24, 34, 31, 30, 11],⟨areaIndex (3,4,7),true,(7349/62500)⟩⟩,
   .regular ⟨.polynomial 8,[44, 21, 40, 30, 3, 24, 15],⟨areaIndex (2,4,8),true,(64073/500000)⟩⟩, .regular ⟨.polynomial 9,[49, 20, 35, 41, 48, 24, 16],⟨areaIndex (1,4,8),true,(23567/250000)⟩⟩,
   .regular ⟨.polynomial 10,[4, 41, 23],⟨areaIndex (0,3,5),true,(314167/1000000)⟩⟩, .regular ⟨.polynomial 11,[40, 4, 32],⟨areaIndex (1,2,3),true,(289173/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(289173/1000000)⟩, ⟨areaIndex (0,3,5),true,(314167/1000000)⟩, ⟨areaIndex (1,4,8),true,(23567/250000)⟩,
   ⟨areaIndex (2,4,8),true,(64073/500000)⟩, ⟨areaIndex (3,4,7),true,(7349/62500)⟩, ⟨areaIndex (1,3,7),true,(103173/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(128167/1000000)⟩, ⟨areaIndex (0,2,8),true,(102049/1000000)⟩, ⟨areaIndex (3,5,9),true,(56919/500000)⟩,
   ⟨areaIndex (2,5,7),true,(150029/1000000)⟩, ⟨areaIndex (0,2,7),true,(55477/500000)⟩, ⟨areaIndex (1,2,5),true,(7087/62500)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[33, 30, 4],⟨areaIndex (2,3,4),true,(9487/31250)⟩⟩, .regular ⟨.polynomial 13,[1],⟨areaIndex (1,2,5),true,(289173/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[47],⟨areaIndex (0,2,5),true,(279/1000)⟩⟩, .regular ⟨.polynomial 15,[31],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 15,[38],⟨areaIndex (3,4,5),false,(153/500)⟩⟩, .regular ⟨.polynomial 16,[4],⟨areaIndex (2,4,5),false,(21763/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[24, 29, 49, 50, 58, 45, 44],⟨areaIndex (1,3,8),true,(63873/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[25, 30, 50, 51, 56, 6, 41],⟨areaIndex (2,3,8),true,(367639/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[26, 31, 51, 52, 18, 38, 17],⟨areaIndex (2,7,8),true,(10363/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[27, 32, 52, 53, 55, 35, 17],⟨areaIndex (3,8,9),true,(47977/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,0,3, true⟩,[26, 39, 46, 51, 62, 59, 56],⟨areaIndex (0,3,7),true,(79089/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,4, false⟩,[27, 40, 47, 52, 50, 10, 37],⟨areaIndex (3,4,7),true,(8229/50000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(8229/50000)⟩, ⟨areaIndex (0,3,7),true,(79089/500000)⟩, ⟨areaIndex (3,8,9),true,(47977/500000)⟩,
   ⟨areaIndex (2,7,8),true,(10363/100000)⟩, ⟨areaIndex (2,3,8),true,(367639/1000000)⟩, ⟨areaIndex (1,3,8),true,(63873/250000)⟩,
   ⟨areaIndex (2,4,5),false,(21763/31250)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (0,2,5),true,(279/1000)⟩, ⟨areaIndex (1,2,5),true,(289173/1000000)⟩, ⟨areaIndex (2,3,4),true,(9487/31250)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[28, 41, 48, 53, 5, 4, 2],⟨areaIndex (3,7,8),true,(173929/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,4,8, false⟩,[29, 42, 49, 54, 15, 16, 35],⟨areaIndex (4,7,8),true,(1556/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[28, 2, 44, 47, 11, 15, 59],⟨areaIndex (0,5,7),true,(142043/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[29, 3, 45, 48, 11, 43],⟨areaIndex (3,5,7),false,(157789/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[30, 4, 46, 49, 10, 11],⟨areaIndex (4,5,7),false,(67401/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[1, 38, 4, 42, 66, 14, 27],⟨areaIndex (0,2,8),true,(24337/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[2, 39, 5, 43, 52, 27],⟨areaIndex (2,5,8),true,(62183/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, true⟩,[2, 40, 5, 42, 64, 4],⟨areaIndex (0,5,8),true,(48559/500000)⟩⟩,
   .regular ⟨.polynomial 17,[11, 41],⟨areaIndex (2,3,5),true,(17587/25000)⟩⟩, .regular ⟨.polynomial 18,[65, 1, 44],⟨areaIndex (0,4,5),true,(141559/500000)⟩⟩,
   .regular ⟨.polynomial 19,[55, 52, 10],⟨areaIndex (2,3,4),true,(17529/50000)⟩⟩, .regular ⟨.polynomial 20,[26, 4, 46],⟨areaIndex (2,4,5),true,(43189/125000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(43189/125000)⟩, ⟨areaIndex (2,3,4),true,(17529/50000)⟩, ⟨areaIndex (0,4,5),true,(141559/500000)⟩,
   ⟨areaIndex (2,3,5),true,(17587/25000)⟩, ⟨areaIndex (0,5,8),true,(48559/500000)⟩, ⟨areaIndex (2,5,8),true,(62183/500000)⟩,
   ⟨areaIndex (0,2,8),true,(24337/125000)⟩, ⟨areaIndex (4,5,7),false,(67401/125000)⟩, ⟨areaIndex (3,5,7),false,(157789/250000)⟩,
   ⟨areaIndex (0,5,7),true,(142043/500000)⟩, ⟨areaIndex (4,7,8),true,(1556/15625)⟩, ⟨areaIndex (3,7,8),true,(173929/1000000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 21,[49, 11, 45],⟨areaIndex (3,5,7),true,(359929/1000000)⟩⟩, .regular ⟨.polynomial 2,[4, 55, 58, 1, 39],⟨areaIndex (2,5,7),true,(75867/500000)⟩⟩,
   .regular ⟨.polynomial 22,[64, 50, 31, 34, 10],⟨areaIndex (1,3,9),true,(27009/250000)⟩⟩, .regular ⟨.polynomial 3,[6, 53, 59, 55, 41],⟨areaIndex (3,5,9),true,(115209/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[6, 49, 13, 51, 11],⟨areaIndex (0,5,8),true,(24457/250000)⟩⟩, .regular ⟨.polynomial 24,[8, 50, 3, 54, 13],⟨areaIndex (2,5,8),true,(63007/500000)⟩⟩,
   .regular ⟨.polynomial 5,[7, 1, 58, 12, 9, 74, 24],⟨areaIndex (0,3,8),true,(16919/100000)⟩⟩, .regular ⟨.polynomial 6,[55, 29, 67, 10, 4, 5, 43],⟨areaIndex (1,3,7),true,(25193/200000)⟩⟩,
   .regular ⟨.polynomial 25,[81, 55, 11, 76, 29, 59, 51],⟨areaIndex (2,4,8),true,(144123/1000000)⟩⟩, .regular ⟨.polynomial 10,[2, 4, 58],⟨areaIndex (0,3,5),true,(180009/500000)⟩⟩,
   .regular ⟨.polynomial 26,[78, 5, 57],⟨areaIndex (0,4,5),true,(70957/250000)⟩⟩, .regular ⟨.polynomial 11,[76, 3, 68],⟨areaIndex (1,2,3),true,(62393/200000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(62393/200000)⟩, ⟨areaIndex (0,4,5),true,(70957/250000)⟩, ⟨areaIndex (0,3,5),true,(180009/500000)⟩,
   ⟨areaIndex (2,4,8),true,(144123/1000000)⟩, ⟨areaIndex (1,3,7),true,(25193/200000)⟩, ⟨areaIndex (0,3,8),true,(16919/100000)⟩,
   ⟨areaIndex (2,5,8),true,(63007/500000)⟩, ⟨areaIndex (0,5,8),true,(24457/250000)⟩, ⟨areaIndex (3,5,9),true,(115209/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(27009/250000)⟩, ⟨areaIndex (2,5,7),true,(75867/500000)⟩, ⟨areaIndex (3,5,7),true,(359929/1000000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 27,[3, 6, 59],⟨areaIndex (2,4,5),true,(363137/1000000)⟩⟩, .regular ⟨.polynomial 13,[1],⟨areaIndex (1,2,5),true,(62393/200000)⟩⟩,
   .regular ⟨.polynomial 14,[3],⟨areaIndex (0,2,5),true,(70957/250000)⟩⟩, .regular ⟨.polynomial 15,[18],⟨areaIndex (3,4,5),false,(7413/25000)⟩⟩,
   .regular ⟨.polynomial 16,[17],⟨areaIndex (2,4,5),false,(32471/50000)⟩⟩, .regular ⟨.polynomial 16,[4],⟨areaIndex (2,3,4),false,(636863/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[60, 65, 13, 86, 52, 72, 16],⟨areaIndex (2,7,8),true,(103871/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[61, 66, 14, 87, 32, 31, 18],⟨areaIndex (3,7,8),true,(93867/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[61, 77, 12, 85, 46, 11, 71],⟨areaIndex (4,7,8),true,(20629/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,4, false⟩,[61, 74, 81, 86, 84, 22, 71],⟨areaIndex (3,4,7),true,(86539/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[4, 0, 76, 79, 95, 94],⟨areaIndex (0,2,7),true,(28003/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[5, 1, 77, 80, 8, 13, 12],⟨areaIndex (0,5,7),true,(294953/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(294953/1000000)⟩, ⟨areaIndex (0,2,7),true,(28003/250000)⟩, ⟨areaIndex (3,4,7),true,(86539/500000)⟩,
   ⟨areaIndex (4,7,8),true,(20629/200000)⟩, ⟨areaIndex (3,7,8),true,(93867/500000)⟩, ⟨areaIndex (2,7,8),true,(103871/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(636863/1000000)⟩, ⟨areaIndex (2,4,5),false,(32471/50000)⟩, ⟨areaIndex (3,4,5),false,(7413/25000)⟩,
   ⟨areaIndex (0,2,5),true,(70957/250000)⟩, ⟨areaIndex (1,2,5),true,(62393/200000)⟩, ⟨areaIndex (2,4,5),true,(363137/1000000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[6, 2, 78, 81, 27, 11],⟨areaIndex (2,5,7),true,(38939/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[7, 3, 79, 82, 45, 77],⟨areaIndex (3,5,7),false,(25141/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[8, 4, 80, 83, 9, 10],⟨areaIndex (4,5,7),false,(503053/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[1, 72, 7, 76, 30, 2],⟨areaIndex (2,5,8),true,(127137/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[1, 73, 7, 75, 100, 13, 5],⟨areaIndex (0,2,8),true,(200861/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, true⟩,[2, 74, 8, 76, 18, 5],⟨areaIndex (0,5,8),true,(106999/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[11, 75],⟨areaIndex (2,3,5),true,(703721/1000000)⟩⟩, .regular ⟨.polynomial 18,[99, 1, 78],⟨areaIndex (0,4,5),true,(292999/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[89, 86, 10],⟨areaIndex (2,3,4),true,(179539/500000)⟩⟩, .regular ⟨.polynomial 20,[24, 5, 80],⟨areaIndex (2,4,5),true,(18213/50000)⟩⟩,
   .regular ⟨.polynomial 21,[83, 14, 79],⟨areaIndex (3,5,7),true,(186867/500000)⟩⟩, .regular ⟨.polynomial 2,[4, 89, 92, 1, 17],⟨areaIndex (2,5,7),true,(31191/200000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(31191/200000)⟩, ⟨areaIndex (3,5,7),true,(186867/500000)⟩, ⟨areaIndex (2,4,5),true,(18213/50000)⟩,
   ⟨areaIndex (2,3,4),true,(179539/500000)⟩, ⟨areaIndex (0,4,5),true,(292999/1000000)⟩, ⟨areaIndex (2,3,5),true,(703721/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(106999/1000000)⟩, ⟨areaIndex (0,2,8),true,(200861/1000000)⟩, ⟨areaIndex (2,5,8),true,(127137/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(503053/1000000)⟩, ⟨areaIndex (3,5,7),false,(25141/40000)⟩, ⟨areaIndex (2,5,7),true,(38939/250000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 22,[98, 84, 28, 32, 10],⟨areaIndex (1,3,9),true,(112891/1000000)⟩⟩, .regular ⟨.polynomial 3,[6, 87, 93, 89, 19],⟨areaIndex (3,5,9),true,(116343/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[6, 83, 14, 85, 11],⟨areaIndex (0,5,8),true,(21739/200000)⟩⟩, .regular ⟨.polynomial 24,[8, 84, 3, 88, 13],⟨areaIndex (2,5,8),true,(63601/500000)⟩⟩,
   .regular ⟨.polynomial 5,[7, 1, 92, 11, 9, 108, 23],⟨areaIndex (0,3,8),true,(4741/25000)⟩⟩, .regular ⟨.polynomial 6,[89, 27, 101, 10, 4, 5, 77],⟨areaIndex (1,3,7),true,(129853/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[115, 89, 11, 110, 27, 93, 85],⟨areaIndex (2,4,8),true,(28933/200000)⟩⟩, .regular ⟨.polynomial 10,[2, 4, 92],⟨areaIndex (0,3,5),true,(78267/200000)⟩⟩,
   .regular ⟨.polynomial 26,[112, 5, 91],⟨areaIndex (0,4,5),true,(58939/200000)⟩⟩, .regular ⟨.polynomial 11,[110, 3, 102],⟨areaIndex (1,2,3),true,(315853/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[3, 6, 93],⟨areaIndex (2,4,5),true,(364867/1000000)⟩⟩, .regular ⟨.polynomial 13,[1],⟨areaIndex (1,2,5),true,(315853/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(315853/1000000)⟩, ⟨areaIndex (2,4,5),true,(364867/1000000)⟩, ⟨areaIndex (1,2,3),true,(315853/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(58939/200000)⟩, ⟨areaIndex (0,3,5),true,(78267/200000)⟩, ⟨areaIndex (2,4,8),true,(28933/200000)⟩,
   ⟨areaIndex (1,3,7),true,(129853/1000000)⟩, ⟨areaIndex (0,3,8),true,(4741/25000)⟩, ⟨areaIndex (2,5,8),true,(63601/500000)⟩,
   ⟨areaIndex (0,5,8),true,(21739/200000)⟩, ⟨areaIndex (3,5,9),true,(116343/1000000)⟩, ⟨areaIndex (1,3,9),true,(112891/1000000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 14,[3],⟨areaIndex (0,2,5),true,(58939/200000)⟩⟩, .regular ⟨.polynomial 15,[18],⟨areaIndex (3,4,5),false,(296279/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[17],⟨areaIndex (2,4,5),false,(320461/500000)⟩⟩, .regular ⟨.polynomial 16,[4],⟨areaIndex (2,3,4),false,(635133/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[94, 99, 13, 120, 29, 106, 16],⟨areaIndex (2,7,8),true,(5231/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[95, 100, 14, 121, 66, 31, 18],⟨areaIndex (3,7,8),true,(38241/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[95, 111, 12, 119, 80, 11, 105],⟨areaIndex (4,7,8),true,(103561/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,4, false⟩,[95, 108, 115, 120, 118, 22, 105],⟨areaIndex (3,4,7),true,(87307/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[4, 0, 110, 113, 129, 128],⟨areaIndex (0,2,7),true,(112317/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[5, 1, 111, 114, 8, 13, 12],⟨areaIndex (0,5,7),true,(61769/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[6, 2, 112, 115, 27, 11],⟨areaIndex (2,5,7),true,(156469/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[7, 3, 113, 116, 79, 111],⟨areaIndex (3,5,7),false,(313883/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(313883/500000)⟩, ⟨areaIndex (2,5,7),true,(156469/1000000)⟩, ⟨areaIndex (0,5,7),true,(61769/200000)⟩,
   ⟨areaIndex (0,2,7),true,(112317/1000000)⟩, ⟨areaIndex (3,4,7),true,(87307/500000)⟩, ⟨areaIndex (4,7,8),true,(103561/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(38241/200000)⟩, ⟨areaIndex (2,7,8),true,(5231/50000)⟩, ⟨areaIndex (2,3,4),false,(635133/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(320461/500000)⟩, ⟨areaIndex (3,4,5),false,(296279/1000000)⟩, ⟨areaIndex (0,2,5),true,(58939/200000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[8, 4, 114, 117, 9, 10],⟨areaIndex (4,5,7),false,(49661/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[1, 106, 7, 110, 134, 12, 4],⟨areaIndex (0,2,8),true,(2053/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[2, 107, 8, 111, 31, 3],⟨areaIndex (2,5,8),true,(15929/125000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, true⟩,[2, 108, 8, 110, 18, 5],⟨areaIndex (0,5,8),true,(1766/15625)⟩⟩,
   .regular ⟨.polynomial 17,[11, 109],⟨areaIndex (2,3,5),true,(70447/100000)⟩⟩, .regular ⟨.polynomial 18,[133, 1, 112],⟨areaIndex (0,4,5),true,(18689/62500)⟩⟩,
   .regular ⟨.polynomial 19,[123, 120, 10],⟨areaIndex (2,3,4),true,(180307/500000)⟩⟩, .regular ⟨.polynomial 20,[24, 4, 114],⟨areaIndex (2,4,5),true,(365097/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[117, 14, 113],⟨areaIndex (3,5,7),true,(75441/200000)⟩⟩, .regular ⟨.polynomial 2,[4, 123, 126, 1, 17],⟨areaIndex (2,5,7),true,(39153/250000)⟩⟩,
   .regular ⟨.polynomial 22,[132, 118, 28, 32, 10],⟨areaIndex (1,3,9),true,(4559/40000)⟩⟩, .regular ⟨.polynomial 3,[6, 121, 127, 123, 19],⟨areaIndex (3,5,9),true,(11677/100000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(11677/100000)⟩, ⟨areaIndex (1,3,9),true,(4559/40000)⟩, ⟨areaIndex (2,5,7),true,(39153/250000)⟩,
   ⟨areaIndex (3,5,7),true,(75441/200000)⟩, ⟨areaIndex (2,4,5),true,(365097/1000000)⟩, ⟨areaIndex (2,3,4),true,(180307/500000)⟩,
   ⟨areaIndex (0,4,5),true,(18689/62500)⟩, ⟨areaIndex (2,3,5),true,(70447/100000)⟩, ⟨areaIndex (0,5,8),true,(1766/15625)⟩,
   ⟨areaIndex (2,5,8),true,(15929/125000)⟩, ⟨areaIndex (0,2,8),true,(2053/10000)⟩, ⟨areaIndex (4,5,7),false,(49661/100000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 23,[6, 117, 14, 119, 11],⟨areaIndex (0,5,8),true,(22767/200000)⟩⟩, .regular ⟨.polynomial 24,[8, 118, 3, 122, 13],⟨areaIndex (2,5,8),true,(31891/250000)⟩⟩,
   .regular ⟨.polynomial 5,[7, 1, 126, 12, 9, 142, 23],⟨areaIndex (0,3,8),true,(196059/1000000)⟩⟩, .regular ⟨.polynomial 6,[123, 27, 135, 10, 4, 5, 111],⟨areaIndex (1,3,7),true,(26127/200000)⟩⟩,
   .regular ⟨.polynomial 25,[149, 123, 11, 144, 27, 127, 119],⟨areaIndex (2,4,8),true,(36477/250000)⟩⟩, .regular ⟨.polynomial 10,[2, 4, 126],⟨areaIndex (0,3,5),true,(201447/500000)⟩⟩,
   .regular ⟨.polynomial 26,[146, 5, 125],⟨areaIndex (0,4,5),true,(59967/200000)⟩⟩, .regular ⟨.polynomial 11,[144, 3, 136],⟨areaIndex (1,2,3),true,(63327/200000)⟩⟩,
   .regular ⟨.polynomial 27,[3, 6, 127],⟨areaIndex (2,4,5),true,(45809/125000)⟩⟩, .regular ⟨.polynomial 13,[1],⟨areaIndex (1,2,5),true,(63327/200000)⟩⟩,
   .regular ⟨.polynomial 14,[3],⟨areaIndex (0,2,5),true,(59967/200000)⟩⟩, .regular ⟨.polynomial 15,[18],⟨areaIndex (3,4,5),false,(29553/100000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(29553/100000)⟩, ⟨areaIndex (0,2,5),true,(59967/200000)⟩, ⟨areaIndex (1,2,5),true,(63327/200000)⟩,
   ⟨areaIndex (2,4,5),true,(45809/125000)⟩, ⟨areaIndex (1,2,3),true,(63327/200000)⟩, ⟨areaIndex (0,4,5),true,(59967/200000)⟩,
   ⟨areaIndex (0,3,5),true,(201447/500000)⟩, ⟨areaIndex (2,4,8),true,(36477/250000)⟩, ⟨areaIndex (1,3,7),true,(26127/200000)⟩,
   ⟨areaIndex (0,3,8),true,(196059/1000000)⟩, ⟨areaIndex (2,5,8),true,(31891/250000)⟩, ⟨areaIndex (0,5,8),true,(22767/200000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 16,[17],⟨areaIndex (2,4,5),false,(319693/500000)⟩⟩, .regular ⟨.polynomial 16,[4],⟨areaIndex (2,3,4),false,(79191/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[128, 133, 13, 154, 29, 140, 16],⟨areaIndex (2,7,8),true,(26189/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[129, 134, 14, 155, 100, 31, 18],⟨areaIndex (3,7,8),true,(2401/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[129, 145, 12, 153, 114, 11, 139],⟨areaIndex (4,7,8),true,(831/8000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,4, false⟩,[129, 142, 149, 154, 152, 22, 139],⟨areaIndex (3,4,7),true,(43723/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[4, 0, 144, 147, 163, 162],⟨areaIndex (0,2,7),true,(56301/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[5, 1, 145, 148, 8, 13, 12],⟨areaIndex (0,5,7),true,(314963/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[6, 2, 146, 149, 27, 11],⟨areaIndex (2,5,7),true,(157211/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[7, 3, 147, 150, 113, 145],⟨areaIndex (3,5,7),false,(627059/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[8, 4, 148, 151, 9, 10],⟨areaIndex (4,5,7),false,(9901/20000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[1, 140, 7, 144, 168, 12, 4],⟨areaIndex (0,2,8),true,(207389/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(207389/1000000)⟩, ⟨areaIndex (4,5,7),false,(9901/20000)⟩, ⟨areaIndex (3,5,7),false,(627059/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(157211/1000000)⟩, ⟨areaIndex (0,5,7),true,(314963/1000000)⟩, ⟨areaIndex (0,2,7),true,(56301/500000)⟩,
   ⟨areaIndex (3,4,7),true,(43723/250000)⟩, ⟨areaIndex (4,7,8),true,(831/8000)⟩, ⟨areaIndex (3,7,8),true,(2401/12500)⟩,
   ⟨areaIndex (2,7,8),true,(26189/250000)⟩, ⟨areaIndex (2,3,4),false,(79191/125000)⟩, ⟨areaIndex (2,4,5),false,(319693/500000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[2, 141, 8, 145, 31, 3],⟨areaIndex (2,5,8),true,(127797/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, true⟩,[2, 142, 8, 144, 18, 5],⟨areaIndex (0,5,8),true,(23099/200000)⟩⟩,
   .regular ⟨.polynomial 17,[11, 143],⟨areaIndex (2,3,5),true,(352303/500000)⟩⟩, .regular ⟨.polynomial 18,[167, 1, 146],⟨areaIndex (0,4,5),true,(60299/200000)⟩⟩,
   .regular ⟨.polynomial 19,[157, 154, 10],⟨areaIndex (2,3,4),true,(90223/250000)⟩⟩, .regular ⟨.polynomial 20,[24, 4, 148],⟨areaIndex (2,4,5),true,(73341/200000)⟩⟩,
   .regular ⟨.polynomial 21,[151, 14, 147],⟨areaIndex (3,5,7),true,(2363/6250)⟩⟩, .regular ⟨.polynomial 2,[4, 157, 160, 1, 17],⟨areaIndex (2,5,7),true,(31453/200000)⟩⟩,
   .regular ⟨.polynomial 22,[166, 152, 28, 32, 10],⟨areaIndex (1,3,9),true,(57169/500000)⟩⟩, .regular ⟨.polynomial 3,[6, 155, 161, 157, 19],⟨areaIndex (3,5,9),true,(58543/500000)⟩⟩,
   .regular ⟨.polynomial 23,[6, 151, 14, 153, 11],⟨areaIndex (0,5,8),true,(115807/1000000)⟩⟩, .regular ⟨.polynomial 24,[8, 152, 3, 156, 13],⟨areaIndex (2,5,8),true,(5113/40000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(5113/40000)⟩, ⟨areaIndex (0,5,8),true,(115807/1000000)⟩, ⟨areaIndex (3,5,9),true,(58543/500000)⟩,
   ⟨areaIndex (1,3,9),true,(57169/500000)⟩, ⟨areaIndex (2,5,7),true,(31453/200000)⟩, ⟨areaIndex (3,5,7),true,(2363/6250)⟩,
   ⟨areaIndex (2,4,5),true,(73341/200000)⟩, ⟨areaIndex (2,3,4),true,(90223/250000)⟩, ⟨areaIndex (0,4,5),true,(60299/200000)⟩,
   ⟨areaIndex (2,3,5),true,(352303/500000)⟩, ⟨areaIndex (0,5,8),true,(23099/200000)⟩, ⟨areaIndex (2,5,8),true,(127797/1000000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 5,[7, 1, 160, 12, 9, 176, 23],⟨areaIndex (0,3,8),true,(198017/1000000)⟩⟩, .regular ⟨.polynomial 6,[157, 27, 169, 10, 4, 5, 145],⟨areaIndex (1,3,7),true,(65443/500000)⟩⟩,
   .regular ⟨.polynomial 25,[183, 157, 11, 178, 27, 161, 153],⟨areaIndex (2,4,8),true,(18309/125000)⟩⟩, .regular ⟨.polynomial 10,[2, 4, 160],⟨areaIndex (0,3,5),true,(50853/125000)⟩⟩,
   .regular ⟨.polynomial 26,[180, 5, 159],⟨areaIndex (0,4,5),true,(301807/1000000)⟩⟩, .regular ⟨.polynomial 11,[178, 3, 170],⟨areaIndex (1,2,3),true,(158443/500000)⟩⟩,
   .regular ⟨.polynomial 27,[3, 6, 161],⟨areaIndex (2,4,5),true,(367297/1000000)⟩⟩, .regular ⟨.polynomial 13,[1],⟨areaIndex (1,2,5),true,(158443/500000)⟩⟩,
   .regular ⟨.polynomial 14,[3],⟨areaIndex (0,2,5),true,(301807/1000000)⟩⟩, .regular ⟨.polynomial 15,[18],⟨areaIndex (3,4,5),false,(147697/500000)⟩⟩,
   .regular ⟨.polynomial 16,[17],⟨areaIndex (2,4,5),false,(159777/250000)⟩⟩, .regular ⟨.polynomial 16,[4],⟨areaIndex (2,3,4),false,(632703/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(632703/1000000)⟩, ⟨areaIndex (2,4,5),false,(159777/250000)⟩, ⟨areaIndex (3,4,5),false,(147697/500000)⟩,
   ⟨areaIndex (0,2,5),true,(301807/1000000)⟩, ⟨areaIndex (1,2,5),true,(158443/500000)⟩, ⟨areaIndex (2,4,5),true,(367297/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(158443/500000)⟩, ⟨areaIndex (0,4,5),true,(301807/1000000)⟩, ⟨areaIndex (0,3,5),true,(50853/125000)⟩,
   ⟨areaIndex (2,4,8),true,(18309/125000)⟩, ⟨areaIndex (1,3,7),true,(65443/500000)⟩, ⟨areaIndex (0,3,8),true,(198017/1000000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[162, 167, 13, 188, 29, 174, 16],⟨areaIndex (2,7,8),true,(104889/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[163, 168, 14, 189, 134, 31, 18],⟨areaIndex (3,7,8),true,(192303/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[163, 179, 12, 187, 148, 11, 173],⟨areaIndex (4,7,8),true,(10401/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,4, false⟩,[163, 176, 183, 188, 186, 22, 173],⟨areaIndex (3,4,7),true,(87471/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[4, 0, 178, 181, 197, 196],⟨areaIndex (0,2,7),true,(112749/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[5, 1, 179, 182, 8, 13, 12],⟨areaIndex (0,5,7),true,(317243/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[6, 2, 180, 183, 27, 11],⟨areaIndex (2,5,7),true,(157557/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[7, 3, 181, 184, 147, 179],⟨areaIndex (3,5,7),false,(313347/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[8, 4, 182, 185, 9, 10],⟨areaIndex (4,5,7),false,(98929/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[1, 174, 7, 178, 202, 12, 4],⟨areaIndex (0,2,8),true,(52049/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[2, 175, 8, 179, 31, 3],⟨areaIndex (2,5,8),true,(127943/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, true⟩,[2, 176, 8, 178, 18, 5],⟨areaIndex (0,5,8),true,(116389/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(116389/1000000)⟩, ⟨areaIndex (2,5,8),true,(127943/1000000)⟩, ⟨areaIndex (0,2,8),true,(52049/250000)⟩,
   ⟨areaIndex (4,5,7),false,(98929/200000)⟩, ⟨areaIndex (3,5,7),false,(313347/500000)⟩, ⟨areaIndex (2,5,7),true,(157557/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(317243/1000000)⟩, ⟨areaIndex (0,2,7),true,(112749/1000000)⟩, ⟨areaIndex (3,4,7),true,(87471/500000)⟩,
   ⟨areaIndex (4,7,8),true,(10401/100000)⟩, ⟨areaIndex (3,7,8),true,(192303/1000000)⟩, ⟨areaIndex (2,7,8),true,(104889/1000000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 17,[11, 177],⟨areaIndex (2,3,5),true,(704739/1000000)⟩⟩, .regular ⟨.polynomial 18,[201, 1, 180],⟨areaIndex (0,4,5),true,(302389/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[191, 188, 10],⟨areaIndex (2,3,4),true,(180471/500000)⟩⟩, .regular ⟨.polynomial 20,[24, 4, 182],⟨areaIndex (2,4,5),true,(73483/200000)⟩⟩,
   .regular ⟨.polynomial 21,[185, 14, 181],⟨areaIndex (3,5,7),true,(378303/1000000)⟩⟩, .regular ⟨.polynomial 2,[4, 191, 194, 1, 17],⟨areaIndex (2,5,7),true,(78797/500000)⟩⟩,
   .regular ⟨.polynomial 22,[200, 186, 28, 32, 10],⟨areaIndex (1,3,9),true,(114517/1000000)⟩⟩, .regular ⟨.polynomial 3,[6, 189, 195, 191, 19],⟨areaIndex (3,5,9),true,(58629/500000)⟩⟩,
   .regular ⟨.polynomial 23,[6, 185, 14, 187, 11],⟨areaIndex (0,5,8),true,(116499/1000000)⟩⟩, .regular ⟨.polynomial 24,[8, 186, 3, 190, 13],⟨areaIndex (2,5,8),true,(3999/31250)⟩⟩,
   .regular ⟨.polynomial 5,[7, 1, 194, 12, 9, 210, 23],⟨areaIndex (0,3,8),true,(198639/1000000)⟩⟩, .regular ⟨.polynomial 6,[191, 27, 203, 10, 4, 5, 179],⟨areaIndex (1,3,7),true,(32751/250000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(32751/250000)⟩, ⟨areaIndex (0,3,8),true,(198639/1000000)⟩, ⟨areaIndex (2,5,8),true,(3999/31250)⟩,
   ⟨areaIndex (0,5,8),true,(116499/1000000)⟩, ⟨areaIndex (3,5,9),true,(58629/500000)⟩, ⟨areaIndex (1,3,9),true,(114517/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(78797/500000)⟩, ⟨areaIndex (3,5,7),true,(378303/1000000)⟩, ⟨areaIndex (2,4,5),true,(73483/200000)⟩,
   ⟨areaIndex (2,3,4),true,(180471/500000)⟩, ⟨areaIndex (0,4,5),true,(302389/1000000)⟩, ⟨areaIndex (2,3,5),true,(704739/1000000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 25,[217, 191, 11, 212, 27, 195, 187],⟨areaIndex (2,4,8),true,(146697/1000000)⟩⟩, .regular ⟨.polynomial 10,[2, 4, 194],⟨areaIndex (0,3,5),true,(204069/500000)⟩⟩,
   .regular ⟨.polynomial 26,[214, 5, 193],⟨areaIndex (0,4,5),true,(302499/1000000)⟩⟩, .regular ⟨.polynomial 11,[212, 3, 204],⟨areaIndex (1,2,3),true,(79251/250000)⟩⟩,
   .regular ⟨.polynomial 27,[3, 6, 195],⟨areaIndex (2,4,5),true,(73533/200000)⟩⟩, .regular ⟨.polynomial 13,[1],⟨areaIndex (1,2,5),true,(79251/250000)⟩⟩,
   .regular ⟨.polynomial 14,[3],⟨areaIndex (0,2,5),true,(302499/1000000)⟩⟩, .regular ⟨.polynomial 15,[18],⟨areaIndex (3,4,5),false,(295261/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[17],⟨areaIndex (2,4,5),false,(319529/500000)⟩⟩, .regular ⟨.polynomial 16,[4],⟨areaIndex (2,3,4),false,(126467/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[196, 201, 13, 222, 29, 208, 16],⟨areaIndex (2,7,8),true,(26239/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[197, 202, 14, 223, 168, 31, 18],⟨areaIndex (3,7,8),true,(192361/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(192361/1000000)⟩, ⟨areaIndex (2,7,8),true,(26239/250000)⟩, ⟨areaIndex (2,3,4),false,(126467/200000)⟩,
   ⟨areaIndex (2,4,5),false,(319529/500000)⟩, ⟨areaIndex (3,4,5),false,(295261/1000000)⟩, ⟨areaIndex (0,2,5),true,(302499/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(79251/250000)⟩, ⟨areaIndex (2,4,5),true,(73533/200000)⟩, ⟨areaIndex (1,2,3),true,(79251/250000)⟩,
   ⟨areaIndex (0,4,5),true,(302499/1000000)⟩, ⟨areaIndex (0,3,5),true,(204069/500000)⟩, ⟨areaIndex (2,4,8),true,(146697/1000000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[197, 213, 12, 221, 182, 11, 207],⟨areaIndex (4,7,8),true,(20813/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,4, false⟩,[197, 210, 217, 222, 220, 22, 207],⟨areaIndex (3,4,7),true,(21869/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[4, 0, 212, 215, 231, 230],⟨areaIndex (0,2,7),true,(56407/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[5, 1, 213, 216, 8, 13, 12],⟨areaIndex (0,5,7),true,(63607/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[6, 2, 214, 217, 27, 11],⟨areaIndex (2,5,7),true,(78861/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[7, 3, 215, 218, 181, 213],⟨areaIndex (3,5,7),false,(62653/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[8, 4, 216, 219, 9, 10],⟨areaIndex (4,5,7),false,(247253/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[1, 208, 7, 212, 236, 12, 4],⟨areaIndex (0,2,8),true,(104243/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[2, 209, 8, 213, 31, 3],⟨areaIndex (2,5,8),true,(6401/50000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, true⟩,[2, 210, 8, 212, 18, 5],⟨areaIndex (0,5,8),true,(116701/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[11, 211],⟨areaIndex (2,3,5),true,(352403/500000)⟩⟩, .regular ⟨.polynomial 18,[235, 1, 214],⟨areaIndex (0,4,5),true,(302701/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(302701/1000000)⟩, ⟨areaIndex (2,3,5),true,(352403/500000)⟩, ⟨areaIndex (0,5,8),true,(116701/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(6401/50000)⟩, ⟨areaIndex (0,2,8),true,(104243/500000)⟩, ⟨areaIndex (4,5,7),false,(247253/500000)⟩,
   ⟨areaIndex (3,5,7),false,(62653/100000)⟩, ⟨areaIndex (2,5,7),true,(78861/500000)⟩, ⟨areaIndex (0,5,7),true,(63607/200000)⟩,
   ⟨areaIndex (0,2,7),true,(56407/500000)⟩, ⟨areaIndex (3,4,7),true,(21869/125000)⟩, ⟨areaIndex (4,7,8),true,(20813/200000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 19,[225, 222, 10],⟨areaIndex (2,3,4),true,(45119/125000)⟩⟩, .regular ⟨.polynomial 20,[24, 4, 216],⟨areaIndex (2,4,5),true,(367717/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[219, 14, 215],⟨areaIndex (3,5,7),true,(378361/1000000)⟩⟩, .regular ⟨.polynomial 2,[4, 225, 228, 1, 17],⟨areaIndex (2,5,7),true,(7887/50000)⟩⟩,
   .regular ⟨.polynomial 22,[234, 220, 28, 32, 10],⟨areaIndex (1,3,9),true,(22921/200000)⟩⟩, .regular ⟨.polynomial 3,[6, 223, 229, 225, 19],⟨areaIndex (3,5,9),true,(14667/125000)⟩⟩,
   .regular ⟨.polynomial 23,[6, 219, 14, 221, 11],⟨areaIndex (0,5,8),true,(116739/1000000)⟩⟩, .regular ⟨.polynomial 24,[8, 220, 3, 224, 13],⟨areaIndex (2,5,8),true,(128033/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[7, 1, 228, 12, 9, 244, 23],⟨areaIndex (0,3,8),true,(49711/250000)⟩⟩, .regular ⟨.polynomial 6,[225, 27, 237, 10, 4, 5, 213],⟨areaIndex (1,3,7),true,(131059/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[251, 225, 11, 246, 27, 229, 221],⟨areaIndex (2,4,8),true,(73389/500000)⟩⟩, .regular ⟨.polynomial 10,[2, 4, 228],⟨areaIndex (0,3,5),true,(408583/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(408583/1000000)⟩, ⟨areaIndex (2,4,8),true,(73389/500000)⟩, ⟨areaIndex (1,3,7),true,(131059/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(49711/250000)⟩, ⟨areaIndex (2,5,8),true,(128033/1000000)⟩, ⟨areaIndex (0,5,8),true,(116739/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(14667/125000)⟩, ⟨areaIndex (1,3,9),true,(22921/200000)⟩, ⟨areaIndex (2,5,7),true,(7887/50000)⟩,
   ⟨areaIndex (3,5,7),true,(378361/1000000)⟩, ⟨areaIndex (2,4,5),true,(367717/1000000)⟩, ⟨areaIndex (2,3,4),true,(45119/125000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 26,[248, 5, 227],⟨areaIndex (0,4,5),true,(302739/1000000)⟩⟩, .regular ⟨.polynomial 11,[246, 3, 238],⟨areaIndex (1,2,3),true,(317059/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[3, 6, 229],⟨areaIndex (2,4,5),true,(367811/1000000)⟩⟩, .regular ⟨.polynomial 13,[1],⟨areaIndex (1,2,5),true,(317059/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[3],⟨areaIndex (0,2,5),true,(302739/1000000)⟩⟩, .regular ⟨.polynomial 15,[18],⟨areaIndex (3,4,5),false,(147597/500000)⟩⟩,
   .regular ⟨.polynomial 16,[17],⟨areaIndex (2,4,5),false,(79881/125000)⟩⟩, .regular ⟨.polynomial 16,[4],⟨areaIndex (2,3,4),false,(632189/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[230, 235, 13, 256, 29, 242, 16],⟨areaIndex (2,7,8),true,(52493/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[231, 236, 14, 257, 202, 31, 18],⟨areaIndex (3,7,8),true,(192377/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[231, 247, 12, 255, 216, 11, 241],⟨areaIndex (4,7,8),true,(52043/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,4, false⟩,[231, 244, 251, 256, 254, 22, 241],⟨areaIndex (3,4,7),true,(174953/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(174953/1000000)⟩, ⟨areaIndex (4,7,8),true,(52043/500000)⟩, ⟨areaIndex (3,7,8),true,(192377/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(52493/500000)⟩, ⟨areaIndex (2,3,4),false,(632189/1000000)⟩, ⟨areaIndex (2,4,5),false,(79881/125000)⟩,
   ⟨areaIndex (3,4,5),false,(147597/500000)⟩, ⟨areaIndex (0,2,5),true,(302739/1000000)⟩, ⟨areaIndex (1,2,5),true,(317059/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(367811/1000000)⟩, ⟨areaIndex (1,2,3),true,(317059/1000000)⟩, ⟨areaIndex (0,4,5),true,(302739/1000000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[4, 0, 246, 249, 265, 264],⟨areaIndex (0,2,7),true,(2821/25000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[5, 1, 247, 250, 8, 13, 12],⟨areaIndex (0,5,7),true,(318309/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[6, 2, 248, 251, 27, 11],⟨areaIndex (2,5,7),true,(15779/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[7, 3, 249, 252, 215, 247],⟨areaIndex (3,5,7),false,(313233/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[8, 4, 250, 253, 9, 10],⟨areaIndex (4,5,7),false,(61807/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[1, 242, 7, 246, 270, 12, 4],⟨areaIndex (0,2,8),true,(208589/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[2, 243, 8, 247, 31, 3],⟨areaIndex (2,5,8),true,(128053/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, true⟩,[2, 244, 8, 246, 18, 5],⟨areaIndex (0,5,8),true,(11681/100000)⟩⟩,
   .regular ⟨.polynomial 17,[11, 245],⟨areaIndex (2,3,5),true,(176209/250000)⟩⟩, .regular ⟨.polynomial 18,[269, 1, 248],⟨areaIndex (0,4,5),true,(30281/100000)⟩⟩,
   .regular ⟨.polynomial 19,[259, 256, 10],⟨areaIndex (2,3,4),true,(360953/1000000)⟩⟩, .regular ⟨.polynomial 20,[24, 4, 250],⟨areaIndex (2,4,5),true,(367831/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(367831/1000000)⟩, ⟨areaIndex (2,3,4),true,(360953/1000000)⟩, ⟨areaIndex (0,4,5),true,(30281/100000)⟩,
   ⟨areaIndex (2,3,5),true,(176209/250000)⟩, ⟨areaIndex (0,5,8),true,(11681/100000)⟩, ⟨areaIndex (2,5,8),true,(128053/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(208589/1000000)⟩, ⟨areaIndex (4,5,7),false,(61807/125000)⟩, ⟨areaIndex (3,5,7),false,(313233/500000)⟩,
   ⟨areaIndex (2,5,7),true,(15779/100000)⟩, ⟨areaIndex (0,5,7),true,(318309/1000000)⟩, ⟨areaIndex (0,2,7),true,(2821/25000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 21,[253, 14, 249],⟨areaIndex (3,5,7),true,(378377/1000000)⟩⟩, .regular ⟨.polynomial 2,[4, 259, 262, 1, 17],⟨areaIndex (2,5,7),true,(157797/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[268, 254, 28, 32, 10],⟨areaIndex (1,3,9),true,(28661/250000)⟩⟩, .regular ⟨.polynomial 3,[6, 257, 263, 259, 19],⟨areaIndex (3,5,9),true,(117367/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[6, 253, 14, 255, 11],⟨areaIndex (0,5,8),true,(116823/1000000)⟩⟩, .regular ⟨.polynomial 24,[8, 254, 3, 258, 13],⟨areaIndex (2,5,8),true,(128059/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[7, 1, 262, 12, 9, 278, 23],⟨areaIndex (0,3,8),true,(99457/500000)⟩⟩, .regular ⟨.polynomial 6,[259, 27, 271, 10, 4, 5, 247],⟨areaIndex (1,3,7),true,(131083/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[285, 259, 11, 280, 27, 263, 255],⟨areaIndex (2,4,8),true,(146807/1000000)⟩⟩, .regular ⟨.polynomial 10,[2, 4, 262],⟨areaIndex (0,3,5),true,(408737/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[282, 5, 261],⟨areaIndex (0,4,5),true,(302823/1000000)⟩⟩, .regular ⟨.polynomial 11,[280, 3, 272],⟨areaIndex (1,2,3),true,(317083/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(317083/1000000)⟩, ⟨areaIndex (0,4,5),true,(302823/1000000)⟩, ⟨areaIndex (0,3,5),true,(408737/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(146807/1000000)⟩, ⟨areaIndex (1,3,7),true,(131083/1000000)⟩, ⟨areaIndex (0,3,8),true,(99457/500000)⟩,
   ⟨areaIndex (2,5,8),true,(128059/1000000)⟩, ⟨areaIndex (0,5,8),true,(116823/1000000)⟩, ⟨areaIndex (3,5,9),true,(117367/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(28661/250000)⟩, ⟨areaIndex (2,5,7),true,(157797/1000000)⟩, ⟨areaIndex (3,5,7),true,(378377/1000000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 27,[3, 6, 263],⟨areaIndex (2,4,5),true,(183933/500000)⟩⟩, .regular ⟨.polynomial 13,[1],⟨areaIndex (1,2,5),true,(317083/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[3],⟨areaIndex (0,2,5),true,(302823/1000000)⟩⟩, .regular ⟨.polynomial 15,[18],⟨areaIndex (3,4,5),false,(73791/250000)⟩⟩,
   .regular ⟨.polynomial 16,[17],⟨areaIndex (2,4,5),false,(639047/1000000)⟩⟩, .regular ⟨.polynomial 16,[4],⟨areaIndex (2,3,4),false,(316067/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[264, 269, 13, 290, 29, 276, 16],⟨areaIndex (2,7,8),true,(52499/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[265, 270, 14, 291, 236, 31, 18],⟨areaIndex (3,7,8),true,(192381/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[265, 281, 12, 289, 250, 11, 275],⟨areaIndex (4,7,8),true,(52047/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[3, 33, 279, 282, 298, 297],⟨areaIndex (0,2,7),true,(2257/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[4, 34, 280, 283, 7, 12, 11],⟨areaIndex (0,5,7),true,(63681/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[5, 35, 281, 284, 26, 10],⟨areaIndex (2,5,7),true,(19727/125000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(19727/125000)⟩, ⟨areaIndex (0,5,7),true,(63681/200000)⟩, ⟨areaIndex (0,2,7),true,(2257/20000)⟩,
   ⟨areaIndex (4,7,8),true,(52047/500000)⟩, ⟨areaIndex (3,7,8),true,(192381/1000000)⟩, ⟨areaIndex (2,7,8),true,(52499/500000)⟩,
   ⟨areaIndex (2,3,4),false,(316067/500000)⟩, ⟨areaIndex (2,4,5),false,(639047/1000000)⟩, ⟨areaIndex (3,4,5),false,(73791/250000)⟩,
   ⟨areaIndex (0,2,5),true,(302823/1000000)⟩, ⟨areaIndex (1,2,5),true,(317083/1000000)⟩, ⟨areaIndex (2,4,5),true,(183933/500000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[6, 36, 282, 285, 248, 280],⟨areaIndex (3,5,7),false,(626441/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[7, 37, 283, 286, 8, 9],⟨areaIndex (4,5,7),false,(247219/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[1, 275, 6, 279, 303, 11, 4],⟨areaIndex (0,2,8),true,(1669/8000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[2, 276, 7, 280, 30, 3],⟨areaIndex (2,5,8),true,(128067/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, true⟩,[2, 277, 7, 279, 17, 5],⟨areaIndex (0,5,8),true,(7303/62500)⟩⟩, .regular ⟨.polynomial 17,[10, 278],⟨areaIndex (2,3,5),true,(44053/62500)⟩⟩,
   .regular ⟨.polynomial 18,[302, 1, 281],⟨areaIndex (0,4,5),true,(4732/15625)⟩⟩, .regular ⟨.polynomial 20,[22, 3, 282],⟨areaIndex (2,4,5),true,(183937/500000)⟩⟩,
   .regular ⟨.polynomial 21,[285, 12, 281],⟨areaIndex (3,5,7),true,(378381/1000000)⟩⟩, .regular ⟨.polynomial 2,[3, 291, 294, 1, 15],⟨areaIndex (2,5,7),true,(157819/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[300, 286, 26, 30, 9],⟨areaIndex (1,3,9),true,(114659/1000000)⟩⟩, .regular ⟨.polynomial 3,[5, 289, 295, 291, 17],⟨areaIndex (3,5,9),true,(117379/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(117379/1000000)⟩, ⟨areaIndex (1,3,9),true,(114659/1000000)⟩, ⟨areaIndex (2,5,7),true,(157819/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(378381/1000000)⟩, ⟨areaIndex (2,4,5),true,(183937/500000)⟩, ⟨areaIndex (0,4,5),true,(4732/15625)⟩,
   ⟨areaIndex (2,3,5),true,(44053/62500)⟩, ⟨areaIndex (0,5,8),true,(7303/62500)⟩, ⟨areaIndex (2,5,8),true,(128067/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(1669/8000)⟩, ⟨areaIndex (4,5,7),false,(247219/500000)⟩, ⟨areaIndex (3,5,7),false,(626441/1000000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 23,[5, 285, 13, 287, 10],⟨areaIndex (0,5,8),true,(29213/250000)⟩⟩, .regular ⟨.polynomial 24,[7, 286, 3, 290, 12],⟨areaIndex (2,5,8),true,(128069/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[39, 1, 294, 11, 8, 310, 21],⟨areaIndex (0,3,8),true,(99469/500000)⟩⟩, .regular ⟨.polynomial 6,[291, 25, 303, 9, 4, 5, 279],⟨areaIndex (1,3,7),true,(131093/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[317, 291, 10, 312, 25, 295, 287],⟨areaIndex (2,4,8),true,(146817/1000000)⟩⟩, .regular ⟨.polynomial 10,[2, 4, 294],⟨areaIndex (0,3,5),true,(40879/100000)⟩⟩,
   .regular ⟨.polynomial 26,[314, 5, 293],⟨areaIndex (0,4,5),true,(75713/250000)⟩⟩, .regular ⟨.polynomial 11,[312, 3, 304],⟨areaIndex (1,2,3),true,(317093/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[3, 6, 295],⟨areaIndex (2,4,5),true,(183943/500000)⟩⟩, .regular ⟨.polynomial 13,[1],⟨areaIndex (1,2,5),true,(317093/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[3],⟨areaIndex (0,2,5),true,(75713/250000)⟩⟩, .regular ⟨.polynomial 15,[17],⟨areaIndex (3,4,5),false,(18447/62500)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(18447/62500)⟩, ⟨areaIndex (0,2,5),true,(75713/250000)⟩, ⟨areaIndex (1,2,5),true,(317093/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(183943/500000)⟩, ⟨areaIndex (1,2,3),true,(317093/1000000)⟩, ⟨areaIndex (0,4,5),true,(75713/250000)⟩,
   ⟨areaIndex (0,3,5),true,(40879/100000)⟩, ⟨areaIndex (2,4,8),true,(146817/1000000)⟩, ⟨areaIndex (1,3,7),true,(131093/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(99469/500000)⟩, ⟨areaIndex (2,5,8),true,(128069/1000000)⟩, ⟨areaIndex (0,5,8),true,(29213/250000)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 16,[3],⟨areaIndex (2,3,4),false,(316057/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[295, 300, 12, 321, 27, 307, 15],⟨areaIndex (2,7,8),true,(105003/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[296, 301, 13, 322, 267, 62, 17],⟨areaIndex (3,7,8),true,(192383/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[296, 312, 11, 320, 281, 10, 306],⟨areaIndex (4,7,8),true,(104097/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[3, 64, 310, 313, 329, 328],⟨areaIndex (0,2,7),true,(56427/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[4, 65, 311, 314, 6, 11, 10],⟨areaIndex (0,5,7),true,(159219/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[5, 66, 312, 315, 24, 9],⟨areaIndex (2,5,7),true,(78913/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[6, 67, 313, 316, 279, 311],⟨areaIndex (3,5,7),false,(9788/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[7, 68, 314, 317, 39, 8],⟨areaIndex (4,5,7),false,(15451/31250)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[1, 306, 6, 310, 334, 10, 4],⟨areaIndex (0,2,8),true,(104319/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[2, 307, 7, 311, 28, 3],⟨areaIndex (2,5,8),true,(16009/125000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, true⟩,[2, 308, 7, 310, 16, 5],⟨areaIndex (0,5,8),true,(116861/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(116861/1000000)⟩, ⟨areaIndex (2,5,8),true,(16009/125000)⟩, ⟨areaIndex (0,2,8),true,(104319/500000)⟩,
   ⟨areaIndex (4,5,7),false,(15451/31250)⟩, ⟨areaIndex (3,5,7),false,(9788/15625)⟩, ⟨areaIndex (2,5,7),true,(78913/500000)⟩,
   ⟨areaIndex (0,5,7),true,(159219/500000)⟩, ⟨areaIndex (0,2,7),true,(56427/500000)⟩, ⟨areaIndex (4,7,8),true,(104097/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(192383/1000000)⟩, ⟨areaIndex (2,7,8),true,(105003/1000000)⟩, ⟨areaIndex (2,3,4),false,(316057/500000)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 17,[10, 309],⟨areaIndex (2,3,5),true,(704853/1000000)⟩⟩, .regular ⟨.polynomial 18,[333, 1, 312],⟨areaIndex (0,4,5),true,(302861/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[21, 3, 313],⟨areaIndex (2,4,5),true,(367889/1000000)⟩⟩, .regular ⟨.polynomial 21,[316, 12, 312],⟨areaIndex (3,5,7),true,(378383/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[3, 322, 325, 1, 15],⟨areaIndex (2,5,7),true,(157827/1000000)⟩⟩, .regular ⟨.polynomial 22,[331, 317, 25, 29, 9],⟨areaIndex (1,3,9),true,(22933/200000)⟩⟩,
   .regular ⟨.polynomial 23,[4, 315, 12, 317, 9],⟨areaIndex (0,5,8),true,(116863/1000000)⟩⟩, .regular ⟨.polynomial 24,[6, 316, 2, 320, 11],⟨areaIndex (2,5,8),true,(128073/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[69, 1, 324, 10, 7, 340, 51],⟨areaIndex (0,3,8),true,(198947/1000000)⟩⟩, .regular ⟨.polynomial 6,[321, 23, 333, 8, 3, 4, 309],⟨areaIndex (1,3,7),true,(16387/125000)⟩⟩,
   .regular ⟨.polynomial 25,[347, 321, 9, 342, 23, 325, 317],⟨areaIndex (2,4,8),true,(146821/1000000)⟩⟩, .regular ⟨.polynomial 10,[2, 4, 324],⟨areaIndex (0,3,5),true,(40881/100000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(40881/100000)⟩, ⟨areaIndex (2,4,8),true,(146821/1000000)⟩, ⟨areaIndex (1,3,7),true,(16387/125000)⟩,
   ⟨areaIndex (0,3,8),true,(198947/1000000)⟩, ⟨areaIndex (2,5,8),true,(128073/1000000)⟩, ⟨areaIndex (0,5,8),true,(116863/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(22933/200000)⟩, ⟨areaIndex (2,5,7),true,(157827/1000000)⟩, ⟨areaIndex (3,5,7),true,(378383/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(367889/1000000)⟩, ⟨areaIndex (0,4,5),true,(302861/1000000)⟩, ⟨areaIndex (2,3,5),true,(704853/1000000)⟩] ++ state24

theorem steps25_checked : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 26,[344, 5, 323],⟨areaIndex (0,4,5),true,(302863/1000000)⟩⟩, .regular ⟨.polynomial 27,[2, 5, 324],⟨areaIndex (2,4,5),true,(183947/500000)⟩⟩,
   .regular ⟨.polynomial 14,[1],⟨areaIndex (0,2,5),true,(302863/1000000)⟩⟩, .regular ⟨.polynomial 15,[14],⟨areaIndex (3,4,5),false,(295147/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[2],⟨areaIndex (2,3,4),false,(316053/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[322, 338, 7, 346, 307, 6, 332],⟨areaIndex (4,7,8),true,(52049/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[1, 90, 336, 339, 3, 6, 5],⟨areaIndex (0,5,7),true,(6369/20000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[2, 91, 337, 340, 62, 3],⟨areaIndex (4,5,7),false,(494429/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, true⟩,[0, 329, 2, 331, 7, 1],⟨areaIndex (0,5,8),true,(58433/500000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(58433/500000)⟩, ⟨areaIndex (4,5,7),false,(494429/1000000)⟩, ⟨areaIndex (0,5,7),true,(6369/20000)⟩,
   ⟨areaIndex (4,7,8),true,(52049/500000)⟩, ⟨areaIndex (2,3,4),false,(316053/500000)⟩, ⟨areaIndex (3,4,5),false,(295147/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(302863/1000000)⟩, ⟨areaIndex (2,4,5),true,(183947/500000)⟩, ⟨areaIndex (0,4,5),true,(302863/1000000)⟩] ++ state25

theorem steps26_checked : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(40881/100000)⟩,
   ⟨areaIndex (0,4,5),true,(302863/1000000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(58433/500000)⟩,
   ⟨areaIndex (1,2,9),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(16387/125000)⟩, ⟨areaIndex (2,3,4),true,(360953/1000000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (3,5,7),true,(378383/1000000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩]

theorem exported_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : ∀ e ∈ exported, e.Holds (areaVars W) := by
  have hx := S.domain.area_vars
  have hr := clauses_hold S hs
  have hb0 := seeds_hold S hbox hs
  have hb1 := replayFast_sound hs hx hr hb0 steps0_checked
  have hb2 := replayFast_sound hs hx hr hb1 steps1_checked
  have hb3 := replayFast_sound hs hx hr hb2 steps2_checked
  have hb4 := replayFast_sound hs hx hr hb3 steps3_checked
  have hb5 := replayFast_sound hs hx hr hb4 steps4_checked
  have hb6 := replayFast_sound hs hx hr hb5 steps5_checked
  have hb7 := replayFast_sound hs hx hr hb6 steps6_checked
  have hb8 := replayFast_sound hs hx hr hb7 steps7_checked
  have hb9 := replayFast_sound hs hx hr hb8 steps8_checked
  have hb10 := replayFast_sound hs hx hr hb9 steps9_checked
  have hb11 := replayFast_sound hs hx hr hb10 steps10_checked
  have hb12 := replayFast_sound hs hx hr hb11 steps11_checked
  have hb13 := replayFast_sound hs hx hr hb12 steps12_checked
  have hb14 := replayFast_sound hs hx hr hb13 steps13_checked
  have hb15 := replayFast_sound hs hx hr hb14 steps14_checked
  have hb16 := replayFast_sound hs hx hr hb15 steps15_checked
  have hb17 := replayFast_sound hs hx hr hb16 steps16_checked
  have hb18 := replayFast_sound hs hx hr hb17 steps17_checked
  have hb19 := replayFast_sound hs hx hr hb18 steps18_checked
  have hb20 := replayFast_sound hs hx hr hb19 steps19_checked
  have hb21 := replayFast_sound hs hx hr hb20 steps20_checked
  have hb22 := replayFast_sound hs hx hr hb21 steps21_checked
  have hb23 := replayFast_sound hs hx hr hb22 steps22_checked
  have hb24 := replayFast_sound hs hx hr hb23 steps23_checked
  have hb25 := replayFast_sound hs hx hr hb24 steps24_checked
  have hb26 := replayFast_sound hs hx hr hb25 steps25_checked
  have hb27 := replayFast_sound hs hx hr hb26 steps26_checked
  have hsub : exported.all (state26.contains) = true := by decide +kernel
  intro e he
  exact hb27 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmmpppStage1
