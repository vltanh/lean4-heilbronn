module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_EF/rmpmmp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmmpStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119811/1000000),(838053/1000000)), ((105659/1000000),(28713/50000)), ((206633/500000),(881867/1000000)), ((415943/1000000),(907/1000)), ((105659/1000000),(881867/1000000)), ((415943/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((198659/1000000),(907/1000)), ((119811/1000000),(333687/500000)), ((198659/1000000),(907/1000)), ((179717/500000),(907/1000)), ((148327/250000),(1)), ((119813/1000000),(748499/1000000))]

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
   Bracket.fact (2,4,7) false, Bracket.fact (3,5,8) true, Bracket.fact (3,5,7) true,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (0,2,7) true,
   Bracket.fact (0,2,8) true, Bracket.fact (0,8,9) false, Bracket.fact (4,7,9) true,
   Bracket.fact (2,4,8) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(480783131/500000000)⟩, ⟨areaIndex (2,3,4),false,(865733549/1000000000)⟩, ⟨areaIndex (1,3,5),false,(990173713/1000000000)⟩,
   ⟨areaIndex (1,3,4),false,(894341/1000000)⟩, ⟨areaIndex (1,2,4),false,(48513/62500)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩,
   ⟨areaIndex (0,3,5),false,(880189/1000000)⟩, ⟨areaIndex (0,2,3),false,(898855084049/1000000000000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(105659/1000000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(93/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(347/500)⟩,
   ⟨areaIndex (1,4,5),true,(105659/1000000)⟩, ⟨areaIndex (1,3,8),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(415943/1000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,2,8),true,(279/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩,
   ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(155475030829/1000000000000)⟩, ⟨areaIndex (0,1,8),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(105659/1000000)⟩, ⟨areaIndex (0,1,3),true,(37775002747/250000000000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (480783131/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (865733549/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (990173713/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (894341/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (48513/62500) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[5]), ((-1),[0])] (880189/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (898855084049/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (105659/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (105659/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (415943/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (155475030829/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (105659/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (37775002747/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (2,3,4) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (2,3,4) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨2,0,1,3,5⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨2,3,4,7,8⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨3,1,2,4,5⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨3,2,4,7,8⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .six 1 3 2 4 7 8

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .six 2 4 0 3 5 8

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 3 5 0 2 4 8

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .affine (0,3,4,8)

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .affine (0,3,5,8)

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .affine (1,2,3,7)

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .affine (2,3,4,7)

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (2,4,7,8)

def clause14 : Clause := [(relation14.index facts true).getD []]

def terms15 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause15 : Clause := [(terms15.index facts).getD []]

theorem clause15_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause15).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms15 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms15,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms16 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause16 : Clause := [(terms16.index facts).getD []]

theorem clause16_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause16).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms16 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms16,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms17 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause17 : Clause := [(terms17.index facts).getD []]

theorem clause17_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause17).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms17 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms17,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation18 : Relation := .fan (0,2,8) 7

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .fan (0,3,5) 8

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .fan (1,2,3) 7

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .plucker ⟨2,1,3,4,5⟩

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .plucker ⟨4,1,2,3,5⟩

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .six 0 4 1 2 3 5

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .six 4 8 1 2 3 5

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (1,3,4,8)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (3,4,7,8)

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .fan (1,3,5) 8

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .fan (1,2,8) 7

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .six 1 7 2 3 4 5

def clause29 : Clause := [(relation29.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   clause15_holds S hs,
   clause16_holds S hs,
   clause17_holds S hs,
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[1, 21, 17],⟨areaIndex (3,4,7),false,(339867/500000)⟩⟩, .regular ⟨.polynomial 1,[2, 21, 14],⟨areaIndex (2,4,8),false,(339867/500000)⟩⟩,
   .regular ⟨.polynomial 2,[44, 24, 38, 32, 9],⟨areaIndex (1,2,5),true,(100671/1000000)⟩⟩, .regular ⟨.polynomial 3,[26, 18, 23, 20, 1],⟨areaIndex (2,3,7),true,(4307/40000)⟩⟩,
   .regular ⟨.polynomial 4,[34, 18, 31, 27, 4],⟨areaIndex (1,3,4),true,(163593/500000)⟩⟩, .regular ⟨.polynomial 5,[28, 16, 1, 18, 4],⟨areaIndex (2,3,8),true,(109683/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[45, 28, 39, 3, 8],⟨areaIndex (0,2,5),true,(23387/250000)⟩⟩, .regular ⟨.polynomial 7,[24, 32, 22, 2, 23, 33, 12],⟨areaIndex (4,7,8),true,(46847/500000)⟩⟩,
   .regular ⟨.polynomial 8,[41, 24, 20, 45, 40, 26, 9],⟨areaIndex (0,5,8),true,(23593/200000)⟩⟩, .regular ⟨.polynomial 9,[46, 21, 25, 42, 43, 23, 9],⟨areaIndex (0,4,8),true,(122973/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[42, 0, 23],⟨areaIndex (0,3,4),true,(308973/1000000)⟩⟩, .regular ⟨.polynomial 11,[43, 2, 23],⟨areaIndex (0,3,5),true,(60793/200000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(60793/200000)⟩, ⟨areaIndex (0,3,4),true,(308973/1000000)⟩, ⟨areaIndex (0,4,8),true,(122973/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(23593/200000)⟩, ⟨areaIndex (4,7,8),true,(46847/500000)⟩, ⟨areaIndex (0,2,5),true,(23387/250000)⟩,
   ⟨areaIndex (2,3,8),true,(109683/1000000)⟩, ⟨areaIndex (1,3,4),true,(163593/500000)⟩, ⟨areaIndex (2,3,7),true,(4307/40000)⟩,
   ⟨areaIndex (1,2,5),true,(100671/1000000)⟩, ⟨areaIndex (2,4,8),false,(339867/500000)⟩, ⟨areaIndex (3,4,7),false,(339867/500000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[41, 38, 8],⟨areaIndex (1,2,3),true,(11747/40000)⟩⟩, .regular ⟨.polynomial 13,[14, 9, 30],⟨areaIndex (3,4,7),false,(665059/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[31, 29, 6],⟨areaIndex (2,4,8),true,(139847/500000)⟩⟩, .regular ⟨.polynomial 15,[2],⟨areaIndex (1,2,5),true,(11747/40000)⟩⟩,
   .regular ⟨.polynomial 16,[30],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 16,[39],⟨areaIndex (3,4,5),false,(153/500)⟩⟩,
   .regular ⟨.polynomial 17,[41],⟨areaIndex (2,4,5),false,(153/500)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,4, false⟩,[25, 31, 10, 51, 56, 20, 37],⟨areaIndex (2,4,8),false,(327599/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[25, 16, 46, 49, 58, 54, 52],⟨areaIndex (0,7,8),true,(4717/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[22, 34, 6, 15, 63, 62, 61],⟨areaIndex (0,1,8),true,(56687/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[23, 35, 7, 16, 15, 10, 53],⟨areaIndex (0,5,8),true,(32243/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,2,3, false⟩,[3, 15, 38, 40, 46, 17],⟨areaIndex (2,3,7),true,(28519/250000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(28519/250000)⟩, ⟨areaIndex (0,5,8),true,(32243/200000)⟩, ⟨areaIndex (0,1,8),true,(56687/500000)⟩,
   ⟨areaIndex (0,7,8),true,(4717/40000)⟩, ⟨areaIndex (2,4,8),false,(327599/500000)⟩, ⟨areaIndex (2,4,5),false,(153/500)⟩,
   ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(11747/40000)⟩,
   ⟨areaIndex (2,4,8),true,(139847/500000)⟩, ⟨areaIndex (3,4,7),false,(665059/1000000)⟩, ⟨areaIndex (1,2,3),true,(11747/40000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,7), 8,2,3, false⟩,[10, 16, 35, 37, 47, 0],⟨areaIndex (2,3,8),true,(112999/1000000)⟩⟩, .regular ⟨.polynomial 18,[60, 4, 40],⟨areaIndex (0,2,8),true,(12157/40000)⟩⟩,
   .regular ⟨.polynomial 19,[58, 3, 38],⟨areaIndex (0,3,5),true,(69443/200000)⟩⟩, .regular ⟨.polynomial 20,[56, 53, 3],⟨areaIndex (1,2,3),true,(75019/250000)⟩⟩,
   .regular ⟨.polynomial 0,[29, 4, 45],⟨areaIndex (3,4,7),false,(329329/500000)⟩⟩, .regular ⟨.polynomial 21,[1, 47, 13, 52, 12],⟨areaIndex (1,2,4),true,(51933/200000)⟩⟩,
   .regular ⟨.polynomial 3,[53, 45, 5, 47, 10],⟨areaIndex (2,3,7),true,(57273/500000)⟩⟩, .regular ⟨.polynomial 4,[3, 45, 58, 54, 14],⟨areaIndex (1,3,4),true,(349031/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[55, 43, 1, 45, 3],⟨areaIndex (2,3,8),true,(114163/1000000)⟩⟩, .regular ⟨.polynomial 22,[3, 47, 57, 56, 36],⟨areaIndex (2,4,5),true,(1703/15625)⟩⟩,
   .regular ⟨.polynomial 6,[73, 56, 7, 18, 36],⟨areaIndex (0,2,5),true,(84081/500000)⟩⟩, .regular ⟨.polynomial 23,[7, 66, 57, 75, 19, 24, 37],⟨areaIndex (0,2,4),true,(193877/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(193877/1000000)⟩, ⟨areaIndex (0,2,5),true,(84081/500000)⟩, ⟨areaIndex (2,4,5),true,(1703/15625)⟩,
   ⟨areaIndex (2,3,8),true,(114163/1000000)⟩, ⟨areaIndex (1,3,4),true,(349031/1000000)⟩, ⟨areaIndex (2,3,7),true,(57273/500000)⟩,
   ⟨areaIndex (1,2,4),true,(51933/200000)⟩, ⟨areaIndex (3,4,7),false,(329329/500000)⟩, ⟨areaIndex (1,2,3),true,(75019/250000)⟩,
   ⟨areaIndex (0,3,5),true,(69443/200000)⟩, ⟨areaIndex (0,2,8),true,(12157/40000)⟩, ⟨areaIndex (2,3,8),true,(112999/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 7,[53, 61, 51, 4, 21, 62, 41],⟨areaIndex (4,7,8),true,(19343/200000)⟩⟩, .regular ⟨.polynomial 9,[1, 49, 22, 10, 11, 51, 20],⟨areaIndex (0,4,8),true,(79057/500000)⟩⟩,
   .regular ⟨.polynomial 24,[10, 46, 65, 23, 22, 51, 21],⟨areaIndex (1,4,8),true,(94573/500000)⟩⟩, .regular ⟨.polynomial 10,[71, 1, 52],⟨areaIndex (0,3,4),true,(172057/500000)⟩⟩,
   .regular ⟨.polynomial 12,[69, 66, 9],⟨areaIndex (1,2,3),true,(150273/500000)⟩⟩, .regular ⟨.polynomial 25,[66, 2, 54],⟨areaIndex (1,3,4),true,(187573/500000)⟩⟩,
   .regular ⟨.polynomial 13,[43, 11, 59],⟨areaIndex (3,4,7),false,(164547/250000)⟩⟩, .regular ⟨.polynomial 14,[60, 58, 6],⟨areaIndex (2,4,8),true,(56543/200000)⟩⟩,
   .regular ⟨.polynomial 15,[3],⟨areaIndex (1,2,5),true,(150273/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,4, false⟩,[51, 57, 22, 77, 9, 46, 11],⟨areaIndex (2,4,8),false,(162697/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[51, 15, 72, 75, 24, 20, 78],⟨areaIndex (0,7,8),true,(124627/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[48, 60, 3, 14, 89, 88, 87],⟨areaIndex (0,1,8),true,(56821/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(56821/500000)⟩, ⟨areaIndex (0,7,8),true,(124627/1000000)⟩, ⟨areaIndex (2,4,8),false,(162697/250000)⟩,
   ⟨areaIndex (1,2,5),true,(150273/500000)⟩, ⟨areaIndex (2,4,8),true,(56543/200000)⟩, ⟨areaIndex (3,4,7),false,(164547/250000)⟩,
   ⟨areaIndex (1,3,4),true,(187573/500000)⟩, ⟨areaIndex (1,2,3),true,(150273/500000)⟩, ⟨areaIndex (0,3,4),true,(172057/500000)⟩,
   ⟨areaIndex (1,4,8),true,(94573/500000)⟩, ⟨areaIndex (0,4,8),true,(79057/500000)⟩, ⟨areaIndex (4,7,8),true,(19343/200000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[49, 61, 4, 15, 13, 21, 79],⟨areaIndex (0,5,8),true,(18409/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,2,3, false⟩,[3, 12, 64, 66, 72, 16],⟨areaIndex (2,3,7),true,(115489/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,3, false⟩,[7, 13, 61, 63, 73, 0],⟨areaIndex (2,3,8),true,(57189/500000)⟩⟩, .regular ⟨.polynomial 18,[86, 4, 66],⟨areaIndex (0,2,8),true,(310627/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[84, 3, 64],⟨areaIndex (0,3,5),true,(37009/100000)⟩⟩, .regular ⟨.polynomial 20,[82, 79, 3],⟨areaIndex (1,2,3),true,(301489/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[55, 4, 71],⟨areaIndex (3,4,7),false,(131449/200000)⟩⟩, .regular ⟨.polynomial 21,[1, 21, 10, 78, 38],⟨areaIndex (1,2,4),true,(133097/500000)⟩⟩,
   .regular ⟨.polynomial 3,[79, 71, 5, 73, 10],⟨areaIndex (2,3,7),true,(361/3125)⟩⟩, .regular ⟨.polynomial 5,[80, 68, 0, 70, 2],⟨areaIndex (2,3,8),true,(57273/500000)⟩⟩,
   .regular ⟨.polynomial 22,[2, 72, 82, 81, 61],⟨areaIndex (2,4,5),true,(109671/1000000)⟩⟩, .regular ⟨.polynomial 6,[98, 81, 6, 14, 61],⟨areaIndex (0,2,5),true,(35503/200000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(35503/200000)⟩, ⟨areaIndex (2,4,5),true,(109671/1000000)⟩, ⟨areaIndex (2,3,8),true,(57273/500000)⟩,
   ⟨areaIndex (2,3,7),true,(361/3125)⟩, ⟨areaIndex (1,2,4),true,(133097/500000)⟩, ⟨areaIndex (3,4,7),false,(131449/200000)⟩,
   ⟨areaIndex (1,2,3),true,(301489/1000000)⟩, ⟨areaIndex (0,3,5),true,(37009/100000)⟩, ⟨areaIndex (0,2,8),true,(310627/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(57189/500000)⟩, ⟨areaIndex (2,3,7),true,(115489/1000000)⟩, ⟨areaIndex (0,5,8),true,(18409/100000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 23,[6, 91, 82, 100, 15, 20, 62],⟨areaIndex (0,2,4),true,(10341/50000)⟩⟩, .regular ⟨.polynomial 7,[78, 86, 76, 19, 17, 87, 66],⟨areaIndex (4,7,8),true,(100619/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[1, 74, 18, 9, 10, 76, 45],⟨areaIndex (0,4,8),true,(33683/200000)⟩⟩, .regular ⟨.polynomial 24,[9, 71, 90, 19, 18, 76, 46],⟨areaIndex (1,4,8),true,(191381/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[96, 1, 77],⟨areaIndex (0,3,4),true,(70883/200000)⟩⟩, .regular ⟨.polynomial 12,[94, 91, 8],⟨areaIndex (1,2,3),true,(3769/12500)⟩⟩,
   .regular ⟨.polynomial 25,[91, 2, 79],⟨areaIndex (1,3,4),true,(377381/1000000)⟩⟩, .regular ⟨.polynomial 13,[68, 10, 84],⟨areaIndex (3,4,7),false,(328607/500000)⟩⟩,
   .regular ⟨.polynomial 14,[85, 83, 6],⟨areaIndex (2,4,8),true,(286619/1000000)⟩⟩, .regular ⟨.polynomial 15,[3],⟨areaIndex (1,2,5),true,(3769/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,4, false⟩,[76, 82, 21, 102, 9, 71, 11],⟨areaIndex (2,4,8),false,(649349/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[76, 14, 97, 100, 23, 19, 103],⟨areaIndex (0,7,8),true,(125599/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(125599/1000000)⟩, ⟨areaIndex (2,4,8),false,(649349/1000000)⟩, ⟨areaIndex (1,2,5),true,(3769/12500)⟩,
   ⟨areaIndex (2,4,8),true,(286619/1000000)⟩, ⟨areaIndex (3,4,7),false,(328607/500000)⟩, ⟨areaIndex (1,3,4),true,(377381/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(3769/12500)⟩, ⟨areaIndex (0,3,4),true,(70883/200000)⟩, ⟨areaIndex (1,4,8),true,(191381/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(33683/200000)⟩, ⟨areaIndex (4,7,8),true,(100619/1000000)⟩, ⟨areaIndex (0,2,4),true,(10341/50000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[73, 85, 3, 14, 114, 113, 112],⟨areaIndex (0,1,8),true,(11391/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[74, 86, 4, 15, 13, 20, 104],⟨areaIndex (0,5,8),true,(38763/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,2,3, false⟩,[3, 12, 89, 91, 97, 16],⟨areaIndex (2,3,7),true,(579/5000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,3, false⟩,[7, 13, 86, 88, 98, 0],⟨areaIndex (2,3,8),true,(114591/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[111, 4, 91],⟨areaIndex (0,2,8),true,(311599/1000000)⟩⟩, .regular ⟨.polynomial 19,[109, 3, 89],⟨areaIndex (0,3,5),true,(75963/200000)⟩⟩,
   .regular ⟨.polynomial 20,[107, 104, 3],⟨areaIndex (1,2,3),true,(1509/5000)⟩⟩, .regular ⟨.polynomial 0,[80, 4, 96],⟨areaIndex (3,4,7),false,(328467/500000)⟩⟩,
   .regular ⟨.polynomial 21,[1, 21, 10, 103, 63],⟨areaIndex (1,2,4),true,(267203/1000000)⟩⟩, .regular ⟨.polynomial 3,[104, 96, 5, 98, 10],⟨areaIndex (2,3,7),true,(57903/500000)⟩⟩,
   .regular ⟨.polynomial 5,[105, 93, 0, 95, 2],⟨areaIndex (2,3,8),true,(114641/1000000)⟩⟩, .regular ⟨.polynomial 22,[2, 97, 107, 106, 86],⟨areaIndex (2,4,5),true,(6861/62500)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(6861/62500)⟩, ⟨areaIndex (2,3,8),true,(114641/1000000)⟩, ⟨areaIndex (2,3,7),true,(57903/500000)⟩,
   ⟨areaIndex (1,2,4),true,(267203/1000000)⟩, ⟨areaIndex (3,4,7),false,(328467/500000)⟩, ⟨areaIndex (1,2,3),true,(1509/5000)⟩,
   ⟨areaIndex (0,3,5),true,(75963/200000)⟩, ⟨areaIndex (0,2,8),true,(311599/1000000)⟩, ⟨areaIndex (2,3,8),true,(114591/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(579/5000)⟩, ⟨areaIndex (0,5,8),true,(38763/200000)⟩, ⟨areaIndex (0,1,8),true,(11391/100000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 6,[123, 106, 6, 14, 86],⟨areaIndex (0,2,5),true,(4521/25000)⟩⟩, .regular ⟨.polynomial 23,[6, 116, 107, 125, 15, 20, 87],⟨areaIndex (0,2,4),true,(52581/250000)⟩⟩,
   .regular ⟨.polynomial 7,[103, 111, 101, 19, 17, 112, 91],⟨areaIndex (4,7,8),true,(50721/500000)⟩⟩, .regular ⟨.polynomial 9,[1, 99, 18, 9, 10, 101, 70],⟨areaIndex (0,4,8),true,(8677/50000)⟩⟩,
   .regular ⟨.polynomial 24,[9, 96, 115, 19, 18, 101, 71],⟨areaIndex (1,4,8),true,(193303/1000000)⟩⟩, .regular ⟨.polynomial 10,[121, 1, 102],⟨areaIndex (0,3,4),true,(17977/50000)⟩⟩,
   .regular ⟨.polynomial 12,[119, 116, 8],⟨areaIndex (1,2,3),true,(150903/500000)⟩⟩, .regular ⟨.polynomial 25,[116, 2, 104],⟨areaIndex (1,3,4),true,(379303/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[93, 10, 109],⟨areaIndex (3,4,7),false,(20529/31250)⟩⟩, .regular ⟨.polynomial 14,[110, 108, 6],⟨areaIndex (2,4,8),true,(143721/500000)⟩⟩,
   .regular ⟨.polynomial 15,[3],⟨areaIndex (1,2,5),true,(150903/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,4, false⟩,[101, 107, 21, 127, 9, 96, 11],⟨areaIndex (2,4,8),false,(648967/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(648967/1000000)⟩, ⟨areaIndex (1,2,5),true,(150903/500000)⟩, ⟨areaIndex (2,4,8),true,(143721/500000)⟩,
   ⟨areaIndex (3,4,7),false,(20529/31250)⟩, ⟨areaIndex (1,3,4),true,(379303/1000000)⟩, ⟨areaIndex (1,2,3),true,(150903/500000)⟩,
   ⟨areaIndex (0,3,4),true,(17977/50000)⟩, ⟨areaIndex (1,4,8),true,(193303/1000000)⟩, ⟨areaIndex (0,4,8),true,(8677/50000)⟩,
   ⟨areaIndex (4,7,8),true,(50721/500000)⟩, ⟨areaIndex (0,2,4),true,(52581/250000)⟩, ⟨areaIndex (0,2,5),true,(4521/25000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[101, 14, 122, 125, 23, 19, 128],⟨areaIndex (0,7,8),true,(62891/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[98, 110, 3, 14, 139, 138, 137],⟨areaIndex (0,1,8),true,(56983/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[99, 111, 4, 15, 13, 20, 129],⟨areaIndex (0,5,8),true,(6177/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,2,3, false⟩,[3, 12, 114, 116, 122, 16],⟨areaIndex (2,3,7),true,(57941/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,3, false⟩,[7, 13, 111, 113, 123, 0],⟨areaIndex (2,3,8),true,(114653/1000000)⟩⟩, .regular ⟨.polynomial 18,[136, 4, 116],⟨areaIndex (0,2,8),true,(155891/500000)⟩⟩,
   .regular ⟨.polynomial 19,[134, 3, 114],⟨areaIndex (0,3,5),true,(23979/62500)⟩⟩, .regular ⟨.polynomial 20,[132, 129, 3],⟨areaIndex (1,2,3),true,(150941/500000)⟩⟩,
   .regular ⟨.polynomial 0,[105, 4, 121],⟨areaIndex (3,4,7),false,(164213/250000)⟩⟩, .regular ⟨.polynomial 21,[1, 21, 10, 128, 88],⟨areaIndex (1,2,4),true,(267467/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[129, 121, 5, 123, 10],⟨areaIndex (2,3,7),true,(115883/1000000)⟩⟩, .regular ⟨.polynomial 5,[130, 118, 0, 120, 2],⟨areaIndex (2,3,8),true,(57333/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(57333/500000)⟩, ⟨areaIndex (2,3,7),true,(115883/1000000)⟩, ⟨areaIndex (1,2,4),true,(267467/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(164213/250000)⟩, ⟨areaIndex (1,2,3),true,(150941/500000)⟩, ⟨areaIndex (0,3,5),true,(23979/62500)⟩,
   ⟨areaIndex (0,2,8),true,(155891/500000)⟩, ⟨areaIndex (2,3,8),true,(114653/1000000)⟩, ⟨areaIndex (2,3,7),true,(57941/500000)⟩,
   ⟨areaIndex (0,5,8),true,(6177/31250)⟩, ⟨areaIndex (0,1,8),true,(56983/500000)⟩, ⟨areaIndex (0,7,8),true,(62891/500000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 22,[2, 122, 132, 131, 111],⟨areaIndex (2,4,5),true,(109803/1000000)⟩⟩, .regular ⟨.polynomial 6,[148, 131, 6, 14, 111],⟨areaIndex (0,2,5),true,(182123/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[6, 141, 132, 150, 15, 20, 112],⟨areaIndex (0,2,4),true,(52999/250000)⟩⟩, .regular ⟨.polynomial 7,[128, 136, 126, 19, 17, 137, 116],⟨areaIndex (4,7,8),true,(10181/100000)⟩⟩,
   .regular ⟨.polynomial 9,[1, 124, 18, 9, 10, 126, 95],⟨areaIndex (0,4,8),true,(87647/500000)⟩⟩, .regular ⟨.polynomial 24,[9, 121, 140, 19, 18, 126, 96],⟨areaIndex (1,4,8),true,(96859/500000)⟩⟩,
   .regular ⟨.polynomial 10,[146, 1, 127],⟨areaIndex (0,3,4),true,(180647/500000)⟩⟩, .regular ⟨.polynomial 12,[144, 141, 8],⟨areaIndex (1,2,3),true,(301883/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[141, 2, 129],⟨areaIndex (1,3,4),true,(189859/500000)⟩⟩, .regular ⟨.polynomial 13,[118, 10, 134],⟨areaIndex (3,4,7),false,(656851/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[135, 133, 6],⟨areaIndex (2,4,8),true,(28781/100000)⟩⟩, .regular ⟨.polynomial 15,[3],⟨areaIndex (1,2,5),true,(301883/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(301883/1000000)⟩, ⟨areaIndex (2,4,8),true,(28781/100000)⟩, ⟨areaIndex (3,4,7),false,(656851/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(189859/500000)⟩, ⟨areaIndex (1,2,3),true,(301883/1000000)⟩, ⟨areaIndex (0,3,4),true,(180647/500000)⟩,
   ⟨areaIndex (1,4,8),true,(96859/500000)⟩, ⟨areaIndex (0,4,8),true,(87647/500000)⟩, ⟨areaIndex (4,7,8),true,(10181/100000)⟩,
   ⟨areaIndex (0,2,4),true,(52999/250000)⟩, ⟨areaIndex (0,2,5),true,(182123/1000000)⟩, ⟨areaIndex (2,4,5),true,(109803/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,2,4, false⟩,[126, 132, 21, 152, 9, 121, 11],⟨areaIndex (2,4,8),false,(162197/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[126, 14, 147, 150, 23, 19, 153],⟨areaIndex (0,7,8),true,(62909/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[123, 135, 3, 14, 164, 163, 162],⟨areaIndex (0,1,8),true,(113991/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[124, 136, 4, 15, 13, 20, 154],⟨areaIndex (0,5,8),true,(49801/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,2,3, false⟩,[3, 12, 139, 141, 147, 16],⟨areaIndex (2,3,7),true,(115917/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,3, false⟩,[7, 13, 136, 138, 148, 0],⟨areaIndex (2,3,8),true,(114671/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[161, 4, 141],⟨areaIndex (0,2,8),true,(155909/500000)⟩⟩, .regular ⟨.polynomial 19,[159, 3, 139],⟨areaIndex (0,3,5),true,(96301/250000)⟩⟩,
   .regular ⟨.polynomial 20,[157, 154, 3],⟨areaIndex (1,2,3),true,(301917/1000000)⟩⟩, .regular ⟨.polynomial 0,[130, 4, 146],⟨areaIndex (3,4,7),false,(656817/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[1, 21, 10, 153, 113],⟨areaIndex (1,2,4),true,(267539/1000000)⟩⟩, .regular ⟨.polynomial 3,[154, 146, 5, 148, 10],⟨areaIndex (2,3,7),true,(57959/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(57959/500000)⟩, ⟨areaIndex (1,2,4),true,(267539/1000000)⟩, ⟨areaIndex (3,4,7),false,(656817/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(301917/1000000)⟩, ⟨areaIndex (0,3,5),true,(96301/250000)⟩, ⟨areaIndex (0,2,8),true,(155909/500000)⟩,
   ⟨areaIndex (2,3,8),true,(114671/1000000)⟩, ⟨areaIndex (2,3,7),true,(115917/1000000)⟩, ⟨areaIndex (0,5,8),true,(49801/250000)⟩,
   ⟨areaIndex (0,1,8),true,(113991/1000000)⟩, ⟨areaIndex (0,7,8),true,(62909/500000)⟩, ⟨areaIndex (2,4,8),false,(162197/250000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 5,[155, 143, 0, 145, 2],⟨areaIndex (2,3,8),true,(114677/1000000)⟩⟩, .regular ⟨.polynomial 22,[2, 147, 157, 156, 136],⟨areaIndex (2,4,5),true,(10981/100000)⟩⟩,
   .regular ⟨.polynomial 6,[173, 156, 6, 14, 136],⟨areaIndex (0,2,5),true,(182623/1000000)⟩⟩, .regular ⟨.polynomial 23,[6, 166, 157, 175, 15, 20, 137],⟨areaIndex (0,2,4),true,(106281/500000)⟩⟩,
   .regular ⟨.polynomial 7,[153, 161, 151, 19, 17, 162, 141],⟨areaIndex (4,7,8),true,(20383/200000)⟩⟩, .regular ⟨.polynomial 9,[1, 149, 18, 9, 10, 151, 120],⟨areaIndex (0,4,8),true,(22/125)⟩⟩,
   .regular ⟨.polynomial 24,[9, 146, 165, 19, 18, 151, 121],⟨areaIndex (1,4,8),true,(96949/500000)⟩⟩, .regular ⟨.polynomial 10,[171, 1, 152],⟨areaIndex (0,3,4),true,(181/500)⟩⟩,
   .regular ⟨.polynomial 12,[169, 166, 8],⟨areaIndex (1,2,3),true,(150959/500000)⟩⟩, .regular ⟨.polynomial 25,[166, 2, 154],⟨areaIndex (1,3,4),true,(189949/500000)⟩⟩,
   .regular ⟨.polynomial 14,[159, 157, 5],⟨areaIndex (2,4,8),true,(57583/200000)⟩⟩, .regular ⟨.polynomial 26,[156, 154, 6],⟨areaIndex (3,4,7),true,(57583/200000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(57583/200000)⟩, ⟨areaIndex (2,4,8),true,(57583/200000)⟩, ⟨areaIndex (1,3,4),true,(189949/500000)⟩,
   ⟨areaIndex (1,2,3),true,(150959/500000)⟩, ⟨areaIndex (0,3,4),true,(181/500)⟩, ⟨areaIndex (1,4,8),true,(96949/500000)⟩,
   ⟨areaIndex (0,4,8),true,(22/125)⟩, ⟨areaIndex (4,7,8),true,(20383/200000)⟩, ⟨areaIndex (0,2,4),true,(106281/500000)⟩,
   ⟨areaIndex (0,2,5),true,(182623/1000000)⟩, ⟨areaIndex (2,4,5),true,(10981/100000)⟩, ⟨areaIndex (2,3,8),true,(114677/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 15,[3],⟨areaIndex (1,2,5),true,(150959/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,4, false⟩,[151, 157, 21, 177, 9, 146, 11],⟨areaIndex (2,4,8),false,(648727/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[151, 14, 172, 175, 23, 19, 178],⟨areaIndex (0,7,8),true,(31457/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[148, 3, 164, 15, 189, 188, 187],⟨areaIndex (0,1,7),true,(12617/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[149, 161, 5, 15, 190, 189, 188],⟨areaIndex (0,1,8),true,(113999/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[150, 162, 6, 16, 14, 21, 180],⟨areaIndex (0,5,8),true,(39961/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,2,3, false⟩,[4, 13, 165, 167, 173, 17],⟨areaIndex (2,3,7),true,(11593/100000)⟩⟩, .regular ⟨.polynomial 18,[186, 4, 166],⟨areaIndex (0,2,8),true,(77957/250000)⟩⟩,
   .regular ⟨.polynomial 19,[184, 2, 164],⟨areaIndex (0,3,5),true,(77161/200000)⟩⟩, .regular ⟨.polynomial 20,[182, 179, 2],⟨areaIndex (1,2,3),true,(30193/100000)⟩⟩,
   .regular ⟨.polynomial 0,[155, 3, 171],⟨areaIndex (3,4,7),false,(164201/250000)⟩⟩, .regular ⟨.polynomial 21,[1, 21, 10, 178, 138],⟨areaIndex (1,2,4),true,(26757/100000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(26757/100000)⟩, ⟨areaIndex (3,4,7),false,(164201/250000)⟩, ⟨areaIndex (1,2,3),true,(30193/100000)⟩,
   ⟨areaIndex (0,3,5),true,(77161/200000)⟩, ⟨areaIndex (0,2,8),true,(77957/250000)⟩, ⟨areaIndex (2,3,7),true,(11593/100000)⟩,
   ⟨areaIndex (0,5,8),true,(39961/200000)⟩, ⟨areaIndex (0,1,8),true,(113999/1000000)⟩, ⟨areaIndex (0,1,7),true,(12617/125000)⟩,
   ⟨areaIndex (0,7,8),true,(31457/250000)⟩, ⟨areaIndex (2,4,8),false,(648727/1000000)⟩, ⟨areaIndex (1,2,5),true,(150959/500000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 5,[179, 167, 5, 169, 1],⟨areaIndex (2,3,8),true,(114681/1000000)⟩⟩, .regular ⟨.polynomial 22,[1, 171, 181, 180, 160],⟨areaIndex (2,4,5),true,(54907/500000)⟩⟩,
   .regular ⟨.polynomial 6,[197, 180, 5, 13, 160],⟨areaIndex (0,2,5),true,(182819/1000000)⟩⟩, .regular ⟨.polynomial 23,[5, 190, 181, 199, 14, 19, 161],⟨areaIndex (0,2,4),true,(26599/125000)⟩⟩,
   .regular ⟨.polynomial 7,[177, 185, 175, 18, 17, 186, 165],⟨areaIndex (4,7,8),true,(101953/1000000)⟩⟩, .regular ⟨.polynomial 9,[1, 173, 18, 8, 9, 175, 144],⟨areaIndex (0,4,8),true,(8813/50000)⟩⟩,
   .regular ⟨.polynomial 24,[8, 170, 189, 19, 17, 175, 145],⟨areaIndex (1,4,8),true,(193951/1000000)⟩⟩, .regular ⟨.polynomial 10,[195, 1, 176],⟨areaIndex (0,3,4),true,(18113/50000)⟩⟩,
   .regular ⟨.polynomial 25,[189, 1, 177],⟨areaIndex (1,3,4),true,(379951/1000000)⟩⟩, .regular ⟨.polynomial 14,[182, 180, 4],⟨areaIndex (2,4,8),true,(287953/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[179, 177, 5],⟨areaIndex (3,4,7),true,(287953/1000000)⟩⟩, .regular ⟨.polynomial 15,[13],⟨areaIndex (1,2,5),true,(30193/100000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(30193/100000)⟩, ⟨areaIndex (3,4,7),true,(287953/1000000)⟩, ⟨areaIndex (2,4,8),true,(287953/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(379951/1000000)⟩, ⟨areaIndex (0,3,4),true,(18113/50000)⟩, ⟨areaIndex (1,4,8),true,(193951/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(8813/50000)⟩, ⟨areaIndex (4,7,8),true,(101953/1000000)⟩, ⟨areaIndex (0,2,4),true,(26599/125000)⟩,
   ⟨areaIndex (0,2,5),true,(182819/1000000)⟩, ⟨areaIndex (2,4,5),true,(54907/500000)⟩, ⟨areaIndex (2,3,8),true,(114681/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,2,4, false⟩,[174, 180, 18, 200, 8, 169, 10],⟨areaIndex (2,4,8),false,(324351/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[174, 18, 195, 198, 20, 17, 201],⟨areaIndex (0,7,8),true,(15729/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[171, 3, 187, 19, 2, 197, 194],⟨areaIndex (1,5,7),true,(12767/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[172, 184, 5, 14, 12, 18, 202],⟨areaIndex (0,5,8),true,(100019/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[173, 185, 6, 15, 4, 199, 196],⟨areaIndex (1,5,8),true,(229947/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,2,3, false⟩,[4, 12, 188, 190, 196, 16],⟨areaIndex (2,3,7),true,(23187/200000)⟩⟩,
   .regular ⟨.polynomial 18,[209, 4, 189],⟨areaIndex (0,2,8),true,(38979/125000)⟩⟩, .regular ⟨.polynomial 19,[207, 3, 187],⟨areaIndex (0,3,5),true,(193019/500000)⟩⟩,
   .regular ⟨.polynomial 20,[205, 202, 2],⟨areaIndex (1,2,3),true,(60387/200000)⟩⟩, .regular ⟨.polynomial 27,[202, 4, 189],⟨areaIndex (1,3,5),true,(415947/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[179, 4, 195],⟨areaIndex (3,4,7),false,(656799/1000000)⟩⟩, .regular ⟨.polynomial 21,[2, 21, 11, 202, 162],⟨areaIndex (1,2,4),true,(267581/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(267581/1000000)⟩, ⟨areaIndex (3,4,7),false,(656799/1000000)⟩, ⟨areaIndex (1,3,5),true,(415947/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(60387/200000)⟩, ⟨areaIndex (0,3,5),true,(193019/500000)⟩, ⟨areaIndex (0,2,8),true,(38979/125000)⟩,
   ⟨areaIndex (2,3,7),true,(23187/200000)⟩, ⟨areaIndex (1,5,8),true,(229947/1000000)⟩, ⟨areaIndex (0,5,8),true,(100019/500000)⟩,
   ⟨areaIndex (1,5,7),true,(12767/62500)⟩, ⟨areaIndex (0,7,8),true,(15729/125000)⟩, ⟨areaIndex (2,4,8),false,(324351/500000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 5,[203, 191, 6, 193, 1],⟨areaIndex (2,3,8),true,(114683/1000000)⟩⟩, .regular ⟨.polynomial 22,[1, 195, 205, 204, 184],⟨areaIndex (2,4,5),true,(21963/200000)⟩⟩,
   .regular ⟨.polynomial 6,[221, 204, 6, 14, 184],⟨areaIndex (0,2,5),true,(36579/200000)⟩⟩, .regular ⟨.polynomial 23,[6, 214, 205, 223, 15, 19, 185],⟨areaIndex (0,2,4),true,(53219/250000)⟩⟩,
   .regular ⟨.polynomial 7,[201, 209, 199, 19, 18, 210, 189],⟨areaIndex (4,7,8),true,(20393/200000)⟩⟩, .regular ⟨.polynomial 9,[1, 197, 19, 9, 10, 199, 168],⟨areaIndex (0,4,8),true,(4409/25000)⟩⟩,
   .regular ⟨.polynomial 24,[9, 194, 8, 20, 18, 199, 169],⟨areaIndex (1,4,8),true,(48493/250000)⟩⟩, .regular ⟨.polynomial 10,[219, 1, 200],⟨areaIndex (0,3,4),true,(9059/25000)⟩⟩,
   .regular ⟨.polynomial 25,[213, 1, 201],⟨areaIndex (1,3,4),true,(94993/250000)⟩⟩, .regular ⟨.polynomial 14,[206, 204, 4],⟨areaIndex (2,4,8),true,(57593/200000)⟩⟩,
   .regular ⟨.polynomial 15,[13],⟨areaIndex (1,2,5),true,(60387/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[197, 203, 19, 223, 43, 217, 20],⟨areaIndex (1,7,8),true,(21119/200000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(21119/200000)⟩, ⟨areaIndex (1,2,5),true,(60387/200000)⟩, ⟨areaIndex (2,4,8),true,(57593/200000)⟩,
   ⟨areaIndex (1,3,4),true,(94993/250000)⟩, ⟨areaIndex (0,3,4),true,(9059/25000)⟩, ⟨areaIndex (1,4,8),true,(48493/250000)⟩,
   ⟨areaIndex (0,4,8),true,(4409/25000)⟩, ⟨areaIndex (4,7,8),true,(20393/200000)⟩, ⟨areaIndex (0,2,4),true,(53219/250000)⟩,
   ⟨areaIndex (0,2,5),true,(36579/200000)⟩, ⟨areaIndex (2,4,5),true,(21963/200000)⟩, ⟨areaIndex (2,3,8),true,(114683/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,2,4, false⟩,[198, 204, 20, 224, 8, 193, 10],⟨areaIndex (2,4,8),false,(324347/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[194, 206, 3, 12, 10, 17, 224],⟨areaIndex (0,5,8),true,(3127/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[195, 207, 4, 13, 3, 16, 218],⟨areaIndex (1,5,8),true,(229953/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,2,3, false⟩,[2, 10, 210, 212, 218, 14],⟨areaIndex (2,3,7),true,(3623/31250)⟩⟩,
   .regular ⟨.polynomial 19,[228, 2, 208],⟨areaIndex (0,3,5),true,(24133/62500)⟩⟩, .regular ⟨.polynomial 20,[226, 223, 1],⟨areaIndex (1,2,3),true,(18871/62500)⟩⟩,
   .regular ⟨.polynomial 28,[227, 6, 213],⟨areaIndex (1,2,8),true,(58319/200000)⟩⟩, .regular ⟨.polynomial 27,[224, 4, 211],⟨areaIndex (1,3,5),true,(415953/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[2, 18, 9, 223, 183],⟨areaIndex (1,2,4),true,(53517/200000)⟩⟩, .regular ⟨.polynomial 22,[204, 182, 0, 215, 224],⟨areaIndex (1,4,5),false,(358477/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[241, 224, 5, 11, 204],⟨areaIndex (0,2,5),true,(7317/40000)⟩⟩, .regular ⟨.polynomial 23,[5, 234, 225, 243, 12, 15, 205],⟨areaIndex (0,2,4),true,(53227/250000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(53227/250000)⟩, ⟨areaIndex (0,2,5),true,(7317/40000)⟩, ⟨areaIndex (1,4,5),false,(358477/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(53517/200000)⟩, ⟨areaIndex (1,3,5),true,(415953/1000000)⟩, ⟨areaIndex (1,2,8),true,(58319/200000)⟩,
   ⟨areaIndex (1,2,3),true,(18871/62500)⟩, ⟨areaIndex (0,3,5),true,(24133/62500)⟩, ⟨areaIndex (2,3,7),true,(3623/31250)⟩,
   ⟨areaIndex (1,5,8),true,(229953/1000000)⟩, ⟨areaIndex (0,5,8),true,(3127/15625)⟩, ⟨areaIndex (2,4,8),false,(324347/500000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 7,[221, 229, 219, 15, 14, 230, 209],⟨areaIndex (4,7,8),true,(101969/1000000)⟩⟩, .regular ⟨.polynomial 24,[7, 213, 5, 15, 14, 218, 188],⟨areaIndex (1,4,8),true,(9699/50000)⟩⟩,
   .regular ⟨.polynomial 25,[231, 0, 219],⟨areaIndex (1,3,4),true,(18999/50000)⟩⟩, .regular ⟨.polynomial 14,[224, 222, 2],⟨areaIndex (2,4,8),true,(287969/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[221, 219, 3],⟨areaIndex (3,4,7),true,(287969/1000000)⟩⟩, .regular ⟨.polynomial 15,[11],⟨areaIndex (1,2,5),true,(18871/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,4, false⟩,[216, 222, 16, 242, 6, 211, 28],⟨areaIndex (2,4,8),false,(64869/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[212, 2, 228, 15, 1, 11, 235],⟨areaIndex (1,5,7),true,(204279/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[213, 225, 4, 31, 9, 15, 243],⟨areaIndex (0,5,8),true,(200163/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[214, 226, 5, 32, 3, 13, 237],⟨areaIndex (1,5,8),true,(57489/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,2,3, false⟩,[3, 9, 229, 231, 237, 33],⟨areaIndex (2,3,7),true,(115937/1000000)⟩⟩, .regular ⟨.polynomial 19,[247, 2, 227],⟨areaIndex (0,3,5),true,(386163/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(386163/1000000)⟩, ⟨areaIndex (2,3,7),true,(115937/1000000)⟩, ⟨areaIndex (1,5,8),true,(57489/250000)⟩,
   ⟨areaIndex (0,5,8),true,(200163/1000000)⟩, ⟨areaIndex (1,5,7),true,(204279/1000000)⟩, ⟨areaIndex (2,4,8),false,(64869/100000)⟩,
   ⟨areaIndex (1,2,5),true,(18871/62500)⟩, ⟨areaIndex (3,4,7),true,(287969/1000000)⟩, ⟨areaIndex (2,4,8),true,(287969/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(18999/50000)⟩, ⟨areaIndex (1,4,8),true,(9699/50000)⟩, ⟨areaIndex (4,7,8),true,(101969/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 20,[245, 242, 1],⟨areaIndex (1,2,3),true,(301937/1000000)⟩⟩, .regular ⟨.polynomial 27,[242, 3, 229],⟨areaIndex (1,3,5),true,(103989/250000)⟩⟩,
   .regular ⟨.polynomial 0,[219, 3, 235],⟨areaIndex (3,4,7),false,(656797/1000000)⟩⟩, .regular ⟨.polynomial 5,[242, 230, 4, 232, 0],⟨areaIndex (2,3,8),true,(28671/250000)⟩⟩,
   .regular ⟨.polynomial 6,[259, 242, 4, 10, 222],⟨areaIndex (0,2,5),true,(22867/125000)⟩⟩, .regular ⟨.polynomial 7,[238, 246, 236, 14, 13, 247, 226],⟨areaIndex (4,7,8),true,(101971/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[245, 10, 236, 251, 40, 248, 205],⟨areaIndex (1,4,7),true,(177101/1000000)⟩⟩, .regular ⟨.polynomial 24,[6, 231, 5, 15, 13, 236, 206],⟨areaIndex (1,4,8),true,(193983/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[241, 239, 2],⟨areaIndex (2,4,8),true,(287971/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[231, 237, 12, 257, 77, 251, 13],⟨areaIndex (1,7,8),true,(26399/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[227, 239, 1, 6, 5, 10, 257],⟨areaIndex (0,5,8),true,(12511/62500)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(12511/62500)⟩, ⟨areaIndex (1,7,8),true,(26399/250000)⟩, ⟨areaIndex (2,4,8),true,(287971/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(193983/1000000)⟩, ⟨areaIndex (1,4,7),true,(177101/1000000)⟩, ⟨areaIndex (4,7,8),true,(101971/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(22867/125000)⟩, ⟨areaIndex (2,3,8),true,(28671/250000)⟩, ⟨areaIndex (3,4,7),false,(656797/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(103989/250000)⟩, ⟨areaIndex (1,2,3),true,(301937/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(22867/125000)⟩, ⟨areaIndex (0,3,5),true,(386163/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(12511/62500)⟩, ⟨areaIndex (1,2,3),true,(301937/1000000)⟩,
   ⟨areaIndex (1,2,4),false,(48513/62500)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(58319/200000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,4,5),false,(358477/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(177101/1000000)⟩, ⟨areaIndex (1,4,8),true,(193983/1000000)⟩, ⟨areaIndex (1,7,8),true,(26399/250000)⟩,
   ⟨areaIndex (2,3,4),true,(347/500)⟩, ⟨areaIndex (2,3,7),true,(115937/1000000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(287971/1000000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(101971/1000000)⟩]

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
  have hsub : exported.all (state18.contains) = true := by decide +kernel
  intro e he
  exact hb19 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmmpStage0
