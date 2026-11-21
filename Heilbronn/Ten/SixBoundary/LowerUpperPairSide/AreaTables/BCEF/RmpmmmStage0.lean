module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_EF/rmpmmm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmmmStage0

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
   Bracket.fact (2,4,7) false, Bracket.fact (3,5,8) false, Bracket.fact (3,5,7) true,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (0,2,7) true,
   Bracket.fact (0,2,8) true, Bracket.fact (0,8,9) false, Bracket.fact (5,8,9) false,
   Bracket.fact (4,7,9) true, Bracket.fact (2,4,8) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(584057/1000000)⟩, ⟨areaIndex (2,3,5),false,(480783131/500000000)⟩, ⟨areaIndex (2,3,4),false,(865733549/1000000000)⟩,
   ⟨areaIndex (1,3,4),false,(894341/1000000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,3,4),false,(212224997253/250000000000)⟩,
   ⟨areaIndex (0,2,3),false,(898855084049/1000000000000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,8),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(279/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(415943/1000000)⟩, ⟨areaIndex (2,3,4),true,(347/500)⟩,
   ⟨areaIndex (1,4,5),true,(105659/1000000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(415943/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(279/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,5),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(279/1000)⟩, ⟨areaIndex (0,2,8),true,(279/1000)⟩,
   ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(155475030829/1000000000000)⟩, ⟨areaIndex (0,1,8),true,(93/1000)⟩,
   ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(105659/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(37775002747/250000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (584057/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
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
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (894341/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (1,2,3) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.1
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (212224997253/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (415943/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (105659/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (415943/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (155475030829/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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

def relation0 : Relation := .fan (2,3,4) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (3,4,5) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨3,1,2,4,5⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨3,1,4,5,8⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨3,2,4,5,8⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨4,0,2,3,5⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨4,0,2,3,8⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨8,2,3,4,5⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .six 1 3 2 4 7 8

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 1 3 2 5 7 8

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 1 5 2 3 4 8

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 1 7 0 2 3 4

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 2 7 3 4 5 8

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 4 8 1 2 3 5

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (0,3,4,8)

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (1,2,3,7)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (2,3,4,8)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (2,4,7,8)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (2,5,7,8)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (3,4,5,8)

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

def relation24 : Relation := .fan (0,2,3) 7

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .fan (0,2,8) 7

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .fan (0,3,4) 8

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .fan (1,2,3) 7

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .fan (1,2,8) 7

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .plucker ⟨2,1,3,4,5⟩

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .plucker ⟨2,1,4,7,8⟩

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .plucker ⟨2,3,4,7,8⟩

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .plucker ⟨4,0,1,2,3⟩

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .plucker ⟨4,1,2,3,5⟩

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .plucker ⟨4,2,3,5,8⟩

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .plucker ⟨5,0,1,2,4⟩

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .plucker ⟨5,0,2,3,4⟩

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .plucker ⟨5,1,2,3,4⟩

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .six 1 5 0 2 3 4

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .six 2 7 1 3 4 5

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .six 3 8 0 2 4 5

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .six 3 8 1 2 4 5

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .six 4 8 0 2 3 5

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .affine (1,2,7,8)

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .affine (1,3,4,8)

def clause44 : Clause := [(relation44.index facts true).getD []]

def terms45 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,4)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause45 : Clause := [(terms45.index facts).getD []]

theorem clause45_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause45).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms45 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms45,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation46 : Relation := .fan (1,3,4) 8

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .fan (2,5,8) 7

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .plucker ⟨1,0,2,3,4⟩

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .plucker ⟨2,4,5,7,8⟩

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .plucker ⟨3,0,1,4,7⟩

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .plucker ⟨3,1,2,4,8⟩

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .plucker ⟨4,0,1,3,5⟩

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .plucker ⟨5,0,2,4,8⟩

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .plucker ⟨7,1,2,3,5⟩

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .plucker ⟨8,0,2,3,5⟩

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .six 0 3 2 5 7 8

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .six 1 3 0 2 4 5

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .six 1 3 4 5 7 8

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .six 2 4 0 1 3 5

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .six 2 7 0 1 3 5

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .six 2 7 0 3 4 5

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .six 2 7 1 3 4 8

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .six 3 4 2 5 7 8

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .six 3 7 0 1 2 4

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .six 3 7 0 2 4 5

def clause65 : Clause := [(relation65.index facts false).getD []]

def relation66 : Relation := .six 3 7 1 2 4 5

def clause66 : Clause := [(relation66.index facts false).getD []]

def relation67 : Relation := .six 3 8 0 1 2 4

def clause67 : Clause := [(relation67.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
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
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   clause45_holds S hs,
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[2, 14, 9],⟨areaIndex (2,3,8),false,(246867/500000)⟩⟩, .regular ⟨.polynomial 1,[1, 10, 9],⟨areaIndex (4,5,8),false,(398057/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[26, 12, 22, 19, 3],⟨areaIndex (1,3,4),true,(190577/500000)⟩⟩, .regular ⟨.polynomial 3,[0, 11, 23, 12, 3],⟨areaIndex (1,3,8),true,(63461/500000)⟩⟩,
   .regular ⟨.polynomial 4,[21, 12, 20, 13, 4],⟨areaIndex (2,3,8),true,(176737/1000000)⟩⟩, .regular ⟨.polynomial 5,[36, 15, 30, 22, 10],⟨areaIndex (2,4,5),true,(15891/125000)⟩⟩,
   .regular ⟨.polynomial 6,[37, 15, 34, 20, 8],⟨areaIndex (0,4,8),true,(53307/500000)⟩⟩, .regular ⟨.polynomial 7,[21, 15, 19, 16, 6],⟨areaIndex (4,5,8),true,(21021/200000)⟩⟩,
   .regular ⟨.polynomial 8,[23, 4, 19, 5, 22, 27, 12],⟨areaIndex (4,7,8),true,(1648/15625)⟩⟩, .regular ⟨.polynomial 9,[22, 5, 20, 29, 21, 28, 13],⟨areaIndex (5,7,8),true,(55067/500000)⟩⟩,
   .regular ⟨.polynomial 10,[19, 33, 24, 30, 5, 28, 12],⟨areaIndex (1,5,8),true,(82803/500000)⟩⟩, .regular ⟨.polynomial 11,[28, 44, 39, 33, 42, 30, 17],⟨areaIndex (1,4,7),true,(116757/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(116757/1000000)⟩, ⟨areaIndex (1,5,8),true,(82803/500000)⟩, ⟨areaIndex (5,7,8),true,(55067/500000)⟩,
   ⟨areaIndex (4,7,8),true,(1648/15625)⟩, ⟨areaIndex (4,5,8),true,(21021/200000)⟩, ⟨areaIndex (0,4,8),true,(53307/500000)⟩,
   ⟨areaIndex (2,4,5),true,(15891/125000)⟩, ⟨areaIndex (2,3,8),true,(176737/1000000)⟩, ⟨areaIndex (1,3,8),true,(63461/500000)⟩,
   ⟨areaIndex (1,3,4),true,(190577/500000)⟩, ⟨areaIndex (4,5,8),false,(398057/1000000)⟩, ⟨areaIndex (2,3,8),false,(246867/500000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[22, 23, 20, 27, 21, 25, 10],⟨areaIndex (2,3,7),true,(679/6250)⟩⟩, .regular ⟨.polynomial 13,[37, 5, 33, 27, 36, 22, 14],⟨areaIndex (1,4,8),true,(160177/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[40, 7, 23],⟨areaIndex (0,3,4),true,(146307/500000)⟩⟩, .regular ⟨.polynomial 15,[37, 34, 2],⟨areaIndex (1,2,3),true,(3683/12500)⟩⟩,
   .regular ⟨.polynomial 16,[18, 11, 25],⟨areaIndex (2,4,8),false,(595997/1000000)⟩⟩, .regular ⟨.polynomial 17,[32, 28, 8],⟨areaIndex (2,4,8),true,(18217/62500)⟩⟩,
   .regular ⟨.polynomial 18,[31, 29, 8],⟨areaIndex (2,5,8),true,(148067/500000)⟩⟩, .regular ⟨.polynomial 19,[28, 27, 11],⟨areaIndex (3,4,5),true,(58221/200000)⟩⟩,
   .regular ⟨.polynomial 20,[29, 27, 11],⟨areaIndex (3,4,7),true,(18217/62500)⟩⟩, .regular ⟨.polynomial 21,[5],⟨areaIndex (1,2,5),true,(3683/12500)⟩⟩,
   .regular ⟨.polynomial 22,[2],⟨areaIndex (2,3,5),false,(141779/200000)⟩⟩, .regular ⟨.polynomial 23,[40],⟨areaIndex (2,4,5),false,(153/500)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(141779/200000)⟩, ⟨areaIndex (1,2,5),true,(3683/12500)⟩,
   ⟨areaIndex (3,4,7),true,(18217/62500)⟩, ⟨areaIndex (3,4,5),true,(58221/200000)⟩, ⟨areaIndex (2,5,8),true,(148067/500000)⟩,
   ⟨areaIndex (2,4,8),true,(18217/62500)⟩, ⟨areaIndex (2,4,8),false,(595997/1000000)⟩, ⟨areaIndex (1,2,3),true,(3683/12500)⟩,
   ⟨areaIndex (0,3,4),true,(146307/500000)⟩, ⟨areaIndex (1,4,8),true,(160177/1000000)⟩, ⟨areaIndex (2,3,7),true,(679/6250)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[28, 11, 43, 46, 56, 53, 50],⟨areaIndex (0,7,8),true,(4717/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,5,8, true⟩,[29, 12, 44, 47, 14, 6, 33],⟨areaIndex (5,7,8),true,(65793/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,2,5, false⟩,[29, 35, 12, 22, 4, 3, 2],⟨areaIndex (2,5,8),false,(547363/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[29, 6, 42, 14, 5, 47, 45],⟨areaIndex (1,5,7),true,(25327/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[30, 37, 10, 23, 65, 64, 63],⟨areaIndex (0,1,8),true,(23029/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,4, true⟩,[31, 38, 11, 24, 60, 14],⟨areaIndex (0,4,8),true,(115217/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[32, 39, 12, 25, 8, 50, 48],⟨areaIndex (1,5,8),true,(9217/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,4,5, false⟩,[33, 40, 13, 26, 25, 11],⟨areaIndex (4,5,8),true,(6979/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,2,3, false⟩,[15, 23, 43, 47, 49, 27],⟨areaIndex (2,3,7),true,(13587/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[6, 7, 44, 46, 11, 54],⟨areaIndex (1,2,7),true,(12183/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,1,7, false⟩,[34, 2, 42, 43, 53, 22, 6],⟨areaIndex (1,7,8),true,(114237/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,4, false⟩,[35, 3, 43, 44, 37, 29],⟨areaIndex (2,4,8),false,(142447/250000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(142447/250000)⟩, ⟨areaIndex (1,7,8),true,(114237/1000000)⟩, ⟨areaIndex (1,2,7),true,(12183/125000)⟩,
   ⟨areaIndex (2,3,7),true,(13587/100000)⟩, ⟨areaIndex (4,5,8),true,(6979/62500)⟩, ⟨areaIndex (1,5,8),true,(9217/40000)⟩,
   ⟨areaIndex (0,4,8),true,(115217/1000000)⟩, ⟨areaIndex (0,1,8),true,(23029/200000)⟩, ⟨areaIndex (1,5,7),true,(25327/125000)⟩,
   ⟨areaIndex (2,5,8),false,(547363/1000000)⟩, ⟨areaIndex (5,7,8),true,(65793/500000)⟩, ⟨areaIndex (0,7,8),true,(4717/40000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 24,[66, 63, 3],⟨areaIndex (0,2,3),true,(32187/100000)⟩⟩, .regular ⟨.polynomial 25,[67, 12, 48],⟨areaIndex (0,2,8),true,(12157/40000)⟩⟩,
   .regular ⟨.polynomial 26,[64, 8, 47],⟨areaIndex (0,3,4),true,(301217/1000000)⟩⟩, .regular ⟨.polynomial 27,[5, 58, 6],⟨areaIndex (1,2,3),true,(163167/500000)⟩⟩,
   .regular ⟨.polynomial 28,[6, 5, 51],⟨areaIndex (1,2,8),true,(304701/1000000)⟩⟩, .regular ⟨.polynomial 1,[50, 49, 9],⟨areaIndex (3,4,5),true,(4651/15625)⟩⟩,
   .regular ⟨.polynomial 29,[2, 36, 20, 59, 19],⟨areaIndex (1,2,4),true,(346971/1000000)⟩⟩, .regular ⟨.polynomial 30,[0, 54, 2, 58, 7],⟨areaIndex (1,2,7),true,(26591/250000)⟩⟩,
   .regular ⟨.polynomial 31,[61, 55, 39, 59, 8],⟨areaIndex (2,3,7),true,(3553/25000)⟩⟩, .regular ⟨.polynomial 2,[5, 3, 65, 62, 22],⟨areaIndex (1,3,4),true,(54423/100000)⟩⟩,
   .regular ⟨.polynomial 2,[6, 4, 66, 63, 49],⟨areaIndex (2,3,5),true,(431381/1000000)⟩⟩, .regular ⟨.polynomial 2,[50, 24, 7, 5, 64],⟨areaIndex (1,3,5),false,(12087/15625)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,3,5),false,(12087/15625)⟩, ⟨areaIndex (2,3,5),true,(431381/1000000)⟩, ⟨areaIndex (1,3,4),true,(54423/100000)⟩,
   ⟨areaIndex (2,3,7),true,(3553/25000)⟩, ⟨areaIndex (1,2,7),true,(26591/250000)⟩, ⟨areaIndex (1,2,4),true,(346971/1000000)⟩,
   ⟨areaIndex (3,4,5),true,(4651/15625)⟩, ⟨areaIndex (1,2,8),true,(304701/1000000)⟩, ⟨areaIndex (1,2,3),true,(163167/500000)⟩,
   ⟨areaIndex (0,3,4),true,(301217/1000000)⟩, ⟨areaIndex (0,2,8),true,(12157/40000)⟩, ⟨areaIndex (0,2,3),true,(32187/100000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 3,[2, 56, 68, 57, 48],⟨areaIndex (1,3,8),true,(152889/1000000)⟩⟩, .regular ⟨.polynomial 4,[66, 57, 2, 58, 49],⟨areaIndex (2,3,8),true,(35839/200000)⟩⟩,
   .regular ⟨.polynomial 32,[85, 67, 11, 7, 53],⟨areaIndex (0,2,4),true,(198851/1000000)⟩⟩, .regular ⟨.polynomial 5,[0, 9, 76, 68, 27],⟨areaIndex (0,3,4),true,(80871/200000)⟩⟩,
   .regular ⟨.polynomial 33,[9, 10, 70, 69, 28],⟨areaIndex (1,3,4),true,(11543/20000)⟩⟩, .regular ⟨.polynomial 33,[10, 11, 71, 70, 56],⟨areaIndex (2,4,5),true,(6171/31250)⟩⟩,
   .regular ⟨.polynomial 33,[57, 30, 72, 71, 12],⟨areaIndex (1,2,4),false,(134609/200000)⟩⟩, .regular ⟨.polynomial 33,[58, 31, 12, 13, 72],⟨areaIndex (1,4,5),false,(61379/250000)⟩⟩,
   .regular ⟨.polynomial 34,[2, 65, 38, 14, 58],⟨areaIndex (4,5,8),true,(121429/1000000)⟩⟩, .regular ⟨.polynomial 35,[91, 3, 82, 35, 1],⟨areaIndex (0,2,5),true,(186409/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[0, 16, 83, 11, 34],⟨areaIndex (0,3,5),true,(78109/250000)⟩⟩, .regular ⟨.polynomial 37,[37, 17, 77, 12, 35],⟨areaIndex (1,3,5),true,(87113/200000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,3,5),true,(87113/200000)⟩, ⟨areaIndex (0,3,5),true,(78109/250000)⟩, ⟨areaIndex (0,2,5),true,(186409/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(121429/1000000)⟩, ⟨areaIndex (1,4,5),false,(61379/250000)⟩, ⟨areaIndex (1,2,4),false,(134609/200000)⟩,
   ⟨areaIndex (2,4,5),true,(6171/31250)⟩, ⟨areaIndex (1,3,4),true,(11543/20000)⟩, ⟨areaIndex (0,3,4),true,(80871/200000)⟩,
   ⟨areaIndex (0,2,4),true,(198851/1000000)⟩, ⟨areaIndex (2,3,8),true,(35839/200000)⟩, ⟨areaIndex (1,3,8),true,(152889/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 37,[12, 36, 78, 13, 18],⟨areaIndex (1,2,5),false,(642109/1000000)⟩⟩, .regular ⟨.polynomial 8,[76, 12, 72, 8, 43, 80, 65],⟨areaIndex (4,7,8),true,(17111/125000)⟩⟩,
   .regular ⟨.polynomial 38,[25, 80, 79, 96, 10, 40, 14],⟨areaIndex (0,2,4),true,(281409/1000000)⟩⟩, .regular ⟨.polynomial 39,[21, 19, 81, 18, 3, 78, 66],⟨areaIndex (2,5,7),true,(24371/250000)⟩⟩,
   .regular ⟨.polynomial 40,[1, 72, 89, 14, 6, 73, 40],⟨areaIndex (0,3,8),true,(196641/1000000)⟩⟩, .regular ⟨.polynomial 41,[22, 73, 83, 15, 43, 74, 41],⟨areaIndex (1,3,8),true,(256873/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[29, 9, 7, 48, 8, 75, 43],⟨areaIndex (0,4,8),true,(208051/1000000)⟩⟩, .regular ⟨.polynomial 13,[27, 10, 7, 49, 45, 76, 44],⟨areaIndex (1,4,8),true,(273641/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[3, 1, 77],⟨areaIndex (0,3,4),true,(124423/250000)⟩⟩, .regular ⟨.polynomial 15,[25, 88, 24],⟨areaIndex (1,2,3),true,(85371/250000)⟩⟩,
   .regular ⟨.polynomial 43,[26, 35, 81],⟨areaIndex (1,2,8),true,(313601/1000000)⟩⟩, .regular ⟨.polynomial 44,[5, 3, 80],⟨areaIndex (1,3,4),true,(311757/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(311757/500000)⟩, ⟨areaIndex (1,2,8),true,(313601/1000000)⟩, ⟨areaIndex (1,2,3),true,(85371/250000)⟩,
   ⟨areaIndex (0,3,4),true,(124423/250000)⟩, ⟨areaIndex (1,4,8),true,(273641/1000000)⟩, ⟨areaIndex (0,4,8),true,(208051/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(256873/1000000)⟩, ⟨areaIndex (0,3,8),true,(196641/1000000)⟩, ⟨areaIndex (2,5,7),true,(24371/250000)⟩,
   ⟨areaIndex (0,2,4),true,(281409/1000000)⟩, ⟨areaIndex (4,7,8),true,(17111/125000)⟩, ⟨areaIndex (1,2,5),false,(642109/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 44,[75, 6, 81],⟨areaIndex (1,4,8),false,(136117/250000)⟩⟩, .regular ⟨.polynomial 17,[88, 84, 11],⟨areaIndex (2,4,8),true,(40361/125000)⟩⟩,
   .regular ⟨.polynomial 18,[10, 85, 48],⟨areaIndex (2,5,8),true,(32207/100000)⟩⟩, .regular ⟨.polynomial 19,[84, 83, 18],⟨areaIndex (3,4,5),true,(307429/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[85, 83, 14],⟨areaIndex (3,4,7),true,(40361/125000)⟩⟩, .regular ⟨.polynomial 21,[7],⟨areaIndex (1,2,5),true,(85371/250000)⟩⟩,
   .regular ⟨.polynomial 21,[17],⟨areaIndex (1,2,3),false,(642109/1000000)⟩⟩, .regular ⟨.polynomial 22,[3],⟨areaIndex (2,3,5),false,(692571/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[26],⟨areaIndex (2,3,4),false,(25079/31250)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[2, 36, 100, 37, 52, 43, 16],⟨areaIndex (0,7,8),true,(77993/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[3, 37, 101, 38, 100, 28, 6],⟨areaIndex (4,5,7),true,(152379/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,5,8, true⟩,[4, 38, 102, 39, 52, 8, 91],⟨areaIndex (5,7,8),true,(78297/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(78297/500000)⟩, ⟨areaIndex (4,5,7),true,(152379/1000000)⟩, ⟨areaIndex (0,7,8),true,(77993/500000)⟩,
   ⟨areaIndex (2,3,4),false,(25079/31250)⟩, ⟨areaIndex (2,3,5),false,(692571/1000000)⟩, ⟨areaIndex (1,2,3),false,(642109/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(85371/250000)⟩, ⟨areaIndex (3,4,7),true,(40361/125000)⟩, ⟨areaIndex (3,4,5),true,(307429/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(32207/100000)⟩, ⟨areaIndex (2,4,8),true,(40361/125000)⟩, ⟨areaIndex (1,4,8),false,(136117/250000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 8,2,3, false⟩,[87, 93, 16, 18, 14, 101],⟨areaIndex (2,3,8),true,(5871/25000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,4, false⟩,[88, 94, 17, 19, 42, 4],⟨areaIndex (2,4,8),false,(452493/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,2,5, false⟩,[89, 95, 18, 20, 8, 6, 62],⟨areaIndex (2,5,8),false,(118503/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,3,7, true⟩,[90, 96, 19, 21, 106, 10],⟨areaIndex (3,7,8),true,(10241/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[7, 11, 103, 43, 10, 28, 106],⟨areaIndex (1,5,7),true,(238771/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,4, true⟩,[8, 98, 15, 4, 26, 20],⟨areaIndex (0,4,8),true,(232851/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[9, 99, 16, 5, 20, 93],⟨areaIndex (1,3,8),false,(391301/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,4, true⟩,[10, 100, 17, 6, 48, 19],⟨areaIndex (1,4,8),true,(4548/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,4,5, false⟩,[11, 101, 18, 7, 38, 16],⟨areaIndex (4,5,8),true,(73287/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,0,2, false⟩,[7, 31, 104, 108, 30, 55],⟨areaIndex (0,2,7),true,(60151/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,2,3, false⟩,[8, 32, 105, 109, 111, 9],⟨areaIndex (2,3,7),true,(95451/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,2,5, true⟩,[9, 33, 106, 110, 41, 20],⟨areaIndex (2,5,7),true,(5339/50000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(5339/50000)⟩, ⟨areaIndex (2,3,7),true,(95451/500000)⟩, ⟨areaIndex (0,2,7),true,(60151/500000)⟩,
   ⟨areaIndex (4,5,8),true,(73287/500000)⟩, ⟨areaIndex (1,4,8),true,(4548/15625)⟩, ⟨areaIndex (1,3,8),false,(391301/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(232851/1000000)⟩, ⟨areaIndex (1,5,7),true,(238771/1000000)⟩, ⟨areaIndex (3,7,8),true,(10241/100000)⟩,
   ⟨areaIndex (2,5,8),false,(118503/250000)⟩, ⟨areaIndex (2,4,8),false,(452493/1000000)⟩, ⟨areaIndex (2,3,8),true,(5871/25000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,4), 7,3,5, true⟩,[10, 34, 107, 111, 16, 20, 104],⟨areaIndex (3,5,7),false,(325587/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,5,8, false⟩,[11, 35, 108, 112, 10, 4],⟨areaIndex (5,7,8),false,(124521/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[11, 14, 109, 2, 20, 27],⟨areaIndex (1,2,7),true,(68821/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,4, false⟩,[12, 15, 110, 3, 116, 23, 108],⟨areaIndex (3,4,7),true,(20851/62500)⟩⟩,
   .regular ⟨.polynomial 45,[111, 12],⟨areaIndex (2,3,4),true,(35113/50000)⟩⟩, .regular ⟨.polynomial 25,[7, 19, 112],⟨areaIndex (0,2,8),true,(46161/125000)⟩⟩,
   .regular ⟨.polynomial 26,[37, 12, 111],⟨areaIndex (0,3,4),true,(130623/250000)⟩⟩, .regular ⟨.polynomial 27,[4, 122, 8],⟨areaIndex (1,2,3),true,(52693/125000)⟩⟩,
   .regular ⟨.polynomial 46,[38, 12, 113],⟨areaIndex (1,3,4),true,(128189/200000)⟩⟩, .regular ⟨.polynomial 47,[9, 116, 21],⟨areaIndex (2,5,8),true,(178187/500000)⟩⟩,
   .regular ⟨.polynomial 1,[115, 114, 13],⟨areaIndex (3,4,5),true,(166287/500000)⟩⟩, .regular ⟨.polynomial 48,[144, 2, 142, 3, 52],⟨areaIndex (0,1,3),true,(154741/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(154741/1000000)⟩, ⟨areaIndex (3,4,5),true,(166287/500000)⟩, ⟨areaIndex (2,5,8),true,(178187/500000)⟩,
   ⟨areaIndex (1,3,4),true,(128189/200000)⟩, ⟨areaIndex (1,2,3),true,(52693/125000)⟩, ⟨areaIndex (0,3,4),true,(130623/250000)⟩,
   ⟨areaIndex (0,2,8),true,(46161/125000)⟩, ⟨areaIndex (2,3,4),true,(35113/50000)⟩, ⟨areaIndex (3,4,7),true,(20851/62500)⟩,
   ⟨areaIndex (1,2,7),true,(68821/500000)⟩, ⟨areaIndex (5,7,8),false,(124521/500000)⟩, ⟨areaIndex (3,5,7),false,(325587/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 29,[4, 54, 30, 7, 28],⟨areaIndex (1,2,4),true,(93291/200000)⟩⟩, .regular ⟨.polynomial 31,[8, 120, 24, 124, 23],⟨areaIndex (2,3,7),true,(963/5000)⟩⟩,
   .regular ⟨.polynomial 49,[56, 121, 125, 4, 24],⟨areaIndex (2,5,7),true,(11383/100000)⟩⟩, .regular ⟨.polynomial 50,[3, 11, 8, 130, 114],⟨areaIndex (0,3,7),true,(22411/200000)⟩⟩,
   .regular ⟨.polynomial 2,[8, 5, 52, 11, 32],⟨areaIndex (1,3,4),true,(161021/250000)⟩⟩, .regular ⟨.polynomial 2,[9, 6, 53, 12, 116],⟨areaIndex (2,3,5),true,(249387/500000)⟩⟩,
   .regular ⟨.polynomial 2,[117, 34, 10, 7, 13],⟨areaIndex (1,3,5),false,(682369/1000000)⟩⟩, .regular ⟨.polynomial 51,[11, 124, 49, 14, 118],⟨areaIndex (2,3,8),true,(122769/500000)⟩⟩,
   .regular ⟨.polynomial 52,[151, 9, 141, 3, 121],⟨areaIndex (1,4,5),true,(22391/200000)⟩⟩, .regular ⟨.polynomial 5,[122, 93, 142, 16, 10],⟨areaIndex (0,2,4),false,(146173/250000)⟩⟩,
   .regular ⟨.polynomial 33,[9, 11, 1, 17, 94],⟨areaIndex (1,3,4),true,(95487/125000)⟩⟩, .regular ⟨.polynomial 33,[10, 12, 2, 18, 122],⟨areaIndex (2,4,5),true,(32671/125000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(32671/125000)⟩, ⟨areaIndex (1,3,4),true,(95487/125000)⟩, ⟨areaIndex (0,2,4),false,(146173/250000)⟩,
   ⟨areaIndex (1,4,5),true,(22391/200000)⟩, ⟨areaIndex (2,3,8),true,(122769/500000)⟩, ⟨areaIndex (1,3,5),false,(682369/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(249387/500000)⟩, ⟨areaIndex (1,3,4),true,(161021/250000)⟩, ⟨areaIndex (0,3,7),true,(22411/200000)⟩,
   ⟨areaIndex (2,5,7),true,(11383/100000)⟩, ⟨areaIndex (2,3,7),true,(963/5000)⟩, ⟨areaIndex (1,2,4),true,(93291/200000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 33,[123, 96, 11, 13, 19],⟨areaIndex (1,4,5),false,(33759/200000)⟩⟩, .regular ⟨.polynomial 34,[1, 130, 47, 14, 40],⟨areaIndex (4,5,8),true,(32819/200000)⟩⟩,
   .regular ⟨.polynomial 35,[156, 2, 147, 44, 1],⟨areaIndex (0,2,5),true,(332149/1000000)⟩⟩, .regular ⟨.polynomial 36,[0, 16, 148, 9, 99],⟨areaIndex (0,3,5),true,(256291/500000)⟩⟩,
   .regular ⟨.polynomial 53,[1, 2, 149, 18, 100],⟨areaIndex (0,5,8),true,(286427/1000000)⟩⟩, .regular ⟨.polynomial 54,[144, 14, 36, 15, 28],⟨areaIndex (1,2,7),true,(86879/500000)⟩⟩,
   .regular ⟨.polynomial 55,[24, 134, 1, 10, 39],⟨areaIndex (0,3,8),true,(110411/500000)⟩⟩, .regular ⟨.polynomial 56,[16, 0, 138, 3, 21, 15, 29],⟨areaIndex (0,2,3),true,(452693/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[8, 20, 153, 24, 5, 9, 10],⟨areaIndex (1,3,5),true,(142543/250000)⟩⟩, .regular ⟨.polynomial 8,[144, 63, 140, 10, 55, 148, 50],⟨areaIndex (4,7,8),true,(12163/62500)⟩⟩,
   .regular ⟨.polynomial 58,[47, 64, 0, 1, 8, 149, 133],⟨areaIndex (5,7,8),true,(184899/1000000)⟩⟩, .regular ⟨.polynomial 38,[13, 16, 3, 14, 30, 165, 53],⟨areaIndex (0,3,4),false,(82869/100000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,3,4),false,(82869/100000)⟩, ⟨areaIndex (5,7,8),true,(184899/1000000)⟩, ⟨areaIndex (4,7,8),true,(12163/62500)⟩,
   ⟨areaIndex (1,3,5),true,(142543/250000)⟩, ⟨areaIndex (0,2,3),true,(452693/1000000)⟩, ⟨areaIndex (0,3,8),true,(110411/500000)⟩,
   ⟨areaIndex (1,2,7),true,(86879/500000)⟩, ⟨areaIndex (0,5,8),true,(286427/1000000)⟩, ⟨areaIndex (0,3,5),true,(256291/500000)⟩,
   ⟨areaIndex (0,2,5),true,(332149/1000000)⟩, ⟨areaIndex (4,5,8),true,(32819/200000)⟩, ⟨areaIndex (1,4,5),false,(33759/200000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 59,[24, 12, 8, 23, 166, 31, 17],⟨areaIndex (0,2,4),true,(505373/1000000)⟩⟩, .regular ⟨.polynomial 59,[18, 15, 25, 13, 167, 32, 9],⟨areaIndex (1,2,4),false,(35753/62500)⟩⟩,
   .regular ⟨.polynomial 60,[26, 23, 10, 8, 168, 24, 19],⟨areaIndex (0,2,7),true,(91293/500000)⟩⟩, .regular ⟨.polynomial 61,[28, 0, 160, 25, 11, 150, 3],⟨areaIndex (2,5,7),true,(30483/200000)⟩⟩,
   .regular ⟨.polynomial 62,[17, 147, 145, 10, 70, 151, 63],⟨areaIndex (2,3,7),true,(40807/200000)⟩⟩, .regular ⟨.polynomial 63,[1, 146, 6, 36, 148, 30, 50],⟨areaIndex (3,4,7),true,(73817/200000)⟩⟩,
   .regular ⟨.polynomial 64,[175, 0, 5, 157, 173, 1, 4],⟨areaIndex (0,3,7),true,(179849/1000000)⟩⟩, .regular ⟨.polynomial 65,[19, 0, 164, 2, 16, 1, 42],⟨areaIndex (0,2,4),true,(579179/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[22, 43, 165, 3, 17, 2, 1],⟨areaIndex (2,4,5),false,(67837/250000)⟩⟩, .regular ⟨.polynomial 66,[21, 160, 24, 4, 63, 3, 44],⟨areaIndex (1,2,4),true,(531921/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[24, 51, 179, 151, 177, 26, 0],⟨areaIndex (0,3,8),false,(365089/1000000)⟩⟩, .regular ⟨.polynomial 40,[2, 0, 168, 27, 20, 152, 151],⟨areaIndex (0,2,4),false,(487541/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,2,4),false,(487541/1000000)⟩, ⟨areaIndex (0,3,8),false,(365089/1000000)⟩, ⟨areaIndex (1,2,4),true,(531921/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(67837/250000)⟩, ⟨areaIndex (0,2,4),true,(579179/1000000)⟩, ⟨areaIndex (0,3,7),true,(179849/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(73817/200000)⟩, ⟨areaIndex (2,3,7),true,(40807/200000)⟩, ⟨areaIndex (2,5,7),true,(30483/200000)⟩,
   ⟨areaIndex (0,2,7),true,(91293/500000)⟩, ⟨areaIndex (1,2,4),false,(35753/62500)⟩, ⟨areaIndex (0,2,4),true,(505373/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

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
  exact false_of_endpoints (l := 4) (u := 0)
    (index := areaIndex (0,2,4)) (low := (579179/1000000))
    (high := (487541/1000000)) hb12
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmmmStage0
