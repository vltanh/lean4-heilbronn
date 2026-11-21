module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_EF/rmmmmm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmmmmmStage0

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
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) false, Bracket.fact (1,3,7) false,
   Bracket.fact (2,4,7) false, Bracket.fact (0,7,9) false, Bracket.fact (3,5,7) true,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (1,7,9) false,
   Bracket.fact (0,2,7) true, Bracket.fact (0,2,8) true, Bracket.fact (3,5,8) true,
   Bracket.fact (4,7,9) true, Bracket.fact (0,8,9) false, Bracket.fact (2,4,8) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(480783131/500000000)⟩, ⟨areaIndex (2,3,4),false,(865733549/1000000000)⟩, ⟨areaIndex (1,3,9),false,(704013608767/1000000000000)⟩,
   ⟨areaIndex (1,3,5),false,(990173713/1000000000)⟩, ⟨areaIndex (1,3,4),false,(894341/1000000)⟩, ⟨areaIndex (1,2,4),false,(48513/62500)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,3,9),false,(787187/1000000)⟩, ⟨areaIndex (0,2,3),false,(898855084049/1000000000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,8,9),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,8),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(279/1000)⟩,
   ⟨areaIndex (2,4,8),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(105659/1000000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,4),true,(347/500)⟩, ⟨areaIndex (1,8,9),true,(279/1000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,5),true,(105659/1000000)⟩, ⟨areaIndex (1,3,8),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(415943/1000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(279/1000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,8,9),true,(279/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,9),true,(347/500)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(279/1000)⟩,
   ⟨areaIndex (0,3,5),true,(93/1000)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(155475030829/1000000000000)⟩,
   ⟨areaIndex (0,2,3),true,(347/500)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(105659/1000000)⟩,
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
   box_seed hbox hs (1,3,9) false false
      [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3])] (704013608767/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (787187/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (155475030829/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (105659/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,2,3) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,3,9) 7

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .fan (0,3,9) 8

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .fan (2,3,4) 8

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨0,2,3,7,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨2,0,1,3,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨2,3,4,7,8⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨3,0,2,7,8⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨3,0,2,7,9⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨3,0,7,8,9⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨3,1,2,4,5⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨8,0,1,3,9⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 0 9 2 3 7 8

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 1 3 2 4 7 8

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 1 3 2 5 7 8

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 2 8 0 3 7 9

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .affine (0,1,3,8)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (0,2,3,8)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (0,3,7,9)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (1,2,3,7)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (2,4,7,8)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (2,5,7,8)

def clause21 : Clause := [(relation21.index facts true).getD []]

def terms22 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms23 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms24 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation25 : Relation := .fan (0,1,3) 8

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .fan (0,2,8) 7

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .fan (1,2,3) 7

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .fan (1,2,8) 7

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .plucker ⟨0,1,2,3,9⟩

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .plucker ⟨2,1,3,4,5⟩

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .plucker ⟨3,0,2,4,5⟩

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .plucker ⟨3,0,2,4,8⟩

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .plucker ⟨4,0,2,3,5⟩

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .plucker ⟨4,1,2,3,5⟩

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .plucker ⟨5,0,1,2,4⟩

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .plucker ⟨5,0,2,3,4⟩

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .plucker ⟨9,0,1,2,3⟩

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .six 0 3 1 2 4 8

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .six 1 3 0 2 7 8

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .six 1 5 0 2 3 4

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .six 2 4 0 1 3 8

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .six 7 8 0 2 3 9

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .affine (0,2,7,8)

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .affine (0,3,7,8)

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .affine (0,7,8,9)

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .affine (3,4,7,8)

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .fan (1,3,4) 8

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .fan (2,5,8) 7

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .plucker ⟨3,0,2,5,8⟩

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .six 0 3 1 2 5 8

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .affine (1,3,5,8)

def clause52 : Clause := [(relation52.index facts true).getD []]

def terms53 : SignedPoly := [((-10137/20000),[]), ((-1),[(0,3,9)]), ((1),[(3,7,8)]), ((1),[(7,8,9)])]

def clause53 : Clause := [(terms53.index facts).getD []]

theorem clause53_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause53).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms53 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 0 9 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms53,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation54 : Relation := .fan (1,3,5) 8

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .fan (3,4,7) 8

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .six 4 7 1 2 3 5

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .six 7 9 0 1 2 3

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .affine (1,3,4,8)

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .affine (1,3,7,9)

def clause59 : Clause := [(relation59.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   clause22_holds S hs,
   clause23_holds S hs,
   clause24_holds S hs,
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   clause53_holds S hs,
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[8, 43, 25],⟨areaIndex (0,2,8),false,(89107/125000)⟩⟩, .regular ⟨.polynomial 1,[8, 40, 12],⟨areaIndex (0,3,7),false,(601187/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[9, 45, 12],⟨areaIndex (0,8,9),false,(601187/1000000)⟩⟩, .regular ⟨.polynomial 2,[10, 46, 41],⟨areaIndex (3,8,9),false,(415187/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[5, 29, 17],⟨areaIndex (2,4,8),false,(339867/500000)⟩⟩, .regular ⟨.polynomial 4,[53, 44, 51, 49, 12],⟨areaIndex (0,2,7),true,(14369/125000)⟩⟩,
   .regular ⟨.polynomial 5,[57, 30, 54, 40, 12],⟨areaIndex (0,2,9),true,(52731/500000)⟩⟩, .regular ⟨.polynomial 6,[34, 24, 32, 29, 2],⟨areaIndex (2,3,7),true,(4307/40000)⟩⟩,
   .regular ⟨.polynomial 7,[56, 20, 51, 0, 6],⟨areaIndex (2,3,8),true,(62007/500000)⟩⟩, .regular ⟨.polynomial 8,[53, 33, 51, 1, 17],⟨areaIndex (3,7,9),true,(112001/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[53, 0, 52, 22, 8],⟨areaIndex (3,8,9),true,(124683/1000000)⟩⟩, .regular ⟨.polynomial 10,[48, 25, 44, 38, 11],⟨areaIndex (1,3,4),true,(163593/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(163593/500000)⟩, ⟨areaIndex (3,8,9),true,(124683/1000000)⟩, ⟨areaIndex (3,7,9),true,(112001/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(62007/500000)⟩, ⟨areaIndex (2,3,7),true,(4307/40000)⟩, ⟨areaIndex (0,2,9),true,(52731/500000)⟩,
   ⟨areaIndex (0,2,7),true,(14369/125000)⟩, ⟨areaIndex (2,4,8),false,(339867/500000)⟩, ⟨areaIndex (3,8,9),false,(415187/1000000)⟩,
   ⟨areaIndex (0,8,9),false,(601187/1000000)⟩, ⟨areaIndex (0,3,7),false,(601187/1000000)⟩, ⟨areaIndex (0,2,8),false,(89107/125000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[55, 40, 50, 43, 8],⟨areaIndex (0,1,8),true,(124989/1000000)⟩⟩, .regular ⟨.polynomial 12,[25, 6, 30, 55, 4, 52, 10],⟨areaIndex (2,3,7),true,(17857/125000)⟩⟩,
   .regular ⟨.polynomial 13,[36, 45, 31, 2, 35, 46, 20],⟨areaIndex (4,7,8),true,(46847/500000)⟩⟩, .regular ⟨.polynomial 14,[34, 46, 32, 48, 33, 47, 21],⟨areaIndex (5,7,8),true,(26397/250000)⟩⟩,
   .regular ⟨.polynomial 15,[60, 31, 55, 7, 58, 33, 15],⟨areaIndex (3,7,9),true,(143117/1000000)⟩⟩, .regular ⟨.polynomial 16,[4, 60, 48],⟨areaIndex (0,1,3),true,(310989/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[26, 61, 9],⟨areaIndex (0,2,8),false,(340921/500000)⟩⟩, .regular ⟨.polynomial 18,[26, 58, 2],⟨areaIndex (0,3,7),false,(55107/100000)⟩⟩,
   .regular ⟨.polynomial 19,[56, 52, 6],⟨areaIndex (1,2,3),true,(41107/125000)⟩⟩, .regular ⟨.polynomial 20,[43, 38, 6],⟨areaIndex (2,4,8),true,(139847/500000)⟩⟩,
   .regular ⟨.polynomial 21,[41, 39, 6],⟨areaIndex (2,5,8),true,(72897/250000)⟩⟩, .regular ⟨.polynomial 22,[2],⟨areaIndex (1,2,5),true,(41107/125000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(41107/125000)⟩, ⟨areaIndex (2,5,8),true,(72897/250000)⟩, ⟨areaIndex (2,4,8),true,(139847/500000)⟩,
   ⟨areaIndex (1,2,3),true,(41107/125000)⟩, ⟨areaIndex (0,3,7),false,(55107/100000)⟩, ⟨areaIndex (0,2,8),false,(340921/500000)⟩,
   ⟨areaIndex (0,1,3),true,(310989/1000000)⟩, ⟨areaIndex (3,7,9),true,(143117/1000000)⟩, ⟨areaIndex (5,7,8),true,(26397/250000)⟩,
   ⟨areaIndex (4,7,8),true,(46847/500000)⟩, ⟨areaIndex (2,3,7),true,(17857/125000)⟩, ⟨areaIndex (0,1,8),true,(124989/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[38],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 23,[51],⟨areaIndex (3,4,5),false,(153/500)⟩⟩,
   .regular ⟨.polynomial 24,[53],⟨areaIndex (2,4,5),false,(153/500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[8, 44, 67, 21, 69, 51, 16],⟨areaIndex (3,7,9),true,(90157/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,2,3, false⟩,[8, 40, 68, 71, 76, 14],⟨areaIndex (2,3,8),true,(141229/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,3,9, true⟩,[9, 41, 69, 72, 71, 1],⟨areaIndex (3,8,9),true,(147551/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,0,2, false⟩,[37, 2, 69, 74, 78, 23],⟨areaIndex (0,2,7),true,(119369/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,0,3, false⟩,[38, 3, 70, 75, 38],⟨areaIndex (0,3,7),false,(513873/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,0,9, true⟩,[39, 2, 70, 75, 39],⟨areaIndex (0,8,9),false,(136659/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[0, 42, 72, 73, 84, 68, 67],⟨areaIndex (1,2,7),true,(31161/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[35, 47, 12, 5, 85, 16, 84],⟨areaIndex (0,1,8),true,(165491/1000000)⟩⟩, .regular ⟨.polynomial 25,[0, 78, 66],⟨areaIndex (0,1,3),true,(351491/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(351491/1000000)⟩, ⟨areaIndex (0,1,8),true,(165491/1000000)⟩, ⟨areaIndex (1,2,7),true,(31161/250000)⟩,
   ⟨areaIndex (0,8,9),false,(136659/250000)⟩, ⟨areaIndex (0,3,7),false,(513873/1000000)⟩, ⟨areaIndex (0,2,7),true,(119369/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(147551/1000000)⟩, ⟨areaIndex (2,3,8),true,(141229/1000000)⟩, ⟨areaIndex (3,7,9),true,(90157/500000)⟩,
   ⟨areaIndex (2,4,5),false,(153/500)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 26,[5, 76, 53],⟨areaIndex (0,2,8),true,(305369/1000000)⟩⟩, .regular ⟨.polynomial 27,[3, 69, 23],⟨areaIndex (1,2,3),true,(721/2000)⟩⟩,
   .regular ⟨.polynomial 28,[4, 67, 55],⟨areaIndex (1,2,8),true,(77661/250000)⟩⟩, .regular ⟨.polynomial 29,[90, 81, 3, 32, 47],⟨areaIndex (0,1,9),true,(28261/250000)⟩⟩,
   .regular ⟨.polynomial 30,[2, 63, 16, 67, 15],⟨areaIndex (1,2,4),true,(293623/1000000)⟩⟩, .regular ⟨.polynomial 31,[89, 55, 86, 68, 16],⟨areaIndex (0,3,4),true,(142319/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[0, 13, 85, 69, 50],⟨areaIndex (3,4,8),true,(18833/200000)⟩⟩, .regular ⟨.polynomial 7,[91, 55, 86, 29, 11],⟨areaIndex (2,3,8),true,(151453/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[87, 16, 86, 56, 12],⟨areaIndex (3,8,9),true,(19779/125000)⟩⟩, .regular ⟨.polynomial 10,[7, 59, 78, 72, 20],⟨areaIndex (1,3,4),true,(355227/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[93, 60, 87, 73, 19],⟨areaIndex (0,3,4),true,(258173/1000000)⟩⟩, .regular ⟨.polynomial 34,[6, 61, 77, 74, 51],⟨areaIndex (2,4,5),true,(112523/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(112523/1000000)⟩, ⟨areaIndex (0,3,4),true,(258173/1000000)⟩, ⟨areaIndex (1,3,4),true,(355227/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(19779/125000)⟩, ⟨areaIndex (2,3,8),true,(151453/1000000)⟩, ⟨areaIndex (3,4,8),true,(18833/200000)⟩,
   ⟨areaIndex (0,3,4),true,(142319/1000000)⟩, ⟨areaIndex (1,2,4),true,(293623/1000000)⟩, ⟨areaIndex (0,1,9),true,(28261/250000)⟩,
   ⟨areaIndex (1,2,8),true,(77661/250000)⟩, ⟨areaIndex (1,2,3),true,(721/2000)⟩, ⟨areaIndex (0,2,8),true,(305369/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 34,[52, 21, 7, 62, 75],⟨areaIndex (1,4,5),false,(88747/250000)⟩⟩, .regular ⟨.polynomial 35,[98, 1, 90, 25, 0],⟨areaIndex (0,2,5),true,(7227/62500)⟩⟩,
   .regular ⟨.polynomial 36,[0, 64, 91, 76, 23],⟨areaIndex (0,3,5),true,(15379/62500)⟩⟩, .regular ⟨.polynomial 37,[11, 75, 93, 85, 53],⟨areaIndex (0,2,9),true,(10661/100000)⟩⟩,
   .regular ⟨.polynomial 38,[11, 95, 30, 16, 13, 5, 60],⟨areaIndex (1,4,8),true,(14311/62500)⟩⟩, .regular ⟨.polynomial 12,[65, 1, 70, 95, 9, 92, 20],⟨areaIndex (2,3,7),true,(6479/40000)⟩⟩,
   .regular ⟨.polynomial 39,[23, 85, 71, 18, 17, 86, 60],⟨areaIndex (0,7,8),true,(104019/1000000)⟩⟩, .regular ⟨.polynomial 13,[77, 86, 72, 9, 33, 87, 61],⟨areaIndex (4,7,8),true,(19509/200000)⟩⟩,
   .regular ⟨.polynomial 14,[75, 87, 73, 89, 33, 88, 62],⟨areaIndex (5,7,8),true,(4291/40000)⟩⟩, .regular ⟨.polynomial 40,[105, 87, 84, 106, 10, 33, 60],⟨areaIndex (0,2,4),true,(224981/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[22, 36, 89, 0, 101, 17, 59],⟨areaIndex (0,1,8),true,(84633/500000)⟩⟩, .regular ⟨.polynomial 42,[83, 4, 101, 76, 7, 71, 67],⟨areaIndex (7,8,9),true,(93597/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(93597/1000000)⟩, ⟨areaIndex (0,1,8),true,(84633/500000)⟩, ⟨areaIndex (0,2,4),true,(224981/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(4291/40000)⟩, ⟨areaIndex (4,7,8),true,(19509/200000)⟩, ⟨areaIndex (0,7,8),true,(104019/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(6479/40000)⟩, ⟨areaIndex (1,4,8),true,(14311/62500)⟩, ⟨areaIndex (0,2,9),true,(10661/100000)⟩,
   ⟨areaIndex (0,3,5),true,(15379/62500)⟩, ⟨areaIndex (0,2,5),true,(7227/62500)⟩, ⟨areaIndex (1,4,5),false,(88747/250000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 16,[1, 103, 91],⟨areaIndex (0,1,3),true,(177633/500000)⟩⟩, .regular ⟨.polynomial 17,[69, 104, 17],⟨areaIndex (0,2,8),false,(654403/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[31, 7, 79],⟨areaIndex (0,2,8),true,(79097/250000)⟩⟩, .regular ⟨.polynomial 44,[106, 8, 75],⟨areaIndex (0,3,7),true,(290019/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[9, 103, 4],⟨areaIndex (0,8,9),true,(36327/125000)⟩⟩, .regular ⟨.polynomial 19,[31, 97, 11],⟨areaIndex (1,2,3),true,(379619/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[88, 83, 10],⟨areaIndex (2,4,8),true,(56709/200000)⟩⟩, .regular ⟨.polynomial 46,[24, 79, 11],⟨areaIndex (3,4,7),true,(28471/100000)⟩⟩,
   .regular ⟨.polynomial 22,[2],⟨areaIndex (1,2,5),true,(379619/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,3,4, false⟩,[77, 25, 112, 6, 22, 96],⟨areaIndex (3,4,8),true,(23061/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[8, 87, 15, 39, 112, 94, 25],⟨areaIndex (3,7,9),true,(190309/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,2,3, false⟩,[39, 83, 16, 114, 119, 17],⟨areaIndex (2,3,8),true,(154913/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(154913/1000000)⟩, ⟨areaIndex (3,7,9),true,(190309/1000000)⟩, ⟨areaIndex (3,4,8),true,(23061/200000)⟩,
   ⟨areaIndex (1,2,5),true,(379619/1000000)⟩, ⟨areaIndex (3,4,7),true,(28471/100000)⟩, ⟨areaIndex (2,4,8),true,(56709/200000)⟩,
   ⟨areaIndex (1,2,3),true,(379619/1000000)⟩, ⟨areaIndex (0,8,9),true,(36327/125000)⟩, ⟨areaIndex (0,3,7),true,(290019/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(79097/250000)⟩, ⟨areaIndex (0,2,8),false,(654403/1000000)⟩, ⟨areaIndex (0,1,3),true,(177633/500000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,3), 8,3,9, true⟩,[40, 84, 17, 115, 114, 1],⟨areaIndex (3,8,9),true,(4001/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,0,2, false⟩,[80, 2, 112, 9, 121, 21],⟨areaIndex (0,2,7),true,(30317/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,0,3, false⟩,[81, 3, 113, 10, 81],⟨areaIndex (0,3,7),false,(251939/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,0,9, true⟩,[82, 2, 10, 118, 82],⟨areaIndex (0,8,9),false,(534147/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[0, 16, 115, 21, 127, 37, 110],⟨areaIndex (1,2,7),true,(130893/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[78, 9, 99, 23, 103, 29],⟨areaIndex (2,5,7),true,(23901/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[79, 8, 11, 6, 129, 17, 128],⟨areaIndex (0,1,8),true,(90581/500000)⟩⟩, .regular ⟨.polynomial 25,[0, 122, 110],⟨areaIndex (0,1,3),true,(183581/500000)⟩⟩,
   .regular ⟨.polynomial 26,[6, 25, 97],⟨areaIndex (0,2,8),true,(318287/1000000)⟩⟩, .regular ⟨.polynomial 27,[4, 113, 27],⟨areaIndex (1,2,3),true,(96467/250000)⟩⟩,
   .regular ⟨.polynomial 28,[5, 111, 99],⟨areaIndex (1,2,8),true,(316893/1000000)⟩⟩, .regular ⟨.polynomial 47,[114, 30, 13],⟨areaIndex (1,3,4),true,(437281/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(437281/1000000)⟩, ⟨areaIndex (1,2,8),true,(316893/1000000)⟩, ⟨areaIndex (1,2,3),true,(96467/250000)⟩,
   ⟨areaIndex (0,2,8),true,(318287/1000000)⟩, ⟨areaIndex (0,1,3),true,(183581/500000)⟩, ⟨areaIndex (0,1,8),true,(90581/500000)⟩,
   ⟨areaIndex (2,5,7),true,(23901/250000)⟩, ⟨areaIndex (1,2,7),true,(130893/1000000)⟩, ⟨areaIndex (0,8,9),false,(534147/1000000)⟩,
   ⟨areaIndex (0,3,7),false,(251939/500000)⟩, ⟨areaIndex (0,2,7),true,(30317/250000)⟩, ⟨areaIndex (3,8,9),true,(4001/25000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 48,[6, 101, 27],⟨areaIndex (2,5,8),true,(295879/1000000)⟩⟩, .regular ⟨.polynomial 29,[136, 127, 5, 33, 93],⟨areaIndex (0,1,9),true,(14419/125000)⟩⟩,
   .regular ⟨.polynomial 30,[4, 38, 17, 113, 61],⟨areaIndex (1,2,4),true,(16917/50000)⟩⟩, .regular ⟨.polynomial 31,[135, 101, 36, 114, 62],⟨areaIndex (0,3,4),true,(129719/500000)⟩⟩,
   .regular ⟨.polynomial 32,[0, 16, 131, 115, 96],⟨areaIndex (3,4,8),true,(116517/1000000)⟩⟩, .regular ⟨.polynomial 49,[38, 17, 132, 115, 97],⟨areaIndex (3,5,8),true,(28553/250000)⟩⟩,
   .regular ⟨.polynomial 7,[138, 102, 133, 36, 15],⟨areaIndex (2,3,8),true,(78993/500000)⟩⟩, .regular ⟨.polynomial 9,[134, 20, 133, 103, 16],⟨areaIndex (3,8,9),true,(32643/200000)⟩⟩,
   .regular ⟨.polynomial 33,[34, 106, 133, 119, 65],⟨areaIndex (0,3,4),true,(139649/500000)⟩⟩, .regular ⟨.polynomial 34,[6, 107, 123, 120, 97],⟨areaIndex (2,4,5),true,(117173/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[143, 120, 43, 25, 97],⟨areaIndex (0,2,5),true,(997/6250)⟩⟩, .regular ⟨.polynomial 36,[0, 109, 136, 121, 68],⟨areaIndex (0,3,5),true,(259403/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(259403/1000000)⟩, ⟨areaIndex (0,2,5),true,(997/6250)⟩, ⟨areaIndex (2,4,5),true,(117173/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(139649/500000)⟩, ⟨areaIndex (3,8,9),true,(32643/200000)⟩, ⟨areaIndex (2,3,8),true,(78993/500000)⟩,
   ⟨areaIndex (3,5,8),true,(28553/250000)⟩, ⟨areaIndex (3,4,8),true,(116517/1000000)⟩, ⟨areaIndex (0,3,4),true,(129719/500000)⟩,
   ⟨areaIndex (1,2,4),true,(16917/50000)⟩, ⟨areaIndex (0,1,9),true,(14419/125000)⟩, ⟨areaIndex (2,5,8),true,(295879/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 37,[10, 120, 138, 130, 98],⟨areaIndex (0,2,9),true,(21383/200000)⟩⟩, .regular ⟨.polynomial 38,[10, 140, 30, 17, 14, 4, 105],⟨areaIndex (1,4,8),true,(49859/200000)⟩⟩,
   .regular ⟨.polynomial 51,[29, 141, 13, 18, 15, 2, 106],⟨areaIndex (1,5,8),true,(25159/100000)⟩⟩, .regular ⟨.polynomial 12,[111, 2, 116, 141, 8, 138, 23],⟨areaIndex (2,3,7),true,(166953/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[26, 131, 117, 20, 19, 132, 106],⟨areaIndex (0,7,8),true,(13513/125000)⟩⟩, .regular ⟨.polynomial 13,[123, 132, 118, 17, 34, 133, 107],⟨areaIndex (4,7,8),true,(109057/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[150, 132, 129, 151, 9, 33, 105],⟨areaIndex (0,2,4),true,(61579/250000)⟩⟩, .regular ⟨.polynomial 41,[23, 36, 134, 0, 146, 16, 104],⟨areaIndex (0,1,8),true,(91529/500000)⟩⟩,
   .regular ⟨.polynomial 42,[128, 3, 146, 121, 7, 116, 112],⟨areaIndex (7,8,9),true,(94051/1000000)⟩⟩, .regular ⟨.polynomial 16,[1, 148, 136],⟨areaIndex (0,1,3),true,(184529/500000)⟩⟩,
   .regular ⟨.polynomial 17,[114, 149, 15],⟨areaIndex (0,2,8),false,(64787/100000)⟩⟩, .regular ⟨.polynomial 43,[33, 6, 124],⟨areaIndex (0,2,8),true,(80593/250000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(80593/250000)⟩, ⟨areaIndex (0,2,8),false,(64787/100000)⟩, ⟨areaIndex (0,1,3),true,(184529/500000)⟩,
   ⟨areaIndex (7,8,9),true,(94051/1000000)⟩, ⟨areaIndex (0,1,8),true,(91529/500000)⟩, ⟨areaIndex (0,2,4),true,(61579/250000)⟩,
   ⟨areaIndex (4,7,8),true,(109057/1000000)⟩, ⟨areaIndex (0,7,8),true,(13513/125000)⟩, ⟨areaIndex (2,3,7),true,(166953/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(25159/100000)⟩, ⟨areaIndex (1,4,8),true,(49859/200000)⟩, ⟨areaIndex (0,2,9),true,(21383/200000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 44,[151, 7, 120],⟨areaIndex (0,3,7),true,(36763/125000)⟩⟩, .regular ⟨.polynomial 45,[8, 148, 4],⟨areaIndex (0,8,9),true,(59031/200000)⟩⟩,
   .regular ⟨.polynomial 19,[33, 142, 10],⟨areaIndex (1,2,3),true,(195423/500000)⟩⟩, .regular ⟨.polynomial 52,[142, 12, 21],⟨areaIndex (1,3,5),true,(229401/500000)⟩⟩,
   .regular ⟨.polynomial 20,[134, 129, 10],⟨areaIndex (2,4,8),true,(295057/1000000)⟩⟩, .regular ⟨.polynomial 46,[24, 125, 11],⟨areaIndex (3,4,7),true,(159287/500000)⟩⟩,
   .regular ⟨.polynomial 22,[3],⟨areaIndex (1,2,5),true,(195423/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,3,4, false⟩,[123, 24, 158, 7, 22, 142],⟨areaIndex (3,4,8),true,(24179/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[9, 133, 15, 42, 158, 140, 24],⟨areaIndex (3,7,9),true,(96207/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,2,3, false⟩,[42, 129, 16, 160, 165, 17],⟨areaIndex (2,3,8),true,(19863/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,3,9, true⟩,[43, 130, 17, 161, 160, 1],⟨areaIndex (3,8,9),true,(40901/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,0,3, false⟩,[126, 2, 158, 10, 126],⟨areaIndex (0,3,7),false,(501773/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,3,7),false,(501773/1000000)⟩, ⟨areaIndex (3,8,9),true,(40901/250000)⟩, ⟨areaIndex (2,3,8),true,(19863/125000)⟩,
   ⟨areaIndex (3,7,9),true,(96207/500000)⟩, ⟨areaIndex (3,4,8),true,(24179/200000)⟩, ⟨areaIndex (1,2,5),true,(195423/500000)⟩,
   ⟨areaIndex (3,4,7),true,(159287/500000)⟩, ⟨areaIndex (2,4,8),true,(295057/1000000)⟩, ⟨areaIndex (1,3,5),true,(229401/500000)⟩,
   ⟨areaIndex (1,2,3),true,(195423/500000)⟩, ⟨areaIndex (0,8,9),true,(59031/200000)⟩, ⟨areaIndex (0,3,7),true,(36763/125000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,3), 8,0,9, true⟩,[127, 1, 10, 163, 127],⟨areaIndex (0,8,9),false,(530583/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[0, 16, 160, 20, 172, 38, 155],⟨areaIndex (1,2,7),true,(132243/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[123, 8, 144, 22, 170, 19],⟨areaIndex (0,2,7),true,(30513/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[124, 7, 10, 5, 174, 17, 173],⟨areaIndex (0,1,8),true,(5919/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[125, 8, 11, 6, 9, 12, 154],⟨areaIndex (1,5,8),true,(265841/1000000)⟩⟩, .regular ⟨.polynomial 25,[1, 168, 156],⟨areaIndex (0,1,3),true,(23463/62500)⟩⟩,
   .regular ⟨.polynomial 26,[3, 25, 143],⟨areaIndex (0,2,8),true,(80789/250000)⟩⟩, .regular ⟨.polynomial 27,[5, 159, 27],⟨areaIndex (1,2,3),true,(98049/250000)⟩⟩,
   .regular ⟨.polynomial 28,[6, 157, 145],⟨areaIndex (1,2,8),true,(318243/1000000)⟩⟩, .regular ⟨.polynomial 47,[160, 31, 13],⟨areaIndex (1,3,4),true,(46319/100000)⟩⟩,
   .regular ⟨.polynomial 29,[181, 172, 4, 33, 138],⟨areaIndex (0,1,9),true,(116457/1000000)⟩⟩, .regular ⟨.polynomial 30,[3, 37, 16, 158, 106],⟨areaIndex (1,2,4),true,(174863/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(174863/500000)⟩, ⟨areaIndex (0,1,9),true,(116457/1000000)⟩, ⟨areaIndex (1,3,4),true,(46319/100000)⟩,
   ⟨areaIndex (1,2,8),true,(318243/1000000)⟩, ⟨areaIndex (1,2,3),true,(98049/250000)⟩, ⟨areaIndex (0,2,8),true,(80789/250000)⟩,
   ⟨areaIndex (0,1,3),true,(23463/62500)⟩, ⟨areaIndex (1,5,8),true,(265841/1000000)⟩, ⟨areaIndex (0,1,8),true,(5919/31250)⟩,
   ⟨areaIndex (0,2,7),true,(30513/250000)⟩, ⟨areaIndex (1,2,7),true,(132243/1000000)⟩, ⟨areaIndex (0,8,9),false,(530583/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 32,[39, 14, 175, 159, 140],⟨areaIndex (3,4,8),true,(6059/50000)⟩⟩, .regular ⟨.polynomial 49,[37, 15, 176, 159, 141],⟨areaIndex (3,5,8),true,(117663/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[182, 146, 177, 34, 14],⟨areaIndex (2,3,8),true,(159571/1000000)⟩⟩, .regular ⟨.polynomial 9,[178, 18, 177, 147, 15],⟨areaIndex (3,8,9),true,(16429/100000)⟩⟩,
   .regular ⟨.polynomial 33,[33, 150, 177, 163, 109],⟨areaIndex (0,3,4),true,(142891/500000)⟩⟩, .regular ⟨.polynomial 34,[5, 151, 167, 164, 141],⟨areaIndex (2,4,5),true,(118357/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[187, 164, 42, 23, 141],⟨areaIndex (0,2,5),true,(6703/40000)⟩⟩, .regular ⟨.polynomial 36,[0, 153, 180, 165, 112],⟨areaIndex (0,3,5),true,(261851/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[9, 164, 182, 174, 142],⟨areaIndex (0,2,9),true,(107061/1000000)⟩⟩, .regular ⟨.polynomial 38,[9, 184, 28, 15, 12, 4, 149],⟨areaIndex (1,4,8),true,(260597/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[154, 1, 159, 184, 7, 181, 21],⟨areaIndex (2,3,7),true,(84189/500000)⟩⟩, .regular ⟨.polynomial 39,[20, 174, 160, 17, 16, 175, 149],⟨areaIndex (0,7,8),true,(109967/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(109967/1000000)⟩, ⟨areaIndex (2,3,7),true,(84189/500000)⟩, ⟨areaIndex (1,4,8),true,(260597/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(107061/1000000)⟩, ⟨areaIndex (0,3,5),true,(261851/1000000)⟩, ⟨areaIndex (0,2,5),true,(6703/40000)⟩,
   ⟨areaIndex (2,4,5),true,(118357/1000000)⟩, ⟨areaIndex (0,3,4),true,(142891/500000)⟩, ⟨areaIndex (3,8,9),true,(16429/100000)⟩,
   ⟨areaIndex (2,3,8),true,(159571/1000000)⟩, ⟨areaIndex (3,5,8),true,(117663/1000000)⟩, ⟨areaIndex (3,4,8),true,(6059/50000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 13,[166, 175, 161, 14, 31, 176, 150],⟨areaIndex (4,7,8),true,(14259/125000)⟩⟩, .regular ⟨.polynomial 40,[193, 175, 172, 194, 8, 30, 148],⟨areaIndex (0,2,4),true,(126021/500000)⟩⟩,
   .regular ⟨.polynomial 41,[20, 33, 177, 0, 189, 14, 147],⟨areaIndex (0,1,8),true,(192589/1000000)⟩⟩, .regular ⟨.polynomial 42,[171, 3, 189, 164, 6, 159, 155],⟨areaIndex (7,8,9),true,(94259/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[1, 191, 179],⟨areaIndex (0,1,3),true,(378589/1000000)⟩⟩, .regular ⟨.polynomial 17,[157, 192, 14],⟨areaIndex (0,2,8),false,(129257/200000)⟩⟩,
   .regular ⟨.polynomial 43,[27, 6, 167],⟨areaIndex (0,2,8),true,(325019/1000000)⟩⟩, .regular ⟨.polynomial 44,[194, 7, 163],⟨areaIndex (0,3,7),true,(295967/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[8, 191, 4],⟨areaIndex (0,8,9),true,(148613/500000)⟩⟩, .regular ⟨.polynomial 19,[31, 185, 10],⟨areaIndex (1,2,3),true,(393621/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[185, 29, 20],⟨areaIndex (1,3,5),true,(59563/125000)⟩⟩, .regular ⟨.polynomial 20,[177, 172, 10],⟨areaIndex (2,4,8),true,(37509/125000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(37509/125000)⟩, ⟨areaIndex (1,3,5),true,(59563/125000)⟩, ⟨areaIndex (1,2,3),true,(393621/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(148613/500000)⟩, ⟨areaIndex (0,3,7),true,(295967/1000000)⟩, ⟨areaIndex (0,2,8),true,(325019/1000000)⟩,
   ⟨areaIndex (0,2,8),false,(129257/200000)⟩, ⟨areaIndex (0,1,3),true,(378589/1000000)⟩, ⟨areaIndex (7,8,9),true,(94259/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(192589/1000000)⟩, ⟨areaIndex (0,2,4),true,(126021/500000)⟩, ⟨areaIndex (4,7,8),true,(14259/125000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 46,[23, 168, 11],⟨areaIndex (3,4,7),true,(82063/250000)⟩⟩, .regular ⟨.polynomial 22,[3],⟨areaIndex (1,2,5),true,(393621/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,3,4, false⟩,[166, 23, 201, 7, 21, 185],⟨areaIndex (3,4,8),true,(61269/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[9, 176, 15, 36, 201, 183, 23],⟨areaIndex (3,7,9),true,(96473/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,2,3, false⟩,[40, 172, 16, 203, 208, 17],⟨areaIndex (2,3,8),true,(31967/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,3,9, true⟩,[41, 173, 17, 204, 203, 1],⟨areaIndex (3,8,9),true,(164389/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,0,3, false⟩,[169, 2, 201, 10, 169],⟨areaIndex (0,3,7),false,(501241/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,0,9, true⟩,[170, 1, 10, 206, 170],⟨areaIndex (0,8,9),false,(264899/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[0, 16, 203, 20, 215, 35, 198],⟨areaIndex (1,2,7),true,(66269/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[166, 8, 187, 22, 213, 19],⟨areaIndex (0,2,7),true,(123571/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[167, 7, 10, 5, 217, 17, 216],⟨areaIndex (0,1,8),true,(7773/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[168, 8, 11, 6, 9, 12, 197],⟨areaIndex (1,5,8),true,(68739/250000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(68739/250000)⟩, ⟨areaIndex (0,1,8),true,(7773/40000)⟩, ⟨areaIndex (0,2,7),true,(123571/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(66269/500000)⟩, ⟨areaIndex (0,8,9),false,(264899/500000)⟩, ⟨areaIndex (0,3,7),false,(501241/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(164389/1000000)⟩, ⟨areaIndex (2,3,8),true,(31967/200000)⟩, ⟨areaIndex (3,7,9),true,(96473/500000)⟩,
   ⟨areaIndex (3,4,8),true,(61269/500000)⟩, ⟨areaIndex (1,2,5),true,(393621/1000000)⟩, ⟨areaIndex (3,4,7),true,(82063/250000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 53,[180, 20],⟨areaIndex (0,3,9),true,(694109/1000000)⟩⟩, .regular ⟨.polynomial 25,[2, 212, 200],⟨areaIndex (0,1,3),true,(15213/40000)⟩⟩,
   .regular ⟨.polynomial 26,[4, 26, 187],⟨areaIndex (0,2,8),true,(163269/500000)⟩⟩, .regular ⟨.polynomial 27,[6, 203, 28],⟨areaIndex (1,2,3),true,(98479/250000)⟩⟩,
   .regular ⟨.polynomial 28,[7, 201, 189],⟨areaIndex (1,2,8),true,(159269/500000)⟩⟩, .regular ⟨.polynomial 47,[204, 31, 14],⟨areaIndex (1,3,4),true,(95227/200000)⟩⟩,
   .regular ⟨.polynomial 29,[225, 5, 4, 33, 182],⟨areaIndex (0,1,9),true,(23423/200000)⟩⟩, .regular ⟨.polynomial 30,[3, 37, 17, 202, 150],⟨areaIndex (1,2,4),true,(176293/500000)⟩⟩,
   .regular ⟨.polynomial 32,[39, 15, 219, 203, 184],⟨areaIndex (3,4,8),true,(61311/500000)⟩⟩, .regular ⟨.polynomial 49,[37, 16, 220, 203, 185],⟨areaIndex (3,5,8),true,(118367/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[226, 190, 221, 35, 15],⟨areaIndex (2,3,8),true,(32001/200000)⟩⟩, .regular ⟨.polynomial 9,[222, 19, 10, 191, 16],⟨areaIndex (3,8,9),true,(164583/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(164583/1000000)⟩, ⟨areaIndex (2,3,8),true,(32001/200000)⟩, ⟨areaIndex (3,5,8),true,(118367/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(61311/500000)⟩, ⟨areaIndex (1,2,4),true,(176293/500000)⟩, ⟨areaIndex (0,1,9),true,(23423/200000)⟩,
   ⟨areaIndex (1,3,4),true,(95227/200000)⟩, ⟨areaIndex (1,2,8),true,(159269/500000)⟩, ⟨areaIndex (1,2,3),true,(98479/250000)⟩,
   ⟨areaIndex (0,2,8),true,(163269/500000)⟩, ⟨areaIndex (0,1,3),true,(15213/40000)⟩, ⟨areaIndex (0,3,9),true,(694109/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 33,[34, 194, 221, 207, 153],⟨areaIndex (0,3,4),true,(143761/500000)⟩⟩, .regular ⟨.polynomial 34,[5, 195, 211, 208, 185],⟨areaIndex (2,4,5),true,(59327/500000)⟩⟩,
   .regular ⟨.polynomial 50,[231, 208, 42, 24, 185],⟨areaIndex (0,2,5),true,(6771/40000)⟩⟩, .regular ⟨.polynomial 36,[0, 197, 224, 209, 156],⟨areaIndex (0,3,5),true,(262367/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[9, 208, 15, 218, 186],⟨areaIndex (0,2,9),true,(53581/500000)⟩⟩, .regular ⟨.polynomial 38,[9, 228, 29, 15, 12, 4, 193],⟨areaIndex (1,4,8),true,(265339/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[198, 1, 203, 17, 7, 225, 22],⟨areaIndex (2,3,7),true,(168741/1000000)⟩⟩, .regular ⟨.polynomial 39,[21, 218, 204, 17, 16, 219, 193],⟨areaIndex (0,7,8),true,(55641/500000)⟩⟩,
   .regular ⟨.polynomial 13,[210, 219, 205, 14, 32, 220, 194],⟨areaIndex (4,7,8),true,(58239/500000)⟩⟩, .regular ⟨.polynomial 40,[237, 219, 216, 238, 8, 31, 192],⟨areaIndex (0,2,4),true,(50707/200000)⟩⟩,
   .regular ⟨.polynomial 41,[20, 34, 221, 0, 233, 14, 191],⟨areaIndex (0,1,8),true,(24617/125000)⟩⟩, .regular ⟨.polynomial 42,[215, 3, 22, 208, 6, 203, 199],⟨areaIndex (7,8,9),true,(94417/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(94417/1000000)⟩, ⟨areaIndex (0,1,8),true,(24617/125000)⟩, ⟨areaIndex (0,2,4),true,(50707/200000)⟩,
   ⟨areaIndex (4,7,8),true,(58239/500000)⟩, ⟨areaIndex (0,7,8),true,(55641/500000)⟩, ⟨areaIndex (2,3,7),true,(168741/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(265339/1000000)⟩, ⟨areaIndex (0,2,9),true,(53581/500000)⟩, ⟨areaIndex (0,3,5),true,(262367/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(6771/40000)⟩, ⟨areaIndex (2,4,5),true,(59327/500000)⟩, ⟨areaIndex (0,3,4),true,(143761/500000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 16,[1, 235, 223],⟨areaIndex (0,1,3),true,(47867/125000)⟩⟩, .regular ⟨.polynomial 17,[201, 236, 14],⟨areaIndex (0,2,8),false,(645851/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[28, 6, 211],⟨areaIndex (0,2,8),true,(327853/1000000)⟩⟩, .regular ⟨.polynomial 44,[238, 7, 207],⟨areaIndex (0,3,7),true,(148641/500000)⟩⟩,
   .regular ⟨.polynomial 45,[8, 235, 4],⟨areaIndex (0,8,9),true,(298699/1000000)⟩⟩, .regular ⟨.polynomial 19,[32, 229, 10],⟨areaIndex (1,2,3),true,(394279/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[229, 30, 20],⟨areaIndex (1,3,5),true,(486323/1000000)⟩⟩, .regular ⟨.polynomial 20,[221, 216, 10],⟨areaIndex (2,4,8),true,(151239/500000)⟩⟩,
   .regular ⟨.polynomial 46,[23, 212, 11],⟨areaIndex (3,4,7),true,(3321/10000)⟩⟩, .regular ⟨.polynomial 22,[3],⟨areaIndex (1,2,5),true,(394279/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,0,2, true⟩,[210, 15, 6, 36, 210],⟨areaIndex (0,2,7),false,(432833/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,3,4, false⟩,[211, 24, 246, 8, 22, 230],⟨areaIndex (3,4,8),true,(61493/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(61493/500000)⟩, ⟨areaIndex (0,2,7),false,(432833/1000000)⟩, ⟨areaIndex (1,2,5),true,(394279/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(3321/10000)⟩, ⟨areaIndex (2,4,8),true,(151239/500000)⟩, ⟨areaIndex (1,3,5),true,(486323/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(394279/1000000)⟩, ⟨areaIndex (0,8,9),true,(298699/1000000)⟩, ⟨areaIndex (0,3,7),true,(148641/500000)⟩,
   ⟨areaIndex (0,2,8),true,(327853/1000000)⟩, ⟨areaIndex (0,2,8),false,(645851/1000000)⟩, ⟨areaIndex (0,1,3),true,(47867/125000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[10, 221, 16, 38, 35, 228, 24],⟨areaIndex (3,7,9),true,(193253/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,0,2, true⟩,[42, 217, 17, 248, 213, 2],⟨areaIndex (0,2,8),false,(645617/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,2,3, false⟩,[43, 218, 18, 249, 254, 19],⟨areaIndex (2,3,8),true,(20009/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,3,9, true⟩,[44, 219, 19, 250, 38, 2],⟨areaIndex (3,8,9),true,(1029/6250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,0,3, false⟩,[215, 3, 247, 12, 215],⟨areaIndex (0,3,7),false,(250467/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,0,9, true⟩,[216, 1, 12, 252, 216],⟨areaIndex (0,8,9),false,(529547/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[0, 18, 249, 22, 261, 37, 244],⟨areaIndex (1,2,7),true,(132609/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[212, 10, 233, 24, 259, 21],⟨areaIndex (0,2,7),true,(1937/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[213, 8, 12, 5, 10, 13, 242],⟨areaIndex (1,5,8),true,(13983/50000)⟩⟩, .regular ⟨.polynomial 53,[225, 21],⟨areaIndex (0,3,9),true,(694267/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[2, 26, 231],⟨areaIndex (0,2,8),true,(1313/4000)⟩⟩, .regular ⟨.polynomial 27,[4, 247, 28],⟨areaIndex (1,2,3),true,(7887/20000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(7887/20000)⟩, ⟨areaIndex (0,2,8),true,(1313/4000)⟩, ⟨areaIndex (0,3,9),true,(694267/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(13983/50000)⟩, ⟨areaIndex (0,2,7),true,(1937/15625)⟩, ⟨areaIndex (1,2,7),true,(132609/1000000)⟩,
   ⟨areaIndex (0,8,9),false,(529547/1000000)⟩, ⟨areaIndex (0,3,7),false,(250467/500000)⟩, ⟨areaIndex (3,8,9),true,(1029/6250)⟩,
   ⟨areaIndex (2,3,8),true,(20009/125000)⟩, ⟨areaIndex (0,2,8),false,(645617/1000000)⟩, ⟨areaIndex (3,7,9),true,(193253/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 28,[5, 245, 233],⟨areaIndex (1,2,8),true,(318609/1000000)⟩⟩, .regular ⟨.polynomial 47,[248, 31, 13],⟨areaIndex (1,3,4),true,(19253/40000)⟩⟩,
   .regular ⟨.polynomial 29,[269, 4, 25, 33, 226],⟨areaIndex (0,1,9),true,(58743/500000)⟩⟩, .regular ⟨.polynomial 30,[3, 37, 17, 246, 194],⟨areaIndex (1,2,4),true,(14131/40000)⟩⟩,
   .regular ⟨.polynomial 32,[39, 13, 263, 247, 228],⟨areaIndex (3,4,8),true,(123007/1000000)⟩⟩, .regular ⟨.polynomial 49,[37, 14, 264, 247, 229],⟨areaIndex (3,5,8),true,(1852/15625)⟩⟩,
   .regular ⟨.polynomial 7,[270, 234, 265, 35, 13],⟨areaIndex (2,3,8),true,(16017/100000)⟩⟩, .regular ⟨.polynomial 9,[266, 18, 9, 235, 14],⟨areaIndex (3,8,9),true,(16477/100000)⟩⟩,
   .regular ⟨.polynomial 33,[34, 238, 265, 251, 197],⟨areaIndex (0,3,4),true,(35997/125000)⟩⟩, .regular ⟨.polynomial 34,[5, 239, 255, 252, 229],⟨areaIndex (2,4,5),true,(59363/500000)⟩⟩,
   .regular ⟨.polynomial 50,[275, 252, 42, 24, 229],⟨areaIndex (0,2,5),true,(84827/500000)⟩⟩, .regular ⟨.polynomial 36,[0, 241, 268, 253, 200],⟨areaIndex (0,3,5),true,(262483/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(262483/1000000)⟩, ⟨areaIndex (0,2,5),true,(84827/500000)⟩, ⟨areaIndex (2,4,5),true,(59363/500000)⟩,
   ⟨areaIndex (0,3,4),true,(35997/125000)⟩, ⟨areaIndex (3,8,9),true,(16477/100000)⟩, ⟨areaIndex (2,3,8),true,(16017/100000)⟩,
   ⟨areaIndex (3,5,8),true,(1852/15625)⟩, ⟨areaIndex (3,4,8),true,(123007/1000000)⟩, ⟨areaIndex (1,2,4),true,(14131/40000)⟩,
   ⟨areaIndex (0,1,9),true,(58743/500000)⟩, ⟨areaIndex (1,3,4),true,(19253/40000)⟩, ⟨areaIndex (1,2,8),true,(318609/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 37,[9, 252, 14, 262, 230],⟨areaIndex (0,2,9),true,(3351/31250)⟩⟩, .regular ⟨.polynomial 38,[9, 272, 29, 36, 12, 4, 237],⟨areaIndex (1,4,8),true,(267491/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[242, 1, 247, 16, 7, 269, 20],⟨areaIndex (2,3,7),true,(16889/100000)⟩⟩, .regular ⟨.polynomial 39,[19, 262, 248, 38, 16, 263, 237],⟨areaIndex (0,7,8),true,(22383/200000)⟩⟩,
   .regular ⟨.polynomial 13,[254, 263, 249, 14, 32, 264, 238],⟨areaIndex (4,7,8),true,(14687/125000)⟩⟩, .regular ⟨.polynomial 40,[281, 263, 260, 282, 8, 31, 236],⟨areaIndex (0,2,4),true,(253907/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[41, 34, 265, 0, 277, 14, 235],⟨areaIndex (0,1,8),true,(199019/1000000)⟩⟩, .regular ⟨.polynomial 42,[259, 3, 21, 252, 6, 247, 243],⟨areaIndex (7,8,9),true,(47253/500000)⟩⟩,
   .regular ⟨.polynomial 16,[1, 279, 267],⟨areaIndex (0,1,3),true,(385019/1000000)⟩⟩, .regular ⟨.polynomial 43,[25, 5, 254],⟨areaIndex (0,2,8),true,(328883/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[281, 6, 250],⟨areaIndex (0,3,7),true,(59583/200000)⟩⟩, .regular ⟨.polynomial 45,[7, 278, 3],⟨areaIndex (0,8,9),true,(299421/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(299421/1000000)⟩, ⟨areaIndex (0,3,7),true,(59583/200000)⟩, ⟨areaIndex (0,2,8),true,(328883/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(385019/1000000)⟩, ⟨areaIndex (7,8,9),true,(47253/500000)⟩, ⟨areaIndex (0,1,8),true,(199019/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(253907/1000000)⟩, ⟨areaIndex (4,7,8),true,(14687/125000)⟩, ⟨areaIndex (0,7,8),true,(22383/200000)⟩,
   ⟨areaIndex (2,3,7),true,(16889/100000)⟩, ⟨areaIndex (1,4,8),true,(267491/1000000)⟩, ⟨areaIndex (0,2,9),true,(3351/31250)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 19,[29, 272, 9],⟨areaIndex (1,2,3),true,(394499/1000000)⟩⟩, .regular ⟨.polynomial 52,[272, 28, 19],⟨areaIndex (1,3,5),true,(122797/250000)⟩⟩,
   .regular ⟨.polynomial 20,[264, 259, 9],⟨areaIndex (2,4,8),true,(37937/125000)⟩⟩, .regular ⟨.polynomial 46,[22, 255, 10],⟨areaIndex (3,4,7),true,(333503/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[3],⟨areaIndex (1,2,5),true,(394499/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,0,2, true⟩,[253, 14, 6, 33, 253],⟨areaIndex (0,2,7),false,(432051/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,3,4, false⟩,[254, 23, 289, 8, 21, 273],⟨areaIndex (3,4,8),true,(1539/12500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[41, 264, 15, 35, 33, 271, 23],⟨areaIndex (3,7,9),true,(12087/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,0,2, true⟩,[39, 260, 16, 291, 256, 2],⟨areaIndex (0,2,8),false,(645317/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,2,3, false⟩,[40, 261, 17, 292, 297, 18],⟨areaIndex (2,3,8),true,(80099/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,3,9, true⟩,[41, 262, 18, 293, 36, 2],⟨areaIndex (3,8,9),true,(41199/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,0,3, false⟩,[258, 3, 290, 12, 258],⟨areaIndex (0,3,7),false,(100159/200000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,3,7),false,(100159/200000)⟩, ⟨areaIndex (3,8,9),true,(41199/250000)⟩, ⟨areaIndex (2,3,8),true,(80099/500000)⟩,
   ⟨areaIndex (0,2,8),false,(645317/1000000)⟩, ⟨areaIndex (3,7,9),true,(12087/62500)⟩, ⟨areaIndex (3,4,8),true,(1539/12500)⟩,
   ⟨areaIndex (0,2,7),false,(432051/1000000)⟩, ⟨areaIndex (1,2,5),true,(394499/1000000)⟩, ⟨areaIndex (3,4,7),true,(333503/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(37937/125000)⟩, ⟨areaIndex (1,3,5),true,(122797/250000)⟩, ⟨areaIndex (1,2,3),true,(394499/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,3), 8,0,9, true⟩,[259, 1, 12, 295, 259],⟨areaIndex (0,8,9),false,(529391/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[0, 17, 292, 21, 304, 36, 287],⟨areaIndex (1,2,7),true,(132633/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[255, 10, 276, 23, 302, 20],⟨areaIndex (0,2,7),true,(31021/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[256, 8, 12, 5, 10, 13, 285],⟨areaIndex (1,5,8),true,(281889/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[268, 20],⟨areaIndex (0,3,9),true,(173589/250000)⟩⟩, .regular ⟨.polynomial 26,[2, 25, 274],⟨areaIndex (0,2,8),true,(328999/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[4, 290, 27],⟨areaIndex (1,2,3),true,(394523/1000000)⟩⟩, .regular ⟨.polynomial 28,[5, 288, 276],⟨areaIndex (1,2,8),true,(318633/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[291, 30, 13],⟨areaIndex (1,3,4),true,(483611/1000000)⟩⟩, .regular ⟨.polynomial 29,[312, 4, 24, 32, 269],⟨areaIndex (0,1,9),true,(117773/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[3, 36, 17, 289, 237],⟨areaIndex (1,2,4),true,(353497/1000000)⟩⟩, .regular ⟨.polynomial 32,[38, 13, 306, 290, 271],⟨areaIndex (3,4,8),true,(123129/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(123129/1000000)⟩, ⟨areaIndex (1,2,4),true,(353497/1000000)⟩, ⟨areaIndex (0,1,9),true,(117773/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(483611/1000000)⟩, ⟨areaIndex (1,2,8),true,(318633/1000000)⟩, ⟨areaIndex (1,2,3),true,(394523/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(328999/1000000)⟩, ⟨areaIndex (0,3,9),true,(173589/250000)⟩, ⟨areaIndex (1,5,8),true,(281889/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(31021/250000)⟩, ⟨areaIndex (1,2,7),true,(132633/1000000)⟩, ⟨areaIndex (0,8,9),false,(529391/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 49,[36, 14, 307, 290, 272],⟨areaIndex (3,5,8),true,(23717/200000)⟩⟩, .regular ⟨.polynomial 7,[313, 277, 308, 34, 13],⟨areaIndex (2,3,8),true,(80121/500000)⟩⟩,
   .regular ⟨.polynomial 9,[309, 18, 9, 278, 14],⟨areaIndex (3,8,9),true,(164859/1000000)⟩⟩, .regular ⟨.polynomial 33,[33, 281, 308, 294, 240],⟨areaIndex (0,3,4),true,(288089/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[5, 282, 298, 295, 272],⟨areaIndex (2,4,5),true,(118749/1000000)⟩⟩, .regular ⟨.polynomial 50,[318, 295, 41, 24, 272],⟨areaIndex (0,2,5),true,(169759/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[0, 284, 311, 296, 243],⟨areaIndex (0,3,5),true,(131257/500000)⟩⟩, .regular ⟨.polynomial 37,[9, 295, 14, 305, 273],⟨areaIndex (0,2,9),true,(53641/500000)⟩⟩,
   .regular ⟨.polynomial 38,[9, 315, 29, 35, 12, 4, 280],⟨areaIndex (1,4,8),true,(268699/1000000)⟩⟩, .regular ⟨.polynomial 12,[285, 1, 290, 16, 7, 312, 20],⟨areaIndex (2,3,7),true,(10561/62500)⟩⟩,
   .regular ⟨.polynomial 39,[19, 305, 291, 37, 16, 306, 280],⟨areaIndex (0,7,8),true,(11231/100000)⟩⟩, .regular ⟨.polynomial 13,[297, 306, 292, 14, 32, 307, 281],⟨areaIndex (4,7,8),true,(117939/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(117939/1000000)⟩, ⟨areaIndex (0,7,8),true,(11231/100000)⟩, ⟨areaIndex (2,3,7),true,(10561/62500)⟩,
   ⟨areaIndex (1,4,8),true,(268699/1000000)⟩, ⟨areaIndex (0,2,9),true,(53641/500000)⟩, ⟨areaIndex (0,3,5),true,(131257/500000)⟩,
   ⟨areaIndex (0,2,5),true,(169759/1000000)⟩, ⟨areaIndex (2,4,5),true,(118749/1000000)⟩, ⟨areaIndex (0,3,4),true,(288089/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(164859/1000000)⟩, ⟨areaIndex (2,3,8),true,(80121/500000)⟩, ⟨areaIndex (3,5,8),true,(23717/200000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 40,[324, 306, 303, 325, 8, 31, 279],⟨areaIndex (0,2,4),true,(3969/15625)⟩⟩, .regular ⟨.polynomial 41,[40, 34, 308, 0, 320, 14, 278],⟨areaIndex (0,1,8),true,(40047/200000)⟩⟩,
   .regular ⟨.polynomial 42,[302, 3, 21, 295, 6, 290, 286],⟨areaIndex (7,8,9),true,(94561/1000000)⟩⟩, .regular ⟨.polynomial 16,[1, 322, 310],⟨areaIndex (0,1,3),true,(77247/200000)⟩⟩,
   .regular ⟨.polynomial 43,[25, 5, 297],⟨areaIndex (0,2,8),true,(164697/500000)⟩⟩, .regular ⟨.polynomial 44,[324, 6, 293],⟨areaIndex (0,3,7),true,(29831/100000)⟩⟩,
   .regular ⟨.polynomial 45,[7, 321, 3],⟨areaIndex (0,8,9),true,(299871/1000000)⟩⟩, .regular ⟨.polynomial 19,[29, 315, 9],⟨areaIndex (1,2,3),true,(394609/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[315, 28, 19],⟨areaIndex (1,3,5),true,(246737/500000)⟩⟩, .regular ⟨.polynomial 20,[307, 302, 9],⟨areaIndex (2,4,8),true,(303939/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[22, 298, 10],⟨areaIndex (3,4,7),true,(83517/250000)⟩⟩, .regular ⟨.polynomial 22,[3],⟨areaIndex (1,2,5),true,(394609/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(394609/1000000)⟩, ⟨areaIndex (3,4,7),true,(83517/250000)⟩, ⟨areaIndex (2,4,8),true,(303939/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(246737/500000)⟩, ⟨areaIndex (1,2,3),true,(394609/1000000)⟩, ⟨areaIndex (0,8,9),true,(299871/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(29831/100000)⟩, ⟨areaIndex (0,2,8),true,(164697/500000)⟩, ⟨areaIndex (0,1,3),true,(77247/200000)⟩,
   ⟨areaIndex (7,8,9),true,(94561/1000000)⟩, ⟨areaIndex (0,1,8),true,(40047/200000)⟩, ⟨areaIndex (0,2,4),true,(3969/15625)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 7,0,2, true⟩,[296, 14, 6, 33, 296],⟨areaIndex (0,2,7),false,(43157/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,3,4, false⟩,[297, 23, 332, 8, 21, 316],⟨areaIndex (3,4,8),true,(123163/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[41, 307, 15, 35, 33, 314, 23],⟨areaIndex (3,7,9),true,(193481/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,0,2, true⟩,[39, 303, 16, 334, 299, 2],⟨areaIndex (0,2,8),false,(645157/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,2,3, false⟩,[40, 304, 17, 335, 340, 18],⟨areaIndex (2,3,8),true,(80129/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,3,9, true⟩,[41, 305, 18, 336, 36, 2],⟨areaIndex (3,8,9),true,(1319/8000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,0,3, false⟩,[301, 3, 333, 12, 301],⟨areaIndex (0,3,7),false,(250353/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,0,9, true⟩,[302, 1, 12, 338, 302],⟨areaIndex (0,8,9),false,(16541/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[0, 17, 335, 21, 347, 36, 330],⟨areaIndex (1,2,7),true,(132643/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[298, 10, 319, 23, 345, 20],⟨areaIndex (0,2,7),true,(124131/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[299, 8, 12, 5, 10, 13, 328],⟨areaIndex (1,5,8),true,(282919/1000000)⟩⟩, .regular ⟨.polynomial 53,[311, 20],⟨areaIndex (0,3,9),true,(694411/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(694411/1000000)⟩, ⟨areaIndex (1,5,8),true,(282919/1000000)⟩, ⟨areaIndex (0,2,7),true,(124131/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(132643/1000000)⟩, ⟨areaIndex (0,8,9),false,(16541/31250)⟩, ⟨areaIndex (0,3,7),false,(250353/500000)⟩,
   ⟨areaIndex (3,8,9),true,(1319/8000)⟩, ⟨areaIndex (2,3,8),true,(80129/500000)⟩, ⟨areaIndex (0,2,8),false,(645157/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(193481/1000000)⟩, ⟨areaIndex (3,4,8),true,(123163/1000000)⟩, ⟨areaIndex (0,2,7),false,(43157/100000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 26,[2, 25, 317],⟨areaIndex (0,2,8),true,(329441/1000000)⟩⟩, .regular ⟨.polynomial 27,[4, 333, 27],⟨areaIndex (1,2,3),true,(394619/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[5, 331, 319],⟨areaIndex (1,2,8),true,(318643/1000000)⟩⟩, .regular ⟨.polynomial 47,[334, 30, 13],⟨areaIndex (1,3,4),true,(242431/500000)⟩⟩,
   .regular ⟨.polynomial 29,[355, 4, 24, 32, 312],⟨areaIndex (0,1,9),true,(23589/200000)⟩⟩, .regular ⟨.polynomial 30,[3, 36, 17, 332, 280],⟨areaIndex (1,2,4),true,(88401/250000)⟩⟩,
   .regular ⟨.polynomial 32,[38, 13, 349, 333, 314],⟨areaIndex (3,4,8),true,(3849/31250)⟩⟩, .regular ⟨.polynomial 49,[36, 14, 350, 333, 315],⟨areaIndex (3,5,8),true,(7413/62500)⟩⟩,
   .regular ⟨.polynomial 7,[356, 320, 351, 34, 13],⟨areaIndex (2,3,8),true,(160287/1000000)⟩⟩, .regular ⟨.polynomial 9,[352, 18, 9, 321, 14],⟨areaIndex (3,8,9),true,(32983/200000)⟩⟩,
   .regular ⟨.polynomial 33,[33, 324, 351, 337, 283],⟨areaIndex (0,3,4),true,(144061/500000)⟩⟩, .regular ⟨.polynomial 34,[5, 325, 341, 338, 315],⟨areaIndex (2,4,5),true,(2969/25000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(2969/25000)⟩, ⟨areaIndex (0,3,4),true,(144061/500000)⟩, ⟨areaIndex (3,8,9),true,(32983/200000)⟩,
   ⟨areaIndex (2,3,8),true,(160287/1000000)⟩, ⟨areaIndex (3,5,8),true,(7413/62500)⟩, ⟨areaIndex (3,4,8),true,(3849/31250)⟩,
   ⟨areaIndex (1,2,4),true,(88401/250000)⟩, ⟨areaIndex (0,1,9),true,(23589/200000)⟩, ⟨areaIndex (1,3,4),true,(242431/500000)⟩,
   ⟨areaIndex (1,2,8),true,(318643/1000000)⟩, ⟨areaIndex (1,2,3),true,(394619/1000000)⟩, ⟨areaIndex (0,2,8),true,(329441/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 50,[361, 338, 41, 24, 315],⟨areaIndex (0,2,5),true,(849/5000)⟩⟩, .regular ⟨.polynomial 36,[0, 327, 354, 339, 286],⟨areaIndex (0,3,5),true,(262527/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[9, 338, 14, 348, 316],⟨areaIndex (0,2,9),true,(107311/1000000)⟩⟩, .regular ⟨.polynomial 38,[9, 358, 29, 35, 12, 4, 323],⟨areaIndex (1,4,8),true,(134663/500000)⟩⟩,
   .regular ⟨.polynomial 12,[328, 1, 333, 16, 7, 355, 20],⟨areaIndex (2,3,7),true,(2641/15625)⟩⟩, .regular ⟨.polynomial 39,[19, 348, 334, 37, 16, 349, 323],⟨areaIndex (0,7,8),true,(56269/500000)⟩⟩,
   .regular ⟨.polynomial 13,[340, 349, 335, 14, 32, 350, 324],⟨areaIndex (4,7,8),true,(59083/500000)⟩⟩, .regular ⟨.polynomial 40,[367, 349, 346, 368, 8, 31, 322],⟨areaIndex (0,2,4),true,(254061/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[40, 34, 351, 0, 363, 14, 321],⟨areaIndex (0,1,8),true,(1607/8000)⟩⟩, .regular ⟨.polynomial 42,[345, 3, 21, 338, 6, 333, 329],⟨areaIndex (7,8,9),true,(94593/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[1, 365, 353],⟨areaIndex (0,1,3),true,(619/1600)⟩⟩, .regular ⟨.polynomial 43,[25, 5, 340],⟨areaIndex (0,2,8),true,(329669/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(329669/1000000)⟩, ⟨areaIndex (0,1,3),true,(619/1600)⟩, ⟨areaIndex (7,8,9),true,(94593/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(1607/8000)⟩, ⟨areaIndex (0,2,4),true,(254061/1000000)⟩, ⟨areaIndex (4,7,8),true,(59083/500000)⟩,
   ⟨areaIndex (0,7,8),true,(56269/500000)⟩, ⟨areaIndex (2,3,7),true,(2641/15625)⟩, ⟨areaIndex (1,4,8),true,(134663/500000)⟩,
   ⟨areaIndex (0,2,9),true,(107311/1000000)⟩, ⟨areaIndex (0,3,5),true,(262527/1000000)⟩, ⟨areaIndex (0,2,5),true,(849/5000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 44,[367, 6, 336],⟨areaIndex (0,3,7),true,(149269/500000)⟩⟩, .regular ⟨.polynomial 45,[7, 364, 3],⟨areaIndex (0,8,9),true,(300131/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[29, 358, 9],⟨areaIndex (1,2,3),true,(394667/1000000)⟩⟩, .regular ⟨.polynomial 52,[358, 28, 19],⟨areaIndex (1,3,5),true,(494527/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[350, 345, 9],⟨areaIndex (2,4,8),true,(152083/500000)⟩⟩, .regular ⟨.polynomial 46,[22, 341, 10],⟨areaIndex (3,4,7),true,(167167/500000)⟩⟩,
   .regular ⟨.polynomial 22,[3],⟨areaIndex (1,2,5),true,(394667/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,0,2, true⟩,[339, 14, 6, 33, 339],⟨areaIndex (0,2,7),false,(215647/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,3,4, false⟩,[340, 23, 375, 8, 21, 359],⟨areaIndex (3,4,8),true,(123183/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[41, 350, 15, 35, 33, 357, 23],⟨areaIndex (3,7,9),true,(19353/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,0,2, true⟩,[39, 346, 16, 377, 342, 2],⟨areaIndex (0,2,8),false,(645061/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,2,3, false⟩,[40, 347, 17, 378, 383, 18],⟨areaIndex (2,3,8),true,(20037/125000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(20037/125000)⟩, ⟨areaIndex (0,2,8),false,(645061/1000000)⟩, ⟨areaIndex (3,7,9),true,(19353/100000)⟩,
   ⟨areaIndex (3,4,8),true,(123183/1000000)⟩, ⟨areaIndex (0,2,7),false,(215647/500000)⟩, ⟨areaIndex (1,2,5),true,(394667/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(167167/500000)⟩, ⟨areaIndex (2,4,8),true,(152083/500000)⟩, ⟨areaIndex (1,3,5),true,(494527/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(394667/1000000)⟩, ⟨areaIndex (0,8,9),true,(300131/1000000)⟩, ⟨areaIndex (0,3,7),true,(149269/500000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,3), 8,3,9, true⟩,[41, 348, 18, 379, 36, 2],⟨areaIndex (3,8,9),true,(41231/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,0,3, false⟩,[344, 3, 376, 12, 344],⟨areaIndex (0,3,7),false,(500657/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,0,9, true⟩,[345, 1, 12, 381, 345],⟨areaIndex (0,8,9),false,(529263/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[0, 17, 378, 21, 390, 36, 373],⟨areaIndex (1,2,7),true,(132649/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[341, 10, 362, 23, 388, 20],⟨areaIndex (0,2,7),true,(62077/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[342, 8, 12, 5, 10, 13, 371],⟨areaIndex (1,5,8),true,(56681/200000)⟩⟩,
   .regular ⟨.polynomial 53,[354, 20],⟨areaIndex (0,3,9),true,(694443/1000000)⟩⟩, .regular ⟨.polynomial 26,[2, 25, 360],⟨areaIndex (0,2,8),true,(82423/250000)⟩⟩,
   .regular ⟨.polynomial 27,[4, 376, 27],⟨areaIndex (1,2,3),true,(394673/1000000)⟩⟩, .regular ⟨.polynomial 28,[5, 374, 362],⟨areaIndex (1,2,8),true,(318649/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[377, 30, 13],⟨areaIndex (1,3,4),true,(485509/1000000)⟩⟩, .regular ⟨.polynomial 29,[398, 4, 24, 32, 355],⟨areaIndex (0,1,9),true,(59019/500000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(59019/500000)⟩, ⟨areaIndex (1,3,4),true,(485509/1000000)⟩, ⟨areaIndex (1,2,8),true,(318649/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(394673/1000000)⟩, ⟨areaIndex (0,2,8),true,(82423/250000)⟩, ⟨areaIndex (0,3,9),true,(694443/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(56681/200000)⟩, ⟨areaIndex (0,2,7),true,(62077/500000)⟩, ⟨areaIndex (1,2,7),true,(132649/1000000)⟩,
   ⟨areaIndex (0,8,9),false,(529263/1000000)⟩, ⟨areaIndex (0,3,7),false,(500657/1000000)⟩, ⟨areaIndex (3,8,9),true,(41231/250000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 30,[3, 36, 17, 375, 323],⟨areaIndex (1,2,4),true,(17683/50000)⟩⟩, .regular ⟨.polynomial 32,[38, 13, 392, 376, 357],⟨areaIndex (3,4,8),true,(61593/500000)⟩⟩,
   .regular ⟨.polynomial 49,[36, 14, 393, 376, 358],⟨areaIndex (3,5,8),true,(59311/500000)⟩⟩, .regular ⟨.polynomial 7,[399, 363, 394, 34, 13],⟨areaIndex (2,3,8),true,(160311/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[395, 18, 9, 364, 14],⟨areaIndex (3,8,9),true,(82473/500000)⟩⟩, .regular ⟨.polynomial 33,[33, 367, 394, 380, 326],⟨areaIndex (0,3,4),true,(36017/125000)⟩⟩,
   .regular ⟨.polynomial 34,[5, 368, 384, 381, 358],⟨areaIndex (2,4,5),true,(59383/500000)⟩⟩, .regular ⟨.polynomial 50,[404, 381, 41, 24, 358],⟨areaIndex (0,2,5),true,(169821/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[0, 370, 397, 382, 329],⟨areaIndex (0,3,5),true,(262533/1000000)⟩⟩, .regular ⟨.polynomial 37,[9, 381, 14, 391, 359],⟨areaIndex (0,2,9),true,(1677/15625)⟩⟩,
   .regular ⟨.polynomial 38,[9, 401, 29, 35, 12, 4, 366],⟨areaIndex (1,4,8),true,(67413/250000)⟩⟩, .regular ⟨.polynomial 12,[371, 1, 376, 16, 7, 398, 20],⟨areaIndex (2,3,7),true,(169053/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(169053/1000000)⟩, ⟨areaIndex (1,4,8),true,(67413/250000)⟩, ⟨areaIndex (0,2,9),true,(1677/15625)⟩,
   ⟨areaIndex (0,3,5),true,(262533/1000000)⟩, ⟨areaIndex (0,2,5),true,(169821/1000000)⟩, ⟨areaIndex (2,4,5),true,(59383/500000)⟩,
   ⟨areaIndex (0,3,4),true,(36017/125000)⟩, ⟨areaIndex (3,8,9),true,(82473/500000)⟩, ⟨areaIndex (2,3,8),true,(160311/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(59311/500000)⟩, ⟨areaIndex (3,4,8),true,(61593/500000)⟩, ⟨areaIndex (1,2,4),true,(17683/50000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 39,[19, 391, 377, 37, 16, 392, 366],⟨areaIndex (0,7,8),true,(112661/1000000)⟩⟩, .regular ⟨.polynomial 13,[383, 392, 378, 14, 32, 393, 367],⟨areaIndex (4,7,8),true,(118283/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[410, 392, 389, 411, 8, 31, 365],⟨areaIndex (0,2,4),true,(254083/1000000)⟩⟩, .regular ⟨.polynomial 41,[40, 34, 394, 0, 406, 14, 364],⟨areaIndex (0,1,8),true,(20121/100000)⟩⟩,
   .regular ⟨.polynomial 42,[388, 3, 21, 381, 6, 376, 372],⟨areaIndex (7,8,9),true,(94611/1000000)⟩⟩, .regular ⟨.polynomial 16,[1, 408, 396],⟨areaIndex (0,1,3),true,(38721/100000)⟩⟩,
   .regular ⟨.polynomial 43,[25, 5, 383],⟨areaIndex (0,2,8),true,(65963/200000)⟩⟩, .regular ⟨.polynomial 44,[410, 6, 379],⟨areaIndex (0,3,7),true,(298661/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[7, 407, 3],⟨areaIndex (0,8,9),true,(18767/62500)⟩⟩, .regular ⟨.polynomial 19,[29, 401, 9],⟨areaIndex (1,2,3),true,(197351/500000)⟩⟩,
   .regular ⟨.polynomial 52,[401, 28, 19],⟨areaIndex (1,3,5),true,(495027/1000000)⟩⟩, .regular ⟨.polynomial 20,[393, 388, 9],⟨areaIndex (2,4,8),true,(304283/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(304283/1000000)⟩, ⟨areaIndex (1,3,5),true,(495027/1000000)⟩, ⟨areaIndex (1,2,3),true,(197351/500000)⟩,
   ⟨areaIndex (0,8,9),true,(18767/62500)⟩, ⟨areaIndex (0,3,7),true,(298661/1000000)⟩, ⟨areaIndex (0,2,8),true,(65963/200000)⟩,
   ⟨areaIndex (0,1,3),true,(38721/100000)⟩, ⟨areaIndex (7,8,9),true,(94611/1000000)⟩, ⟨areaIndex (0,1,8),true,(20121/100000)⟩,
   ⟨areaIndex (0,2,4),true,(254083/1000000)⟩, ⟨areaIndex (4,7,8),true,(118283/1000000)⟩, ⟨areaIndex (0,7,8),true,(112661/1000000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 46,[22, 384, 10],⟨areaIndex (3,4,7),true,(334469/1000000)⟩⟩, .regular ⟨.polynomial 22,[3],⟨areaIndex (1,2,5),true,(197351/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,0,2, true⟩,[382, 14, 6, 33, 382],⟨areaIndex (0,2,7),false,(215571/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[383, 15, 7, 34, 416, 20, 389],⟨areaIndex (4,5,7),true,(101561/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,3,4, false⟩,[384, 24, 419, 9, 22, 403],⟨areaIndex (3,4,8),true,(123193/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[385, 25, 420, 10, 20, 403],⟨areaIndex (3,5,8),true,(118627/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[43, 395, 17, 37, 35, 402, 25],⟨areaIndex (3,7,9),true,(96779/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,0,2, true⟩,[41, 391, 18, 422, 387, 4],⟨areaIndex (0,2,8),false,(645007/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,2,3, false⟩,[42, 392, 19, 423, 428, 20],⟨areaIndex (2,3,8),true,(160317/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,3,9, true⟩,[43, 393, 20, 424, 38, 2],⟨areaIndex (3,8,9),true,(164951/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,0,3, false⟩,[389, 3, 421, 14, 389],⟨areaIndex (0,3,7),false,(500629/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,0,9, true⟩,[390, 1, 14, 426, 390],⟨areaIndex (0,8,9),false,(132309/250000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (0,8,9),false,(132309/250000)⟩, ⟨areaIndex (0,3,7),false,(500629/1000000)⟩, ⟨areaIndex (3,8,9),true,(164951/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(160317/1000000)⟩, ⟨areaIndex (0,2,8),false,(645007/1000000)⟩, ⟨areaIndex (3,7,9),true,(96779/500000)⟩,
   ⟨areaIndex (3,5,8),true,(118627/1000000)⟩, ⟨areaIndex (3,4,8),true,(123193/1000000)⟩, ⟨areaIndex (4,5,7),true,(101561/1000000)⟩,
   ⟨areaIndex (0,2,7),false,(215571/500000)⟩, ⟨areaIndex (1,2,5),true,(197351/500000)⟩, ⟨areaIndex (3,4,7),true,(334469/1000000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[0, 19, 423, 23, 435, 38, 418],⟨areaIndex (1,2,7),true,(33163/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[386, 12, 407, 25, 433, 22],⟨areaIndex (0,2,7),true,(62083/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[387, 9, 14, 5, 12, 15, 416],⟨areaIndex (1,5,8),true,(141821/500000)⟩⟩, .regular ⟨.polynomial 53,[399, 22],⟨areaIndex (0,3,9),true,(694461/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[2, 27, 405],⟨areaIndex (0,2,8),true,(329827/1000000)⟩⟩, .regular ⟨.polynomial 27,[4, 421, 29],⟨areaIndex (1,2,3),true,(78941/200000)⟩⟩,
   .regular ⟨.polynomial 28,[5, 419, 407],⟨areaIndex (1,2,8),true,(79663/250000)⟩⟩, .regular ⟨.polynomial 47,[422, 32, 14],⟨areaIndex (1,3,4),true,(97169/200000)⟩⟩,
   .regular ⟨.polynomial 54,[423, 5, 14],⟨areaIndex (1,3,5),true,(495269/1000000)⟩⟩, .regular ⟨.polynomial 55,[16, 405, 31],⟨areaIndex (3,4,7),true,(83619/250000)⟩⟩,
   .regular ⟨.polynomial 29,[445, 6, 28, 36, 402],⟨areaIndex (0,1,9),true,(118087/1000000)⟩⟩, .regular ⟨.polynomial 30,[5, 40, 21, 422, 370],⟨areaIndex (1,2,4),true,(176847/500000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(176847/500000)⟩, ⟨areaIndex (0,1,9),true,(118087/1000000)⟩, ⟨areaIndex (3,4,7),true,(83619/250000)⟩,
   ⟨areaIndex (1,3,5),true,(495269/1000000)⟩, ⟨areaIndex (1,3,4),true,(97169/200000)⟩, ⟨areaIndex (1,2,8),true,(79663/250000)⟩,
   ⟨areaIndex (1,2,3),true,(78941/200000)⟩, ⟨areaIndex (0,2,8),true,(329827/1000000)⟩, ⟨areaIndex (0,3,9),true,(694461/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(141821/500000)⟩, ⟨areaIndex (0,2,7),true,(62083/500000)⟩, ⟨areaIndex (1,2,7),true,(33163/250000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 32,[42, 15, 439, 423, 404],⟨areaIndex (3,4,8),true,(24639/200000)⟩⟩, .regular ⟨.polynomial 7,[445, 409, 440, 37, 14],⟨areaIndex (2,3,8),true,(80163/500000)⟩⟩,
   .regular ⟨.polynomial 9,[441, 19, 10, 410, 15],⟨areaIndex (3,8,9),true,(41241/250000)⟩⟩, .regular ⟨.polynomial 33,[36, 413, 440, 426, 372],⟨areaIndex (0,3,4),true,(144071/500000)⟩⟩,
   .regular ⟨.polynomial 34,[404, 373, 4, 414, 427],⟨areaIndex (1,4,5),false,(173469/500000)⟩⟩, .regular ⟨.polynomial 50,[450, 427, 44, 27, 404],⟨areaIndex (0,2,5),true,(169833/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[7, 426, 14, 436, 404],⟨areaIndex (0,2,9),true,(107337/1000000)⟩⟩, .regular ⟨.polynomial 38,[7, 446, 31, 37, 12, 3, 411],⟨areaIndex (1,4,8),true,(269823/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[416, 1, 421, 16, 6, 443, 20],⟨areaIndex (2,3,7),true,(169069/1000000)⟩⟩, .regular ⟨.polynomial 39,[19, 436, 422, 39, 16, 437, 411],⟨areaIndex (0,7,8),true,(56363/500000)⟩⟩,
   .regular ⟨.polynomial 13,[428, 437, 423, 14, 34, 438, 412],⟨areaIndex (4,7,8),true,(14793/125000)⟩⟩, .regular ⟨.polynomial 40,[455, 437, 434, 456, 7, 33, 410],⟨areaIndex (0,2,4),true,(15881/62500)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(15881/62500)⟩, ⟨areaIndex (4,7,8),true,(14793/125000)⟩, ⟨areaIndex (0,7,8),true,(56363/500000)⟩,
   ⟨areaIndex (2,3,7),true,(169069/1000000)⟩, ⟨areaIndex (1,4,8),true,(269823/1000000)⟩, ⟨areaIndex (0,2,9),true,(107337/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(169833/1000000)⟩, ⟨areaIndex (1,4,5),false,(173469/500000)⟩, ⟨areaIndex (0,3,4),true,(144071/500000)⟩,
   ⟨areaIndex (3,8,9),true,(41241/250000)⟩, ⟨areaIndex (2,3,8),true,(80163/500000)⟩, ⟨areaIndex (3,4,8),true,(24639/200000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 41,[42, 36, 439, 0, 451, 12, 409],⟨areaIndex (0,1,8),true,(40277/200000)⟩⟩, .regular ⟨.polynomial 56,[19, 33, 16, 431, 35, 15, 384],⟨areaIndex (1,4,7),true,(120267/500000)⟩⟩,
   .regular ⟨.polynomial 42,[434, 4, 22, 427, 7, 422, 418],⟨areaIndex (7,8,9),true,(94621/1000000)⟩⟩, .regular ⟨.polynomial 57,[462, 32, 21, 450, 45, 427, 419],⟨areaIndex (1,7,9),true,(100927/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[3, 455, 443],⟨areaIndex (0,1,3),true,(77477/200000)⟩⟩, .regular ⟨.polynomial 43,[27, 7, 430],⟨areaIndex (0,2,8),true,(82473/250000)⟩⟩,
   .regular ⟨.polynomial 44,[457, 8, 426],⟨areaIndex (0,3,7),true,(149363/500000)⟩⟩, .regular ⟨.polynomial 45,[9, 454, 4],⟨areaIndex (0,8,9),true,(300347/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[31, 448, 11],⟨areaIndex (1,2,3),true,(394721/1000000)⟩⟩, .regular ⟨.polynomial 58,[448, 13, 20],⟨areaIndex (1,3,4),true,(243009/500000)⟩⟩,
   .regular ⟨.polynomial 59,[450, 6, 39],⟨areaIndex (1,3,9),true,(77497/200000)⟩⟩, .regular ⟨.polynomial 20,[441, 436, 12],⟨areaIndex (2,4,8),true,(38043/125000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(38043/125000)⟩, ⟨areaIndex (1,3,9),true,(77497/200000)⟩, ⟨areaIndex (1,3,4),true,(243009/500000)⟩,
   ⟨areaIndex (1,2,3),true,(394721/1000000)⟩, ⟨areaIndex (0,8,9),true,(300347/1000000)⟩, ⟨areaIndex (0,3,7),true,(149363/500000)⟩,
   ⟨areaIndex (0,2,8),true,(82473/250000)⟩, ⟨areaIndex (0,1,3),true,(77477/200000)⟩, ⟨areaIndex (1,7,9),true,(100927/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(94621/1000000)⟩, ⟨areaIndex (1,4,7),true,(120267/500000)⟩, ⟨areaIndex (0,1,8),true,(40277/200000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 46,[23, 432, 13],⟨areaIndex (3,4,7),true,(334539/1000000)⟩⟩, .regular ⟨.polynomial 22,[4],⟨areaIndex (1,2,5),true,(394721/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,3,4, false⟩,[430, 24, 465, 8, 22, 449],⟨areaIndex (3,4,8),true,(123199/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[43, 440, 17, 37, 35, 447, 24],⟨areaIndex (3,7,9),true,(96787/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,2,3, false⟩,[41, 436, 18, 467, 472, 19],⟨areaIndex (2,3,8),true,(160329/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,3,9, true⟩,[42, 437, 19, 468, 37, 1],⟨areaIndex (3,8,9),true,(82483/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,0,9, true⟩,[433, 0, 10, 469, 433],⟨areaIndex (0,8,9),false,(529221/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[0, 16, 466, 21, 478, 36, 461],⟨areaIndex (1,2,7),true,(132653/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[429, 5, 8, 3, 429],⟨areaIndex (2,3,8),false,(438191/1000000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(438191/1000000)⟩, ⟨areaIndex (1,2,7),true,(132653/1000000)⟩, ⟨areaIndex (0,8,9),false,(529221/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(82483/500000)⟩, ⟨areaIndex (2,3,8),true,(160329/1000000)⟩, ⟨areaIndex (3,7,9),true,(96787/500000)⟩,
   ⟨areaIndex (3,4,8),true,(123199/1000000)⟩, ⟨areaIndex (1,2,5),true,(394721/1000000)⟩, ⟨areaIndex (3,4,7),true,(334539/1000000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(77477/200000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,2,3),true,(347/500)⟩, ⟨areaIndex (0,2,5),true,(169833/1000000)⟩, ⟨areaIndex (0,3,4),true,(144071/500000)⟩,
   ⟨areaIndex (0,3,7),true,(149363/500000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(694461/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,8,9),true,(300347/1000000)⟩,
   ⟨areaIndex (1,2,4),false,(48513/62500)⟩, ⟨areaIndex (1,2,5),true,(394721/1000000)⟩, ⟨areaIndex (1,2,7),true,(132653/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(79663/250000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,3,4),true,(243009/500000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(77497/200000)⟩, ⟨areaIndex (1,4,5),false,(173469/500000)⟩,
   ⟨areaIndex (1,4,7),true,(120267/500000)⟩, ⟨areaIndex (1,4,8),true,(269823/1000000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,3,4),true,(347/500)⟩, ⟨areaIndex (2,3,8),false,(438191/1000000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),false,(153/500)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(38043/125000)⟩,
   ⟨areaIndex (2,4,9),true,(279/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (3,4,7),true,(334539/1000000)⟩, ⟨areaIndex (3,4,8),true,(123199/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(96787/500000)⟩, ⟨areaIndex (3,8,9),true,(82483/500000)⟩, ⟨areaIndex (4,7,8),true,(14793/125000)⟩]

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
  have hb33 := replay_sound hs hx hr hb32 steps32_checked
  have hb34 := replay_sound hs hx hr hb33 steps33_checked
  have hb35 := replay_sound hs hx hr hb34 steps34_checked
  have hb36 := replay_sound hs hx hr hb35 steps35_checked
  have hsub : exported.all (state35.contains) = true := by decide +kernel
  intro e he
  exact hb36 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmmmmmStage0
