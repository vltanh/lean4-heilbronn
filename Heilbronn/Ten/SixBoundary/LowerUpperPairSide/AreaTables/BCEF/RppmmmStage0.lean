module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_EF/rppmmm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RppmmmStage0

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
   Bracket.fact (0,3,7) true, Bracket.fact (2,4,7) true, Bracket.fact (2,4,8) false,
   Bracket.fact (3,5,8) false, Bracket.fact (4,8,9) false, Bracket.fact (1,7,9) false,
   Bracket.fact (1,3,7) true, Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true,
   Bracket.fact (0,2,8) true, Bracket.fact (0,8,9) false, Bracket.fact (0,2,7) true,
   Bracket.fact (0,3,8) true, Bracket.fact (4,7,9) true, Bracket.fact (0,7,9) false,
   Bracket.fact (5,8,9) false, Bracket.fact (3,5,7) true]

def seeds : List Endpoint :=
  [⟨areaIndex (3,4,9),false,(347/500)⟩, ⟨areaIndex (3,4,5),false,(584057/1000000)⟩, ⟨areaIndex (2,3,4),false,(865733549/1000000000)⟩,
   ⟨areaIndex (1,4,9),false,(894341/1000000)⟩, ⟨areaIndex (1,3,4),false,(894341/1000000)⟩, ⟨areaIndex (1,2,4),false,(48513/62500)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,4,9),false,(440094394341/500000000000)⟩, ⟨areaIndex (0,3,4),false,(212224997253/250000000000)⟩,
   ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,7),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(279/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(279/1000)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩, ⟨areaIndex (2,8,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,8,9),true,(279/1000)⟩,
   ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,4,9),true,(279/1000)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩,
   ⟨areaIndex (1,3,4),true,(347/500)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(279/1000)⟩,
   ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (0,8,9),true,(279/1000)⟩, ⟨areaIndex (0,4,9),true,(279/1000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(279/1000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(347/500)⟩,
   ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,3),true,(30274035889/125000000000)⟩,
   ⟨areaIndex (0,1,9),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(105659/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(37775002747/250000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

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
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (584057/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (894341/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (440094394341/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (212224997253/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (30274035889/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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

def relation0 : Relation := .fan (0,3,4) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨1,2,3,4,9⟩

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨3,0,1,4,7⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨3,0,2,4,8⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨3,0,2,4,9⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨3,1,2,4,9⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨4,0,1,3,5⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨4,0,3,8,9⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨4,1,3,8,9⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨8,0,3,4,9⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 0 3 1 2 7 8

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 0 3 1 4 7 8

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 2 7 0 3 4 9

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 7 8 0 1 3 4

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .affine (0,3,4,8)

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (0,3,7,8)

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .affine (1,2,7,8)

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .affine (1,3,4,8)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (1,3,7,8)

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .affine (2,3,4,8)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (3,4,8,9)

def clause20 : Clause := [(relation20.index facts false).getD []]

def terms21 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause21 : Clause := [(terms21.index facts).getD []]

theorem clause21_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause21).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms21 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms21,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms22 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms23 : SignedPoly := [((-10137/20000),[]), ((1),[(0,3,4)]), ((-1),[(0,7,8)]), ((-1),[(4,7,8)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 4 0 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation24 : Relation := .fan (0,3,4) 7

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .fan (0,3,5) 7

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .fan (1,2,4) 7

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .fan (1,2,8) 7

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .fan (1,4,9) 7

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .fan (1,8,9) 7

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .fan (2,3,4) 8

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .fan (2,4,5) 7

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .fan (3,4,9) 8

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .plucker ⟨4,0,3,7,8⟩

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .plucker ⟨8,1,3,4,9⟩

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .six 1 8 0 2 3 7

def clause35 : Clause := [(relation35.index facts true).getD []]

def terms36 : SignedPoly := [((1),[(1,2,8),(1,3,8)]), ((-1023/1000),[(1,2,8)]), ((1023/1000),[(1,2,3)])]

def clause36 : Clause := [(terms36.index facts).getD []]

theorem clause36_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause36).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms36 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 2) (c := 9) (d := 3) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms36,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation37 : Relation := .plucker ⟨2,1,3,4,9⟩

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .six 2 7 1 3 4 9

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .plucker ⟨4,1,2,3,8⟩

def clause39 : Clause := [(relation39.index facts true).getD []]

def terms40 : SignedPoly := [((1),[(3,4,9),(3,4,7)]), ((-1023/1000),[(3,4,9)]), ((1023/1000),[(3,7,9)])]

def clause40 : Clause := [(terms40.index facts).getD []]

theorem clause40_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause40).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms40 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 9) (c := 2) (d := 7) (e := 4) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms40,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   clause21_holds S hs,
   clause22_holds S hs,
   clause23_holds S hs,
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   clause36_holds S hs,
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   clause40_holds S hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[8, 39, 17],⟨areaIndex (0,3,8),false,(6629/10000)⟩⟩, .regular ⟨.polynomial 0,[9, 42, 18],⟨areaIndex (0,4,8),false,(4769/10000)⟩⟩,
   .regular ⟨.polynomial 1,[38, 34, 36, 35, 5],⟨areaIndex (1,2,3),true,(101179/1000000)⟩⟩, .regular ⟨.polynomial 2,[54, 21, 45, 36, 11],⟨areaIndex (1,3,7),true,(12569/100000)⟩⟩,
   .regular ⟨.polynomial 3,[51, 21, 45, 32, 12],⟨areaIndex (2,3,8),true,(118229/1000000)⟩⟩, .regular ⟨.polynomial 4,[52, 21, 49, 32, 7],⟨areaIndex (0,3,9),true,(152603/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[3, 22, 39, 33, 8],⟨areaIndex (1,3,9),true,(53579/500000)⟩⟩, .regular ⟨.polynomial 6,[57, 26, 47, 40, 15],⟨areaIndex (1,4,5),true,(27689/250000)⟩⟩,
   .regular ⟨.polynomial 7,[52, 17, 46, 25, 8],⟨areaIndex (0,4,8),true,(130387/1000000)⟩⟩, .regular ⟨.polynomial 8,[42, 18, 40, 26, 9],⟨areaIndex (1,4,8),true,(130387/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[51, 19, 47, 27, 8],⟨areaIndex (3,8,9),true,(21763/200000)⟩⟩, .regular ⟨.polynomial 10,[33, 62, 41, 58, 46, 53, 10],⟨areaIndex (1,2,7),true,(94317/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(94317/1000000)⟩, ⟨areaIndex (3,8,9),true,(21763/200000)⟩, ⟨areaIndex (1,4,8),true,(130387/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(130387/1000000)⟩, ⟨areaIndex (1,4,5),true,(27689/250000)⟩, ⟨areaIndex (1,3,9),true,(53579/500000)⟩,
   ⟨areaIndex (0,3,9),true,(152603/1000000)⟩, ⟨areaIndex (2,3,8),true,(118229/1000000)⟩, ⟨areaIndex (1,3,7),true,(12569/100000)⟩,
   ⟨areaIndex (1,2,3),true,(101179/1000000)⟩, ⟨areaIndex (0,4,8),false,(4769/10000)⟩, ⟨areaIndex (0,3,8),false,(6629/10000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[23, 63, 42, 56, 2, 54, 11],⟨areaIndex (1,4,7),true,(136853/1000000)⟩⟩, .regular ⟨.polynomial 12,[57, 34, 29, 59, 7, 38, 20],⟨areaIndex (2,3,7),true,(11893/100000)⟩⟩,
   .regular ⟨.polynomial 13,[65, 25, 58, 44, 64, 27, 18],⟨areaIndex (0,7,8),true,(49433/500000)⟩⟩, .regular ⟨.polynomial 14,[23, 6, 32],⟨areaIndex (0,3,8),false,(625513/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[58, 1, 29],⟨areaIndex (0,3,8),true,(142433/500000)⟩⟩, .regular ⟨.polynomial 16,[5, 47, 39],⟨areaIndex (1,2,8),true,(280317/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[22, 8, 35],⟨areaIndex (1,3,8),false,(335477/500000)⟩⟩, .regular ⟨.polynomial 18,[15, 49, 32],⟨areaIndex (1,3,8),true,(31169/100000)⟩⟩,
   .regular ⟨.polynomial 19,[15, 44, 37],⟨areaIndex (2,3,4),true,(304229/1000000)⟩⟩, .regular ⟨.polynomial 20,[38, 10, 30],⟨areaIndex (3,4,9),true,(58963/200000)⟩⟩,
   .regular ⟨.polynomial 21,[41],⟨areaIndex (2,3,5),false,(721/1000)⟩⟩, .regular ⟨.polynomial 22,[49],⟨areaIndex (2,3,4),false,(721/1000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(721/1000)⟩, ⟨areaIndex (2,3,5),false,(721/1000)⟩, ⟨areaIndex (3,4,9),true,(58963/200000)⟩,
   ⟨areaIndex (2,3,4),true,(304229/1000000)⟩, ⟨areaIndex (1,3,8),true,(31169/100000)⟩, ⟨areaIndex (1,3,8),false,(335477/500000)⟩,
   ⟨areaIndex (1,2,8),true,(280317/1000000)⟩, ⟨areaIndex (0,3,8),true,(142433/500000)⟩, ⟨areaIndex (0,3,8),false,(625513/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(49433/500000)⟩, ⟨areaIndex (2,3,7),true,(11893/100000)⟩, ⟨areaIndex (1,4,7),true,(136853/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,1,4, false⟩,[32, 41, 15, 7, 74, 28],⟨areaIndex (1,4,8),false,(484673/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,3, false⟩,[33, 42, 16, 8, 72, 4],⟨areaIndex (2,3,8),true,(128623/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,3,9, true⟩,[34, 43, 17, 9, 20, 4],⟨areaIndex (3,8,9),true,(115649/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,1,2, false⟩,[11, 40, 12, 69, 79, 24, 9],⟨areaIndex (1,2,7),true,(61071/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,1,9, false⟩,[12, 41, 13, 70, 76, 21, 57],⟨areaIndex (1,7,9),true,(122891/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,4,5, false⟩,[13, 42, 14, 71, 69, 48, 41],⟨areaIndex (4,5,7),true,(61199/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,8,9, true⟩,[35, 55, 17, 2, 59, 50, 39],⟨areaIndex (7,8,9),true,(23057/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[35, 48, 21, 11, 80, 74, 71],⟨areaIndex (0,5,8),true,(120117/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,4, true⟩,[13, 45, 62, 28, 82, 76, 23],⟨areaIndex (0,4,7),true,(1199/6250)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[14, 46, 63, 29, 82, 76, 1],⟨areaIndex (0,5,7),true,(123861/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,3, true⟩,[10, 51, 58, 8, 81, 42],⟨areaIndex (0,3,8),false,(299333/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[11, 52, 59, 9, 41, 40],⟨areaIndex (1,2,8),false,(166371/250000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,2,8),false,(166371/250000)⟩, ⟨areaIndex (0,3,8),false,(299333/500000)⟩, ⟨areaIndex (0,5,7),true,(123861/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(1199/6250)⟩, ⟨areaIndex (0,5,8),true,(120117/1000000)⟩, ⟨areaIndex (7,8,9),true,(23057/200000)⟩,
   ⟨areaIndex (4,5,7),true,(61199/500000)⟩, ⟨areaIndex (1,7,9),true,(122891/1000000)⟩, ⟨areaIndex (1,2,7),true,(61071/500000)⟩,
   ⟨areaIndex (3,8,9),true,(115649/1000000)⟩, ⟨areaIndex (2,3,8),true,(128623/1000000)⟩, ⟨areaIndex (1,4,8),false,(484673/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[13, 51, 59, 22, 88, 87, 85],⟨areaIndex (0,1,7),true,(50247/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[14, 52, 60, 23, 13, 38],⟨areaIndex (3,4,7),false,(151353/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,1, false⟩,[0, 49, 51, 55, 89, 88, 1],⟨areaIndex (0,1,8),true,(109061/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,1,3, true⟩,[39, 48, 12, 56, 43, 32],⟨areaIndex (1,3,8),false,(20009/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[40, 49, 13, 57, 26, 65, 61],⟨areaIndex (2,7,8),true,(48237/500000)⟩⟩, .regular ⟨.polynomial 23,[26, 52],⟨areaIndex (0,3,4),true,(174679/250000)⟩⟩,
   .regular ⟨.polynomial 24,[50, 84, 9],⟨areaIndex (3,4,7),false,(28203/50000)⟩⟩, .regular ⟨.polynomial 25,[85, 9, 58],⟨areaIndex (0,3,5),true,(309861/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[16, 31, 69],⟨areaIndex (1,2,4),true,(70399/200000)⟩⟩, .regular ⟨.polynomial 27,[17, 75, 4],⟨areaIndex (1,2,8),true,(4869/15625)⟩⟩,
   .regular ⟨.polynomial 28,[33, 17, 56],⟨areaIndex (1,4,9),true,(44093/125000)⟩⟩, .regular ⟨.polynomial 29,[77, 18, 16],⟨areaIndex (1,8,9),true,(41397/125000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(41397/125000)⟩, ⟨areaIndex (1,4,9),true,(44093/125000)⟩, ⟨areaIndex (1,2,8),true,(4869/15625)⟩,
   ⟨areaIndex (1,2,4),true,(70399/200000)⟩, ⟨areaIndex (0,3,5),true,(309861/1000000)⟩, ⟨areaIndex (3,4,7),false,(28203/50000)⟩,
   ⟨areaIndex (0,3,4),true,(174679/250000)⟩, ⟨areaIndex (2,7,8),true,(48237/500000)⟩, ⟨areaIndex (1,3,8),false,(20009/31250)⟩,
   ⟨areaIndex (0,1,8),true,(109061/1000000)⟩, ⟨areaIndex (3,4,7),false,(151353/250000)⟩, ⟨areaIndex (0,1,7),true,(50247/500000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 30,[22, 72, 65],⟨areaIndex (2,3,4),true,(314623/1000000)⟩⟩, .regular ⟨.polynomial 31,[74, 72, 19],⟨areaIndex (2,4,5),true,(154199/500000)⟩⟩,
   .regular ⟨.polynomial 32,[67, 23, 59],⟨areaIndex (3,4,9),true,(301649/1000000)⟩⟩, .regular ⟨.polynomial 1,[6, 44, 85, 84, 54],⟨areaIndex (1,2,3),true,(57171/500000)⟩⟩,
   .regular ⟨.polynomial 3,[99, 69, 35, 3, 60],⟨areaIndex (2,3,8),true,(132111/1000000)⟩⟩, .regular ⟨.polynomial 4,[100, 2, 11, 80, 29],⟨areaIndex (0,3,9),true,(191453/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[2, 3, 87, 81, 30],⟨areaIndex (1,3,9),true,(27471/200000)⟩⟩, .regular ⟨.polynomial 33,[13, 66, 22, 72, 12],⟨areaIndex (0,4,8),true,(146831/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[89, 65, 9, 73, 56],⟨areaIndex (1,4,8),true,(140269/1000000)⟩⟩, .regular ⟨.polynomial 34,[37, 66, 9, 74, 32],⟨areaIndex (3,8,9),true,(61677/500000)⟩⟩,
   .regular ⟨.polynomial 11,[69, 109, 88, 16, 1, 100, 23],⟨areaIndex (1,4,7),true,(30761/200000)⟩⟩, .regular ⟨.polynomial 35,[106, 89, 45, 20, 101, 13, 19],⟨areaIndex (0,2,7),true,(12587/125000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(12587/125000)⟩, ⟨areaIndex (1,4,7),true,(30761/200000)⟩, ⟨areaIndex (3,8,9),true,(61677/500000)⟩,
   ⟨areaIndex (1,4,8),true,(140269/1000000)⟩, ⟨areaIndex (0,4,8),true,(146831/1000000)⟩, ⟨areaIndex (1,3,9),true,(27471/200000)⟩,
   ⟨areaIndex (0,3,9),true,(191453/1000000)⟩, ⟨areaIndex (2,3,8),true,(132111/1000000)⟩, ⟨areaIndex (1,2,3),true,(57171/500000)⟩,
   ⟨areaIndex (3,4,9),true,(301649/1000000)⟩, ⟨areaIndex (2,4,5),true,(154199/500000)⟩, ⟨areaIndex (2,3,4),true,(314623/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 12,[18, 81, 9, 0, 6, 85, 67],⟨areaIndex (2,3,7),true,(128563/1000000)⟩⟩, .regular ⟨.polynomial 13,[112, 72, 19, 91, 111, 74, 65],⟨areaIndex (0,7,8),true,(99357/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[104, 0, 75],⟨areaIndex (0,3,8),true,(285357/1000000)⟩⟩, .regular ⟨.polynomial 19,[10, 87, 80],⟨areaIndex (2,3,4),true,(318111/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[81, 6, 73],⟨areaIndex (3,4,9),true,(154677/500000)⟩⟩, .support 36 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [19, 25] ⟨areaIndex (1,2,3),true,(116577/1000000)⟩,
   .regular ⟨.polynomial 22,[16],⟨areaIndex (2,3,4),false,(345801/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,4, false⟩,[75, 84, 11, 4, 117, 71],⟨areaIndex (1,4,8),false,(121039/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,2,3, false⟩,[76, 85, 12, 5, 115, 4],⟨areaIndex (2,3,8),true,(26693/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,3,9, true⟩,[77, 86, 13, 6, 15, 4],⟨areaIndex (3,8,9),true,(124963/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,1,2, false⟩,[35, 83, 8, 112, 122, 4, 24],⟨areaIndex (1,2,7),true,(130873/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,1,9, false⟩,[36, 84, 9, 113, 119, 16, 23],⟨areaIndex (1,7,9),true,(1717/12500)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(1717/12500)⟩, ⟨areaIndex (1,2,7),true,(130873/1000000)⟩, ⟨areaIndex (3,8,9),true,(124963/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(26693/200000)⟩, ⟨areaIndex (1,4,8),false,(121039/250000)⟩, ⟨areaIndex (2,3,4),false,(345801/500000)⟩,
   ⟨areaIndex (1,2,3),true,(116577/1000000)⟩, ⟨areaIndex (3,4,9),true,(154677/500000)⟩, ⟨areaIndex (2,3,4),true,(318111/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(285357/1000000)⟩, ⟨areaIndex (0,7,8),true,(99357/1000000)⟩, ⟨areaIndex (2,3,7),true,(128563/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,4), 7,8,9, true⟩,[77, 97, 13, 1, 24, 92, 81],⟨areaIndex (7,8,9),true,(1899/15625)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[37, 32, 103, 2, 65, 23, 85],⟨areaIndex (4,5,7),true,(5027/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[78, 91, 17, 54, 123, 30, 114],⟨areaIndex (0,5,8),true,(31753/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,4, true⟩,[35, 88, 105, 71, 125, 33, 19],⟨areaIndex (0,4,7),true,(4997/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[36, 89, 106, 72, 125, 32, 1],⟨areaIndex (0,5,7),true,(5247/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,3, true⟩,[10, 94, 101, 8, 124, 85],⟨areaIndex (0,3,8),false,(588029/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[11, 95, 102, 9, 84, 83],⟨areaIndex (1,2,8),false,(660777/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[36, 90, 92, 96, 35, 119, 2],⟨areaIndex (0,5,8),true,(135049/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,1,3, true⟩,[80, 89, 10, 97, 84, 25],⟨areaIndex (1,3,8),false,(636241/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[81, 90, 11, 98, 20, 106, 102],⟨areaIndex (2,7,8),true,(19553/200000)⟩⟩,
   .regular ⟨.polynomial 23,[20, 93],⟨areaIndex (0,3,4),true,(699207/1000000)⟩⟩, .regular ⟨.polynomial 24,[91, 125, 7],⟨areaIndex (3,4,7),false,(27801/50000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(27801/50000)⟩, ⟨areaIndex (0,3,4),true,(699207/1000000)⟩, ⟨areaIndex (2,7,8),true,(19553/200000)⟩,
   ⟨areaIndex (1,3,8),false,(636241/1000000)⟩, ⟨areaIndex (0,5,8),true,(135049/1000000)⟩, ⟨areaIndex (1,2,8),false,(660777/1000000)⟩,
   ⟨areaIndex (0,3,8),false,(588029/1000000)⟩, ⟨areaIndex (0,5,7),true,(5247/40000)⟩, ⟨areaIndex (0,4,7),true,(4997/25000)⟩,
   ⟨areaIndex (0,5,8),true,(31753/250000)⟩, ⟨areaIndex (4,5,7),true,(5027/40000)⟩, ⟨areaIndex (7,8,9),true,(1899/15625)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 25,[126, 7, 99],⟨areaIndex (0,3,5),true,(12687/40000)⟩⟩, .regular ⟨.polynomial 26,[14, 26, 110],⟨areaIndex (1,2,4),true,(188839/500000)⟩⟩,
   .regular ⟨.polynomial 27,[15, 116, 4],⟨areaIndex (1,2,8),true,(160819/500000)⟩⟩, .regular ⟨.polynomial 28,[28, 15, 97],⟨areaIndex (1,4,9),true,(76833/200000)⟩⟩,
   .regular ⟨.polynomial 29,[118, 16, 15],⟨areaIndex (1,8,9),true,(43987/125000)⟩⟩, .regular ⟨.polynomial 30,[20, 113, 106],⟨areaIndex (2,3,4),true,(63893/200000)⟩⟩,
   .regular ⟨.polynomial 31,[115, 113, 16],⟨areaIndex (2,4,5),true,(12467/40000)⟩⟩, .regular ⟨.polynomial 32,[108, 21, 100],⟨areaIndex (3,4,9),true,(310963/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[6, 37, 126, 125, 95],⟨areaIndex (1,2,3),true,(130171/1000000)⟩⟩, .regular ⟨.polynomial 37,[7, 120, 127, 3, 99],⟨areaIndex (2,4,9),true,(93421/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[141, 111, 31, 4, 102],⟨areaIndex (2,3,8),true,(837/6250)⟩⟩, .regular ⟨.polynomial 4,[142, 3, 12, 122, 28],⟨areaIndex (0,3,9),true,(101459/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(101459/500000)⟩, ⟨areaIndex (2,3,8),true,(837/6250)⟩, ⟨areaIndex (2,4,9),true,(93421/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(130171/1000000)⟩, ⟨areaIndex (3,4,9),true,(310963/1000000)⟩, ⟨areaIndex (2,4,5),true,(12467/40000)⟩,
   ⟨areaIndex (2,3,4),true,(63893/200000)⟩, ⟨areaIndex (1,8,9),true,(43987/125000)⟩, ⟨areaIndex (1,4,9),true,(76833/200000)⟩,
   ⟨areaIndex (1,2,8),true,(160819/500000)⟩, ⟨areaIndex (1,2,4),true,(188839/500000)⟩, ⟨areaIndex (0,3,5),true,(12687/40000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 5,[3, 4, 129, 123, 29],⟨areaIndex (1,3,9),true,(3037/20000)⟩⟩, .regular ⟨.polynomial 33,[14, 108, 21, 114, 13],⟨areaIndex (0,4,8),true,(150381/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[131, 107, 10, 115, 98],⟨areaIndex (1,4,8),true,(903/6250)⟩⟩, .regular ⟨.polynomial 34,[79, 108, 10, 116, 31],⟨areaIndex (3,8,9),true,(63733/500000)⟩⟩,
   .regular ⟨.polynomial 11,[111, 151, 130, 17, 1, 142, 22],⟨areaIndex (1,4,7),true,(157331/1000000)⟩⟩, .regular ⟨.polynomial 38,[134, 122, 9, 30, 4, 126, 104],⟨areaIndex (2,3,7),true,(66731/500000)⟩⟩,
   .regular ⟨.polynomial 13,[153, 113, 19, 132, 152, 115, 106],⟨areaIndex (0,7,8),true,(6213/62500)⟩⟩, .regular ⟨.polynomial 15,[145, 0, 116],⟨areaIndex (0,3,8),true,(8919/31250)⟩⟩,
   .regular ⟨.polynomial 19,[9, 128, 121],⟨areaIndex (2,3,4),true,(3999/12500)⟩⟩, .regular ⟨.polynomial 20,[122, 5, 114],⟨areaIndex (3,4,9),true,(156733/500000)⟩⟩,
   .regular ⟨.polynomial 22,[15],⟨areaIndex (2,3,4),false,(27533/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,4, false⟩,[115, 124, 9, 3, 157, 111],⟨areaIndex (1,4,8),false,(242051/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,4,8),false,(242051/500000)⟩, ⟨areaIndex (2,3,4),false,(27533/40000)⟩, ⟨areaIndex (3,4,9),true,(156733/500000)⟩,
   ⟨areaIndex (2,3,4),true,(3999/12500)⟩, ⟨areaIndex (0,3,8),true,(8919/31250)⟩, ⟨areaIndex (0,7,8),true,(6213/62500)⟩,
   ⟨areaIndex (2,3,7),true,(66731/500000)⟩, ⟨areaIndex (1,4,7),true,(157331/1000000)⟩, ⟨areaIndex (3,8,9),true,(63733/500000)⟩,
   ⟨areaIndex (1,4,8),true,(903/6250)⟩, ⟨areaIndex (0,4,8),true,(150381/1000000)⟩, ⟨areaIndex (1,3,9),true,(3037/20000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,2,3, false⟩,[116, 125, 10, 4, 155, 3],⟨areaIndex (2,3,8),true,(134093/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,9, false⟩,[117, 126, 11, 5, 154, 136, 15],⟨areaIndex (2,8,9),true,(93141/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,3,9, true⟩,[118, 127, 12, 6, 14, 4],⟨areaIndex (3,8,9),true,(6381/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,1,2, false⟩,[33, 124, 8, 153, 163, 18, 24],⟨areaIndex (1,2,7),true,(33861/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,1,9, false⟩,[34, 125, 9, 154, 160, 15, 23],⟨areaIndex (1,7,9),true,(71947/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,8,9, true⟩,[118, 138, 12, 1, 24, 3, 122],⟨areaIndex (7,8,9),true,(124047/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[35, 32, 144, 2, 106, 23, 126],⟨areaIndex (4,5,7),true,(31601/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[119, 133, 14, 111, 149, 142, 21],⟨areaIndex (2,7,9),true,(93059/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,4, true⟩,[35, 129, 146, 112, 166, 33, 18],⟨areaIndex (0,4,7),true,(201253/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[36, 130, 147, 113, 166, 32, 37],⟨areaIndex (0,5,7),true,(67037/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,3, true⟩,[11, 135, 142, 9, 165, 126],⟨areaIndex (0,3,8),false,(586787/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[12, 136, 143, 10, 125, 124],⟨areaIndex (1,2,8),false,(660227/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,2,8),false,(660227/1000000)⟩, ⟨areaIndex (0,3,8),false,(586787/1000000)⟩, ⟨areaIndex (0,5,7),true,(67037/500000)⟩,
   ⟨areaIndex (0,4,7),true,(201253/1000000)⟩, ⟨areaIndex (2,7,9),true,(93059/1000000)⟩, ⟨areaIndex (4,5,7),true,(31601/250000)⟩,
   ⟨areaIndex (7,8,9),true,(124047/1000000)⟩, ⟨areaIndex (1,7,9),true,(71947/500000)⟩, ⟨areaIndex (1,2,7),true,(33861/250000)⟩,
   ⟨areaIndex (3,8,9),true,(6381/50000)⟩, ⟨areaIndex (2,8,9),true,(93141/1000000)⟩, ⟨areaIndex (2,3,8),true,(134093/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[36, 131, 133, 137, 35, 160, 2],⟨areaIndex (0,5,8),true,(27473/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,1,3, true⟩,[121, 130, 10, 138, 125, 24],⟨areaIndex (1,3,8),false,(634299/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[122, 131, 11, 139, 20, 147, 6],⟨areaIndex (2,7,8),true,(9843/100000)⟩⟩, .regular ⟨.polynomial 23,[20, 134],⟨areaIndex (0,3,4),true,(349629/500000)⟩⟩,
   .regular ⟨.polynomial 24,[132, 166, 7],⟨areaIndex (3,4,7),false,(554647/1000000)⟩⟩, .regular ⟨.polynomial 25,[167, 7, 140],⟨areaIndex (0,3,5),true,(160037/500000)⟩⟩,
   .regular ⟨.polynomial 26,[14, 25, 151],⟨areaIndex (1,2,4),true,(15431/40000)⟩⟩, .regular ⟨.polynomial 27,[15, 157, 4],⟨areaIndex (1,2,8),true,(163437/500000)⟩⟩,
   .regular ⟨.polynomial 29,[158, 15, 14],⟨areaIndex (1,8,9),true,(360941/1000000)⟩⟩, .regular ⟨.polynomial 30,[20, 153, 146],⟨areaIndex (2,3,4),true,(320093/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[155, 153, 15],⟨areaIndex (2,4,5),true,(78101/250000)⟩⟩, .regular ⟨.polynomial 32,[148, 20, 140],⟨areaIndex (3,4,9),true,(15681/50000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (3,4,9),true,(15681/50000)⟩, ⟨areaIndex (2,4,5),true,(78101/250000)⟩, ⟨areaIndex (2,3,4),true,(320093/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(360941/1000000)⟩, ⟨areaIndex (1,2,8),true,(163437/500000)⟩, ⟨areaIndex (1,2,4),true,(15431/40000)⟩,
   ⟨areaIndex (0,3,5),true,(160037/500000)⟩, ⟨areaIndex (3,4,7),false,(554647/1000000)⟩, ⟨areaIndex (0,3,4),true,(349629/500000)⟩,
   ⟨areaIndex (2,7,8),true,(9843/100000)⟩, ⟨areaIndex (1,3,8),false,(634299/1000000)⟩, ⟨areaIndex (0,5,8),true,(27473/200000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 1,[5, 35, 166, 165, 135],⟨areaIndex (1,2,3),true,(137667/1000000)⟩⟩, .regular ⟨.polynomial 37,[6, 160, 167, 3, 139],⟨areaIndex (2,4,9),true,(9459/100000)⟩⟩,
   .regular ⟨.polynomial 3,[181, 151, 30, 4, 142],⟨areaIndex (2,3,8),true,(134151/1000000)⟩⟩, .regular ⟨.polynomial 5,[2, 3, 168, 162, 28],⟨areaIndex (1,3,9),true,(156491/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[12, 147, 19, 153, 11],⟨areaIndex (0,4,8),true,(9437/62500)⟩⟩, .regular ⟨.polynomial 39,[10, 154, 170, 161, 30],⟨areaIndex (1,4,8),true,(145889/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[118, 147, 9, 155, 30],⟨areaIndex (3,8,9),true,(129217/1000000)⟩⟩, .regular ⟨.polynomial 11,[150, 190, 169, 15, 1, 181, 20],⟨areaIndex (1,4,7),true,(31579/200000)⟩⟩,
   .regular ⟨.polynomial 38,[173, 24, 8, 28, 4, 165, 143],⟨areaIndex (2,3,7),true,(67991/500000)⟩⟩, .regular ⟨.polynomial 13,[192, 152, 17, 171, 191, 154, 145],⟨areaIndex (0,7,8),true,(99413/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[184, 0, 155],⟨areaIndex (0,3,8),true,(285413/1000000)⟩⟩, .regular ⟨.polynomial 19,[8, 167, 160],⟨areaIndex (2,3,4),true,(320151/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(320151/1000000)⟩, ⟨areaIndex (0,3,8),true,(285413/1000000)⟩, ⟨areaIndex (0,7,8),true,(99413/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(67991/500000)⟩, ⟨areaIndex (1,4,7),true,(31579/200000)⟩, ⟨areaIndex (3,8,9),true,(129217/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(145889/1000000)⟩, ⟨areaIndex (0,4,8),true,(9437/62500)⟩, ⟨areaIndex (1,3,9),true,(156491/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(134151/1000000)⟩, ⟨areaIndex (2,4,9),true,(9459/100000)⟩, ⟨areaIndex (1,2,3),true,(137667/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 20,[161, 5, 153],⟨areaIndex (3,4,9),true,(315217/1000000)⟩⟩, .regular ⟨.polynomial 22,[14],⟨areaIndex (2,3,4),false,(171899/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,4, false⟩,[154, 163, 9, 3, 196, 150],⟨areaIndex (1,4,8),false,(484097/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,3, false⟩,[155, 164, 10, 4, 194, 3],⟨areaIndex (2,3,8),true,(33543/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,2,9, false⟩,[156, 165, 11, 5, 193, 175, 14],⟨areaIndex (2,8,9),true,(46767/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,1,2, false⟩,[30, 162, 7, 191, 201, 16, 21],⟨areaIndex (1,2,7),true,(68817/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,1,9, false⟩,[31, 163, 8, 192, 198, 14, 21],⟨areaIndex (1,7,9),true,(73111/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,8,9, true⟩,[156, 176, 11, 1, 22, 2, 160],⟨areaIndex (7,8,9),true,(125211/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[32, 29, 182, 2, 144, 21, 164],⟨areaIndex (4,5,7),true,(15819/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[157, 171, 13, 149, 187, 180, 19],⟨areaIndex (2,7,9),true,(93223/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,4, true⟩,[32, 167, 184, 150, 204, 30, 17],⟨areaIndex (0,4,7),true,(100837/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[33, 168, 185, 151, 204, 29, 34],⟨areaIndex (0,5,7),true,(33771/250000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(33771/250000)⟩, ⟨areaIndex (0,4,7),true,(100837/500000)⟩, ⟨areaIndex (2,7,9),true,(93223/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(15819/125000)⟩, ⟨areaIndex (7,8,9),true,(125211/1000000)⟩, ⟨areaIndex (1,7,9),true,(73111/500000)⟩,
   ⟨areaIndex (1,2,7),true,(68817/500000)⟩, ⟨areaIndex (2,8,9),true,(46767/500000)⟩, ⟨areaIndex (2,3,8),true,(33543/250000)⟩,
   ⟨areaIndex (1,4,8),false,(484097/1000000)⟩, ⟨areaIndex (2,3,4),false,(171899/250000)⟩, ⟨areaIndex (3,4,9),true,(315217/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,0,3, true⟩,[10, 173, 180, 8, 203, 164],⟨areaIndex (0,3,8),false,(586509/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[11, 174, 181, 9, 163, 162],⟨areaIndex (1,2,8),false,(82513/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[33, 169, 171, 175, 32, 198, 2],⟨areaIndex (0,5,8),true,(13813/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,1,3, true⟩,[159, 168, 20, 176, 163, 23],⟨areaIndex (1,3,8),false,(633677/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[160, 169, 21, 177, 19, 185, 6],⟨areaIndex (2,7,8),true,(98789/1000000)⟩⟩, .regular ⟨.polynomial 23,[19, 172],⟨areaIndex (0,3,4),true,(699263/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[170, 204, 7],⟨areaIndex (3,4,7),false,(277113/500000)⟩⟩, .regular ⟨.polynomial 25,[205, 7, 178],⟨areaIndex (0,3,5),true,(80271/250000)⟩⟩,
   .regular ⟨.polynomial 26,[14, 24, 189],⟨areaIndex (1,2,4),true,(388529/1000000)⟩⟩, .regular ⟨.polynomial 27,[15, 195, 4],⟨areaIndex (1,2,8),true,(329423/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[196, 15, 14],⟨areaIndex (1,8,9),true,(364433/1000000)⟩⟩, .regular ⟨.polynomial 30,[19, 191, 184],⟨areaIndex (2,3,4),true,(80043/250000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(80043/250000)⟩, ⟨areaIndex (1,8,9),true,(364433/1000000)⟩, ⟨areaIndex (1,2,8),true,(329423/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(388529/1000000)⟩, ⟨areaIndex (0,3,5),true,(80271/250000)⟩, ⟨areaIndex (3,4,7),false,(277113/500000)⟩,
   ⟨areaIndex (0,3,4),true,(699263/1000000)⟩, ⟨areaIndex (2,7,8),true,(98789/1000000)⟩, ⟨areaIndex (1,3,8),false,(633677/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(13813/100000)⟩, ⟨areaIndex (1,2,8),false,(82513/125000)⟩, ⟨areaIndex (0,3,8),false,(586509/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 31,[193, 191, 15],⟨areaIndex (2,4,5),true,(39069/125000)⟩⟩, .regular ⟨.polynomial 1,[4, 33, 203, 202, 172],⟨areaIndex (1,2,3),true,(140151/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[5, 197, 204, 2, 176],⟨areaIndex (2,4,9),true,(9497/100000)⟩⟩, .regular ⟨.polynomial 3,[218, 188, 28, 3, 179],⟨areaIndex (2,3,8),true,(134179/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[2, 27, 205, 199, 26],⟨areaIndex (1,3,9),true,(39529/250000)⟩⟩, .regular ⟨.polynomial 33,[11, 184, 18, 190, 10],⟨areaIndex (0,4,8),true,(75589/500000)⟩⟩,
   .regular ⟨.polynomial 39,[9, 191, 207, 198, 28],⟨areaIndex (1,4,8),true,(9151/62500)⟩⟩, .regular ⟨.polynomial 34,[155, 184, 8, 192, 28],⟨areaIndex (3,8,9),true,(12989/100000)⟩⟩,
   .regular ⟨.polynomial 11,[187, 227, 206, 14, 1, 218, 19],⟨areaIndex (1,4,7),true,(79027/500000)⟩⟩, .regular ⟨.polynomial 38,[210, 23, 32, 27, 4, 202, 180],⟨areaIndex (2,3,7),true,(34323/250000)⟩⟩,
   .regular ⟨.polynomial 13,[229, 189, 16, 208, 228, 191, 182],⟨areaIndex (0,7,8),true,(49707/500000)⟩⟩, .regular ⟨.polynomial 15,[221, 0, 192],⟨areaIndex (0,3,8),true,(142707/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(142707/500000)⟩, ⟨areaIndex (0,7,8),true,(49707/500000)⟩, ⟨areaIndex (2,3,7),true,(34323/250000)⟩,
   ⟨areaIndex (1,4,7),true,(79027/500000)⟩, ⟨areaIndex (3,8,9),true,(12989/100000)⟩, ⟨areaIndex (1,4,8),true,(9151/62500)⟩,
   ⟨areaIndex (0,4,8),true,(75589/500000)⟩, ⟨areaIndex (1,3,9),true,(39529/250000)⟩, ⟨areaIndex (2,3,8),true,(134179/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(9497/100000)⟩, ⟨areaIndex (1,2,3),true,(140151/1000000)⟩, ⟨areaIndex (2,4,5),true,(39069/125000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 19,[8, 204, 197],⟨areaIndex (2,3,4),true,(320179/1000000)⟩⟩, .regular ⟨.polynomial 20,[198, 5, 190],⟨areaIndex (3,4,9),true,(31589/100000)⟩⟩,
   .regular ⟨.polynomial 22,[13],⟨areaIndex (2,3,4),false,(85931/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,4, false⟩,[191, 200, 9, 3, 233, 187],⟨areaIndex (1,4,8),false,(7564/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,2,3, false⟩,[192, 201, 10, 4, 231, 3],⟨areaIndex (2,3,8),true,(67091/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,9, false⟩,[193, 202, 11, 5, 230, 212, 14],⟨areaIndex (2,8,9),true,(46831/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,1,2, false⟩,[29, 199, 7, 228, 238, 16, 20],⟨areaIndex (1,2,7),true,(1731/12500)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,1,9, false⟩,[30, 200, 8, 229, 235, 14, 20],⟨areaIndex (1,7,9),true,(147077/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,8,9, true⟩,[193, 213, 11, 1, 21, 2, 197],⟨areaIndex (7,8,9),true,(15707/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[31, 28, 219, 2, 181, 20, 201],⟨areaIndex (4,5,7),true,(126589/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[194, 208, 13, 186, 224, 217, 19],⟨areaIndex (2,7,9),true,(23319/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,4, true⟩,[31, 204, 221, 187, 241, 29, 17],⟨areaIndex (0,4,7),true,(100903/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(100903/500000)⟩, ⟨areaIndex (2,7,9),true,(23319/250000)⟩, ⟨areaIndex (4,5,7),true,(126589/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(15707/125000)⟩, ⟨areaIndex (1,7,9),true,(147077/1000000)⟩, ⟨areaIndex (1,2,7),true,(1731/12500)⟩,
   ⟨areaIndex (2,8,9),true,(46831/500000)⟩, ⟨areaIndex (2,3,8),true,(67091/500000)⟩, ⟨areaIndex (1,4,8),false,(7564/15625)⟩,
   ⟨areaIndex (2,3,4),false,(85931/125000)⟩, ⟨areaIndex (3,4,9),true,(31589/100000)⟩, ⟨areaIndex (2,3,4),true,(320179/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[32, 205, 222, 188, 241, 28, 33],⟨areaIndex (0,5,7),true,(5417/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,3, true⟩,[10, 210, 217, 8, 240, 201],⟨areaIndex (0,3,8),false,(586453/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[11, 211, 218, 9, 200, 199],⟨areaIndex (1,2,8),false,(660079/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[12, 212, 219, 10, 25, 199],⟨areaIndex (1,3,8),false,(633403/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[33, 207, 209, 213, 32, 236, 3],⟨areaIndex (0,5,8),true,(138391/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[197, 206, 21, 214, 19, 222, 6],⟨areaIndex (2,7,8),true,(24743/250000)⟩⟩,
   .regular ⟨.polynomial 23,[19, 209],⟨areaIndex (0,3,4),true,(10926/15625)⟩⟩, .regular ⟨.polynomial 24,[207, 241, 7],⟨areaIndex (3,4,7),false,(277047/500000)⟩⟩,
   .regular ⟨.polynomial 25,[242, 7, 215],⟨areaIndex (0,3,5),true,(12857/40000)⟩⟩, .regular ⟨.polynomial 26,[14, 24, 226],⟨areaIndex (1,2,4),true,(194767/500000)⟩⟩,
   .regular ⟨.polynomial 27,[15, 232, 4],⟨areaIndex (1,2,8),true,(82613/250000)⟩⟩, .regular ⟨.polynomial 29,[233, 15, 14],⟨areaIndex (1,8,9),true,(365733/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(365733/1000000)⟩, ⟨areaIndex (1,2,8),true,(82613/250000)⟩, ⟨areaIndex (1,2,4),true,(194767/500000)⟩,
   ⟨areaIndex (0,3,5),true,(12857/40000)⟩, ⟨areaIndex (3,4,7),false,(277047/500000)⟩, ⟨areaIndex (0,3,4),true,(10926/15625)⟩,
   ⟨areaIndex (2,7,8),true,(24743/250000)⟩, ⟨areaIndex (0,5,8),true,(138391/1000000)⟩, ⟨areaIndex (1,3,8),false,(633403/1000000)⟩,
   ⟨areaIndex (1,2,8),false,(660079/1000000)⟩, ⟨areaIndex (0,3,8),false,(586453/1000000)⟩, ⟨areaIndex (0,5,7),true,(5417/40000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 30,[19, 228, 221],⟨areaIndex (2,3,4),true,(160091/500000)⟩⟩, .regular ⟨.polynomial 31,[230, 228, 15],⟨areaIndex (2,4,5),true,(312589/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[4, 33, 240, 239, 209],⟨areaIndex (1,2,3),true,(28207/200000)⟩⟩, .regular ⟨.polynomial 37,[5, 234, 241, 2, 213],⟨areaIndex (2,4,9),true,(47553/500000)⟩⟩,
   .regular ⟨.polynomial 3,[255, 225, 28, 3, 216],⟨areaIndex (2,3,8),true,(134183/1000000)⟩⟩, .regular ⟨.polynomial 5,[2, 27, 242, 236, 26],⟨areaIndex (1,3,9),true,(158693/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[11, 221, 18, 227, 10],⟨areaIndex (0,4,8),true,(37809/250000)⟩⟩, .regular ⟨.polynomial 39,[9, 228, 244, 235, 28],⟨areaIndex (1,4,8),true,(146583/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[192, 221, 8, 229, 28],⟨areaIndex (3,8,9),true,(6507/50000)⟩⟩, .regular ⟨.polynomial 11,[224, 264, 243, 14, 1, 255, 19],⟨areaIndex (1,4,7),true,(9881/62500)⟩⟩,
   .regular ⟨.polynomial 38,[247, 23, 32, 27, 4, 239, 217],⟨areaIndex (2,3,7),true,(27559/200000)⟩⟩, .regular ⟨.polynomial 19,[6, 239, 232],⟨areaIndex (2,3,4),true,(320183/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(320183/1000000)⟩, ⟨areaIndex (2,3,7),true,(27559/200000)⟩, ⟨areaIndex (1,4,7),true,(9881/62500)⟩,
   ⟨areaIndex (3,8,9),true,(6507/50000)⟩, ⟨areaIndex (1,4,8),true,(146583/1000000)⟩, ⟨areaIndex (0,4,8),true,(37809/250000)⟩,
   ⟨areaIndex (1,3,9),true,(158693/1000000)⟩, ⟨areaIndex (2,3,8),true,(134183/1000000)⟩, ⟨areaIndex (2,4,9),true,(47553/500000)⟩,
   ⟨areaIndex (1,2,3),true,(28207/200000)⟩, ⟨areaIndex (2,4,5),true,(312589/1000000)⟩, ⟨areaIndex (2,3,4),true,(160091/500000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 20,[233, 3, 225],⟨areaIndex (3,4,9),true,(15807/50000)⟩⟩, .regular ⟨.polynomial 22,[11],⟨areaIndex (2,3,4),false,(687411/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,2,9, false⟩,[226, 235, 7, 38, 263, 245, 10],⟨areaIndex (2,8,9),true,(23427/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,1,2, false⟩,[25, 232, 40, 261, 271, 12, 16],⟨areaIndex (1,2,7),true,(69399/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,1,9, false⟩,[26, 233, 41, 262, 268, 10, 16],⟨areaIndex (1,7,9),true,(73693/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,8,9, true⟩,[226, 246, 7, 1, 17, 2, 230],⟨areaIndex (7,8,9),true,(125821/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[27, 24, 252, 2, 214, 16, 234],⟨areaIndex (4,5,7),true,(633/5000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[227, 241, 9, 219, 257, 250, 15],⟨areaIndex (2,7,9),true,(18659/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[228, 241, 12, 204, 258, 251, 16],⟨areaIndex (2,8,9),true,(93733/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,4, true⟩,[29, 238, 255, 221, 275, 26, 14],⟨areaIndex (0,4,7),true,(201859/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[30, 239, 256, 222, 275, 25, 29],⟨areaIndex (0,5,7),true,(27109/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,3, true⟩,[9, 244, 251, 18, 274, 235],⟨areaIndex (0,3,8),false,(293219/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,3,8),false,(293219/500000)⟩, ⟨areaIndex (0,5,7),true,(27109/200000)⟩, ⟨areaIndex (0,4,7),true,(201859/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(93733/1000000)⟩, ⟨areaIndex (2,7,9),true,(18659/200000)⟩, ⟨areaIndex (4,5,7),true,(633/5000)⟩,
   ⟨areaIndex (7,8,9),true,(125821/1000000)⟩, ⟨areaIndex (1,7,9),true,(73693/500000)⟩, ⟨areaIndex (1,2,7),true,(69399/500000)⟩,
   ⟨areaIndex (2,8,9),true,(23427/250000)⟩, ⟨areaIndex (2,3,4),false,(687411/1000000)⟩, ⟨areaIndex (3,4,9),true,(15807/50000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[10, 245, 252, 19, 234, 233],⟨areaIndex (1,2,8),false,(660073/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[11, 246, 253, 20, 22, 233],⟨areaIndex (1,3,8),false,(63327/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[30, 241, 243, 247, 29, 270, 3],⟨areaIndex (0,5,8),true,(1731/12500)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[231, 240, 18, 248, 16, 256, 7],⟨areaIndex (2,7,8),true,(49521/500000)⟩⟩,
   .regular ⟨.polynomial 24,[240, 274, 6],⟨areaIndex (3,4,7),false,(554041/1000000)⟩⟩, .regular ⟨.polynomial 25,[275, 6, 248],⟨areaIndex (0,3,5),true,(64309/200000)⟩⟩,
   .regular ⟨.polynomial 26,[14, 20, 259],⟨areaIndex (1,2,4),true,(194947/500000)⟩⟩, .regular ⟨.polynomial 27,[15, 265, 3],⟨areaIndex (1,2,8),true,(8271/25000)⟩⟩,
   .regular ⟨.polynomial 29,[266, 15, 14],⟨areaIndex (1,8,9),true,(366207/1000000)⟩⟩, .regular ⟨.polynomial 31,[262, 260, 14],⟨areaIndex (2,4,5),true,(1563/5000)⟩⟩,
   .regular ⟨.polynomial 1,[3, 28, 272, 271, 241],⟨areaIndex (1,2,3),true,(2827/20000)⟩⟩, .regular ⟨.polynomial 37,[4, 266, 273, 23, 245],⟨areaIndex (2,4,9),true,(47577/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(47577/500000)⟩, ⟨areaIndex (1,2,3),true,(2827/20000)⟩, ⟨areaIndex (2,4,5),true,(1563/5000)⟩,
   ⟨areaIndex (1,8,9),true,(366207/1000000)⟩, ⟨areaIndex (1,2,8),true,(8271/25000)⟩, ⟨areaIndex (1,2,4),true,(194947/500000)⟩,
   ⟨areaIndex (0,3,5),true,(64309/200000)⟩, ⟨areaIndex (3,4,7),false,(554041/1000000)⟩, ⟨areaIndex (2,7,8),true,(49521/500000)⟩,
   ⟨areaIndex (0,5,8),true,(1731/12500)⟩, ⟨areaIndex (1,3,8),false,(63327/100000)⟩, ⟨areaIndex (1,2,8),false,(660073/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 5,[1, 23, 273, 267, 22],⟨areaIndex (1,3,9),true,(79449/500000)⟩⟩, .regular ⟨.polynomial 33,[42, 252, 15, 258, 8],⟨areaIndex (0,4,8),true,(7563/50000)⟩⟩,
   .regular ⟨.polynomial 39,[7, 259, 275, 266, 24],⟨areaIndex (1,4,8),true,(1833/12500)⟩⟩, .regular ⟨.polynomial 34,[223, 252, 6, 260, 59],⟨areaIndex (3,8,9),true,(130231/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[255, 295, 274, 45, 1, 286, 16],⟨areaIndex (1,4,7),true,(158109/1000000)⟩⟩, .regular ⟨.polynomial 38,[278, 21, 28, 25, 4, 270, 248],⟨areaIndex (2,3,7),true,(68991/500000)⟩⟩,
   .regular ⟨.polynomial 20,[263, 2, 255],⟨areaIndex (3,4,9),true,(316231/1000000)⟩⟩, .regular ⟨.polynomial 22,[9],⟨areaIndex (2,3,4),false,(3437/5000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,1,2, false⟩,[20, 261, 69, 290, 300, 9, 12],⟨areaIndex (1,2,7),true,(69457/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,1,9, false⟩,[21, 262, 70, 291, 297, 8, 12],⟨areaIndex (1,7,9),true,(147497/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,8,9, true⟩,[255, 275, 5, 1, 13, 25, 259],⟨areaIndex (7,8,9),true,(125883/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[22, 19, 281, 2, 243, 13, 263],⟨areaIndex (4,5,7),true,(31651/250000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(31651/250000)⟩, ⟨areaIndex (7,8,9),true,(125883/1000000)⟩, ⟨areaIndex (1,7,9),true,(147497/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(69457/500000)⟩, ⟨areaIndex (2,3,4),false,(3437/5000)⟩, ⟨areaIndex (3,4,9),true,(316231/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(68991/500000)⟩, ⟨areaIndex (1,4,7),true,(158109/1000000)⟩, ⟨areaIndex (3,8,9),true,(130231/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(1833/12500)⟩, ⟨areaIndex (0,4,8),true,(7563/50000)⟩, ⟨areaIndex (1,3,9),true,(79449/500000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[256, 270, 7, 248, 286, 279, 12],⟨areaIndex (2,7,9),true,(46651/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[257, 270, 10, 233, 287, 280, 13],⟨areaIndex (2,8,9),true,(3/32)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,4, true⟩,[24, 267, 284, 250, 304, 55, 12],⟨areaIndex (0,4,7),true,(50471/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[25, 268, 285, 251, 304, 21, 24],⟨areaIndex (0,5,7),true,(13559/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,3, true⟩,[8, 273, 280, 47, 303, 264],⟨areaIndex (0,3,8),false,(293217/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[9, 274, 281, 48, 263, 262],⟨areaIndex (1,2,8),false,(660071/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[10, 275, 282, 49, 19, 262],⟨areaIndex (1,3,8),false,(633223/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[26, 270, 272, 276, 25, 299, 3],⟨areaIndex (0,5,8),true,(8657/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[260, 269, 16, 277, 14, 285, 7],⟨areaIndex (2,7,8),true,(24767/250000)⟩⟩, .regular ⟨.polynomial 24,[269, 303, 6],⟨areaIndex (3,4,7),false,(17313/31250)⟩⟩,
   .regular ⟨.polynomial 25,[304, 6, 277],⟨areaIndex (0,3,5),true,(32159/100000)⟩⟩, .regular ⟨.polynomial 26,[14, 18, 288],⟨areaIndex (1,2,4),true,(390023/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(390023/1000000)⟩, ⟨areaIndex (0,3,5),true,(32159/100000)⟩, ⟨areaIndex (3,4,7),false,(17313/31250)⟩,
   ⟨areaIndex (2,7,8),true,(24767/250000)⟩, ⟨areaIndex (0,5,8),true,(8657/62500)⟩, ⟨areaIndex (1,3,8),false,(633223/1000000)⟩,
   ⟨areaIndex (1,2,8),false,(660071/1000000)⟩, ⟨areaIndex (0,3,8),false,(293217/500000)⟩, ⟨areaIndex (0,5,7),true,(13559/100000)⟩,
   ⟨areaIndex (0,4,7),true,(50471/250000)⟩, ⟨areaIndex (2,8,9),true,(3/32)⟩, ⟨areaIndex (2,7,9),true,(46651/500000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 27,[15, 294, 3],⟨areaIndex (1,2,8),true,(165491/500000)⟩⟩, .regular ⟨.polynomial 29,[295, 15, 14],⟨areaIndex (1,8,9),true,(18319/50000)⟩⟩,
   .regular ⟨.polynomial 31,[291, 289, 14],⟨areaIndex (2,4,5),true,(78151/250000)⟩⟩, .regular ⟨.polynomial 1,[3, 26, 301, 300, 270],⟨areaIndex (1,2,3),true,(70731/500000)⟩⟩,
   .regular ⟨.polynomial 37,[4, 295, 302, 52, 274],⟨areaIndex (2,4,9),true,(95171/1000000)⟩⟩, .regular ⟨.polynomial 5,[1, 22, 302, 296, 21],⟨areaIndex (1,3,9),true,(158971/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[71, 281, 15, 287, 8],⟨areaIndex (0,4,8),true,(151271/1000000)⟩⟩, .regular ⟨.polynomial 39,[7, 288, 304, 295, 23],⟨areaIndex (1,4,8),true,(7333/50000)⟩⟩,
   .regular ⟨.polynomial 34,[252, 281, 6, 289, 88],⟨areaIndex (3,8,9),true,(16283/125000)⟩⟩, .regular ⟨.polynomial 11,[284, 324, 303, 74, 1, 315, 16],⟨areaIndex (1,4,7),true,(158113/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[307, 21, 27, 25, 4, 299, 277],⟨areaIndex (2,3,7),true,(138051/1000000)⟩⟩, .regular ⟨.polynomial 20,[292, 2, 284],⟨areaIndex (3,4,9),true,(39533/125000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (3,4,9),true,(39533/125000)⟩, ⟨areaIndex (2,3,7),true,(138051/1000000)⟩, ⟨areaIndex (1,4,7),true,(158113/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(16283/125000)⟩, ⟨areaIndex (1,4,8),true,(7333/50000)⟩, ⟨areaIndex (0,4,8),true,(151271/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(158971/1000000)⟩, ⟨areaIndex (2,4,9),true,(95171/1000000)⟩, ⟨areaIndex (1,2,3),true,(70731/500000)⟩,
   ⟨areaIndex (2,4,5),true,(78151/250000)⟩, ⟨areaIndex (1,8,9),true,(18319/50000)⟩, ⟨areaIndex (1,2,8),true,(165491/500000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 22,[9],⟨areaIndex (2,3,4),false,(171849/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,1,2, false⟩,[20, 290, 98, 319, 329, 9, 12],⟨areaIndex (1,2,7),true,(27791/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,1,9, false⟩,[21, 291, 99, 320, 326, 8, 12],⟨areaIndex (1,7,9),true,(147537/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,8,9, true⟩,[284, 304, 5, 1, 13, 25, 288],⟨areaIndex (7,8,9),true,(125907/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[22, 19, 310, 2, 272, 13, 292],⟨areaIndex (4,5,7),true,(25321/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[285, 299, 7, 277, 315, 308, 12],⟨areaIndex (2,7,9),true,(18661/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[286, 299, 10, 262, 316, 309, 13],⟨areaIndex (2,8,9),true,(23439/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,4, true⟩,[24, 296, 313, 279, 333, 84, 12],⟨areaIndex (0,4,7),true,(100947/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[25, 297, 314, 280, 333, 21, 24],⟨areaIndex (0,5,7),true,(67803/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,3, true⟩,[8, 302, 309, 76, 332, 293],⟨areaIndex (0,3,8),false,(586433/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[9, 303, 310, 77, 18, 290],⟨areaIndex (1,3,8),false,(316603/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[25, 298, 300, 304, 24, 327, 2],⟨areaIndex (0,5,8),true,(34631/250000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(34631/250000)⟩, ⟨areaIndex (1,3,8),false,(316603/500000)⟩, ⟨areaIndex (0,3,8),false,(586433/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(67803/500000)⟩, ⟨areaIndex (0,4,7),true,(100947/500000)⟩, ⟨areaIndex (2,8,9),true,(23439/250000)⟩,
   ⟨areaIndex (2,7,9),true,(18661/200000)⟩, ⟨areaIndex (4,5,7),true,(25321/200000)⟩, ⟨areaIndex (7,8,9),true,(125907/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(147537/1000000)⟩, ⟨areaIndex (1,2,7),true,(27791/200000)⟩, ⟨areaIndex (2,3,4),false,(171849/250000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[288, 297, 15, 305, 13, 313, 6],⟨areaIndex (2,7,8),true,(99077/1000000)⟩⟩, .regular ⟨.polynomial 24,[297, 331, 5],⟨areaIndex (3,4,7),false,(277003/500000)⟩⟩,
   .regular ⟨.polynomial 25,[332, 5, 305],⟨areaIndex (0,3,5),true,(160803/500000)⟩⟩, .regular ⟨.polynomial 26,[13, 17, 316],⟨areaIndex (1,2,4),true,(97517/250000)⟩⟩,
   .regular ⟨.polynomial 27,[14, 322, 3],⟨areaIndex (1,2,8),true,(41379/125000)⟩⟩, .regular ⟨.polynomial 29,[323, 14, 13],⟨areaIndex (1,8,9),true,(91611/250000)⟩⟩,
   .regular ⟨.polynomial 31,[319, 317, 13],⟨areaIndex (2,4,5),true,(62521/200000)⟩⟩, .regular ⟨.polynomial 1,[3, 25, 329, 328, 298],⟨areaIndex (1,2,3),true,(70751/500000)⟩⟩,
   .regular ⟨.polynomial 5,[0, 20, 329, 323, 19],⟨areaIndex (1,3,9),true,(158997/1000000)⟩⟩, .regular ⟨.polynomial 33,[98, 308, 13, 314, 7],⟨areaIndex (0,4,8),true,(6051/40000)⟩⟩,
   .regular ⟨.polynomial 39,[6, 315, 331, 322, 21],⟨areaIndex (1,4,8),true,(146667/1000000)⟩⟩, .regular ⟨.polynomial 34,[279, 308, 5, 316, 115],⟨areaIndex (3,8,9),true,(32569/250000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(32569/250000)⟩, ⟨areaIndex (1,4,8),true,(146667/1000000)⟩, ⟨areaIndex (0,4,8),true,(6051/40000)⟩,
   ⟨areaIndex (1,3,9),true,(158997/1000000)⟩, ⟨areaIndex (1,2,3),true,(70751/500000)⟩, ⟨areaIndex (2,4,5),true,(62521/200000)⟩,
   ⟨areaIndex (1,8,9),true,(91611/250000)⟩, ⟨areaIndex (1,2,8),true,(41379/125000)⟩, ⟨areaIndex (1,2,4),true,(97517/250000)⟩,
   ⟨areaIndex (0,3,5),true,(160803/500000)⟩, ⟨areaIndex (3,4,7),false,(277003/500000)⟩, ⟨areaIndex (2,7,8),true,(99077/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 11,[311, 351, 330, 101, 1, 342, 14],⟨areaIndex (1,4,7),true,(31623/200000)⟩⟩, .regular ⟨.polynomial 38,[334, 19, 25, 23, 4, 326, 304],⟨areaIndex (2,3,7),true,(5523/40000)⟩⟩,
   .regular ⟨.polynomial 20,[319, 2, 311],⟨areaIndex (3,4,9),true,(79069/250000)⟩⟩, .regular ⟨.polynomial 22,[8],⟨areaIndex (2,3,4),false,(137479/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,1,2, false⟩,[18, 317, 125, 346, 356, 8, 11],⟨areaIndex (1,2,7),true,(13897/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,1,9, false⟩,[19, 318, 126, 347, 353, 8, 11],⟨areaIndex (1,7,9),true,(4611/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,8,9, true⟩,[311, 331, 5, 1, 12, 23, 315],⟨areaIndex (7,8,9),true,(31479/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,4, true⟩,[20, 320, 337, 303, 357, 108, 9],⟨areaIndex (0,4,7),true,(201897/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[21, 321, 338, 304, 357, 17, 20],⟨areaIndex (0,5,7),true,(33903/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,3, true⟩,[5, 326, 333, 100, 356, 317],⟨areaIndex (0,3,8),false,(9163/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[310, 319, 10, 327, 8, 335, 28],⟨areaIndex (2,7,8),true,(99081/1000000)⟩⟩, .regular ⟨.polynomial 24,[319, 353, 3],⟨areaIndex (3,4,7),false,(554003/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(554003/1000000)⟩, ⟨areaIndex (2,7,8),true,(99081/1000000)⟩, ⟨areaIndex (0,3,8),false,(9163/15625)⟩,
   ⟨areaIndex (0,5,7),true,(33903/250000)⟩, ⟨areaIndex (0,4,7),true,(201897/1000000)⟩, ⟨areaIndex (7,8,9),true,(31479/250000)⟩,
   ⟨areaIndex (1,7,9),true,(4611/31250)⟩, ⟨areaIndex (1,2,7),true,(13897/100000)⟩, ⟨areaIndex (2,3,4),false,(137479/200000)⟩,
   ⟨areaIndex (3,4,9),true,(79069/250000)⟩, ⟨areaIndex (2,3,7),true,(5523/40000)⟩, ⟨areaIndex (1,4,7),true,(31623/200000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 25,[354, 3, 327],⟨areaIndex (0,3,5),true,(80403/250000)⟩⟩, .regular ⟨.polynomial 26,[8, 12, 338],⟨areaIndex (1,2,4),true,(78017/200000)⟩⟩,
   .regular ⟨.polynomial 27,[9, 344, 3],⟨areaIndex (1,2,8),true,(331051/1000000)⟩⟩, .regular ⟨.polynomial 29,[345, 9, 8],⟨areaIndex (1,8,9),true,(91617/250000)⟩⟩,
   .regular ⟨.polynomial 1,[2, 19, 350, 349, 319],⟨areaIndex (1,2,3),true,(35379/250000)⟩⟩, .regular ⟨.polynomial 37,[3, 344, 351, 101, 323],⟨areaIndex (2,4,9),true,(4759/50000)⟩⟩,
   .regular ⟨.polynomial 4,[365, 15, 119, 345, 14],⟨areaIndex (0,3,9),true,(5151/25000)⟩⟩, .regular ⟨.polynomial 5,[2, 16, 352, 346, 15],⟨areaIndex (1,3,9),true,(79503/500000)⟩⟩,
   .regular ⟨.polynomial 39,[6, 337, 353, 344, 16],⟨areaIndex (1,4,8),true,(146669/1000000)⟩⟩, .regular ⟨.polynomial 34,[301, 330, 5, 338, 137],⟨areaIndex (3,8,9),true,(130281/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[355, 40, 19, 17, 2, 347, 325],⟨areaIndex (2,3,7),true,(138083/1000000)⟩⟩, .regular ⟨.polynomial 20,[340, 1, 332],⟨areaIndex (3,4,9),true,(316281/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (3,4,9),true,(316281/1000000)⟩, ⟨areaIndex (2,3,7),true,(138083/1000000)⟩, ⟨areaIndex (3,8,9),true,(130281/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(146669/1000000)⟩, ⟨areaIndex (1,3,9),true,(79503/500000)⟩, ⟨areaIndex (0,3,9),true,(5151/25000)⟩,
   ⟨areaIndex (2,4,9),true,(4759/50000)⟩, ⟨areaIndex (1,2,3),true,(35379/250000)⟩, ⟨areaIndex (1,8,9),true,(91617/250000)⟩,
   ⟨areaIndex (1,2,8),true,(331051/1000000)⟩, ⟨areaIndex (1,2,4),true,(78017/200000)⟩, ⟨areaIndex (0,3,5),true,(80403/250000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.support 40 ⟨areaIndex (3,4,9), areaIndex (3,4,7), areaIndex (3,7,9), (1023/1000)⟩ [0, 12] ⟨areaIndex (3,7,9),true,(144999/1000000)⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,1,2, false⟩,[15, 338, 146, 367, 377, 8, 10],⟨areaIndex (1,2,7),true,(4343/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[330, 344, 25, 322, 360, 353, 8],⟨areaIndex (2,7,9),true,(46653/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[327, 336, 5, 344, 4, 352, 0],⟨areaIndex (2,7,8),true,(49541/500000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(49541/500000)⟩, ⟨areaIndex (2,7,9),true,(46653/500000)⟩, ⟨areaIndex (1,2,7),true,(4343/31250)⟩,
   ⟨areaIndex (3,7,9),true,(144999/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(10926/15625)⟩, ⟨areaIndex (0,3,5),true,(80403/250000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(5151/25000)⟩, ⟨areaIndex (1,2,4),true,(78017/200000)⟩,
   ⟨areaIndex (1,2,4),false,(48513/62500)⟩, ⟨areaIndex (1,2,7),true,(4343/31250)⟩, ⟨areaIndex (1,2,8),true,(331051/1000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,3,4),true,(347/500)⟩, ⟨areaIndex (1,4,7),true,(31623/200000)⟩,
   ⟨areaIndex (1,4,8),true,(146669/1000000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(49541/500000)⟩, ⟨areaIndex (3,4,9),true,(316281/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(144999/1000000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,8,9),true,(93/1000)⟩]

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
  have hsub : exported.all (state27.contains) = true := by decide +kernel
  intro e he
  exact hb28 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RppmmmStage0
