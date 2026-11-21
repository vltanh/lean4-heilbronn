module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage AB_EF/rmpmmp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmpmmpStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119811/1000000),(168467/200000)), ((105659/1000000),(589857/1000000)), ((93/250),(881867/1000000)), ((415943/1000000),(907/1000)), ((105659/1000000),(881867/1000000)), ((415943/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((105659/1000000),(907/1000)), ((119811/1000000),(907/1000)), ((105659/1000000),(907/1000)), ((119811/1000000),(907/1000)), ((557493/1000000),(1)), ((119813/1000000),(119149/157000))]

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
   Bracket.fact (1,7,8) false, Bracket.fact (2,7,8) false, Bracket.fact (7,8,9) false,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) true, Bracket.fact (5,7,8) true,
   Bracket.fact (1,3,7) true, Bracket.fact (1,3,8) true, Bracket.fact (0,4,7) false,
   Bracket.fact (0,4,8) false, Bracket.fact (1,7,9) false, Bracket.fact (1,8,9) false,
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (2,4,7) false,
   Bracket.fact (3,5,8) false, Bracket.fact (0,7,9) true, Bracket.fact (0,2,7) true,
   Bracket.fact (4,7,9) true, Bracket.fact (5,7,9) true, Bracket.fact (3,5,7) true,
   Bracket.fact (0,2,8) true, Bracket.fact (1,4,7) false, Bracket.fact (1,5,7) false,
   Bracket.fact (1,5,8) false, Bracket.fact (0,8,9) false, Bracket.fact (5,8,9) false,
   Bracket.fact (1,4,8) false, Bracket.fact (2,4,8) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(584057/1000000)⟩, ⟨areaIndex (2,4,9),false,(130330263809/157000000000)⟩, ⟨areaIndex (2,3,4),false,(869571287/1000000000)⟩,
   ⟨areaIndex (1,3,4),false,(894341/1000000)⟩, ⟨areaIndex (0,3,4),false,(212224997253/250000000000)⟩, ⟨areaIndex (0,2,9),false,(347/500)⟩,
   ⟨areaIndex (0,2,3),false,(179872185911/200000000000)⟩, ⟨areaIndex (0,1,3),false,(176095620581/200000000000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(279/1000)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩,
   ⟨areaIndex (2,5,8),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(279/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(415943/1000000)⟩, ⟨areaIndex (2,3,4),true,(347/500)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (1,3,9),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(415943/1000000)⟩, ⟨areaIndex (1,3,4),true,(347/500)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,5),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,9),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,4),true,(279/1000)⟩, ⟨areaIndex (0,2,9),true,(279/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩,
   ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(29530330753/200000000000)⟩, ⟨areaIndex (0,1,8),true,(279/1000)⟩,
   ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(105659/1000000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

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
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (130330263809/157000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (869571287/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (212224997253/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (179872185911/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (176095620581/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (415943/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (415943/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (29530330753/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (105659/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (2,3,4) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨3,1,4,5,8⟩

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨3,2,4,5,8⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨3,2,5,8,9⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨4,0,1,3,5⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨4,0,2,3,5⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨4,0,2,3,8⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨4,1,2,3,7⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨8,2,3,4,5⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 2 4 0 3 7 9

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 2 4 1 3 7 8

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 7 9 0 2 3 4

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .affine (1,3,4,8)

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .affine (1,4,7,8)

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (2,4,7,9)

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (3,4,5,8)

def clause15 : Clause := [(relation15.index facts true).getD []]

def terms16 : SignedPoly := [((-1),[(0,1,8),(1,4,8)]), ((-1023/1000),[(0,1,8)]), ((1023/1000),[(0,1,4)])]

def clause16 : Clause := [(terms16.index facts).getD []]

theorem clause16_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause16).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms16 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 0) (c := 5) (d := 4) (e := 8) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms16,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms17 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause17 : Clause := [(terms17.index facts).getD []]

theorem clause17_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause17).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms17 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms17,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms18 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause18 : Clause := [(terms18.index facts).getD []]

theorem clause18_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause18).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms18 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms18,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms19 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,4)]), ((1),[(1,7,8)]), ((1),[(3,7,8)])]

def clause19 : Clause := [(terms19.index facts).getD []]

theorem clause19_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause19).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms19 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 1 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms19,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms20 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,4)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause20 : Clause := [(terms20.index facts).getD []]

theorem clause20_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause20).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms20 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms20,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation21 : Relation := .fan (0,1,3) 7

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .fan (0,2,3) 7

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .fan (1,5,8) 7

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .fan (2,3,5) 7

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .fan (2,5,8) 7

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .fan (2,5,9) 7

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .fan (3,4,5) 8

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .fan (3,4,7) 8

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .plucker ⟨2,0,3,4,5⟩

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .plucker ⟨2,1,3,4,5⟩

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .plucker ⟨3,0,2,4,5⟩

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .plucker ⟨3,1,2,4,5⟩

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .plucker ⟨4,2,3,5,8⟩

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .plucker ⟨5,0,2,3,4⟩

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .plucker ⟨5,0,2,4,8⟩

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .plucker ⟨8,1,3,4,5⟩

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .six 0 7 2 3 4 5

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .six 1 5 0 2 3 4

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .six 1 7 2 5 8 9

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .six 2 7 0 1 3 4

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .six 2 7 1 3 4 5

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .six 3 5 1 2 4 7

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .six 3 5 2 4 7 8

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .six 3 7 0 1 4 5

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .six 3 8 0 2 4 5

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .six 4 8 0 2 3 5

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .six 7 8 1 2 3 4

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .six 7 9 2 3 4 5

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .affine (0,1,3,7)

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .affine (0,2,7,9)

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .affine (1,4,7,9)

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .affine (1,5,7,9)

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .affine (2,3,5,7)

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .affine (2,4,7,8)

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .affine (2,5,7,9)

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .affine (3,4,7,8)

def clause56 : Clause := [(relation56.index facts true).getD []]

def terms57 : SignedPoly := [((0),[]), ((1),[(0,4,5)]), ((-1),[(0,1,5)])]

def clause57 : Clause := [(terms57.index facts).getD []]

theorem clause57_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause57).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms57 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.1
  norm_num [terms57,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms58 : SignedPoly := [((1),[(0,2,3),(0,2,5)]), ((-110889/40000),[(0,2,3)]), ((110889/40000),[(2,3,5)])]

def clause58 : Clause := [(terms58.index facts).getD []]

theorem clause58_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause58).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms58 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 2) (b := 3)
        (c := 4) (d := 5) (e := 0) (by decide +kernel)
      have he0 := UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((833/1000) : ℝ)^2 ≤ sarea (W 2) (W 3) (W 4) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((66/125) : ℝ)^2 ≤ sarea (W 3) (W 4) (W 5) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (0,4,5) true hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((38/125) : ℝ)^2 ≤ sarea (W 4) (W 5) (W 0) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (833/1000)) (v := (66/125))
        (w := (38/125)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms58,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation59 : Relation := .fan (0,1,8) 7

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .fan (1,3,5) 7

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .plucker ⟨3,0,2,8,9⟩

def clause61 : Clause := [(relation61.index facts false).getD []]

def relation62 : Relation := .plucker ⟨4,1,2,3,5⟩

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .plucker ⟨4,1,3,5,8⟩

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .plucker ⟨8,1,3,5,9⟩

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .six 5 8 1 2 3 4

def clause65 : Clause := [(relation65.index facts false).getD []]

def relation66 : Relation := .six 7 9 0 2 3 5

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .affine (0,1,4,5)

def clause67 : Clause := [(relation67.index facts false).getD []]

def relation68 : Relation := .affine (2,5,7,8)

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .plucker ⟨2,1,3,4,9⟩

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .plucker ⟨5,0,1,4,8⟩

def clause70 : Clause := [(relation70.index facts true).getD []]

def relation71 : Relation := .six 1 8 0 2 4 7

def clause71 : Clause := [(relation71.index facts false).getD []]

def relation72 : Relation := .six 1 8 2 3 4 7

def clause72 : Clause := [(relation72.index facts false).getD []]

def relation73 : Relation := .affine (1,3,5,7)

def clause73 : Clause := [(relation73.index facts true).getD []]

def terms74 : SignedPoly := [((-1),[(0,3,5),(0,5,7)]), ((-1023/1000),[(0,3,5)]), ((1023/1000),[(3,5,7)])]

def clause74 : Clause := [(terms74.index facts).getD []]

theorem clause74_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause74).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms74 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 3) (c := 9) (d := 7) (e := 0) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms74,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms75 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause75 : Clause := [(terms75.index facts).getD []]

theorem clause75_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause75).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms75 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms75,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation76 : Relation := .fan (1,4,8) 7

def clause76 : Clause := [(relation76.index facts false).getD []]

def relation77 : Relation := .plucker ⟨2,1,3,7,8⟩

def clause77 : Clause := [(relation77.index facts false).getD []]

def relation78 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause78 : Clause := [(relation78.index facts false).getD []]

def relation79 : Relation := .plucker ⟨5,0,1,3,4⟩

def clause79 : Clause := [(relation79.index facts false).getD []]

def relation80 : Relation := .plucker ⟨7,0,2,3,5⟩

def clause80 : Clause := [(relation80.index facts true).getD []]

def relation81 : Relation := .affine (0,2,3,5)

def clause81 : Clause := [(relation81.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81]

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
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   clause16_holds S hs,
   clause17_holds S hs,
   clause18_holds S hs,
   clause19_holds S hs,
   clause20_holds S hs,
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   clause57_holds S hs,
   clause58_holds S hs,
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 true (by decide) (by decide +kernel),
   clause74_holds S hs,
   clause75_holds S hs,
   UpperPairSidePair.equation_clause hs relation76 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[2, 23, 15],⟨areaIndex (2,3,8),false,(124393/250000)⟩⟩, .regular ⟨.polynomial 0,[3, 27, 16],⟨areaIndex (2,4,8),false,(170893/250000)⟩⟩,
   .regular ⟨.polynomial 1,[34, 16, 33, 17, 2],⟨areaIndex (1,3,8),true,(176737/1000000)⟩⟩, .regular ⟨.polynomial 2,[31, 17, 30, 18, 3],⟨areaIndex (2,3,8),true,(176737/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[31, 15, 29, 18, 3],⟨areaIndex (3,5,9),true,(761/8000)⟩⟩, .regular ⟨.polynomial 4,[58, 22, 46, 37, 9],⟨areaIndex (1,4,5),true,(27689/250000)⟩⟩,
   .regular ⟨.polynomial 5,[55, 23, 47, 34, 10],⟨areaIndex (2,4,5),true,(124557/1000000)⟩⟩, .regular ⟨.polynomial 6,[56, 22, 52, 30, 9],⟨areaIndex (0,4,8),true,(105307/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[44, 24, 40, 32, 10],⟨areaIndex (1,4,7),true,(104061/1000000)⟩⟩, .regular ⟨.polynomial 8,[32, 23, 30, 24, 8],⟨areaIndex (4,5,8),true,(52147/500000)⟩⟩,
   .regular ⟨.polynomial 9,[22, 59, 48, 38, 52, 34, 11],⟨areaIndex (0,3,7),true,(104709/1000000)⟩⟩, .regular ⟨.polynomial 10,[24, 47, 40, 39, 8, 35, 9],⟨areaIndex (1,3,7),true,(32779/250000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(32779/250000)⟩, ⟨areaIndex (0,3,7),true,(104709/1000000)⟩, ⟨areaIndex (4,5,8),true,(52147/500000)⟩,
   ⟨areaIndex (1,4,7),true,(104061/1000000)⟩, ⟨areaIndex (0,4,8),true,(105307/1000000)⟩, ⟨areaIndex (2,4,5),true,(124557/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(27689/250000)⟩, ⟨areaIndex (3,5,9),true,(761/8000)⟩, ⟨areaIndex (2,3,8),true,(176737/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(176737/1000000)⟩, ⟨areaIndex (2,4,8),false,(170893/250000)⟩, ⟨areaIndex (2,3,8),false,(124393/250000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[40, 50, 57, 30, 61, 24, 18],⟨areaIndex (4,7,9),true,(57941/500000)⟩⟩, .regular ⟨.polynomial 12,[16, 10, 28],⟨areaIndex (1,4,8),false,(156151/250000)⟩⟩,
   .regular ⟨.polynomial 13,[5, 43, 24],⟨areaIndex (1,4,8),true,(290061/1000000)⟩⟩, .regular ⟨.polynomial 14,[39, 33, 2],⟨areaIndex (2,4,9),true,(150941/500000)⟩⟩,
   .regular ⟨.polynomial 15,[31, 30, 6],⟨areaIndex (3,4,5),true,(145147/500000)⟩⟩, .support 16 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [67, 3] ⟨areaIndex (0,1,4),true,(108653/1000000)⟩,
   .regular ⟨.polynomial 17,[1],⟨areaIndex (2,3,5),false,(354853/500000)⟩⟩, .regular ⟨.polynomial 18,[47],⟨areaIndex (2,4,5),false,(153/500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[27, 8, 9, 71, 66, 53, 45],⟨areaIndex (2,7,9),true,(60349/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[26, 0, 59, 68, 65, 48, 16],⟨areaIndex (3,5,7),true,(1707/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[27, 1, 60, 69, 65, 18, 33],⟨areaIndex (3,7,8),true,(104221/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[28, 2, 61, 70, 62, 44, 31],⟨areaIndex (5,7,8),true,(4717/40000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(4717/40000)⟩, ⟨areaIndex (3,7,8),true,(104221/1000000)⟩, ⟨areaIndex (3,5,7),true,(1707/12500)⟩,
   ⟨areaIndex (2,7,9),true,(60349/500000)⟩, ⟨areaIndex (2,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(354853/500000)⟩,
   ⟨areaIndex (0,1,4),true,(108653/1000000)⟩, ⟨areaIndex (3,4,5),true,(145147/500000)⟩, ⟨areaIndex (2,4,9),true,(150941/500000)⟩,
   ⟨areaIndex (1,4,8),true,(290061/1000000)⟩, ⟨areaIndex (1,4,8),false,(156151/250000)⟩, ⟨areaIndex (4,7,9),true,(57941/500000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,2,9, false⟩,[28, 39, 16, 67, 70, 49, 8],⟨areaIndex (2,8,9),true,(6813/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,5, false⟩,[28, 40, 10, 22, 60, 6, 5],⟨areaIndex (2,5,8),false,(68307/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,1,3, false⟩,[12, 36, 55, 17, 58, 23],⟨areaIndex (1,3,7),true,(132777/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,2,3, false⟩,[13, 37, 56, 18, 64, 55, 23],⟨areaIndex (2,3,7),true,(49109/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,2,9, false⟩,[14, 38, 57, 19, 61, 12, 3],⟨areaIndex (2,7,9),true,(32827/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[31, 45, 53, 1, 64, 60, 23],⟨areaIndex (1,5,7),true,(131549/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[32, 46, 54, 2, 11, 13],⟨areaIndex (3,5,7),false,(12747/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[33, 46, 54, 27, 68, 34],⟨areaIndex (1,3,8),false,(501799/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,4,5, false⟩,[34, 47, 55, 28, 25, 15],⟨areaIndex (4,5,8),true,(106461/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[7, 9, 52, 55, 87, 85, 83],⟨areaIndex (0,1,7),true,(62327/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[8, 10, 53, 56, 59, 29, 45],⟨areaIndex (3,7,9),true,(93361/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,4, false⟩,[35, 2, 49, 50, 38, 29],⟨areaIndex (1,4,8),false,(147973/250000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,4,8),false,(147973/250000)⟩, ⟨areaIndex (3,7,9),true,(93361/1000000)⟩, ⟨areaIndex (0,1,7),true,(62327/500000)⟩,
   ⟨areaIndex (4,5,8),true,(106461/1000000)⟩, ⟨areaIndex (1,3,8),false,(501799/1000000)⟩, ⟨areaIndex (3,5,7),false,(12747/31250)⟩,
   ⟨areaIndex (1,5,7),true,(131549/1000000)⟩, ⟨areaIndex (2,7,9),true,(32827/250000)⟩, ⟨areaIndex (2,3,7),true,(49109/250000)⟩,
   ⟨areaIndex (1,3,7),true,(132777/1000000)⟩, ⟨areaIndex (2,5,8),false,(68307/125000)⟩, ⟨areaIndex (2,8,9),true,(6813/50000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,2,4, false⟩,[36, 3, 50, 51, 38, 29],⟨areaIndex (2,4,8),false,(572813/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[37, 4, 51, 52, 18, 17],⟨areaIndex (2,5,8),false,(532417/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,9, false⟩,[38, 5, 52, 53, 63, 22, 58],⟨areaIndex (2,8,9),true,(155877/1000000)⟩⟩, .regular ⟨.polynomial 19,[68, 16],⟨areaIndex (1,3,4),true,(704071/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[59, 17],⟨areaIndex (2,3,4),true,(704071/1000000)⟩⟩, .regular ⟨.polynomial 21,[7, 30, 14],⟨areaIndex (0,1,3),true,(18107/50000)⟩⟩,
   .regular ⟨.polynomial 22,[89, 31, 14],⟨areaIndex (0,2,3),true,(78829/200000)⟩⟩, .regular ⟨.polynomial 23,[13, 72, 19],⟨areaIndex (1,5,8),true,(171237/500000)⟩⟩,
   .regular ⟨.polynomial 24,[16, 66, 22],⟨areaIndex (2,3,5),true,(106499/250000)⟩⟩, .regular ⟨.polynomial 25,[67, 64, 21],⟨areaIndex (2,5,8),true,(12157/40000)⟩⟩,
   .regular ⟨.polynomial 26,[68, 17, 55],⟨areaIndex (2,5,9),true,(79327/250000)⟩⟩, .regular ⟨.polynomial 27,[62, 61, 14],⟨areaIndex (3,4,5),true,(292461/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (3,4,5),true,(292461/1000000)⟩, ⟨areaIndex (2,5,9),true,(79327/250000)⟩, ⟨areaIndex (2,5,8),true,(12157/40000)⟩,
   ⟨areaIndex (2,3,5),true,(106499/250000)⟩, ⟨areaIndex (1,5,8),true,(171237/500000)⟩, ⟨areaIndex (0,2,3),true,(78829/200000)⟩,
   ⟨areaIndex (0,1,3),true,(18107/50000)⟩, ⟨areaIndex (2,3,4),true,(704071/1000000)⟩, ⟨areaIndex (1,3,4),true,(704071/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(155877/1000000)⟩, ⟨areaIndex (2,5,8),false,(532417/1000000)⟩, ⟨areaIndex (2,4,8),false,(572813/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 28,[63, 25, 58],⟨areaIndex (3,4,7),true,(290221/1000000)⟩⟩, .regular ⟨.polynomial 29,[6, 42, 97, 8, 30],⟨areaIndex (0,2,4),true,(40359/250000)⟩⟩,
   .regular ⟨.polynomial 30,[87, 43, 85, 9, 31],⟨areaIndex (1,2,4),true,(108583/1000000)⟩⟩, .regular ⟨.polynomial 31,[55, 32, 8, 3, 10],⟨areaIndex (0,3,5),false,(172993/250000)⟩⟩,
   .regular ⟨.polynomial 32,[55, 33, 89, 4, 11],⟨areaIndex (1,3,5),false,(215717/250000)⟩⟩, .regular ⟨.polynomial 1,[13, 67, 84, 68, 53],⟨areaIndex (1,3,8),true,(8917/50000)⟩⟩,
   .regular ⟨.polynomial 2,[13, 68, 9, 69, 54],⟨areaIndex (2,3,8),true,(179941/1000000)⟩⟩, .regular ⟨.polynomial 3,[10, 66, 80, 69, 54],⟨areaIndex (3,5,9),true,(24251/250000)⟩⟩,
   .regular ⟨.polynomial 4,[38, 8, 97, 16, 60],⟨areaIndex (1,4,5),true,(57283/500000)⟩⟩, .regular ⟨.polynomial 5,[7, 9, 98, 16, 37],⟨areaIndex (0,3,4),true,(14731/40000)⟩⟩,
   .regular ⟨.polynomial 5,[8, 10, 99, 17, 62],⟨areaIndex (2,4,5),true,(132751/1000000)⟩⟩, .regular ⟨.polynomial 5,[63, 39, 9, 11, 18],⟨areaIndex (0,4,5),false,(301887/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,4,5),false,(301887/1000000)⟩, ⟨areaIndex (2,4,5),true,(132751/1000000)⟩, ⟨areaIndex (0,3,4),true,(14731/40000)⟩,
   ⟨areaIndex (1,4,5),true,(57283/500000)⟩, ⟨areaIndex (3,5,9),true,(24251/250000)⟩, ⟨areaIndex (2,3,8),true,(179941/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(8917/50000)⟩, ⟨areaIndex (1,3,5),false,(215717/250000)⟩, ⟨areaIndex (0,3,5),false,(172993/250000)⟩,
   ⟨areaIndex (1,2,4),true,(108583/1000000)⟩, ⟨areaIndex (0,2,4),true,(40359/250000)⟩, ⟨areaIndex (3,4,7),true,(290221/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 33,[1, 75, 83, 12, 62],⟨areaIndex (4,5,8),true,(108033/1000000)⟩⟩, .regular ⟨.polynomial 34,[109, 13, 102, 16, 41],⟨areaIndex (0,3,5),true,(109177/500000)⟩⟩,
   .regular ⟨.polynomial 34,[10, 42, 103, 17, 14],⟨areaIndex (0,2,5),false,(588543/1000000)⟩⟩, .regular ⟨.polynomial 35,[111, 2, 104, 17, 43],⟨areaIndex (0,5,8),true,(62601/500000)⟩⟩,
   .regular ⟨.polynomial 36,[49, 78, 20, 79, 32],⟨areaIndex (4,5,8),true,(117229/1000000)⟩⟩, .regular ⟨.polynomial 37,[24, 105, 17, 112, 6, 54, 46],⟨areaIndex (0,4,7),true,(150171/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[23, 9, 25, 118, 8, 101, 13],⟨areaIndex (0,2,4),true,(167909/1000000)⟩⟩, .regular ⟨.polynomial 39,[75, 101, 28, 37, 20, 96, 29],⟨areaIndex (1,7,9),true,(13773/125000)⟩⟩,
   .regular ⟨.polynomial 9,[33, 1, 106, 27, 110, 92, 69],⟨areaIndex (0,3,7),true,(5409/50000)⟩⟩, .regular ⟨.polynomial 10,[46, 18, 98, 28, 15, 93, 32],⟨areaIndex (1,3,7),true,(163021/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[28, 94, 12, 104, 52, 42, 73],⟨areaIndex (0,2,7),true,(49909/500000)⟩⟩, .regular ⟨.polynomial 41,[23, 105, 14, 43, 102, 95, 74],⟨areaIndex (2,5,7),true,(24707/250000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(24707/250000)⟩, ⟨areaIndex (0,2,7),true,(49909/500000)⟩, ⟨areaIndex (1,3,7),true,(163021/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(5409/50000)⟩, ⟨areaIndex (1,7,9),true,(13773/125000)⟩, ⟨areaIndex (0,2,4),true,(167909/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(150171/1000000)⟩, ⟨areaIndex (4,5,8),true,(117229/1000000)⟩, ⟨areaIndex (0,5,8),true,(62601/500000)⟩,
   ⟨areaIndex (0,2,5),false,(588543/1000000)⟩, ⟨areaIndex (0,3,5),true,(109177/500000)⟩, ⟨areaIndex (4,5,8),true,(108033/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 42,[21, 50, 96, 103, 106, 24, 53],⟨areaIndex (1,4,7),true,(56861/500000)⟩⟩, .regular ⟨.polynomial 43,[97, 87, 92, 25, 96, 51, 54],⟨areaIndex (4,7,8),true,(20839/200000)⟩⟩,
   .regular ⟨.polynomial 44,[17, 5, 115, 4, 126, 25, 43],⟨areaIndex (0,1,4),true,(3343/25000)⟩⟩, .regular ⟨.polynomial 45,[8, 89, 116, 20, 123, 90, 55],⟨areaIndex (0,3,8),true,(133983/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[33, 11, 14, 99, 124, 91, 57],⟨areaIndex (0,4,8),true,(16313/100000)⟩⟩, .regular ⟨.polynomial 47,[114, 3, 36, 106, 26, 54, 80],⟨areaIndex (2,7,8),true,(48351/500000)⟩⟩,
   .regular ⟨.polynomial 48,[37, 87, 30, 49, 19, 43, 59],⟨areaIndex (4,7,9),true,(32767/200000)⟩⟩, .regular ⟨.polynomial 49,[45, 10, 9],⟨areaIndex (0,1,3),true,(79171/200000)⟩⟩,
   .regular ⟨.polynomial 50,[9, 118, 51],⟨areaIndex (0,2,9),true,(162063/500000)⟩⟩, .regular ⟨.polynomial 13,[8, 110, 7],⟨areaIndex (1,4,8),true,(310917/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[9, 14, 3],⟨areaIndex (1,4,9),true,(387741/1000000)⟩⟩, .regular ⟨.polynomial 52,[53, 15, 92],⟨areaIndex (1,5,9),true,(334733/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,5,9),true,(334733/1000000)⟩, ⟨areaIndex (1,4,9),true,(387741/1000000)⟩, ⟨areaIndex (1,4,8),true,(310917/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(162063/500000)⟩, ⟨areaIndex (0,1,3),true,(79171/200000)⟩, ⟨areaIndex (4,7,9),true,(32767/200000)⟩,
   ⟨areaIndex (2,7,8),true,(48351/500000)⟩, ⟨areaIndex (0,4,8),true,(16313/100000)⟩, ⟨areaIndex (0,3,8),true,(133983/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(3343/25000)⟩, ⟨areaIndex (4,7,8),true,(20839/200000)⟩, ⟨areaIndex (1,4,7),true,(56861/500000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 53,[56, 12, 62],⟨areaIndex (2,3,5),true,(26989/62500)⟩⟩, .regular ⟨.polynomial 54,[109, 7, 11],⟨areaIndex (2,4,8),true,(293897/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[110, 57, 7],⟨areaIndex (2,4,9),true,(388143/1000000)⟩⟩, .regular ⟨.polynomial 55,[15, 58, 96],⟨areaIndex (2,5,9),true,(5049/15625)⟩⟩,
   .regular ⟨.polynomial 15,[103, 102, 23],⟨areaIndex (3,4,5),true,(303229/1000000)⟩⟩, .regular ⟨.polynomial 56,[104, 66, 15],⟨areaIndex (3,4,7),true,(37677/125000)⟩⟩,
   .regular ⟨.polynomial 57,[30],⟨areaIndex (0,1,5),false,(301887/1000000)⟩⟩, .regular ⟨.polynomial 17,[2],⟨areaIndex (2,3,5),false,(696771/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[7],⟨areaIndex (3,4,5),false,(35511/62500)⟩⟩, .regular ⟨.polynomial 18,[52],⟨areaIndex (2,4,5),false,(295929/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[35],⟨areaIndex (2,3,4),false,(867249/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[102, 25, 26, 61, 14, 128, 120],⟨areaIndex (2,7,9),true,(135793/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(135793/1000000)⟩, ⟨areaIndex (2,3,4),false,(867249/1000000)⟩, ⟨areaIndex (2,4,5),false,(295929/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(35511/62500)⟩, ⟨areaIndex (2,3,5),false,(696771/1000000)⟩, ⟨areaIndex (0,1,5),false,(301887/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(37677/125000)⟩, ⟨areaIndex (3,4,5),true,(303229/1000000)⟩, ⟨areaIndex (2,5,9),true,(5049/15625)⟩,
   ⟨areaIndex (2,4,9),true,(388143/1000000)⟩, ⟨areaIndex (2,4,8),true,(293897/1000000)⟩, ⟨areaIndex (2,3,5),true,(26989/62500)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 7,5,8, true⟩,[103, 26, 27, 62, 32, 52, 110],⟨areaIndex (5,7,8),true,(129613/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[102, 1, 135, 26, 35, 12, 41],⟨areaIndex (3,5,7),true,(10351/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[103, 2, 136, 27, 22, 43, 109],⟨areaIndex (3,7,8),true,(112669/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,9, false⟩,[103, 114, 22, 23, 18, 124, 12],⟨areaIndex (2,8,9),true,(164903/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[103, 10, 27, 30, 152, 38, 141],⟨areaIndex (0,5,7),true,(108939/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,4,5, false⟩,[104, 116, 19, 47, 44, 12],⟨areaIndex (4,5,8),true,(11733/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,2,3, false⟩,[66, 28, 131, 29, 139, 61, 47],⟨areaIndex (2,3,7),true,(205717/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,2,9, false⟩,[67, 29, 132, 30, 136, 16, 3],⟨areaIndex (2,7,9),true,(38297/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[9, 14, 128, 1, 12, 15],⟨areaIndex (3,5,7),false,(192423/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[10, 120, 19, 50, 142, 108],⟨areaIndex (1,3,8),false,(97077/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[11, 121, 20, 51, 11],⟨areaIndex (2,3,8),false,(15011/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[15, 9, 35, 4, 161, 27, 159],⟨areaIndex (0,1,7),true,(33989/250000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(33989/250000)⟩, ⟨areaIndex (2,3,8),false,(15011/31250)⟩, ⟨areaIndex (1,3,8),false,(97077/200000)⟩,
   ⟨areaIndex (3,5,7),false,(192423/500000)⟩, ⟨areaIndex (2,7,9),true,(38297/250000)⟩, ⟨areaIndex (2,3,7),true,(205717/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(11733/100000)⟩, ⟨areaIndex (0,5,7),true,(108939/1000000)⟩, ⟨areaIndex (2,8,9),true,(164903/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(112669/1000000)⟩, ⟨areaIndex (3,5,7),true,(10351/62500)⟩, ⟨areaIndex (5,7,8),true,(129613/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,4), 7,1,5, true⟩,[71, 34, 30, 132, 143, 51, 64],⟨areaIndex (1,5,7),true,(17143/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[71, 12, 31, 37, 134, 53, 120],⟨areaIndex (3,7,9),true,(93727/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,4, false⟩,[17, 8, 124, 125, 114, 151],⟨areaIndex (0,4,8),false,(555779/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[18, 9, 125, 126, 42, 45, 10],⟨areaIndex (0,7,8),true,(115177/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,1,4, false⟩,[19, 10, 126, 127, 115, 55],⟨areaIndex (1,4,8),false,(116563/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,9, false⟩,[20, 11, 127, 128, 143, 30, 29],⟨areaIndex (1,8,9),true,(18081/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,4, false⟩,[21, 12, 128, 129, 19, 55],⟨areaIndex (2,4,8),false,(112323/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[22, 13, 129, 130, 23, 21],⟨areaIndex (2,5,8),false,(64639/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,9, false⟩,[23, 14, 130, 131, 141, 29, 28],⟨areaIndex (2,8,9),true,(89489/500000)⟩⟩, .support 58 ⟨areaIndex (0,2,3), areaIndex (0,2,5), areaIndex (2,3,5), (110889/40000)⟩ [25, 54] ⟨areaIndex (0,2,3),false,(221141/250000)⟩,
   .regular ⟨.polynomial 19,[147, 19],⟨areaIndex (1,3,4),true,(712519/1000000)⟩⟩, .regular ⟨.polynomial 20,[41, 20],⟨areaIndex (2,3,4),true,(716221/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(716221/1000000)⟩, ⟨areaIndex (1,3,4),true,(712519/1000000)⟩, ⟨areaIndex (0,2,3),false,(221141/250000)⟩,
   ⟨areaIndex (2,8,9),true,(89489/500000)⟩, ⟨areaIndex (2,5,8),false,(64639/125000)⟩, ⟨areaIndex (2,4,8),false,(112323/200000)⟩,
   ⟨areaIndex (1,8,9),true,(18081/100000)⟩, ⟨areaIndex (1,4,8),false,(116563/200000)⟩, ⟨areaIndex (0,7,8),true,(115177/1000000)⟩,
   ⟨areaIndex (0,4,8),false,(555779/1000000)⟩, ⟨areaIndex (3,7,9),true,(93727/1000000)⟩, ⟨areaIndex (1,5,7),true,(17143/125000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 21,[12, 51, 50],⟨areaIndex (0,1,3),true,(407157/1000000)⟩⟩, .regular ⟨.polynomial 59,[13, 9, 150],⟨areaIndex (0,1,8),true,(344133/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[51, 53, 19],⟨areaIndex (0,2,3),true,(82743/200000)⟩⟩, .regular ⟨.polynomial 60,[53, 14, 25],⟨areaIndex (1,3,5),true,(465781/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[15, 153, 27],⟨areaIndex (1,5,8),true,(359757/1000000)⟩⟩, .regular ⟨.polynomial 24,[22, 53, 27],⟨areaIndex (2,3,5),true,(470161/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[54, 48, 29],⟨areaIndex (2,5,8),true,(325143/1000000)⟩⟩, .regular ⟨.polynomial 26,[55, 23, 136],⟨areaIndex (2,5,9),true,(43127/125000)⟩⟩,
   .regular ⟨.polynomial 27,[143, 142, 26],⟨areaIndex (3,4,5),true,(30333/100000)⟩⟩, .regular ⟨.polynomial 28,[144, 30, 55],⟨areaIndex (3,4,7),true,(38733/125000)⟩⟩,
   .regular ⟨.polynomial 29,[7, 71, 178, 10, 38],⟨areaIndex (0,2,4),true,(87209/500000)⟩⟩, .regular ⟨.polynomial 30,[168, 72, 166, 11, 39],⟨areaIndex (1,2,4),true,(56657/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(56657/500000)⟩, ⟨areaIndex (0,2,4),true,(87209/500000)⟩, ⟨areaIndex (3,4,7),true,(38733/125000)⟩,
   ⟨areaIndex (3,4,5),true,(30333/100000)⟩, ⟨areaIndex (2,5,9),true,(43127/125000)⟩, ⟨areaIndex (2,5,8),true,(325143/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(470161/1000000)⟩, ⟨areaIndex (1,5,8),true,(359757/1000000)⟩, ⟨areaIndex (1,3,5),true,(465781/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(82743/200000)⟩, ⟨areaIndex (0,1,8),true,(344133/1000000)⟩, ⟨areaIndex (0,1,3),true,(407157/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 31,[9, 3, 70, 12, 40],⟨areaIndex (0,3,4),true,(202277/500000)⟩⟩, .regular ⟨.polynomial 61,[10, 144, 57, 158, 26],⟨areaIndex (0,3,9),true,(53019/500000)⟩⟩,
   .regular ⟨.polynomial 32,[137, 42, 171, 5, 14],⟨areaIndex (1,3,5),false,(207667/250000)⟩⟩, .regular ⟨.polynomial 1,[16, 149, 11, 150, 42],⟨areaIndex (1,3,8),true,(96433/500000)⟩⟩,
   .regular ⟨.polynomial 2,[16, 150, 10, 151, 43],⟨areaIndex (2,3,8),true,(48547/250000)⟩⟩, .regular ⟨.polynomial 3,[11, 148, 162, 151, 30],⟨areaIndex (3,5,9),true,(13629/125000)⟩⟩,
   .regular ⟨.polynomial 4,[63, 9, 179, 19, 142],⟨areaIndex (1,4,5),true,(125839/1000000)⟩⟩, .regular ⟨.polynomial 5,[8, 10, 180, 19, 143],⟨areaIndex (2,4,5),true,(140787/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[143, 46, 8, 11, 20],⟨areaIndex (1,4,5),false,(64307/200000)⟩⟩, .regular ⟨.polynomial 63,[2, 156, 59, 12, 144],⟨areaIndex (4,5,8),true,(59269/500000)⟩⟩,
   .regular ⟨.polynomial 34,[190, 13, 183, 16, 48],⟨areaIndex (0,3,5),true,(6077/25000)⟩⟩, .regular ⟨.polynomial 35,[191, 1, 184, 16, 49],⟨areaIndex (0,5,8),true,(139433/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(139433/1000000)⟩, ⟨areaIndex (0,3,5),true,(6077/25000)⟩, ⟨areaIndex (4,5,8),true,(59269/500000)⟩,
   ⟨areaIndex (1,4,5),false,(64307/200000)⟩, ⟨areaIndex (2,4,5),true,(140787/1000000)⟩, ⟨areaIndex (1,4,5),true,(125839/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(13629/125000)⟩, ⟨areaIndex (2,3,8),true,(48547/250000)⟩, ⟨areaIndex (1,3,8),true,(96433/500000)⟩,
   ⟨areaIndex (1,3,5),false,(207667/250000)⟩, ⟨areaIndex (0,3,9),true,(53019/500000)⟩, ⟨areaIndex (0,3,4),true,(202277/500000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 36,[62, 158, 19, 159, 38],⟨areaIndex (4,5,8),true,(128501/1000000)⟩⟩, .regular ⟨.polynomial 64,[20, 156, 31, 159, 39],⟨areaIndex (5,8,9),true,(25893/250000)⟩⟩,
   .regular ⟨.polynomial 37,[26, 45, 17, 75, 6, 77, 54],⟨areaIndex (0,4,7),true,(44323/250000)⟩⟩, .regular ⟨.polynomial 38,[24, 8, 27, 199, 14, 182, 12],⟨areaIndex (0,2,4),true,(94077/500000)⟩⟩,
   .regular ⟨.polynomial 39,[2, 182, 31, 39, 20, 177, 32],⟨areaIndex (1,7,9),true,(128143/1000000)⟩⟩, .regular ⟨.polynomial 9,[39, 1, 187, 29, 15, 173, 150],⟨areaIndex (0,3,7),true,(56681/500000)⟩⟩,
   .regular ⟨.polynomial 10,[51, 18, 179, 30, 14, 174, 35],⟨areaIndex (1,3,7),true,(173271/1000000)⟩⟩, .regular ⟨.polynomial 40,[30, 175, 18, 185, 76, 48, 154],⟨areaIndex (0,2,7),true,(23033/200000)⟩⟩,
   .regular ⟨.polynomial 41,[23, 186, 13, 49, 28, 176, 155],⟨areaIndex (2,5,7),true,(108923/1000000)⟩⟩, .regular ⟨.polynomial 42,[21, 55, 177, 29, 187, 24, 61],⟨areaIndex (1,4,7),true,(129589/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[178, 168, 76, 25, 68, 56, 62],⟨areaIndex (4,7,8),true,(124367/1000000)⟩⟩, .regular ⟨.polynomial 44,[16, 5, 196, 4, 207, 25, 50],⟨areaIndex (0,1,4),true,(153819/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(153819/1000000)⟩, ⟨areaIndex (4,7,8),true,(124367/1000000)⟩, ⟨areaIndex (1,4,7),true,(129589/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(108923/1000000)⟩, ⟨areaIndex (0,2,7),true,(23033/200000)⟩, ⟨areaIndex (1,3,7),true,(173271/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(56681/500000)⟩, ⟨areaIndex (1,7,9),true,(128143/1000000)⟩, ⟨areaIndex (0,2,4),true,(94077/500000)⟩,
   ⟨areaIndex (0,4,7),true,(44323/250000)⟩, ⟨areaIndex (5,8,9),true,(25893/250000)⟩, ⟨areaIndex (4,5,8),true,(128501/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 45,[8, 170, 197, 19, 204, 171, 62],⟨areaIndex (0,3,8),true,(149383/1000000)⟩⟩, .regular ⟨.polynomial 46,[34, 12, 14, 71, 205, 172, 65],⟨areaIndex (0,4,8),true,(95621/500000)⟩⟩,
   .regular ⟨.polynomial 65,[161, 42, 195, 13, 26, 172, 38],⟨areaIndex (1,5,8),false,(153579/250000)⟩⟩, .regular ⟨.polynomial 47,[196, 4, 39, 188, 27, 60, 162],⟨areaIndex (2,7,8),true,(20337/200000)⟩⟩,
   .regular ⟨.polynomial 66,[34, 198, 17, 56, 208, 50, 42],⟨areaIndex (5,7,9),true,(101381/1000000)⟩⟩, .regular ⟨.polynomial 48,[41, 0, 32, 57, 21, 51, 69],⟨areaIndex (4,7,9),true,(189837/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[71, 203, 21],⟨areaIndex (0,1,4),false,(265211/500000)⟩⟩, .regular ⟨.polynomial 50,[11, 201, 59],⟨areaIndex (0,2,9),true,(361353/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[10, 193, 9],⟨areaIndex (1,4,8),true,(86739/250000)⟩⟩, .regular ⟨.polynomial 51,[11, 16, 3],⟨areaIndex (1,4,9),true,(447569/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[57, 17, 5],⟨areaIndex (1,5,9),true,(91667/250000)⟩⟩, .regular ⟨.polynomial 53,[64, 14, 69],⟨areaIndex (2,3,5),true,(7504/15625)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(7504/15625)⟩, ⟨areaIndex (1,5,9),true,(91667/250000)⟩, ⟨areaIndex (1,4,9),true,(447569/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(86739/250000)⟩, ⟨areaIndex (0,2,9),true,(361353/1000000)⟩, ⟨areaIndex (0,1,4),false,(265211/500000)⟩,
   ⟨areaIndex (4,7,9),true,(189837/1000000)⟩, ⟨areaIndex (5,7,9),true,(101381/1000000)⟩, ⟨areaIndex (2,7,8),true,(20337/200000)⟩,
   ⟨areaIndex (1,5,8),false,(153579/250000)⟩, ⟨areaIndex (0,4,8),true,(95621/500000)⟩, ⟨areaIndex (0,3,8),true,(149383/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 54,[192, 8, 13],⟨areaIndex (2,4,8),true,(79763/250000)⟩⟩, .regular ⟨.polynomial 14,[193, 65, 7],⟨areaIndex (2,4,9),true,(17441/40000)⟩⟩,
   .regular ⟨.polynomial 68,[17, 10, 73],⟨areaIndex (2,5,8),true,(340221/1000000)⟩⟩, .regular ⟨.polynomial 15,[186, 185, 26],⟨areaIndex (3,4,5),true,(314501/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[187, 73, 17],⟨areaIndex (3,4,7),true,(82509/250000)⟩⟩, .regular ⟨.polynomial 17,[1],⟨areaIndex (2,3,5),false,(685499/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[6],⟨areaIndex (3,4,5),false,(8121/15625)⟩⟩, .regular ⟨.polynomial 18,[55],⟨areaIndex (2,4,5),false,(283779/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[36],⟨areaIndex (2,3,4),false,(859213/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[182, 73, 215, 25, 34, 9, 39],⟨areaIndex (3,5,7),true,(94183/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[183, 74, 216, 26, 21, 41, 189],⟨areaIndex (3,7,8),true,(23801/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[184, 75, 217, 27, 35, 8, 33],⟨areaIndex (5,7,8),true,(143199/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(143199/1000000)⟩, ⟨areaIndex (3,7,8),true,(23801/200000)⟩, ⟨areaIndex (3,5,7),true,(94183/500000)⟩,
   ⟨areaIndex (2,3,4),false,(859213/1000000)⟩, ⟨areaIndex (2,4,5),false,(283779/1000000)⟩, ⟨areaIndex (3,4,5),false,(8121/15625)⟩,
   ⟨areaIndex (2,3,5),false,(685499/1000000)⟩, ⟨areaIndex (3,4,7),true,(82509/250000)⟩, ⟨areaIndex (3,4,5),true,(314501/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(340221/1000000)⟩, ⟨areaIndex (2,4,9),true,(17441/40000)⟩, ⟨areaIndex (2,4,8),true,(79763/250000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,2,9, false⟩,[184, 195, 22, 23, 16, 205, 10],⟨areaIndex (2,8,9),true,(182761/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[184, 8, 27, 30, 233, 38, 222],⟨areaIndex (0,5,7),true,(57373/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,1,3, true⟩,[185, 197, 17, 46, 185],⟨areaIndex (1,3,8),false,(90877/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,4,5, false⟩,[186, 198, 18, 47, 44, 11],⟨areaIndex (4,5,8),true,(27019/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,2,3, false⟩,[71, 29, 213, 30, 221, 64, 47],⟨areaIndex (2,3,7),true,(107473/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,2,9, false⟩,[72, 30, 214, 31, 218, 15, 4],⟨areaIndex (2,7,9),true,(83847/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,0,4, false⟩,[27, 6, 215, 77, 23, 227, 75],⟨areaIndex (0,4,7),false,(451651/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[10, 14, 211, 2, 10],⟨areaIndex (3,4,7),false,(551267/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[11, 15, 212, 3, 14, 16],⟨areaIndex (3,5,7),false,(22571/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[12, 204, 20, 52, 12],⟨areaIndex (2,3,8),false,(447161/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,1,5, true⟩,[75, 35, 30, 214, 225, 51, 65],⟨areaIndex (1,5,7),true,(143119/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[75, 11, 31, 38, 245, 243, 69],⟨areaIndex (0,1,7),true,(145897/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(145897/1000000)⟩, ⟨areaIndex (1,5,7),true,(143119/1000000)⟩, ⟨areaIndex (2,3,8),false,(447161/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(22571/62500)⟩, ⟨areaIndex (3,4,7),false,(551267/1000000)⟩, ⟨areaIndex (0,4,7),false,(451651/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(83847/500000)⟩, ⟨areaIndex (2,3,7),true,(107473/500000)⟩, ⟨areaIndex (4,5,8),true,(27019/200000)⟩,
   ⟨areaIndex (1,3,8),false,(90877/200000)⟩, ⟨areaIndex (0,5,7),true,(57373/500000)⟩, ⟨areaIndex (2,8,9),true,(182761/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[76, 12, 32, 39, 217, 54, 203],⟨areaIndex (3,7,9),true,(12019/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[18, 9, 207, 208, 43, 46, 11],⟨areaIndex (0,7,8),true,(15631/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,1,4, false⟩,[19, 10, 208, 209, 197, 55],⟨areaIndex (1,4,8),false,(68971/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,9, false⟩,[20, 11, 209, 210, 225, 29, 28],⟨areaIndex (1,8,9),true,(205413/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,4, false⟩,[21, 12, 210, 211, 19, 56],⟨areaIndex (2,4,8),false,(526537/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,2, false⟩,[9, 42, 18, 212, 234, 65, 231],⟨areaIndex (1,2,8),true,(19477/200000)⟩⟩,
   .regular ⟨.polynomial 19,[227, 19],⟨areaIndex (1,3,4),true,(143771/200000)⟩⟩, .regular ⟨.polynomial 20,[39, 20],⟨areaIndex (2,3,4),true,(36377/50000)⟩⟩,
   .regular ⟨.polynomial 59,[8, 6, 229],⟨areaIndex (0,1,8),true,(72789/200000)⟩⟩, .regular ⟨.polynomial 22,[49, 51, 16],⟨areaIndex (0,2,3),true,(443473/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[51, 11, 24],⟨areaIndex (1,3,5),true,(126189/250000)⟩⟩, .regular ⟨.polynomial 23,[12, 232, 23],⟨areaIndex (1,5,8),true,(189659/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(189659/500000)⟩, ⟨areaIndex (1,3,5),true,(126189/250000)⟩, ⟨areaIndex (0,2,3),true,(443473/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(72789/200000)⟩, ⟨areaIndex (2,3,4),true,(36377/50000)⟩, ⟨areaIndex (1,3,4),true,(143771/200000)⟩,
   ⟨areaIndex (1,2,8),true,(19477/200000)⟩, ⟨areaIndex (2,4,8),false,(526537/1000000)⟩, ⟨areaIndex (1,8,9),true,(205413/1000000)⟩,
   ⟨areaIndex (1,4,8),false,(68971/125000)⟩, ⟨areaIndex (0,7,8),true,(15631/125000)⟩, ⟨areaIndex (3,7,9),true,(12019/125000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 24,[19, 51, 26],⟨areaIndex (2,3,5),true,(102447/200000)⟩⟩, .regular ⟨.polynomial 27,[220, 219, 21],⟨areaIndex (3,4,5),true,(64219/200000)⟩⟩,
   .regular ⟨.polynomial 28,[221, 27, 51],⟨areaIndex (3,4,7),true,(84093/250000)⟩⟩, .regular ⟨.polynomial 30,[244, 67, 242, 7, 33],⟨areaIndex (1,2,4),true,(117803/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[0, 233, 241, 8, 209],⟨areaIndex (1,2,3),true,(5919/62500)⟩⟩, .regular ⟨.polynomial 31,[7, 3, 66, 9, 35],⟨areaIndex (0,3,4),true,(93143/200000)⟩⟩,
   .regular ⟨.polynomial 61,[8, 221, 53, 235, 20],⟨areaIndex (0,3,9),true,(123301/1000000)⟩⟩, .regular ⟨.polynomial 32,[214, 37, 2, 5, 11],⟨areaIndex (1,3,5),false,(160173/200000)⟩⟩,
   .regular ⟨.polynomial 1,[13, 226, 9, 227, 37],⟨areaIndex (1,3,8),true,(43789/200000)⟩⟩, .regular ⟨.polynomial 2,[13, 227, 8, 228, 38],⟨areaIndex (2,3,8),true,(110919/500000)⟩⟩,
   .regular ⟨.polynomial 3,[9, 225, 239, 228, 24],⟨areaIndex (3,5,9),true,(31469/250000)⟩⟩, .regular ⟨.polynomial 4,[59, 9, 256, 16, 219],⟨areaIndex (1,4,5),true,(68467/500000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(68467/500000)⟩, ⟨areaIndex (3,5,9),true,(31469/250000)⟩, ⟨areaIndex (2,3,8),true,(110919/500000)⟩,
   ⟨areaIndex (1,3,8),true,(43789/200000)⟩, ⟨areaIndex (1,3,5),false,(160173/200000)⟩, ⟨areaIndex (0,3,9),true,(123301/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(93143/200000)⟩, ⟨areaIndex (1,2,3),true,(5919/62500)⟩, ⟨areaIndex (1,2,4),true,(117803/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(84093/250000)⟩, ⟨areaIndex (3,4,5),true,(64219/200000)⟩, ⟨areaIndex (2,3,5),true,(102447/200000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 62,[8, 10, 0, 16, 219],⟨areaIndex (2,4,5),true,(153689/1000000)⟩⟩, .regular ⟨.polynomial 62,[220, 41, 9, 11, 17],⟨areaIndex (1,4,5),false,(296849/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[2, 233, 53, 12, 221],⟨areaIndex (4,5,8),true,(69403/500000)⟩⟩, .regular ⟨.polynomial 70,[271, 0, 260, 15, 1],⟨areaIndex (0,5,8),true,(162323/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[268, 14, 261, 15, 44],⟨areaIndex (0,3,5),true,(136549/500000)⟩⟩, .regular ⟨.polynomial 36,[56, 235, 17, 236, 38],⟨areaIndex (4,5,8),true,(18581/125000)⟩⟩,
   .regular ⟨.polynomial 64,[18, 233, 26, 236, 39],⟨areaIndex (5,8,9),true,(59839/500000)⟩⟩, .regular ⟨.polynomial 37,[49, 36, 17, 71, 6, 73, 23],⟨areaIndex (0,5,7),false,(175389/500000)⟩⟩,
   .regular ⟨.polynomial 37,[24, 42, 18, 72, 7, 74, 50],⟨areaIndex (0,4,7),true,(201143/1000000)⟩⟩, .regular ⟨.polynomial 38,[23, 9, 25, 277, 15, 260, 13],⟨areaIndex (0,2,4),true,(26799/125000)⟩⟩,
   .regular ⟨.polynomial 71,[0, 255, 250, 25, 1, 28, 31],⟨areaIndex (0,2,7),true,(132979/1000000)⟩⟩, .regular ⟨.polynomial 72,[27, 256, 20, 29, 251, 14, 32],⟨areaIndex (2,3,7),true,(218897/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(218897/1000000)⟩, ⟨areaIndex (0,2,7),true,(132979/1000000)⟩, ⟨areaIndex (0,2,4),true,(26799/125000)⟩,
   ⟨areaIndex (0,4,7),true,(201143/1000000)⟩, ⟨areaIndex (0,5,7),false,(175389/500000)⟩, ⟨areaIndex (5,8,9),true,(59839/500000)⟩,
   ⟨areaIndex (4,5,8),true,(18581/125000)⟩, ⟨areaIndex (0,3,5),true,(136549/500000)⟩, ⟨areaIndex (0,5,8),true,(162323/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(69403/500000)⟩, ⟨areaIndex (1,4,5),false,(296849/1000000)⟩, ⟨areaIndex (2,4,5),true,(153689/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 9,[35, 2, 266, 28, 17, 252, 229],⟨areaIndex (0,3,7),true,(15019/125000)⟩⟩, .regular ⟨.polynomial 10,[50, 21, 258, 29, 16, 253, 32],⟨areaIndex (1,3,7),true,(96899/500000)⟩⟩,
   .regular ⟨.polynomial 41,[24, 264, 14, 2, 27, 254, 233],⟨areaIndex (2,5,7),true,(119393/1000000)⟩⟩, .regular ⟨.polynomial 42,[23, 53, 255, 28, 265, 25, 57],⟨areaIndex (1,4,7),true,(144411/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[256, 246, 72, 26, 63, 54, 58],⟨areaIndex (4,7,8),true,(73959/500000)⟩⟩, .regular ⟨.polynomial 44,[17, 4, 274, 3, 285, 26, 44],⟨areaIndex (0,1,4),true,(22761/125000)⟩⟩,
   .regular ⟨.polynomial 45,[8, 248, 275, 20, 282, 249, 58],⟨areaIndex (0,3,8),true,(173439/1000000)⟩⟩, .regular ⟨.polynomial 47,[26, 2, 35, 264, 27, 56, 238],⟨areaIndex (2,7,8),true,(106993/1000000)⟩⟩,
   .regular ⟨.polynomial 73,[6, 45, 58],⟨areaIndex (1,3,5),true,(525283/1000000)⟩⟩, .regular ⟨.polynomial 13,[5, 266, 4],⟨areaIndex (1,4,8),true,(385329/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[10, 7, 60],⟨areaIndex (2,3,5),true,(8229/15625)⟩⟩, .regular ⟨.polynomial 53,[65, 11, 8],⟨areaIndex (3,5,7),false,(347209/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(347209/1000000)⟩, ⟨areaIndex (2,3,5),true,(8229/15625)⟩, ⟨areaIndex (1,4,8),true,(385329/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(525283/1000000)⟩, ⟨areaIndex (2,7,8),true,(106993/1000000)⟩, ⟨areaIndex (0,3,8),true,(173439/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(22761/125000)⟩, ⟨areaIndex (4,7,8),true,(73959/500000)⟩, ⟨areaIndex (1,4,7),true,(144411/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(119393/1000000)⟩, ⟨areaIndex (1,3,7),true,(96899/500000)⟩, ⟨areaIndex (0,3,7),true,(15019/125000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 54,[264, 4, 7],⟨areaIndex (2,4,8),true,(347911/1000000)⟩⟩, .regular ⟨.polynomial 68,[10, 5, 61],⟨areaIndex (2,5,8),true,(73917/200000)⟩⟩,
   .regular ⟨.polynomial 15,[257, 256, 20],⟨areaIndex (3,4,5),true,(41831/125000)⟩⟩, .regular ⟨.polynomial 56,[258, 64, 10],⟨areaIndex (3,4,7),true,(359923/1000000)⟩⟩,
   .support 74 ⟨areaIndex (0,3,5), areaIndex (0,5,7), areaIndex (3,5,7), (1023/1000)⟩ [4, 20] ⟨areaIndex (0,3,5),false,(52839/100000)⟩, .regular ⟨.polynomial 75,[36],⟨areaIndex (1,2,5),true,(5919/62500)⟩⟩,
   .regular ⟨.polynomial 17,[3],⟨areaIndex (2,3,5),false,(83169/125000)⟩⟩, .regular ⟨.polynomial 17,[8],⟨areaIndex (3,4,5),false,(7396/15625)⟩⟩,
   .regular ⟨.polynomial 18,[48],⟨areaIndex (2,4,5),false,(13623/50000)⟩⟩, .regular ⟨.polynomial 18,[32],⟨areaIndex (2,3,4),false,(846311/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[255, 64, 288, 23, 29, 11, 35],⟨areaIndex (3,5,7),true,(53789/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[256, 65, 289, 24, 16, 37, 262],⟨areaIndex (3,7,8),true,(129701/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(129701/1000000)⟩, ⟨areaIndex (3,5,7),true,(53789/250000)⟩, ⟨areaIndex (2,3,4),false,(846311/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(13623/50000)⟩, ⟨areaIndex (3,4,5),false,(7396/15625)⟩, ⟨areaIndex (2,3,5),false,(83169/125000)⟩,
   ⟨areaIndex (1,2,5),true,(5919/62500)⟩, ⟨areaIndex (0,3,5),false,(52839/100000)⟩, ⟨areaIndex (3,4,7),true,(359923/1000000)⟩,
   ⟨areaIndex (3,4,5),true,(41831/125000)⟩, ⟨areaIndex (2,5,8),true,(73917/200000)⟩, ⟨areaIndex (2,4,8),true,(347911/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[257, 66, 290, 25, 32, 10, 29],⟨areaIndex (5,7,8),true,(163471/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[256, 9, 21, 23, 305, 32, 294],⟨areaIndex (0,5,7),true,(763/6250)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,4,5, false⟩,[257, 269, 16, 41, 38, 11],⟨areaIndex (4,5,8),true,(158423/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,2,3, false⟩,[60, 22, 284, 23, 46, 55, 41],⟨areaIndex (2,3,7),true,(234641/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[6, 12, 280, 0, 10, 19, 40],⟨areaIndex (1,5,7),true,(2402/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[7, 272, 16, 43, 7],⟨areaIndex (2,3,8),false,(2027/5000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,2,5, false⟩,[8, 273, 17, 44, 11, 9],⟨areaIndex (2,5,8),false,(122313/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[12, 8, 28, 3, 12],⟨areaIndex (2,3,7),false,(330803/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[13, 9, 29, 4, 13],⟨areaIndex (3,5,7),false,(155659/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[2, 8, 25, 30, 315, 313, 60],⟨areaIndex (0,1,7),true,(159119/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[3, 9, 26, 31, 287, 47, 273],⟨areaIndex (3,7,9),true,(100189/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,4,8, true⟩,[4, 10, 27, 32, 22, 8],⟨areaIndex (4,7,8),true,(15089/100000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(15089/100000)⟩, ⟨areaIndex (3,7,9),true,(100189/1000000)⟩, ⟨areaIndex (0,1,7),true,(159119/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(155659/500000)⟩, ⟨areaIndex (2,3,7),false,(330803/1000000)⟩, ⟨areaIndex (2,5,8),false,(122313/250000)⟩,
   ⟨areaIndex (2,3,8),false,(2027/5000)⟩, ⟨areaIndex (1,5,7),true,(2402/15625)⟩, ⟨areaIndex (2,3,7),true,(234641/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(158423/1000000)⟩, ⟨areaIndex (0,5,7),true,(763/6250)⟩, ⟨areaIndex (5,7,8),true,(163471/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[16, 9, 278, 279, 35, 39, 10],⟨areaIndex (0,7,8),true,(136443/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,4, false⟩,[17, 10, 279, 280, 268, 49],⟨areaIndex (1,4,8),false,(516007/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, false⟩,[18, 11, 280, 281, 66, 27],⟨areaIndex (2,3,8),true,(246417/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,4,5, true⟩,[19, 12, 281, 282, 19],⟨areaIndex (4,5,8),false,(17959/62500)⟩⟩,
   .regular ⟨.polynomial 19,[297, 16],⟨areaIndex (1,3,4),true,(729551/1000000)⟩⟩, .regular ⟨.polynomial 20,[33, 17],⟨areaIndex (2,3,4),true,(92943/125000)⟩⟩,
   .regular ⟨.polynomial 59,[8, 5, 299],⟨areaIndex (0,1,8),true,(194281/500000)⟩⟩, .regular ⟨.polynomial 22,[44, 42, 15],⟨areaIndex (0,2,3),true,(121943/250000)⟩⟩,
   .regular ⟨.polynomial 60,[42, 15, 21],⟨areaIndex (1,3,5),true,(281341/500000)⟩⟩, .regular ⟨.polynomial 76,[41, 302, 9],⟨areaIndex (1,4,8),true,(388301/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[17, 303, 21],⟨areaIndex (1,5,8),true,(410199/1000000)⟩⟩, .regular ⟨.polynomial 24,[19, 44, 24],⟨areaIndex (2,3,5),true,(56919/100000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(56919/100000)⟩, ⟨areaIndex (1,5,8),true,(410199/1000000)⟩, ⟨areaIndex (1,4,8),true,(388301/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(281341/500000)⟩, ⟨areaIndex (0,2,3),true,(121943/250000)⟩, ⟨areaIndex (0,1,8),true,(194281/500000)⟩,
   ⟨areaIndex (2,3,4),true,(92943/125000)⟩, ⟨areaIndex (1,3,4),true,(729551/1000000)⟩, ⟨areaIndex (4,5,8),false,(17959/62500)⟩,
   ⟨areaIndex (2,3,8),true,(246417/1000000)⟩, ⟨areaIndex (1,4,8),false,(516007/1000000)⟩, ⟨areaIndex (0,7,8),true,(136443/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 27,[291, 290, 21],⟨areaIndex (3,4,5),true,(344423/1000000)⟩⟩, .regular ⟨.polynomial 28,[292, 25, 13],⟨areaIndex (3,4,7),true,(373591/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[69, 61, 32, 8, 31],⟨areaIndex (1,2,4),true,(127709/1000000)⟩⟩, .regular ⟨.polynomial 69,[0, 304, 312, 9, 280],⟨areaIndex (1,2,3),true,(97607/1000000)⟩⟩,
   .regular ⟨.polynomial 77,[0, 44, 314, 13, 20],⟨areaIndex (1,2,8),true,(20169/200000)⟩⟩, .regular ⟨.polynomial 31,[9, 4, 60, 11, 34],⟨areaIndex (0,3,4),true,(55769/100000)⟩⟩,
   .regular ⟨.polynomial 61,[10, 293, 47, 307, 24],⟨areaIndex (0,3,9),true,(151683/1000000)⟩⟩, .regular ⟨.polynomial 32,[286, 36, 3, 6, 13],⟨areaIndex (1,3,5),false,(377539/500000)⟩⟩,
   .regular ⟨.polynomial 4,[50, 7, 325, 15, 288],⟨areaIndex (1,4,5),true,(153803/1000000)⟩⟩, .regular ⟨.polynomial 62,[6, 8, 0, 15, 288],⟨areaIndex (2,4,5),true,(44263/250000)⟩⟩,
   .regular ⟨.polynomial 78,[338, 10, 65, 40, 2],⟨areaIndex (0,2,5),true,(104357/1000000)⟩⟩, .regular ⟨.polynomial 79,[339, 10, 328, 14, 42],⟨areaIndex (1,4,5),true,(19957/125000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(19957/125000)⟩, ⟨areaIndex (0,2,5),true,(104357/1000000)⟩, ⟨areaIndex (2,4,5),true,(44263/250000)⟩,
   ⟨areaIndex (1,4,5),true,(153803/1000000)⟩, ⟨areaIndex (1,3,5),false,(377539/500000)⟩, ⟨areaIndex (0,3,9),true,(151683/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(55769/100000)⟩, ⟨areaIndex (1,2,8),true,(20169/200000)⟩, ⟨areaIndex (1,2,3),true,(97607/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(127709/1000000)⟩, ⟨areaIndex (3,4,7),true,(373591/1000000)⟩, ⟨areaIndex (3,4,5),true,(344423/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 34,[1, 11, 329, 12, 39],⟨areaIndex (0,3,5),true,(81551/250000)⟩⟩, .regular ⟨.polynomial 34,[44, 40, 330, 13, 12],⟨areaIndex (0,2,5),false,(264299/1000000)⟩⟩,
   .regular ⟨.polynomial 80,[61, 59, 36, 34, 29],⟨areaIndex (0,2,7),true,(138091/1000000)⟩⟩, .regular ⟨.polynomial 36,[17, 305, 16, 306, 23],⟨areaIndex (1,3,8),true,(258437/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[22, 38, 15, 1, 6, 63, 45],⟨areaIndex (0,4,7),true,(239883/1000000)⟩⟩, .regular ⟨.polynomial 38,[21, 5, 23, 345, 11, 47, 9],⟨areaIndex (0,2,4),true,(132331/500000)⟩⟩,
   .regular ⟨.polynomial 71,[0, 323, 318, 23, 1, 13, 28],⟨areaIndex (0,2,7),true,(164611/1000000)⟩⟩, .regular ⟨.polynomial 72,[25, 324, 17, 14, 319, 3, 29],⟨areaIndex (2,3,7),true,(253599/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[33, 2, 334, 26, 13, 320, 297],⟨areaIndex (0,3,7),true,(26447/200000)⟩⟩, .regular ⟨.polynomial 41,[20, 331, 9, 1, 24, 321, 300],⟨areaIndex (2,5,7),true,(139599/1000000)⟩⟩,
   .regular ⟨.polynomial 81,[8, 9, 51],⟨areaIndex (0,2,3),false,(603447/1000000)⟩⟩, .regular ⟨.polynomial 53,[52, 3, 1],⟨areaIndex (3,5,7),false,(136077/500000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(136077/500000)⟩, ⟨areaIndex (0,2,3),false,(603447/1000000)⟩, ⟨areaIndex (2,5,7),true,(139599/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(26447/200000)⟩, ⟨areaIndex (2,3,7),true,(253599/1000000)⟩, ⟨areaIndex (0,2,7),true,(164611/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(132331/500000)⟩, ⟨areaIndex (0,4,7),true,(239883/1000000)⟩, ⟨areaIndex (1,3,8),true,(258437/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(138091/1000000)⟩, ⟨areaIndex (0,2,5),false,(264299/1000000)⟩, ⟨areaIndex (0,3,5),true,(81551/250000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.support 74 ⟨areaIndex (0,3,5), areaIndex (0,5,7), areaIndex (3,5,7), (1023/1000)⟩ [11, 0] ⟨areaIndex (0,5,7),true,(5297/31250)⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(5297/31250)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def zeroTest : BaryTest := ⟨(0,2,3), 7,5,7, true⟩

def zeroInputs : List Endpoint := [⟨areaIndex (0,2,3),false,(603447/1000000)⟩, ⟨areaIndex (2,3,7),true,(253599/1000000)⟩, ⟨areaIndex (0,3,7),true,(26447/200000)⟩,
   ⟨areaIndex (0,2,7),true,(164611/1000000)⟩, ⟨areaIndex (0,5,7),true,(5297/31250)⟩, ⟨areaIndex (2,5,7),true,(139599/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(136077/500000)⟩]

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
  have hb25 := replay_sound hs hx hr hb24 steps24_checked
  have hb26 := replay_sound hs hx hr hb25 steps25_checked
  have hsub : zeroInputs.all (state25.contains) = true := by decide +kernel
  have hz : ∀ e ∈ zeroInputs, e.Holds (areaVars W) := fun e he =>
    hb26 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))
  have hc : zeroTest.upperAt facts (scalarBox zeroInputs) = some (-740556753/201149000000) := by decide +kernel
  have hh := zeroTest.upperAt_sound hs (scalarBox_sound hx hz) hc
  norm_num [BaryTest.target,zeroTest,Bracket.eval,sgArea,sarea_self₁₃,sarea_self₂₃] at hh


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmpmmpStage0
