module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage AB_EF/rmpmpm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmpmpmStage0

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
   Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) false, Bracket.fact (0,2,7) true,
   Bracket.fact (3,5,7) true, Bracket.fact (0,2,8) true, Bracket.fact (1,4,7) false,
   Bracket.fact (1,5,7) false, Bracket.fact (1,5,8) false, Bracket.fact (0,8,9) false,
   Bracket.fact (1,4,8) false, Bracket.fact (2,4,8) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(241351/250000)⟩, ⟨areaIndex (2,3,4),false,(869571287/1000000000)⟩, ⟨areaIndex (1,3,5),false,(990173713/1000000000)⟩,
   ⟨areaIndex (1,3,4),false,(894341/1000000)⟩, ⟨areaIndex (0,3,5),false,(880189/1000000)⟩, ⟨areaIndex (0,3,4),false,(212224997253/250000000000)⟩,
   ⟨areaIndex (0,1,8),false,(160428189581/200000000000)⟩, ⟨areaIndex (0,1,5),false,(519185642973/1000000000000)⟩, ⟨areaIndex (0,1,3),false,(176095620581/200000000000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,7),true,(279/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(279/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(279/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(105659/1000000)⟩, ⟨areaIndex (2,3,8),true,(93/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(347/500)⟩,
   ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(105659/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(93/1000)⟩, ⟨areaIndex (1,3,8),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩,
   ⟨areaIndex (1,3,4),true,(347/500)⟩, ⟨areaIndex (1,2,8),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,5),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩,
   ⟨areaIndex (0,8,9),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,2,8),true,(279/1000)⟩,
   ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(29530330753/200000000000)⟩, ⟨areaIndex (0,1,8),true,(279/1000)⟩,
   ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(105659/1000000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (241351/250000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (880189/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,1,8) true false
      [((1),[1, 11]), ((-1),[0, 1]), ((1),[0, 10])] (160428189581/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,5) true false
      [((1),[1, 5]), ((-1),[0, 1])] (519185642973/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (105659/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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

def relation0 : Relation := .fan (1,3,4) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (2,3,4) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (2,3,4) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨1,3,4,7,8⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨3,1,4,7,8⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨4,1,2,3,7⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .six 1 8 2 3 4 7

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .six 2 4 0 3 5 8

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .six 2 4 1 3 7 8

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .six 3 5 0 2 4 8

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .affine (0,1,3,7)

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .affine (0,2,3,7)

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .affine (0,3,5,8)

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .affine (1,4,7,8)

def clause13 : Clause := [(relation13.index facts true).getD []]

def terms14 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause14 : Clause := [(terms14.index facts).getD []]

theorem clause14_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause14).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms14 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms14,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms15 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause15 : Clause := [(terms15.index facts).getD []]

theorem clause15_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause15).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms15 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms15,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation16 : Relation := .fan (0,1,8) 7

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .fan (0,3,5) 8

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .fan (0,3,9) 7

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .fan (1,5,8) 7

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .plucker ⟨4,0,2,3,5⟩

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 2 7 1 3 4 5

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .six 4 7 1 2 3 5

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (2,5,7,8)

def clause23 : Clause := [(relation23.index facts true).getD []]

def terms24 : SignedPoly := [((0),[]), ((1),[(0,4,5)]), ((-1),[(0,1,5)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.1
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms25 : SignedPoly := [((-1),[(0,1,8),(1,4,8)]), ((-1023/1000),[(0,1,8)]), ((1023/1000),[(0,1,4)])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms25 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 0) (c := 5) (d := 4) (e := 8) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation26 : Relation := .affine (1,3,4,7)

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .fan (0,1,3) 7

def clause27 : Clause := [(relation27.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   clause14_holds S hs,
   clause15_holds S hs,
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   clause24_holds S hs,
   clause25_holds S hs,
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[3, 31, 16],⟨areaIndex (1,4,8),false,(708341/1000000)⟩⟩, .regular ⟨.polynomial 1,[2, 25, 22],⟨areaIndex (3,4,7),false,(170893/250000)⟩⟩,
   .regular ⟨.polynomial 2,[3, 25, 18],⟨areaIndex (2,4,8),false,(170893/250000)⟩⟩, .regular ⟨.polynomial 3,[36, 30, 34, 31, 2],⟨areaIndex (1,3,7),true,(103327/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[37, 17, 0, 20, 2],⟨areaIndex (1,3,8),true,(27119/250000)⟩⟩, .regular ⟨.polynomial 5,[42, 22, 38, 26, 6],⟨areaIndex (1,4,7),true,(104061/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[32, 33, 23, 40, 27, 1, 5],⟨areaIndex (2,3,7),true,(141989/1000000)⟩⟩, .regular ⟨.polynomial 7,[53, 27, 21, 56, 51, 29, 8],⟨areaIndex (0,5,8),true,(116607/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[21, 45, 35, 34, 3, 29, 5],⟨areaIndex (1,3,7),true,(121829/1000000)⟩⟩, .regular ⟨.polynomial 9,[58, 23, 29, 55, 56, 27, 9],⟨areaIndex (0,4,8),true,(121731/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[61, 55, 1],⟨areaIndex (0,1,3),true,(307829/1000000)⟩⟩, .regular ⟨.polynomial 11,[59, 56, 4],⟨areaIndex (0,2,3),true,(327989/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(327989/1000000)⟩, ⟨areaIndex (0,1,3),true,(307829/1000000)⟩, ⟨areaIndex (0,4,8),true,(121731/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(121829/1000000)⟩, ⟨areaIndex (0,5,8),true,(116607/1000000)⟩, ⟨areaIndex (2,3,7),true,(141989/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(104061/1000000)⟩, ⟨areaIndex (1,3,8),true,(27119/250000)⟩, ⟨areaIndex (1,3,7),true,(103327/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(170893/250000)⟩, ⟨areaIndex (3,4,7),false,(170893/250000)⟩, ⟨areaIndex (1,4,8),false,(708341/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[56, 4, 26],⟨areaIndex (0,3,5),true,(302607/1000000)⟩⟩, .regular ⟨.polynomial 13,[7, 40, 23],⟨areaIndex (1,4,8),true,(290061/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[32],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 14,[40],⟨areaIndex (3,4,5),false,(153/500)⟩⟩,
   .regular ⟨.polynomial 15,[42],⟨areaIndex (2,4,5),false,(153/500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,3,9, true⟩,[23, 44, 58, 68, 60, 47, 29],⟨areaIndex (3,7,9),true,(28641/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,4,5, false⟩,[24, 45, 59, 69, 60, 47, 29],⟨areaIndex (4,5,7),true,(94467/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,3, false⟩,[24, 35, 9, 63, 8, 52],⟨areaIndex (1,3,8),true,(109753/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,2,3, false⟩,[25, 36, 10, 64, 8, 46],⟨areaIndex (2,3,8),true,(55981/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,0,1, true⟩,[25, 35, 13, 65, 29, 28],⟨areaIndex (0,1,8),false,(374637/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,4, false⟩,[26, 36, 14, 66, 75, 25, 51],⟨areaIndex (1,4,8),false,(683023/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,4, false⟩,[27, 37, 15, 67, 72, 24, 45],⟨areaIndex (2,4,8),false,(659051/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(659051/1000000)⟩, ⟨areaIndex (1,4,8),false,(683023/1000000)⟩, ⟨areaIndex (0,1,8),false,(374637/500000)⟩,
   ⟨areaIndex (2,3,8),true,(55981/500000)⟩, ⟨areaIndex (1,3,8),true,(109753/1000000)⟩, ⟨areaIndex (4,5,7),true,(94467/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(28641/250000)⟩, ⟨areaIndex (2,4,5),false,(153/500)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,4,8),true,(290061/1000000)⟩, ⟨areaIndex (0,3,5),true,(302607/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[27, 40, 10, 4, 76, 11, 66],⟨areaIndex (0,5,8),true,(160981/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,2,3, false⟩,[2, 35, 52, 19, 63, 51, 4],⟨areaIndex (2,3,7),true,(4443/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[27, 43, 47, 0, 62, 58, 55],⟨areaIndex (1,5,7),true,(159863/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[28, 44, 48, 1, 28],⟨areaIndex (3,4,7),false,(149713/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,0,1, false⟩,[4, 38, 47, 49, 82, 81, 78],⟨areaIndex (0,1,7),true,(121033/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[1, 39, 42, 45, 62, 20],⟨areaIndex (1,3,8),true,(25339/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,3, false⟩,[2, 40, 43, 46, 56, 4],⟨areaIndex (2,3,8),true,(1083/8000)⟩⟩, .regular ⟨.polynomial 16,[2, 72, 58],⟨areaIndex (0,1,8),true,(307033/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[76, 7, 46],⟨areaIndex (0,3,5),true,(346981/1000000)⟩⟩, .regular ⟨.polynomial 18,[78, 73, 15],⟨areaIndex (0,3,9),true,(75141/250000)⟩⟩,
   .regular ⟨.polynomial 0,[37, 4, 50],⟨areaIndex (1,4,8),false,(337323/500000)⟩⟩, .regular ⟨.polynomial 19,[8, 62, 44],⟨areaIndex (1,5,8),true,(345863/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(345863/1000000)⟩, ⟨areaIndex (1,4,8),false,(337323/500000)⟩, ⟨areaIndex (0,3,9),true,(75141/250000)⟩,
   ⟨areaIndex (0,3,5),true,(346981/1000000)⟩, ⟨areaIndex (0,1,8),true,(307033/1000000)⟩, ⟨areaIndex (2,3,8),true,(1083/8000)⟩,
   ⟨areaIndex (1,3,8),true,(25339/200000)⟩, ⟨areaIndex (0,1,7),true,(121033/1000000)⟩, ⟨areaIndex (3,4,7),false,(149713/250000)⟩,
   ⟨areaIndex (1,5,7),true,(159863/1000000)⟩, ⟨areaIndex (2,3,7),true,(4443/25000)⟩, ⟨areaIndex (0,5,8),true,(160981/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 2,[37, 5, 52],⟨areaIndex (2,4,8),false,(641197/1000000)⟩⟩, .regular ⟨.polynomial 20,[42, 20, 86, 55, 63],⟨areaIndex (0,4,5),false,(354513/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[51, 75, 65, 64, 8, 59, 1],⟨areaIndex (1,3,7),true,(132523/1000000)⟩⟩, .regular ⟨.polynomial 21,[57, 74, 68, 13, 71, 60, 42],⟨areaIndex (2,5,7),true,(51417/500000)⟩⟩,
   .regular ⟨.polynomial 22,[78, 21, 72, 61, 76, 57, 25],⟨areaIndex (1,4,7),true,(109453/1000000)⟩⟩, .regular ⟨.polynomial 13,[0, 68, 51],⟨areaIndex (1,4,8),true,(295453/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[2, 61, 51],⟨areaIndex (2,5,8),true,(144417/500000)⟩⟩, .regular ⟨.polynomial 24,[5],⟨areaIndex (0,1,5),false,(354513/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,3,9, true⟩,[22, 71, 85, 15, 10, 74, 56],⟨areaIndex (3,7,9),true,(59381/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,4,5, false⟩,[23, 72, 86, 16, 87, 74, 56],⟨areaIndex (4,5,7),true,(94571/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[49, 62, 4, 16, 98, 13, 88],⟨areaIndex (0,5,8),true,(22113/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,0,1, true⟩,[49, 61, 11, 17, 55, 3],⟨areaIndex (0,1,8),false,(730483/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,1,8),false,(730483/1000000)⟩, ⟨areaIndex (0,5,8),true,(22113/125000)⟩, ⟨areaIndex (4,5,7),true,(94571/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(59381/500000)⟩, ⟨areaIndex (0,1,5),false,(354513/1000000)⟩, ⟨areaIndex (2,5,8),true,(144417/500000)⟩,
   ⟨areaIndex (1,4,8),true,(295453/1000000)⟩, ⟨areaIndex (1,4,7),true,(109453/1000000)⟩, ⟨areaIndex (2,5,7),true,(51417/500000)⟩,
   ⟨areaIndex (1,3,7),true,(132523/1000000)⟩, ⟨areaIndex (0,4,5),false,(354513/1000000)⟩, ⟨areaIndex (2,4,8),false,(641197/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(1,8,4), 7,2,3, false⟩,[13, 58, 75, 7, 86, 74, 17],⟨areaIndex (2,3,7),true,(91361/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[50, 66, 70, 0, 85, 81, 78],⟨areaIndex (1,5,7),true,(2499/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[51, 67, 71, 1, 51],⟨areaIndex (3,4,7),false,(11877/20000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, false⟩,[36, 65, 8, 20, 52, 73],⟨areaIndex (2,4,8),false,(634851/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,0,1, false⟩,[0, 62, 71, 73, 106, 105, 20],⟨areaIndex (0,1,7),true,(1972/15625)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[2, 63, 66, 69, 86, 14],⟨areaIndex (1,3,8),true,(129437/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,3, false⟩,[3, 64, 67, 70, 80, 5],⟨areaIndex (2,3,8),true,(137299/1000000)⟩⟩, .regular ⟨.polynomial 16,[2, 96, 82],⟨areaIndex (0,1,8),true,(19513/62500)⟩⟩,
   .regular ⟨.polynomial 17,[100, 9, 70],⟨areaIndex (0,3,5),true,(45363/125000)⟩⟩, .regular ⟨.polynomial 18,[102, 97, 12],⟨areaIndex (0,3,9),true,(152381/500000)⟩⟩,
   .regular ⟨.polynomial 0,[61, 4, 74],⟨areaIndex (1,4,8),false,(20997/31250)⟩⟩, .regular ⟨.polynomial 19,[9, 86, 68],⟨areaIndex (1,5,8),true,(21621/62500)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(21621/62500)⟩, ⟨areaIndex (1,4,8),false,(20997/31250)⟩, ⟨areaIndex (0,3,9),true,(152381/500000)⟩,
   ⟨areaIndex (0,3,5),true,(45363/125000)⟩, ⟨areaIndex (0,1,8),true,(19513/62500)⟩, ⟨areaIndex (2,3,8),true,(137299/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(129437/1000000)⟩, ⟨areaIndex (0,1,7),true,(1972/15625)⟩, ⟨areaIndex (2,4,8),false,(634851/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(11877/20000)⟩, ⟨areaIndex (1,5,7),true,(2499/15625)⟩, ⟨areaIndex (2,3,7),true,(91361/500000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 8,[73, 97, 87, 86, 6, 81, 8],⟨areaIndex (1,3,7),true,(134249/1000000)⟩⟩, .regular ⟨.polynomial 21,[79, 96, 90, 12, 93, 82, 64],⟨areaIndex (2,5,7),true,(4137/40000)⟩⟩,
   .regular ⟨.polynomial 22,[100, 16, 94, 83, 98, 79, 47],⟨areaIndex (1,4,7),true,(13683/125000)⟩⟩, .regular ⟨.polynomial 13,[0, 90, 73],⟨areaIndex (1,4,8),true,(36933/125000)⟩⟩,
   .regular ⟨.polynomial 23,[2, 83, 73],⟨areaIndex (2,5,8),true,(11577/40000)⟩⟩, .support 25 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [9, 6] ⟨areaIndex (0,1,4),true,(2143/20000)⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,3,9, true⟩,[18, 93, 107, 13, 8, 96, 78],⟨areaIndex (3,7,9),true,(2999/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,4,5, false⟩,[19, 94, 108, 14, 109, 96, 78],⟨areaIndex (4,5,7),true,(94611/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[71, 84, 4, 14, 120, 11, 110],⟨areaIndex (0,5,8),true,(22771/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,0,1, true⟩,[71, 83, 9, 15, 77, 25],⟨areaIndex (0,1,8),false,(729027/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,2,3, false⟩,[11, 80, 97, 7, 108, 96, 15],⟨areaIndex (2,3,7),true,(183403/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[72, 88, 92, 0, 107, 103, 100],⟨areaIndex (1,5,7),true,(79973/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(79973/500000)⟩, ⟨areaIndex (2,3,7),true,(183403/1000000)⟩, ⟨areaIndex (0,1,8),false,(729027/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(22771/125000)⟩, ⟨areaIndex (4,5,7),true,(94611/1000000)⟩, ⟨areaIndex (3,7,9),true,(2999/25000)⟩,
   ⟨areaIndex (0,1,4),true,(2143/20000)⟩, ⟨areaIndex (2,5,8),true,(11577/40000)⟩, ⟨areaIndex (1,4,8),true,(36933/125000)⟩,
   ⟨areaIndex (1,4,7),true,(13683/125000)⟩, ⟨areaIndex (2,5,7),true,(4137/40000)⟩, ⟨areaIndex (1,3,7),true,(134249/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[73, 89, 93, 1, 73],⟨areaIndex (3,4,7),false,(593169/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, false⟩,[58, 87, 8, 18, 74, 95],⟨areaIndex (2,4,8),false,(316391/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,0,1, false⟩,[0, 84, 93, 95, 128, 8, 18],⟨areaIndex (0,1,7),true,(1989/15625)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[2, 85, 88, 91, 108, 14],⟨areaIndex (1,3,8),true,(129857/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,3, false⟩,[3, 86, 89, 92, 102, 5],⟨areaIndex (2,3,8),true,(137563/1000000)⟩⟩, .regular ⟨.polynomial 16,[2, 118, 104],⟨areaIndex (0,1,8),true,(19581/62500)⟩⟩,
   .regular ⟨.polynomial 17,[122, 9, 92],⟨areaIndex (0,3,5),true,(46021/125000)⟩⟩, .regular ⟨.polynomial 18,[124, 119, 12],⟨areaIndex (0,3,9),true,(7649/25000)⟩⟩,
   .regular ⟨.polynomial 0,[83, 4, 96],⟨areaIndex (1,4,8),false,(167871/250000)⟩⟩, .regular ⟨.polynomial 19,[9, 108, 90],⟨areaIndex (1,5,8),true,(172973/500000)⟩⟩,
   .regular ⟨.polynomial 8,[95, 119, 109, 108, 6, 103, 8],⟨areaIndex (1,3,7),true,(539/4000)⟩⟩, .regular ⟨.polynomial 21,[101, 118, 112, 12, 115, 104, 86],⟨areaIndex (2,5,7),true,(20701/200000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(20701/200000)⟩, ⟨areaIndex (1,3,7),true,(539/4000)⟩, ⟨areaIndex (1,5,8),true,(172973/500000)⟩,
   ⟨areaIndex (1,4,8),false,(167871/250000)⟩, ⟨areaIndex (0,3,9),true,(7649/25000)⟩, ⟨areaIndex (0,3,5),true,(46021/125000)⟩,
   ⟨areaIndex (0,1,8),true,(19581/62500)⟩, ⟨areaIndex (2,3,8),true,(137563/1000000)⟩, ⟨areaIndex (1,3,8),true,(129857/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(1989/15625)⟩, ⟨areaIndex (2,4,8),false,(316391/500000)⟩, ⟨areaIndex (3,4,7),false,(593169/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 22,[122, 16, 116, 105, 120, 101, 69],⟨areaIndex (1,4,7),true,(27367/250000)⟩⟩, .regular ⟨.polynomial 13,[0, 112, 95],⟨areaIndex (1,4,8),true,(73867/250000)⟩⟩,
   .regular ⟨.polynomial 23,[2, 105, 95],⟨areaIndex (2,5,8),true,(57901/200000)⟩⟩, .support 25 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [9, 6] ⟨areaIndex (0,1,4),true,(26913/250000)⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,3,9, true⟩,[18, 115, 129, 13, 8, 118, 100],⟨areaIndex (3,7,9),true,(60083/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[92, 105, 3, 13, 141, 10, 131],⟨areaIndex (0,5,8),true,(45977/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,0,1, true⟩,[92, 104, 8, 14, 98, 46],⟨areaIndex (0,1,8),false,(728803/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,2,3, false⟩,[10, 101, 118, 6, 129, 117, 14],⟨areaIndex (2,3,7),true,(91751/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[93, 109, 113, 0, 128, 124, 121],⟨areaIndex (1,5,7),true,(159947/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[94, 110, 114, 1, 94],⟨areaIndex (3,4,7),false,(59307/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, false⟩,[79, 108, 7, 17, 95, 116],⟨areaIndex (2,4,8),false,(316249/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,0,1, false⟩,[0, 105, 114, 116, 149, 7, 17],⟨areaIndex (0,1,7),true,(25509/200000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(25509/200000)⟩, ⟨areaIndex (2,4,8),false,(316249/500000)⟩, ⟨areaIndex (3,4,7),false,(59307/100000)⟩,
   ⟨areaIndex (1,5,7),true,(159947/1000000)⟩, ⟨areaIndex (2,3,7),true,(91751/500000)⟩, ⟨areaIndex (0,1,8),false,(728803/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(45977/250000)⟩, ⟨areaIndex (3,7,9),true,(60083/500000)⟩, ⟨areaIndex (0,1,4),true,(26913/250000)⟩,
   ⟨areaIndex (2,5,8),true,(57901/200000)⟩, ⟨areaIndex (1,4,8),true,(73867/250000)⟩, ⟨areaIndex (1,4,7),true,(27367/250000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[2, 106, 109, 112, 129, 13],⟨areaIndex (1,3,8),true,(129957/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,3, false⟩,[3, 107, 110, 113, 123, 5],⟨areaIndex (2,3,8),true,(68801/500000)⟩⟩,
   .regular ⟨.polynomial 16,[2, 139, 125],⟨areaIndex (0,1,8),true,(62709/200000)⟩⟩, .regular ⟨.polynomial 17,[143, 9, 113],⟨areaIndex (0,3,5),true,(92477/250000)⟩⟩,
   .regular ⟨.polynomial 18,[145, 140, 11],⟨areaIndex (0,3,9),true,(153083/500000)⟩⟩, .regular ⟨.polynomial 0,[104, 4, 117],⟨areaIndex (1,4,8),false,(83923/125000)⟩⟩,
   .regular ⟨.polynomial 19,[9, 129, 111],⟨areaIndex (1,5,8),true,(345947/1000000)⟩⟩, .regular ⟨.polynomial 8,[116, 140, 130, 129, 6, 124, 8],⟨areaIndex (1,3,7),true,(5393/40000)⟩⟩,
   .regular ⟨.polynomial 21,[122, 139, 133, 12, 136, 125, 107],⟨areaIndex (2,5,7),true,(103517/1000000)⟩⟩, .regular ⟨.polynomial 23,[0, 124, 114],⟨areaIndex (2,5,8),true,(289517/1000000)⟩⟩,
   .support 25 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [7, 4] ⟨areaIndex (0,1,4),true,(13471/125000)⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,3,9, true⟩,[16, 134, 148, 11, 6, 137, 119],⟨areaIndex (3,7,9),true,(120201/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(120201/1000000)⟩, ⟨areaIndex (0,1,4),true,(13471/125000)⟩, ⟨areaIndex (2,5,8),true,(289517/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(103517/1000000)⟩, ⟨areaIndex (1,3,7),true,(5393/40000)⟩, ⟨areaIndex (1,5,8),true,(345947/1000000)⟩,
   ⟨areaIndex (1,4,8),false,(83923/125000)⟩, ⟨areaIndex (0,3,9),true,(153083/500000)⟩, ⟨areaIndex (0,3,5),true,(92477/250000)⟩,
   ⟨areaIndex (0,1,8),true,(62709/200000)⟩, ⟨areaIndex (2,3,8),true,(68801/500000)⟩, ⟨areaIndex (1,3,8),true,(129957/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[111, 124, 22, 11, 160, 8, 150],⟨areaIndex (0,5,8),true,(184483/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,0,1, true⟩,[111, 123, 6, 12, 117, 65],⟨areaIndex (0,1,8),false,(583/800)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,2,3, false⟩,[8, 120, 137, 25, 148, 136, 12],⟨areaIndex (2,3,7),true,(91761/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[112, 128, 132, 0, 147, 143, 140],⟨areaIndex (1,5,7),true,(39987/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[113, 129, 133, 1, 113],⟨areaIndex (3,4,7),false,(11861/20000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, false⟩,[98, 127, 7, 15, 114, 135],⟨areaIndex (2,4,8),false,(79057/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,0,1, false⟩,[0, 124, 133, 135, 168, 7, 15],⟨areaIndex (0,1,7),true,(127601/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[2, 125, 128, 131, 148, 11],⟨areaIndex (1,3,8),true,(129973/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,3, false⟩,[3, 126, 129, 132, 142, 5],⟨areaIndex (2,3,8),true,(137609/1000000)⟩⟩, .regular ⟨.polynomial 16,[2, 158, 144],⟨areaIndex (0,1,8),true,(313601/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[162, 9, 132],⟨areaIndex (0,3,5),true,(370483/1000000)⟩⟩, .regular ⟨.polynomial 18,[164, 159, 11],⟨areaIndex (0,3,9),true,(306201/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(306201/1000000)⟩, ⟨areaIndex (0,3,5),true,(370483/1000000)⟩, ⟨areaIndex (0,1,8),true,(313601/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(137609/1000000)⟩, ⟨areaIndex (1,3,8),true,(129973/1000000)⟩, ⟨areaIndex (0,1,7),true,(127601/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(79057/125000)⟩, ⟨areaIndex (3,4,7),false,(11861/20000)⟩, ⟨areaIndex (1,5,7),true,(39987/250000)⟩,
   ⟨areaIndex (2,3,7),true,(91761/500000)⟩, ⟨areaIndex (0,1,8),false,(583/800)⟩, ⟨areaIndex (0,5,8),true,(184483/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 0,[123, 4, 136],⟨areaIndex (1,4,8),false,(83921/125000)⟩⟩, .regular ⟨.polynomial 19,[9, 148, 130],⟨areaIndex (1,5,8),true,(86487/250000)⟩⟩,
   .regular ⟨.polynomial 8,[135, 159, 149, 148, 6, 143, 8],⟨areaIndex (1,3,7),true,(134837/1000000)⟩⟩, .regular ⟨.polynomial 21,[141, 158, 152, 12, 155, 144, 126],⟨areaIndex (2,5,7),true,(103519/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[0, 143, 133],⟨areaIndex (2,5,8),true,(289519/1000000)⟩⟩, .support 25 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [7, 4] ⟨areaIndex (0,1,4),true,(6737/62500)⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,3,9, true⟩,[16, 153, 167, 11, 6, 156, 138],⟨areaIndex (3,7,9),true,(120207/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[130, 143, 41, 11, 179, 8, 169],⟨areaIndex (0,5,8),true,(184673/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,0,1, true⟩,[130, 142, 6, 12, 136, 84],⟨areaIndex (0,1,8),false,(364371/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,2,3, false⟩,[8, 139, 156, 44, 167, 155, 12],⟨areaIndex (2,3,7),true,(7341/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[131, 147, 151, 0, 131],⟨areaIndex (3,4,7),false,(593047/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, false⟩,[116, 145, 6, 14, 132, 153],⟨areaIndex (2,4,8),false,(632449/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(632449/1000000)⟩, ⟨areaIndex (3,4,7),false,(593047/1000000)⟩, ⟨areaIndex (2,3,7),true,(7341/40000)⟩,
   ⟨areaIndex (0,1,8),false,(364371/500000)⟩, ⟨areaIndex (0,5,8),true,(184673/1000000)⟩, ⟨areaIndex (3,7,9),true,(120207/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(6737/62500)⟩, ⟨areaIndex (2,5,8),true,(289519/1000000)⟩, ⟨areaIndex (2,5,7),true,(103519/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(134837/1000000)⟩, ⟨areaIndex (1,5,8),true,(86487/250000)⟩, ⟨areaIndex (1,4,8),false,(83921/125000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,4), 7,0,1, false⟩,[0, 142, 151, 153, 186, 6, 14],⟨areaIndex (0,1,7),true,(127613/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[2, 143, 146, 149, 166, 10],⟨areaIndex (1,3,8),true,(5199/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,3, false⟩,[3, 144, 147, 150, 160, 4],⟨areaIndex (2,3,8),true,(137611/1000000)⟩⟩, .regular ⟨.polynomial 16,[2, 176, 162],⟨areaIndex (0,1,8),true,(313613/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[180, 8, 150],⟨areaIndex (0,3,5),true,(370673/1000000)⟩⟩, .regular ⟨.polynomial 18,[182, 177, 10],⟨areaIndex (0,3,9),true,(306207/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[141, 4, 154],⟨areaIndex (1,4,8),false,(335683/500000)⟩⟩, .regular ⟨.polynomial 8,[152, 176, 166, 165, 5, 160, 7],⟨areaIndex (1,3,7),true,(67419/500000)⟩⟩,
   .support 25 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [4, 1] ⟨areaIndex (0,1,4),true,(107797/1000000)⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,3,9, true⟩,[12, 168, 182, 8, 3, 171, 153],⟨areaIndex (3,7,9),true,(7513/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[145, 158, 56, 8, 194, 5, 184],⟨areaIndex (0,5,8),true,(5773/31250)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,0,1, true⟩,[145, 157, 21, 9, 151, 99],⟨areaIndex (0,1,8),false,(728741/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,1,8),false,(728741/1000000)⟩, ⟨areaIndex (0,5,8),true,(5773/31250)⟩, ⟨areaIndex (3,7,9),true,(7513/62500)⟩,
   ⟨areaIndex (0,1,4),true,(107797/1000000)⟩, ⟨areaIndex (1,3,7),true,(67419/500000)⟩, ⟨areaIndex (1,4,8),false,(335683/500000)⟩,
   ⟨areaIndex (0,3,9),true,(306207/1000000)⟩, ⟨areaIndex (0,3,5),true,(370673/1000000)⟩, ⟨areaIndex (0,1,8),true,(313613/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(137611/1000000)⟩, ⟨areaIndex (1,3,8),true,(5199/40000)⟩, ⟨areaIndex (0,1,7),true,(127613/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(1,8,4), 7,2,3, false⟩,[5, 154, 171, 59, 182, 170, 9],⟨areaIndex (2,3,7),true,(91763/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[146, 162, 166, 0, 146],⟨areaIndex (3,4,7),false,(296523/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, false⟩,[131, 160, 21, 11, 147, 168],⟨areaIndex (2,4,8),false,(632447/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,0,1, false⟩,[0, 157, 166, 168, 201, 6, 11],⟨areaIndex (0,1,7),true,(1994/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[2, 158, 161, 164, 181, 8],⟨areaIndex (1,3,8),true,(16247/125000)⟩⟩, .regular ⟨.polynomial 16,[1, 190, 176],⟨areaIndex (0,1,8),true,(19601/62500)⟩⟩,
   .regular ⟨.polynomial 17,[194, 7, 164],⟨areaIndex (0,3,5),true,(23171/62500)⟩⟩, .regular ⟨.polynomial 18,[196, 191, 9],⟨areaIndex (0,3,9),true,(9569/31250)⟩⟩,
   .regular ⟨.polynomial 0,[155, 3, 168],⟨areaIndex (1,4,8),false,(134273/200000)⟩⟩, .regular ⟨.polynomial 8,[166, 190, 180, 179, 4, 174, 6],⟨areaIndex (1,3,7),true,(134839/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[157, 0, 171],⟨areaIndex (1,4,7),false,(240251/500000)⟩⟩, .support 25 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [5, 2] ⟨areaIndex (0,1,4),true,(53899/500000)⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(53899/500000)⟩, ⟨areaIndex (1,4,7),false,(240251/500000)⟩, ⟨areaIndex (1,3,7),true,(134839/1000000)⟩,
   ⟨areaIndex (1,4,8),false,(134273/200000)⟩, ⟨areaIndex (0,3,9),true,(9569/31250)⟩, ⟨areaIndex (0,3,5),true,(23171/62500)⟩,
   ⟨areaIndex (0,1,8),true,(19601/62500)⟩, ⟨areaIndex (1,3,8),true,(16247/125000)⟩, ⟨areaIndex (0,1,7),true,(1994/15625)⟩,
   ⟨areaIndex (2,4,8),false,(632447/1000000)⟩, ⟨areaIndex (3,4,7),false,(296523/500000)⟩, ⟨areaIndex (2,3,7),true,(91763/500000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,8), 7,3,9, true⟩,[12, 183, 197, 8, 4, 186, 168],⟨areaIndex (3,7,9),true,(120209/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[160, 173, 71, 8, 209, 6, 199],⟨areaIndex (0,5,8),true,(184757/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,0,1, false⟩,[11, 168, 177, 179, 212, 2, 8],⟨areaIndex (0,1,7),true,(127617/1000000)⟩⟩, .regular ⟨.polynomial 27,[0, 204, 5],⟨areaIndex (0,1,3),true,(5554/15625)⟩⟩,
   .regular ⟨.polynomial 17,[204, 2, 174],⟨areaIndex (0,3,5),true,(370757/1000000)⟩⟩, .regular ⟨.polynomial 18,[206, 201, 4],⟨areaIndex (0,3,9),true,(306209/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[165, 178, 76, 13, 214, 1, 204],⟨areaIndex (0,5,8),true,(184763/1000000)⟩⟩, .regular ⟨.polynomial 17,[207, 0, 177],⟨areaIndex (0,3,5),true,(370763/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[167, 181, 79, 10, 216, 0, 206],⟨areaIndex (0,5,7),true,(63499/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[168, 181, 79, 16, 217, 1, 207],⟨areaIndex (0,5,8),true,(36953/200000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(36953/200000)⟩, ⟨areaIndex (0,5,7),true,(63499/500000)⟩, ⟨areaIndex (0,3,5),true,(370763/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(184763/1000000)⟩, ⟨areaIndex (0,3,9),true,(306209/1000000)⟩, ⟨areaIndex (0,3,5),true,(370757/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(5554/15625)⟩, ⟨areaIndex (0,1,7),true,(127617/1000000)⟩, ⟨areaIndex (0,5,8),true,(184757/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(120209/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(5554/15625)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(370763/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(306209/1000000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,5,7),true,(63499/500000)⟩, ⟨areaIndex (0,5,8),true,(36953/200000)⟩, ⟨areaIndex (0,8,9),true,(279/1000)⟩,
   ⟨areaIndex (1,3,4),true,(347/500)⟩, ⟨areaIndex (1,3,7),true,(134839/1000000)⟩, ⟨areaIndex (1,4,7),false,(240251/500000)⟩,
   ⟨areaIndex (1,4,8),true,(73867/250000)⟩, ⟨areaIndex (1,5,8),true,(86487/250000)⟩, ⟨areaIndex (2,3,4),true,(347/500)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(279/1000)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩,
   ⟨areaIndex (3,4,7),true,(279/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(279/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩]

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
  have hsub : exported.all (state13.contains) = true := by decide +kernel
  intro e he
  exact hb14 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmpmpmStage0
