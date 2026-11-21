module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage AB_EF/rpmpp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RpmppStage0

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
   Bracket.fact (0,3,7) true, Bracket.fact (2,4,7) false, Bracket.fact (3,5,7) true,
   Bracket.fact (3,5,8) true, Bracket.fact (0,2,7) true, Bracket.fact (0,2,8) true,
   Bracket.fact (1,4,7) false, Bracket.fact (1,5,7) false, Bracket.fact (1,5,8) false,
   Bracket.fact (0,7,9) false, Bracket.fact (0,3,8) true, Bracket.fact (0,8,9) false,
   Bracket.fact (1,4,8) false, Bracket.fact (2,4,8) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,4,9),false,(130330263809/157000000000)⟩, ⟨areaIndex (2,3,5),false,(241351/250000)⟩, ⟨areaIndex (2,3,4),false,(869571287/1000000000)⟩,
   ⟨areaIndex (1,3,5),false,(990173713/1000000000)⟩, ⟨areaIndex (1,3,4),false,(894341/1000000)⟩, ⟨areaIndex (0,3,5),false,(880189/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(212224997253/250000000000)⟩, ⟨areaIndex (0,1,8),false,(160428189581/200000000000)⟩, ⟨areaIndex (0,1,5),false,(519185642973/1000000000000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(279/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(279/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(105659/1000000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(347/500)⟩,
   ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(105659/1000000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩,
   ⟨areaIndex (1,3,4),true,(347/500)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(93/1000)⟩,
   ⟨areaIndex (1,2,5),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩,
   ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(279/1000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(347/500)⟩, ⟨areaIndex (0,3,4),true,(347/500)⟩,
   ⟨areaIndex (0,2,8),true,(279/1000)⟩, ⟨areaIndex (0,2,3),true,(28746513/125000000)⟩, ⟨areaIndex (0,1,8),true,(279/1000)⟩,
   ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(37775002747/250000000000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (130330263809/157000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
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
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (105659/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (28746513/125000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (37775002747/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,3,4) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,3,5) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨3,0,1,4,8⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨3,0,4,5,8⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨4,1,2,3,7⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .six 1 5 0 2 3 4

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .six 1 7 0 3 4 8

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .six 2 4 0 3 5 8

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 2 4 1 3 5 7

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 3 5 0 2 4 8

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 7 8 0 3 4 5

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .affine (0,1,3,5)

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .affine (1,3,4,8)

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (3,4,7,8)

def clause14 : Clause := [(relation14.index facts true).getD []]

def terms15 : SignedPoly := [((-1),[(0,1,8),(1,4,8)]), ((-1023/1000),[(0,1,8)]), ((1023/1000),[(0,1,4)])]

def clause15 : Clause := [(terms15.index facts).getD []]

theorem clause15_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause15).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms15 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 0) (c := 5) (d := 4) (e := 8) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms15,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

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

def terms18 : SignedPoly := [((-10137/20000),[]), ((1),[(0,3,5)]), ((-1),[(0,7,8)]), ((-1),[(5,7,8)])]

def clause18 : Clause := [(terms18.index facts).getD []]

theorem clause18_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause18).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms18 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 0 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms18,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation19 : Relation := .fan (0,1,8) 7

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .fan (1,4,8) 7

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .fan (1,5,8) 7

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .plucker ⟨1,0,2,3,4⟩

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .plucker ⟨4,0,1,2,3⟩

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .plucker ⟨4,0,2,3,5⟩

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .plucker ⟨4,0,2,3,8⟩

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .six 0 7 1 3 4 8

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .six 0 7 1 3 5 8

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .six 0 8 1 2 3 4

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .six 1 8 0 2 4 7

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .six 2 7 0 3 4 5

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .six 4 7 1 2 3 5

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .affine (0,2,7,8)

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .affine (1,3,5,8)

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .affine (1,4,7,8)

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .affine (1,5,7,8)

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .affine (2,5,7,8)

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .affine (3,5,7,8)

def clause37 : Clause := [(relation37.index facts true).getD []]

def terms38 : SignedPoly := [((1),[(0,1,8),(0,3,8)]), ((-1023/1000),[(0,1,8)]), ((1023/1000),[(0,1,3)])]

def clause38 : Clause := [(terms38.index facts).getD []]

theorem clause38_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause38).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms38 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 0) (b := 1) (c := 2) (d := 3) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms38,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms39 : SignedPoly := [((1),[(0,5,7),(2,5,7)]), ((1023/1000),[(0,5,7)]), ((1023/1000),[(0,2,5)])]

def clause39 : Clause := [(terms39.index facts).getD []]

theorem clause39_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause39).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms39 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 0) (c := 1) (d := 2) (e := 7) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms39,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms40 : SignedPoly := [((-1),[(0,2,8),(2,4,8)]), ((-1023/1000),[(0,2,8)]), ((1023/1000),[(0,2,4)])]

def clause40 : Clause := [(terms40.index facts).getD []]

theorem clause40_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause40).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms40 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 2) (b := 0) (c := 5) (d := 4) (e := 8) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms40,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms41 : SignedPoly := [((0),[]), ((1),[(0,4,5)]), ((-1),[(0,1,5)])]

def clause41 : Clause := [(terms41.index facts).getD []]

theorem clause41_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause41).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms41 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.1
  norm_num [terms41,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation42 : Relation := .fan (1,3,5) 8

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .plucker ⟨8,0,1,5,7⟩

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .six 0 7 1 2 3 4

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .six 0 7 2 3 5 8

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .six 1 8 2 3 4 7

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .six 2 7 0 1 4 8

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .six 3 5 1 2 4 7

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .fan (2,5,8) 7

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .plucker ⟨4,0,2,5,8⟩

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .plucker ⟨8,0,1,3,7⟩

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .plucker ⟨8,0,1,4,7⟩

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .six 3 4 0 1 7 8

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .six 3 5 0 1 7 8

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .six 7 8 1 2 3 4

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .affine (0,1,3,8)

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .affine (0,3,4,7)

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .affine (0,3,7,8)

def clause59 : Clause := [(relation59.index facts false).getD []]

def terms60 : SignedPoly := [((-1),[(0,1,4),(0,4,7)]), ((-1023/1000),[(0,1,4)]), ((1023/1000),[(0,1,7)])]

def clause60 : Clause := [(terms60.index facts).getD []]

theorem clause60_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause60).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms60 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 0) (b := 1) (c := 2) (d := 7) (e := 4) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms60,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms61 : SignedPoly := [((-10137/20000),[]), ((1),[(0,3,4)]), ((-1),[(0,7,8)]), ((-1),[(4,7,8)])]

def clause61 : Clause := [(terms61.index facts).getD []]

theorem clause61_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause61).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms61 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 4 0 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms61,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms62 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,4)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause62 : Clause := [(terms62.index facts).getD []]

theorem clause62_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause62).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms62 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms62,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation63 : Relation := .fan (0,3,8) 7

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .fan (1,3,4) 8

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .fan (2,3,5) 7

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .fan (2,4,8) 7

def clause66 : Clause := [(relation66.index facts false).getD []]

def relation67 : Relation := .fan (3,5,7) 8

def clause67 : Clause := [(relation67.index facts true).getD []]

def relation68 : Relation := .plucker ⟨0,3,4,7,8⟩

def clause68 : Clause := [(relation68.index facts false).getD []]

def relation69 : Relation := .plucker ⟨2,1,3,4,9⟩

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .plucker ⟨8,0,1,3,4⟩

def clause70 : Clause := [(relation70.index facts false).getD []]

def relation71 : Relation := .plucker ⟨8,0,1,3,5⟩

def clause71 : Clause := [(relation71.index facts false).getD []]

def relation72 : Relation := .plucker ⟨8,0,2,3,4⟩

def clause72 : Clause := [(relation72.index facts false).getD []]

def relation73 : Relation := .plucker ⟨8,2,3,4,5⟩

def clause73 : Clause := [(relation73.index facts false).getD []]

def relation74 : Relation := .affine (0,1,4,8)

def clause74 : Clause := [(relation74.index facts true).getD []]

def relation75 : Relation := .affine (0,1,5,8)

def clause75 : Clause := [(relation75.index facts true).getD []]

def relation76 : Relation := .affine (0,3,4,8)

def clause76 : Clause := [(relation76.index facts true).getD []]

def relation77 : Relation := .affine (0,4,5,7)

def clause77 : Clause := [(relation77.index facts false).getD []]

def relation78 : Relation := .affine (2,3,4,8)

def clause78 : Clause := [(relation78.index facts true).getD []]

def terms79 : SignedPoly := [((-1),[(0,4,7),(0,1,4)]), ((1023/1000),[(0,4,7)]), ((-1023/1000),[(1,4,7)])]

def clause79 : Clause := [(terms79.index facts).getD []]

theorem clause79_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause79).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms79 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 4) (b := 7) (c := 2) (d := 1) (e := 0) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms79,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms80 : SignedPoly := [((-1),[(0,5,7),(0,1,5)]), ((1023/1000),[(0,5,7)]), ((-1023/1000),[(1,5,7)])]

def clause80 : Clause := [(terms80.index facts).getD []]

theorem clause80_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause80).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms80 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 7) (c := 2) (d := 1) (e := 0) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms80,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation81 : Relation := .fan (3,4,7) 8

def clause81 : Clause := [(relation81.index facts true).getD []]

def relation82 : Relation := .plucker ⟨0,3,5,7,8⟩

def clause82 : Clause := [(relation82.index facts false).getD []]

def relation83 : Relation := .plucker ⟨1,3,4,7,8⟩

def clause83 : Clause := [(relation83.index facts true).getD []]

def relation84 : Relation := .plucker ⟨4,0,5,7,8⟩

def clause84 : Clause := [(relation84.index facts true).getD []]

def relation85 : Relation := .plucker ⟨7,0,1,3,8⟩

def clause85 : Clause := [(relation85.index facts true).getD []]

def relation86 : Relation := .plucker ⟨7,0,1,4,5⟩

def clause86 : Clause := [(relation86.index facts false).getD []]

def relation87 : Relation := .plucker ⟨7,0,1,5,8⟩

def clause87 : Clause := [(relation87.index facts false).getD []]

def relation88 : Relation := .plucker ⟨7,0,3,5,8⟩

def clause88 : Clause := [(relation88.index facts true).getD []]

def relation89 : Relation := .plucker ⟨7,0,4,5,8⟩

def clause89 : Clause := [(relation89.index facts true).getD []]

def relation90 : Relation := .plucker ⟨7,1,2,3,4⟩

def clause90 : Clause := [(relation90.index facts false).getD []]

def relation91 : Relation := .plucker ⟨7,1,3,4,8⟩

def clause91 : Clause := [(relation91.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90, clause91]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   clause15_holds S hs,
   clause16_holds S hs,
   clause17_holds S hs,
   clause18_holds S hs,
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   clause38_holds S hs,
   clause39_holds S hs,
   clause40_holds S hs,
   clause41_holds S hs,
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   clause60_holds S hs,
   clause61_holds S hs,
   clause62_holds S hs,
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 true (by decide) (by decide +kernel),
   clause79_holds S hs,
   clause80_holds S hs,
   UpperPairSidePair.equation_clause hs relation81 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation86 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation87 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation88 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation89 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation90 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation91 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[6, 35, 14],⟨areaIndex (0,4,8),false,(4769/10000)⟩⟩, .regular ⟨.polynomial 1,[6, 36, 13],⟨areaIndex (0,5,8),false,(508189/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[46, 16, 37, 29, 8],⟨areaIndex (1,3,8),true,(61161/250000)⟩⟩, .regular ⟨.polynomial 3,[41, 15, 38, 19, 8],⟨areaIndex (3,4,8),true,(51403/500000)⟩⟩,
   .regular ⟨.polynomial 4,[35, 19, 31, 23, 6],⟨areaIndex (1,4,7),true,(104061/1000000)⟩⟩, .regular ⟨.polynomial 5,[48, 27, 42, 35, 8],⟨areaIndex (0,2,5),true,(26073/200000)⟩⟩,
   .regular ⟨.polynomial 6,[46, 31, 29, 49, 44, 36, 9],⟨areaIndex (0,2,4),true,(19363/125000)⟩⟩, .regular ⟨.polynomial 7,[45, 31, 3, 49, 42, 2, 6],⟨areaIndex (1,3,7),true,(216263/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[45, 26, 20, 1, 43, 28, 10],⟨areaIndex (0,5,8),true,(54627/200000)⟩⟩, .regular ⟨.polynomial 9,[35, 28, 22, 40, 1, 29, 11],⟨areaIndex (1,5,7),true,(130339/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[3, 22, 28, 47, 49, 26, 11],⟨areaIndex (0,4,8),true,(242363/1000000)⟩⟩, .regular ⟨.polynomial 11,[27, 44, 45, 22, 48, 20, 17],⟨areaIndex (5,7,8),true,(96407/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(96407/1000000)⟩, ⟨areaIndex (0,4,8),true,(242363/1000000)⟩, ⟨areaIndex (1,5,7),true,(130339/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(54627/200000)⟩, ⟨areaIndex (1,3,7),true,(216263/1000000)⟩, ⟨areaIndex (0,2,4),true,(19363/125000)⟩,
   ⟨areaIndex (0,2,5),true,(26073/200000)⟩, ⟨areaIndex (1,4,7),true,(104061/1000000)⟩, ⟨areaIndex (3,4,8),true,(51403/500000)⟩,
   ⟨areaIndex (1,3,8),true,(61161/250000)⟩, ⟨areaIndex (0,5,8),false,(508189/1000000)⟩, ⟨areaIndex (0,4,8),false,(4769/10000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[20, 49, 15],⟨areaIndex (0,1,3),false,(2548/3125)⟩⟩, .regular ⟨.polynomial 13,[17, 10, 9],⟨areaIndex (1,4,8),false,(546891/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[10, 25, 23],⟨areaIndex (3,4,7),true,(144403/500000)⟩⟩, .support 15 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [56, 1] ⟨areaIndex (0,1,4),true,(129847/1000000)⟩,
   .regular ⟨.polynomial 16,[32],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 16,[39],⟨areaIndex (3,4,5),false,(153/500)⟩⟩,
   .regular ⟨.polynomial 17,[41],⟨areaIndex (2,4,5),false,(153/500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,4,5, false⟩,[26, 43, 52, 61, 53, 44, 29],⟨areaIndex (4,5,7),true,(94467/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,2,3, false⟩,[26, 16, 9, 55, 60, 43],⟨areaIndex (2,3,8),true,(255941/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,0,4, false⟩,[26, 33, 12, 56, 27, 55],⟨areaIndex (0,4,8),false,(92129/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,4, false⟩,[27, 34, 13, 57, 6, 26, 47],⟨areaIndex (1,4,8),false,(469149/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,5, false⟩,[28, 35, 14, 58, 66, 26],⟨areaIndex (1,5,8),false,(70233/125000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,5,8),false,(70233/125000)⟩, ⟨areaIndex (1,4,8),false,(469149/1000000)⟩, ⟨areaIndex (0,4,8),false,(92129/200000)⟩,
   ⟨areaIndex (2,3,8),true,(255941/1000000)⟩, ⟨areaIndex (4,5,7),true,(94467/1000000)⟩, ⟨areaIndex (2,4,5),false,(153/500)⟩,
   ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (0,1,4),true,(129847/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(144403/500000)⟩, ⟨areaIndex (1,4,8),false,(546891/1000000)⟩, ⟨areaIndex (0,1,3),false,(2548/3125)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,2,4, false⟩,[29, 36, 15, 59, 17, 26, 44],⟨areaIndex (2,4,8),false,(452201/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,5, false⟩,[30, 37, 16, 60, 19, 8],⟨areaIndex (2,5,8),false,(101979/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,2,3, false⟩,[3, 35, 50, 21, 58, 49, 5],⟨areaIndex (2,3,7),true,(124139/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,0,5, false⟩,[3, 15, 51, 17, 35, 25],⟨areaIndex (0,5,7),false,(430699/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,4, true⟩,[30, 13, 47, 1, 59, 55],⟨areaIndex (1,4,7),true,(10511/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[31, 14, 48, 2, 59, 55, 54],⟨areaIndex (1,5,7),true,(16089/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,3, true⟩,[32, 26, 48, 9, 70, 36],⟨areaIndex (0,3,8),false,(224491/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[33, 27, 49, 10, 25, 68, 65],⟨areaIndex (0,5,8),true,(290247/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[34, 28, 50, 11, 64, 36],⟨areaIndex (1,3,8),false,(98133/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,0,1, false⟩,[8, 42, 50, 52, 78, 17, 74],⟨areaIndex (0,1,7),true,(13883/100000)⟩⟩,
   .regular ⟨.polynomial 18,[67, 22],⟨areaIndex (0,3,5),true,(696257/1000000)⟩⟩, .regular ⟨.polynomial 19,[1, 68, 59],⟨areaIndex (0,1,8),true,(32483/100000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(32483/100000)⟩, ⟨areaIndex (0,3,5),true,(696257/1000000)⟩, ⟨areaIndex (0,1,7),true,(13883/100000)⟩,
   ⟨areaIndex (1,3,8),false,(98133/200000)⟩, ⟨areaIndex (0,5,8),true,(290247/1000000)⟩, ⟨areaIndex (0,3,8),false,(224491/500000)⟩,
   ⟨areaIndex (1,5,7),true,(16089/100000)⟩, ⟨areaIndex (1,4,7),true,(10511/100000)⟩, ⟨areaIndex (0,5,7),false,(430699/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(124139/500000)⟩, ⟨areaIndex (2,5,8),false,(101979/200000)⟩, ⟨areaIndex (2,4,8),false,(452201/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 20,[7, 60, 45],⟨areaIndex (1,4,8),true,(29111/100000)⟩⟩, .regular ⟨.polynomial 21,[7, 61, 25],⟨areaIndex (1,5,8),true,(350297/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[83, 65, 22, 70, 25],⟨areaIndex (1,2,4),true,(5873/62500)⟩⟩, .regular ⟨.polynomial 23,[23, 62, 77, 0, 43],⟨areaIndex (0,2,4),true,(86839/500000)⟩⟩,
   .regular ⟨.polynomial 24,[46, 21, 0, 56, 63],⟨areaIndex (0,4,5),false,(14041/40000)⟩⟩, .regular ⟨.polynomial 25,[1, 37, 79, 59, 43],⟨areaIndex (0,4,8),true,(243201/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[69, 75, 38, 8, 5, 78, 9],⟨areaIndex (0,4,7),true,(53951/250000)⟩⟩, .regular ⟨.polynomial 27,[69, 76, 55, 9, 5, 79, 15],⟨areaIndex (1,3,8),true,(25547/100000)⟩⟩,
   .regular ⟨.polynomial 27,[70, 77, 56, 10, 6, 80, 11],⟨areaIndex (0,5,7),true,(28031/125000)⟩⟩, .regular ⟨.polynomial 28,[77, 3, 68, 9, 6, 80, 49],⟨areaIndex (0,2,8),true,(306669/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[6, 70, 65, 10, 3, 75, 23],⟨areaIndex (0,2,7),true,(70799/500000)⟩⟩, .regular ⟨.polynomial 30,[63, 0, 81, 20, 12, 66, 53],⟨areaIndex (2,5,7),true,(118989/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(118989/1000000)⟩, ⟨areaIndex (0,2,7),true,(70799/500000)⟩, ⟨areaIndex (0,2,8),true,(306669/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(28031/125000)⟩, ⟨areaIndex (1,3,8),true,(25547/100000)⟩, ⟨areaIndex (0,4,7),true,(53951/250000)⟩,
   ⟨areaIndex (0,4,8),true,(243201/1000000)⟩, ⟨areaIndex (0,4,5),false,(14041/40000)⟩, ⟨areaIndex (0,2,4),true,(86839/500000)⟩,
   ⟨areaIndex (1,2,4),true,(5873/62500)⟩, ⟨areaIndex (1,5,8),true,(350297/1000000)⟩, ⟨areaIndex (1,4,8),true,(29111/100000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 10,[8, 60, 66, 13, 2, 64, 31],⟨areaIndex (0,4,8),true,(131713/500000)⟩⟩, .regular ⟨.polynomial 31,[81, 29, 75, 68, 79, 34, 32],⟨areaIndex (1,4,7),true,(110459/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[66, 83, 84, 61, 15, 59, 56],⟨areaIndex (5,7,8),true,(48327/500000)⟩⟩, .regular ⟨.polynomial 12,[59, 16, 54],⟨areaIndex (0,1,3),false,(813103/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[5, 85, 69],⟨areaIndex (0,2,8),true,(163799/500000)⟩⟩, .regular ⟨.polynomial 33,[9, 15, 65],⟨areaIndex (1,3,5),true,(698767/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[4, 78, 63],⟨areaIndex (1,4,8),true,(296459/1000000)⟩⟩, .regular ⟨.polynomial 35,[25, 79, 4],⟨areaIndex (1,5,8),true,(21909/62500)⟩⟩,
   .regular ⟨.polynomial 36,[30, 73, 5],⟨areaIndex (2,5,7),false,(320241/1000000)⟩⟩, .regular ⟨.polynomial 36,[9, 74, 6],⟨areaIndex (2,5,8),true,(308643/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[70, 69, 7],⟨areaIndex (3,5,7),true,(141327/500000)⟩⟩, .support 38 ⟨areaIndex (0,1,8), areaIndex (0,3,8), areaIndex (0,1,3), (1023/1000)⟩ [23, 28] ⟨areaIndex (0,1,3),true,(91133/500000)⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(91133/500000)⟩, ⟨areaIndex (3,5,7),true,(141327/500000)⟩, ⟨areaIndex (2,5,8),true,(308643/1000000)⟩,
   ⟨areaIndex (2,5,7),false,(320241/1000000)⟩, ⟨areaIndex (1,5,8),true,(21909/62500)⟩, ⟨areaIndex (1,4,8),true,(296459/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(698767/1000000)⟩, ⟨areaIndex (0,2,8),true,(163799/500000)⟩, ⟨areaIndex (0,1,3),false,(813103/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(48327/500000)⟩, ⟨areaIndex (1,4,7),true,(110459/1000000)⟩, ⟨areaIndex (0,4,8),true,(131713/500000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.support 39 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [15, 3] ⟨areaIndex (0,2,5),true,(154049/1000000)⟩, .support 15 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [25, 38] ⟨areaIndex (0,1,4),true,(87931/500000)⟩,
   .support 40 ⟨areaIndex (0,2,8), areaIndex (2,4,8), areaIndex (0,2,4), (1023/1000)⟩ [9, 37] ⟨areaIndex (0,2,4),true,(45697/250000)⟩, .regular ⟨.polynomial 41,[22],⟨areaIndex (0,1,5),false,(14041/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,1,2, false⟩,[70, 49, 21, 100, 109, 96, 25],⟨areaIndex (1,2,7),true,(46553/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[71, 61, 16, 100, 110, 97, 26],⟨areaIndex (1,2,8),true,(46659/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,0,1, true⟩,[71, 78, 34, 101, 14, 2],⟨areaIndex (0,1,8),false,(580723/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,4, false⟩,[72, 79, 35, 102, 5, 71, 92],⟨areaIndex (1,4,8),false,(464287/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,4, false⟩,[73, 80, 36, 103, 5, 70, 88],⟨areaIndex (2,4,8),false,(224627/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,5, false⟩,[74, 81, 37, 104, 8, 52],⟨areaIndex (2,5,8),false,(507393/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,3, true⟩,[74, 66, 15, 26, 10, 76],⟨areaIndex (0,3,8),false,(44897/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,2,3, false⟩,[3, 80, 95, 21, 103, 94, 50],⟨areaIndex (2,3,7),true,(5043/20000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(5043/20000)⟩, ⟨areaIndex (0,3,8),false,(44897/100000)⟩, ⟨areaIndex (2,5,8),false,(507393/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(224627/500000)⟩, ⟨areaIndex (1,4,8),false,(464287/1000000)⟩, ⟨areaIndex (0,1,8),false,(580723/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(46659/500000)⟩, ⟨areaIndex (1,2,7),true,(46553/500000)⟩, ⟨areaIndex (0,1,5),false,(14041/40000)⟩,
   ⟨areaIndex (0,2,4),true,(45697/250000)⟩, ⟨areaIndex (0,1,4),true,(87931/500000)⟩, ⟨areaIndex (0,2,5),true,(154049/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(1,8,5), 7,0,5, false⟩,[48, 21, 96, 42, 8, 70],⟨areaIndex (0,5,7),false,(198519/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[75, 58, 92, 1, 103, 19, 98],⟨areaIndex (1,5,7),true,(161457/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[76, 70, 92, 53, 13, 39, 108],⟨areaIndex (0,5,8),true,(293771/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,0,1, false⟩,[6, 84, 92, 94, 120, 13, 39],⟨areaIndex (0,1,7),true,(2471/15625)⟩⟩,
   .regular ⟨.polynomial 18,[109, 25],⟨areaIndex (0,3,5),true,(87063/125000)⟩⟩, .regular ⟨.polynomial 19,[1, 110, 101],⟨areaIndex (0,1,8),true,(21509/62500)⟩⟩,
   .regular ⟨.polynomial 42,[34, 22, 90],⟨areaIndex (1,3,5),true,(349507/500000)⟩⟩, .regular ⟨.polynomial 21,[5, 103, 28],⟨areaIndex (1,5,8),true,(351111/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[125, 107, 18, 112, 28],⟨areaIndex (1,2,4),true,(99491/1000000)⟩⟩, .regular ⟨.polynomial 23,[19, 104, 119, 0, 85],⟨areaIndex (0,2,4),true,(213671/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[88, 63, 0, 98, 105],⟨areaIndex (0,4,5),false,(172833/500000)⟩⟩, .regular ⟨.polynomial 43,[8, 107, 116, 3, 16],⟨areaIndex (5,7,8),true,(51637/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(51637/500000)⟩, ⟨areaIndex (0,4,5),false,(172833/500000)⟩, ⟨areaIndex (0,2,4),true,(213671/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(99491/1000000)⟩, ⟨areaIndex (1,5,8),true,(351111/1000000)⟩, ⟨areaIndex (1,3,5),true,(349507/500000)⟩,
   ⟨areaIndex (0,1,8),true,(21509/62500)⟩, ⟨areaIndex (0,3,5),true,(87063/125000)⟩, ⟨areaIndex (0,1,7),true,(2471/15625)⟩,
   ⟨areaIndex (0,5,8),true,(293771/1000000)⟩, ⟨areaIndex (1,5,7),true,(161457/1000000)⟩, ⟨areaIndex (0,5,7),false,(198519/500000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 44,[116, 41, 107, 8, 3, 120, 88],⟨areaIndex (0,2,7),true,(9719/62500)⟩⟩, .regular ⟨.polynomial 26,[112, 118, 81, 9, 30, 121, 52],⟨areaIndex (0,4,7),true,(44173/200000)⟩⟩,
   .regular ⟨.polynomial 27,[7, 119, 98, 10, 6, 122, 13],⟨areaIndex (1,3,8),true,(141509/500000)⟩⟩, .regular ⟨.polynomial 27,[8, 120, 99, 11, 7, 123, 54],⟨areaIndex (0,5,7),true,(229013/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[110, 121, 100, 3, 30, 124, 15],⟨areaIndex (2,3,8),true,(271277/1000000)⟩⟩, .regular ⟨.polynomial 46,[112, 113, 74, 23, 108, 2, 21],⟨areaIndex (2,3,7),true,(253751/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[28, 107, 41, 25, 12, 109, 22],⟨areaIndex (0,2,7),true,(156987/1000000)⟩⟩, .regular ⟨.polynomial 30,[107, 0, 125, 1, 14, 110, 97],⟨areaIndex (2,5,7),true,(60651/500000)⟩⟩,
   .regular ⟨.polynomial 10,[10, 104, 110, 15, 39, 108, 75],⟨areaIndex (0,4,8),true,(269749/1000000)⟩⟩, .regular ⟨.polynomial 48,[12, 34, 112, 14, 28, 109, 76],⟨areaIndex (1,4,7),true,(4489/40000)⟩⟩,
   .regular ⟨.polynomial 12,[30, 17, 97],⟨areaIndex (0,1,3),false,(128939/200000)⟩⟩, .regular ⟨.polynomial 32,[4, 128, 112],⟨areaIndex (0,2,8),true,(342987/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(342987/1000000)⟩, ⟨areaIndex (0,1,3),false,(128939/200000)⟩, ⟨areaIndex (1,4,7),true,(4489/40000)⟩,
   ⟨areaIndex (0,4,8),true,(269749/1000000)⟩, ⟨areaIndex (2,5,7),true,(60651/500000)⟩, ⟨areaIndex (0,2,7),true,(156987/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(253751/1000000)⟩, ⟨areaIndex (2,3,8),true,(271277/1000000)⟩, ⟨areaIndex (0,5,7),true,(229013/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(141509/500000)⟩, ⟨areaIndex (0,4,7),true,(44173/200000)⟩, ⟨areaIndex (0,2,7),true,(9719/62500)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 33,[9, 16, 108],⟨areaIndex (1,3,5),true,(727129/1000000)⟩⟩, .regular ⟨.polynomial 34,[3, 121, 106],⟨areaIndex (1,4,8),true,(11929/40000)⟩⟩,
   .regular ⟨.polynomial 35,[24, 122, 14],⟨areaIndex (1,5,8),true,(357731/1000000)⟩⟩, .regular ⟨.polynomial 36,[29, 116, 15],⟨areaIndex (2,5,7),false,(311119/1000000)⟩⟩,
   .support 38 ⟨areaIndex (0,1,8), areaIndex (0,3,8), areaIndex (0,1,3), (1023/1000)⟩ [22, 29] ⟨areaIndex (0,1,3),true,(193107/1000000)⟩, .support 39 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [13, 1] ⟨areaIndex (0,2,5),true,(39841/250000)⟩,
   .support 15 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [24, 34] ⟨areaIndex (0,1,4),true,(93977/500000)⟩, .regular ⟨.polynomial 41,[20],⟨areaIndex (0,1,5),false,(172833/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,3,4, false⟩,[37, 128, 137, 28, 142, 131, 100],⟨areaIndex (3,4,7),true,(292159/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,5,8, true⟩,[38, 129, 138, 29, 30, 6],⟨areaIndex (5,7,8),true,(52167/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,1,2, false⟩,[112, 1, 20, 142, 151, 138, 25],⟨areaIndex (1,2,7),true,(93711/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[113, 103, 14, 142, 152, 139, 26],⟨areaIndex (1,2,8),true,(95133/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(95133/1000000)⟩, ⟨areaIndex (1,2,7),true,(93711/1000000)⟩, ⟨areaIndex (5,7,8),true,(52167/500000)⟩,
   ⟨areaIndex (3,4,7),true,(292159/1000000)⟩, ⟨areaIndex (0,1,5),false,(172833/500000)⟩, ⟨areaIndex (0,1,4),true,(93977/500000)⟩,
   ⟨areaIndex (0,2,5),true,(39841/250000)⟩, ⟨areaIndex (0,1,3),true,(193107/1000000)⟩, ⟨areaIndex (2,5,7),false,(311119/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(357731/1000000)⟩, ⟨areaIndex (1,4,8),true,(11929/40000)⟩, ⟨areaIndex (1,3,5),true,(727129/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,0,1, true⟩,[113, 120, 33, 143, 13, 4],⟨areaIndex (0,1,8),false,(7528/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,4, false⟩,[114, 121, 34, 144, 6, 113, 134],⟨areaIndex (1,4,8),false,(46301/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,4, false⟩,[115, 122, 35, 145, 28, 112, 130],⟨areaIndex (2,4,8),false,(445991/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,5, false⟩,[116, 123, 36, 146, 9, 94],⟨areaIndex (2,5,8),false,(506831/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,3, true⟩,[116, 108, 14, 25, 11, 118],⟨areaIndex (0,3,8),false,(13939/31250)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,2,3, false⟩,[3, 122, 137, 19, 145, 136, 24],⟨areaIndex (2,3,7),true,(256927/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,0,5, false⟩,[90, 8, 138, 40, 10, 112],⟨areaIndex (0,5,7),false,(196947/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[117, 10, 134, 1, 145, 18, 140],⟨areaIndex (1,5,7),true,(164559/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[118, 112, 134, 27, 14, 39, 150],⟨areaIndex (0,5,8),true,(147239/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,0,1, false⟩,[6, 126, 134, 136, 162, 14, 39],⟨areaIndex (0,1,7),true,(165169/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[151, 12],⟨areaIndex (0,3,5),true,(88023/125000)⟩⟩, .regular ⟨.polynomial 19,[1, 152, 143],⟨areaIndex (0,1,8),true,(351169/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(351169/1000000)⟩, ⟨areaIndex (0,3,5),true,(88023/125000)⟩, ⟨areaIndex (0,1,7),true,(165169/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(147239/500000)⟩, ⟨areaIndex (1,5,7),true,(164559/1000000)⟩, ⟨areaIndex (0,5,7),false,(196947/500000)⟩,
   ⟨areaIndex (2,3,7),true,(256927/1000000)⟩, ⟨areaIndex (0,3,8),false,(13939/31250)⟩, ⟨areaIndex (2,5,8),false,(506831/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(445991/1000000)⟩, ⟨areaIndex (1,4,8),false,(46301/100000)⟩, ⟨areaIndex (0,1,8),false,(7528/15625)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 19,[11, 153, 144],⟨areaIndex (0,1,7),false,(18487/62500)⟩⟩, .regular ⟨.polynomial 42,[34, 22, 133],⟨areaIndex (1,3,5),true,(733749/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[6, 146, 16],⟨areaIndex (1,5,8),true,(361893/1000000)⟩⟩, .regular ⟨.polynomial 49,[31, 140, 17],⟨areaIndex (2,5,8),true,(79659/250000)⟩⟩,
   .regular ⟨.polynomial 22,[169, 151, 21, 156, 29],⟨areaIndex (1,2,4),true,(5089/40000)⟩⟩, .regular ⟨.polynomial 50,[170, 3, 168, 157, 30],⟨areaIndex (1,2,5),true,(59631/500000)⟩⟩,
   .regular ⟨.polynomial 23,[23, 149, 164, 1, 130],⟨areaIndex (0,2,4),true,(9783/40000)⟩⟩, .regular ⟨.polynomial 24,[133, 108, 0, 143, 150],⟨areaIndex (0,4,5),false,(13661/40000)⟩⟩,
   .regular ⟨.polynomial 51,[1, 138, 162, 146, 106],⟨areaIndex (2,4,5),true,(13213/125000)⟩⟩, .regular ⟨.polynomial 52,[164, 153, 162, 42, 20],⟨areaIndex (3,7,8),true,(21697/200000)⟩⟩,
   .regular ⟨.polynomial 53,[37, 154, 163, 32, 21],⟨areaIndex (4,7,8),true,(21927/200000)⟩⟩, .regular ⟨.polynomial 43,[14, 155, 164, 8, 22],⟨areaIndex (5,7,8),true,(63349/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(63349/500000)⟩, ⟨areaIndex (4,7,8),true,(21927/200000)⟩, ⟨areaIndex (3,7,8),true,(21697/200000)⟩,
   ⟨areaIndex (2,4,5),true,(13213/125000)⟩, ⟨areaIndex (0,4,5),false,(13661/40000)⟩, ⟨areaIndex (0,2,4),true,(9783/40000)⟩,
   ⟨areaIndex (1,2,5),true,(59631/500000)⟩, ⟨areaIndex (1,2,4),true,(5089/40000)⟩, ⟨areaIndex (2,5,8),true,(79659/250000)⟩,
   ⟨areaIndex (1,5,8),true,(361893/1000000)⟩, ⟨areaIndex (1,3,5),true,(733749/1000000)⟩, ⟨areaIndex (0,1,7),false,(18487/62500)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 44,[164, 46, 155, 14, 7, 168, 136],⟨areaIndex (0,2,7),true,(82183/500000)⟩⟩, .regular ⟨.polynomial 26,[160, 166, 129, 15, 35, 169, 100],⟨areaIndex (0,4,7),true,(222671/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[12, 167, 146, 16, 11, 170, 19],⟨areaIndex (1,3,8),true,(148841/500000)⟩⟩, .regular ⟨.polynomial 27,[13, 168, 147, 17, 12, 171, 102],⟨areaIndex (0,5,7),true,(59743/250000)⟩⟩,
   .regular ⟨.polynomial 45,[158, 169, 148, 3, 12, 172, 21],⟨areaIndex (2,3,8),true,(55579/200000)⟩⟩, .regular ⟨.polynomial 29,[10, 161, 156, 17, 3, 29, 27],⟨areaIndex (0,2,7),true,(41353/250000)⟩⟩,
   .regular ⟨.polynomial 46,[161, 162, 33, 30, 157, 3, 28],⟨areaIndex (2,3,7),true,(259217/1000000)⟩⟩, .regular ⟨.polynomial 30,[155, 1, 173, 0, 20, 158, 145],⟨areaIndex (2,5,7),true,(24733/200000)⟩⟩,
   .regular ⟨.polynomial 54,[22, 136, 164, 178, 173, 167, 31],⟨areaIndex (3,4,7),true,(4737/15625)⟩⟩, .regular ⟨.polynomial 55,[23, 153, 165, 22, 174, 19, 32],⟨areaIndex (3,5,7),true,(61889/200000)⟩⟩,
   .regular ⟨.polynomial 10,[15, 154, 160, 23, 46, 158, 125],⟨areaIndex (0,4,8),true,(138429/500000)⟩⟩, .regular ⟨.polynomial 48,[18, 1, 162, 21, 36, 159, 126],⟨areaIndex (1,4,7),true,(513/4000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(513/4000)⟩, ⟨areaIndex (0,4,8),true,(138429/500000)⟩, ⟨areaIndex (3,5,7),true,(61889/200000)⟩,
   ⟨areaIndex (3,4,7),true,(4737/15625)⟩, ⟨areaIndex (2,5,7),true,(24733/200000)⟩, ⟨areaIndex (2,3,7),true,(259217/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(41353/250000)⟩, ⟨areaIndex (2,3,8),true,(55579/200000)⟩, ⟨areaIndex (0,5,7),true,(59743/250000)⟩,
   ⟨areaIndex (1,3,8),true,(148841/500000)⟩, ⟨areaIndex (0,4,7),true,(222671/1000000)⟩, ⟨areaIndex (0,2,7),true,(82183/500000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 56,[176, 13, 167, 168, 19, 14, 148],⟨areaIndex (2,7,8),true,(99/1000)⟩⟩, .regular ⟨.polynomial 12,[41, 26, 148],⟨areaIndex (0,1,3),false,(78957/125000)⟩⟩,
   .regular ⟨.polynomial 57,[26, 33, 11],⟨areaIndex (0,1,3),true,(202803/1000000)⟩⟩, .regular ⟨.polynomial 32,[9, 180, 2],⟨areaIndex (0,2,8),true,(89353/250000)⟩⟩,
   .regular ⟨.polynomial 58,[154, 184, 7],⟨areaIndex (0,4,7),false,(113183/250000)⟩⟩, .regular ⟨.polynomial 59,[185, 182, 19],⟨areaIndex (0,3,8),true,(58897/200000)⟩⟩,
   .regular ⟨.polynomial 13,[15, 52, 146],⟨areaIndex (1,3,4),true,(698713/1000000)⟩⟩, .regular ⟨.polynomial 33,[16, 28, 163],⟨areaIndex (1,3,5),true,(30103/40000)⟩⟩,
   .regular ⟨.polynomial 34,[8, 176, 21],⟨areaIndex (1,4,8),true,(66177/200000)⟩⟩, .regular ⟨.polynomial 35,[37, 177, 21],⟨areaIndex (1,5,8),true,(384257/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[42, 9, 22],⟨areaIndex (2,5,7),false,(281133/1000000)⟩⟩, .support 60 ⟨areaIndex (0,1,4), areaIndex (0,4,7), areaIndex (0,1,7), (1023/1000)⟩ [34, 6] ⟨areaIndex (0,1,4),false,(26531/50000)⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,1,4),false,(26531/50000)⟩, ⟨areaIndex (2,5,7),false,(281133/1000000)⟩, ⟨areaIndex (1,5,8),true,(384257/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(66177/200000)⟩, ⟨areaIndex (1,3,5),true,(30103/40000)⟩, ⟨areaIndex (1,3,4),true,(698713/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(58897/200000)⟩, ⟨areaIndex (0,4,7),false,(113183/250000)⟩, ⟨areaIndex (0,2,8),true,(89353/250000)⟩,
   ⟨areaIndex (0,1,3),true,(202803/1000000)⟩, ⟨areaIndex (0,1,3),false,(78957/125000)⟩, ⟨areaIndex (2,7,8),true,(99/1000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.support 39 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [20, 1] ⟨areaIndex (0,2,5),true,(173299/1000000)⟩, .support 15 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [37, 47] ⟨areaIndex (0,1,4),true,(192229/1000000)⟩,
   .regular ⟨.polynomial 41,[30],⟨areaIndex (0,1,5),false,(13661/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,3,4, false⟩,[50, 183, 192, 41, 197, 8, 155],⟨areaIndex (3,4,7),true,(331951/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,3,5, false⟩,[51, 184, 193, 42, 41, 8, 172],⟨areaIndex (3,5,7),true,(338293/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,3,8, false⟩,[52, 185, 194, 43, 11, 26],⟨areaIndex (3,7,8),true,(22861/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,4,8, true⟩,[53, 186, 195, 44, 19, 9],⟨areaIndex (4,7,8),true,(1833/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,5,8, true⟩,[54, 187, 196, 45, 46, 9],⟨areaIndex (5,7,8),true,(26203/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,1,2, false⟩,[170, 4, 30, 200, 209, 196, 39],⟨areaIndex (1,2,7),true,(96749/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,0,1, true⟩,[170, 177, 48, 15, 19, 6],⟨areaIndex (0,1,8),false,(467847/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,0,4, false⟩,[171, 178, 49, 16, 172, 200],⟨areaIndex (0,4,8),false,(17763/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,0,5, false⟩,[172, 179, 50, 17, 172],⟨areaIndex (0,5,8),false,(15397/31250)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,5,8),false,(15397/31250)⟩, ⟨areaIndex (0,4,8),false,(17763/40000)⟩, ⟨areaIndex (0,1,8),false,(467847/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(96749/1000000)⟩, ⟨areaIndex (5,7,8),true,(26203/200000)⟩, ⟨areaIndex (4,7,8),true,(1833/15625)⟩,
   ⟨areaIndex (3,7,8),true,(22861/200000)⟩, ⟨areaIndex (3,5,7),true,(338293/1000000)⟩, ⟨areaIndex (3,4,7),true,(331951/1000000)⟩,
   ⟨areaIndex (0,1,5),false,(13661/40000)⟩, ⟨areaIndex (0,1,4),true,(192229/1000000)⟩, ⟨areaIndex (0,2,5),true,(173299/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,1,4, false⟩,[173, 180, 51, 18, 10, 172, 193],⟨areaIndex (1,4,8),false,(88993/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,5, false⟩,[174, 181, 52, 19, 212, 172],⟨areaIndex (1,5,8),false,(136111/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,4, false⟩,[175, 182, 53, 20, 43, 172, 41],⟨areaIndex (2,4,8),false,(212777/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,5, false⟩,[176, 183, 54, 21, 14, 154],⟨areaIndex (2,5,8),false,(244701/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,3,4, false⟩,[177, 184, 55, 22, 210, 188],⟨areaIndex (3,4,8),true,(52221/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,3, true⟩,[177, 0, 20, 38, 26, 179],⟨areaIndex (0,3,8),false,(412009/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,4, true⟩,[178, 1, 21, 39, 16, 212],⟨areaIndex (0,4,8),true,(69803/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,1,3, true⟩,[179, 2, 22, 40, 179],⟨areaIndex (1,3,8),false,(229507/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,0,4, false⟩,[7, 13, 200, 32, 20, 9],⟨areaIndex (0,4,7),false,(197387/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,2,3, false⟩,[8, 14, 201, 33, 209, 200, 40],⟨areaIndex (2,3,7),true,(271903/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,0,5, false⟩,[8, 14, 202, 62, 19, 10],⟨areaIndex (0,5,7),false,(372163/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[181, 19, 198, 1, 53, 27, 204],⟨areaIndex (1,5,7),true,(180039/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(180039/1000000)⟩, ⟨areaIndex (0,5,7),false,(372163/1000000)⟩, ⟨areaIndex (2,3,7),true,(271903/1000000)⟩,
   ⟨areaIndex (0,4,7),false,(197387/500000)⟩, ⟨areaIndex (1,3,8),false,(229507/500000)⟩, ⟨areaIndex (0,4,8),true,(69803/250000)⟩,
   ⟨areaIndex (0,3,8),false,(412009/1000000)⟩, ⟨areaIndex (3,4,8),true,(52221/500000)⟩, ⟨areaIndex (2,5,8),false,(244701/500000)⟩,
   ⟨areaIndex (2,4,8),false,(212777/500000)⟩, ⟨areaIndex (1,5,8),false,(136111/250000)⟩, ⟨areaIndex (1,4,8),false,(88993/200000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[182, 20, 199, 2, 161, 162],⟨areaIndex (4,5,7),false,(210319/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,0,1, false⟩,[10, 18, 36, 200, 226, 23, 61],⟨areaIndex (0,1,7),true,(21563/125000)⟩⟩,
   .regular ⟨.polynomial 61,[215, 19],⟨areaIndex (0,3,4),true,(358581/500000)⟩⟩, .regular ⟨.polynomial 18,[216, 19],⟨areaIndex (0,3,5),true,(146173/200000)⟩⟩,
   .regular ⟨.polynomial 62,[39, 22],⟨areaIndex (2,3,4),true,(144031/200000)⟩⟩, .regular ⟨.polynomial 19,[3, 218, 209],⟨areaIndex (0,1,8),true,(44813/125000)⟩⟩,
   .regular ⟨.polynomial 19,[20, 219, 210],⟨areaIndex (0,1,7),false,(281847/1000000)⟩⟩, .regular ⟨.polynomial 63,[223, 220, 25],⟨areaIndex (0,3,8),true,(60061/200000)⟩⟩,
   .regular ⟨.polynomial 64,[53, 35, 15],⟨areaIndex (1,3,4),true,(733009/1000000)⟩⟩, .regular ⟨.polynomial 42,[54, 35, 201],⟨areaIndex (1,3,5),true,(774939/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[46, 214, 27],⟨areaIndex (1,4,8),true,(169281/500000)⟩⟩, .regular ⟨.polynomial 21,[11, 215, 27],⟨areaIndex (1,5,8),true,(202027/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(202027/500000)⟩, ⟨areaIndex (1,4,8),true,(169281/500000)⟩, ⟨areaIndex (1,3,5),true,(774939/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(733009/1000000)⟩, ⟨areaIndex (0,3,8),true,(60061/200000)⟩, ⟨areaIndex (0,1,7),false,(281847/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(44813/125000)⟩, ⟨areaIndex (2,3,4),true,(144031/200000)⟩, ⟨areaIndex (0,3,5),true,(146173/200000)⟩,
   ⟨areaIndex (0,3,4),true,(358581/500000)⟩, ⟨areaIndex (0,1,7),true,(21563/125000)⟩, ⟨areaIndex (4,5,7),false,(210319/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 65,[14, 52, 31],⟨areaIndex (2,3,5),true,(733861/1000000)⟩⟩, .regular ⟨.polynomial 66,[212, 48, 30],⟨areaIndex (2,4,8),true,(4833/15625)⟩⟩,
   .regular ⟨.polynomial 49,[54, 49, 30],⟨areaIndex (2,5,8),true,(4421/12500)⟩⟩, .regular ⟨.polynomial 67,[207, 33, 31],⟨areaIndex (3,5,7),true,(4229/12500)⟩⟩,
   .regular ⟨.polynomial 68,[13, 229, 232, 21, 22],⟨areaIndex (0,4,7),true,(28113/125000)⟩⟩, .regular ⟨.polynomial 22,[242, 8, 39, 229, 51],⟨areaIndex (1,2,4),true,(4257/31250)⟩⟩,
   .regular ⟨.polynomial 69,[0, 219, 226, 13, 198],⟨areaIndex (1,2,3),true,(4797/50000)⟩⟩, .regular ⟨.polynomial 3,[16, 211, 11, 215, 204],⟨areaIndex (3,4,8),true,(6719/62500)⟩⟩,
   .regular ⟨.polynomial 23,[42, 15, 17, 2, 204],⟨areaIndex (0,2,4),true,(132013/500000)⟩⟩, .regular ⟨.polynomial 70,[15, 1, 13, 10, 25],⟨areaIndex (0,4,8),true,(38183/125000)⟩⟩,
   .regular ⟨.polynomial 70,[16, 2, 14, 11, 35],⟨areaIndex (1,3,8),true,(15787/50000)⟩⟩, .regular ⟨.polynomial 71,[17, 215, 15, 11, 27],⟨areaIndex (0,5,8),true,(336983/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(336983/1000000)⟩, ⟨areaIndex (1,3,8),true,(15787/50000)⟩, ⟨areaIndex (0,4,8),true,(38183/125000)⟩,
   ⟨areaIndex (0,2,4),true,(132013/500000)⟩, ⟨areaIndex (3,4,8),true,(6719/62500)⟩, ⟨areaIndex (1,2,3),true,(4797/50000)⟩,
   ⟨areaIndex (1,2,4),true,(4257/31250)⟩, ⟨areaIndex (0,4,7),true,(28113/125000)⟩, ⟨areaIndex (3,5,7),true,(4229/12500)⟩,
   ⟨areaIndex (2,5,8),true,(4421/12500)⟩, ⟨areaIndex (2,4,8),true,(4833/15625)⟩, ⟨areaIndex (2,3,5),true,(733861/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 52,[16, 228, 237, 1, 38],⟨areaIndex (3,7,8),true,(122459/1000000)⟩⟩, .regular ⟨.polynomial 53,[3, 229, 238, 14, 39],⟨areaIndex (4,7,8),true,(128021/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[2, 230, 239, 14, 40],⟨areaIndex (5,7,8),true,(29461/200000)⟩⟩, .regular ⟨.polynomial 72,[59, 7, 19, 13, 40],⟨areaIndex (2,3,8),true,(59139/200000)⟩⟩,
   .regular ⟨.polynomial 73,[0, 218, 14, 220, 36],⟨areaIndex (3,4,8),true,(14371/125000)⟩⟩, .regular ⟨.polynomial 44,[10, 12, 24, 27, 11, 245, 213],⟨areaIndex (0,2,7),true,(88599/500000)⟩⟩,
   .regular ⟨.polynomial 26,[21, 243, 1, 28, 19, 246, 34],⟨areaIndex (0,4,7),true,(52063/200000)⟩⟩, .regular ⟨.polynomial 27,[21, 244, 223, 29, 19, 247, 32],⟨areaIndex (1,3,8),true,(168863/500000)⟩⟩,
   .regular ⟨.polynomial 27,[22, 245, 224, 30, 20, 248, 36],⟨areaIndex (0,5,7),true,(8557/31250)⟩⟩, .regular ⟨.polynomial 45,[20, 246, 225, 3, 18, 249, 34],⟨areaIndex (2,3,8),true,(158023/500000)⟩⟩,
   .regular ⟨.polynomial 28,[15, 12, 29, 28, 16, 26, 218],⟨areaIndex (0,2,8),true,(36719/100000)⟩⟩, .regular ⟨.polynomial 10,[14, 227, 21, 31, 0, 231, 198],⟨areaIndex (0,4,8),true,(313967/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(313967/1000000)⟩, ⟨areaIndex (0,2,8),true,(36719/100000)⟩, ⟨areaIndex (2,3,8),true,(158023/500000)⟩,
   ⟨areaIndex (0,5,7),true,(8557/31250)⟩, ⟨areaIndex (1,3,8),true,(168863/500000)⟩, ⟨areaIndex (0,4,7),true,(52063/200000)⟩,
   ⟨areaIndex (0,2,7),true,(88599/500000)⟩, ⟨areaIndex (3,4,8),true,(14371/125000)⟩, ⟨areaIndex (2,3,8),true,(59139/200000)⟩,
   ⟨areaIndex (5,7,8),true,(29461/200000)⟩, ⟨areaIndex (4,7,8),true,(128021/1000000)⟩, ⟨areaIndex (3,7,8),true,(122459/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 48,[18, 20, 235, 26, 51, 232, 199],⟨areaIndex (1,4,7),true,(4381/31250)⟩⟩, .regular ⟨.polynomial 12,[58, 33, 220],⟨areaIndex (0,1,3),false,(300417/500000)⟩⟩,
   .regular ⟨.polynomial 57,[32, 44, 6],⟨areaIndex (0,1,3),true,(284221/1000000)⟩⟩, .regular ⟨.polynomial 74,[33, 3, 50],⟨areaIndex (0,1,4),true,(113753/500000)⟩⟩,
   .regular ⟨.polynomial 75,[34, 16, 50],⟨areaIndex (0,1,5),true,(151043/1000000)⟩⟩, .regular ⟨.polynomial 76,[33, 5, 12],⟨areaIndex (0,3,4),true,(18231/25000)⟩⟩,
   .regular ⟨.polynomial 59,[258, 255, 17],⟨areaIndex (0,3,8),true,(308459/1000000)⟩⟩, .regular ⟨.polynomial 77,[12, 44, 42],⟨areaIndex (0,4,5),false,(322167/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[12, 33, 15],⟨areaIndex (1,3,4),true,(98907/125000)⟩⟩, .regular ⟨.polynomial 34,[8, 249, 19],⟨areaIndex (1,4,8),true,(361213/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[46, 250, 19],⟨areaIndex (1,5,8),true,(52543/125000)⟩⟩, .regular ⟨.polynomial 78,[13, 33, 18],⟨areaIndex (2,3,4),true,(370163/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(370163/500000)⟩, ⟨areaIndex (1,5,8),true,(52543/125000)⟩, ⟨areaIndex (1,4,8),true,(361213/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(98907/125000)⟩, ⟨areaIndex (0,4,5),false,(322167/1000000)⟩, ⟨areaIndex (0,3,8),true,(308459/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(18231/25000)⟩, ⟨areaIndex (0,1,5),true,(151043/1000000)⟩, ⟨areaIndex (0,1,4),true,(113753/500000)⟩,
   ⟨areaIndex (0,1,3),true,(284221/1000000)⟩, ⟨areaIndex (0,1,3),false,(300417/500000)⟩, ⟨areaIndex (1,4,7),true,(4381/31250)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.support 60 ⟨areaIndex (0,1,4), areaIndex (0,4,7), areaIndex (0,1,7), (1023/1000)⟩ [41, 51] ⟨areaIndex (0,1,4),false,(458959/1000000)⟩, .support 79 ⟨areaIndex (0,4,7), areaIndex (0,1,4), areaIndex (1,4,7), (1023/1000)⟩ [18, 0] ⟨areaIndex (1,4,7),true,(143527/1000000)⟩,
   .support 80 ⟨areaIndex (0,5,7), areaIndex (0,1,5), areaIndex (1,5,7), (1023/1000)⟩ [17, 71] ⟨areaIndex (1,5,7),true,(22801/125000)⟩, .regular ⟨.polynomial 41,[10],⟨areaIndex (0,4,5),true,(151043/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[8],⟨areaIndex (0,1,5),false,(322167/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,3,4, false⟩,[67, 257, 266, 51, 11, 8, 24],⟨areaIndex (3,4,7),true,(371509/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,3,8, false⟩,[68, 258, 267, 52, 11, 22],⟨areaIndex (3,7,8),true,(2569/20000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,4,8, true⟩,[69, 259, 268, 53, 19, 9],⟨areaIndex (4,7,8),true,(67107/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,5,8, true⟩,[70, 260, 269, 54, 32, 9],⟨areaIndex (5,7,8),true,(150543/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,2, false⟩,[243, 3, 26, 273, 282, 38, 39],⟨areaIndex (1,2,7),true,(24659/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,4, false⟩,[244, 29, 22, 15, 18, 242],⟨areaIndex (1,4,8),false,(417437/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,0,1, true⟩,[244, 251, 35, 16, 21, 6],⟨areaIndex (0,1,8),false,(439693/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,1,8),false,(439693/1000000)⟩, ⟨areaIndex (1,4,8),false,(417437/1000000)⟩, ⟨areaIndex (1,2,7),true,(24659/250000)⟩,
   ⟨areaIndex (5,7,8),true,(150543/1000000)⟩, ⟨areaIndex (4,7,8),true,(67107/500000)⟩, ⟨areaIndex (3,7,8),true,(2569/20000)⟩,
   ⟨areaIndex (3,4,7),true,(371509/1000000)⟩, ⟨areaIndex (0,1,5),false,(322167/1000000)⟩, ⟨areaIndex (0,4,5),true,(151043/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(22801/125000)⟩, ⟨areaIndex (1,4,7),true,(143527/1000000)⟩, ⟨areaIndex (0,1,4),false,(458959/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,0,4, false⟩,[245, 252, 36, 17, 246, 8],⟨areaIndex (0,4,8),false,(20439/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,5, false⟩,[246, 253, 37, 18, 20, 244],⟨areaIndex (1,5,8),false,(16331/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,3, true⟩,[246, 33, 16, 30, 23, 248],⟨areaIndex (0,3,8),false,(360377/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,4, true⟩,[247, 34, 17, 31, 23, 21],⟨areaIndex (0,4,8),true,(5059/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[248, 35, 18, 32, 23, 60, 12],⟨areaIndex (0,5,8),true,(15409/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,1,3, true⟩,[249, 36, 19, 33, 249],⟨areaIndex (1,3,8),false,(5227/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,2,3, false⟩,[7, 10, 270, 16, 47, 18, 32],⟨areaIndex (2,3,7),true,(15759/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,3,8, true⟩,[8, 11, 271, 17, 1, 38],⟨areaIndex (3,7,8),false,(15561/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,5,8, false⟩,[9, 12, 272, 18, 6, 258],⟨areaIndex (5,7,8),false,(51441/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,0,4, false⟩,[7, 12, 273, 18, 20, 17, 8],⟨areaIndex (0,4,7),false,(332889/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,3, true⟩,[252, 16, 269, 3, 252],⟨areaIndex (2,3,7),false,(405063/1000000)⟩⟩, .regular ⟨.polynomial 19,[11, 284, 275],⟨areaIndex (0,1,7),false,(253693/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,1,7),false,(253693/1000000)⟩, ⟨areaIndex (2,3,7),false,(405063/1000000)⟩, ⟨areaIndex (0,4,7),false,(332889/1000000)⟩,
   ⟨areaIndex (5,7,8),false,(51441/250000)⟩, ⟨areaIndex (3,7,8),false,(15561/100000)⟩, ⟨areaIndex (2,3,7),true,(15759/50000)⟩,
   ⟨areaIndex (1,3,8),false,(5227/12500)⟩, ⟨areaIndex (0,5,8),true,(15409/40000)⟩, ⟨areaIndex (0,4,8),true,(5059/15625)⟩,
   ⟨areaIndex (0,3,8),false,(360377/1000000)⟩, ⟨areaIndex (1,5,8),false,(16331/31250)⟩, ⟨areaIndex (0,4,8),false,(20439/50000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 0,[29, 8, 43],⟨areaIndex (0,3,4),true,(747203/1000000)⟩⟩, .regular ⟨.polynomial 1,[30, 8, 265],⟨areaIndex (0,3,5),true,(196671/250000)⟩⟩,
   .regular ⟨.polynomial 64,[42, 28, 45],⟨areaIndex (1,3,4),true,(813907/1000000)⟩⟩, .regular ⟨.polynomial 81,[46, 20, 19],⟨areaIndex (3,4,7),true,(11801/31250)⟩⟩,
   .regular ⟨.polynomial 67,[268, 21, 19],⟨areaIndex (3,5,7),true,(371993/1000000)⟩⟩, .regular ⟨.polynomial 68,[4, 290, 293, 13, 14],⟨areaIndex (0,4,7),true,(13819/50000)⟩⟩,
   .regular ⟨.polynomial 82,[4, 291, 294, 13, 15],⟨areaIndex (0,5,7),true,(151213/500000)⟩⟩, .regular ⟨.polynomial 22,[304, 4, 39, 60, 41],⟨areaIndex (1,2,4),true,(40577/250000)⟩⟩,
   .regular ⟨.polynomial 83,[5, 284, 48, 30, 21],⟨areaIndex (1,3,7),true,(37181/125000)⟩⟩, .regular ⟨.polynomial 84,[29, 25, 3, 271, 20],⟨areaIndex (4,5,7),true,(112469/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[2, 6, 7, 281, 264],⟨areaIndex (1,4,7),true,(39383/250000)⟩⟩, .regular ⟨.polynomial 85,[299, 287, 296, 2, 15],⟨areaIndex (0,1,7),true,(4667/20000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(4667/20000)⟩, ⟨areaIndex (1,4,7),true,(39383/250000)⟩, ⟨areaIndex (4,5,7),true,(112469/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(37181/125000)⟩, ⟨areaIndex (1,2,4),true,(40577/250000)⟩, ⟨areaIndex (0,5,7),true,(151213/500000)⟩,
   ⟨areaIndex (0,4,7),true,(13819/50000)⟩, ⟨areaIndex (3,5,7),true,(371993/1000000)⟩, ⟨areaIndex (3,4,7),true,(11801/31250)⟩,
   ⟨areaIndex (1,3,4),true,(813907/1000000)⟩, ⟨areaIndex (0,3,5),true,(196671/250000)⟩, ⟨areaIndex (0,3,4),true,(747203/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 85,[12, 16, 300, 288, 297],⟨areaIndex (1,3,7),false,(165743/500000)⟩⟩, .regular ⟨.polynomial 86,[1, 3, 6, 2, 15],⟨areaIndex (1,5,7),true,(44391/200000)⟩⟩,
   .regular ⟨.polynomial 87,[7, 290, 299, 0, 14],⟨areaIndex (5,7,8),true,(19223/100000)⟩⟩, .regular ⟨.polynomial 87,[15, 18, 300, 1, 291],⟨areaIndex (0,5,7),false,(67869/200000)⟩⟩,
   .regular ⟨.polynomial 88,[304, 1, 301, 11, 20],⟨areaIndex (0,5,7),true,(168603/500000)⟩⟩, .regular ⟨.polynomial 88,[305, 2, 302, 12, 1],⟨areaIndex (3,7,8),true,(154629/1000000)⟩⟩,
   .regular ⟨.polynomial 88,[2, 22, 303, 13, 306],⟨areaIndex (5,7,8),false,(6119/31250)⟩⟩, .regular ⟨.polynomial 89,[21, 0, 304, 9, 2],⟨areaIndex (4,7,8),false,(162283/1000000)⟩⟩,
   .regular ⟨.polynomial 90,[34, 16, 11, 291, 21],⟨areaIndex (1,4,7),true,(20031/125000)⟩⟩, .regular ⟨.polynomial 91,[0, 3, 297, 17, 1],⟨areaIndex (1,3,7),true,(3691/10000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(3691/10000)⟩, ⟨areaIndex (1,4,7),true,(20031/125000)⟩, ⟨areaIndex (4,7,8),false,(162283/1000000)⟩,
   ⟨areaIndex (5,7,8),false,(6119/31250)⟩, ⟨areaIndex (3,7,8),true,(154629/1000000)⟩, ⟨areaIndex (0,5,7),true,(168603/500000)⟩,
   ⟨areaIndex (0,5,7),false,(67869/200000)⟩, ⟨areaIndex (5,7,8),true,(19223/100000)⟩, ⟨areaIndex (1,5,7),true,(44391/200000)⟩,
   ⟨areaIndex (1,3,7),false,(165743/500000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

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
  exact false_of_endpoints (l := 0) (u := 9)
    (index := areaIndex (1,3,7)) (low := (3691/10000))
    (high := (165743/500000)) hb23
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RpmppStage0
