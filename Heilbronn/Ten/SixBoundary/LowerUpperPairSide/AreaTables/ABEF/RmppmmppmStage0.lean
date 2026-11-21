module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage AB_EF/rmppmmppm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmppmmppmStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119811/1000000),(168467/200000)), ((105659/1000000),(589857/1000000)), ((93/250),(881867/1000000)), ((415943/1000000),(907/1000)), ((105659/1000000),(881867/1000000)), ((415943/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((105659/1000000),(788867/1000000)), ((119811/1000000),(200087/250000)), ((55857/250000),(907/1000)), ((508943/1000000),(907/1000)), ((557493/1000000),(1)), ((119813/1000000),(119149/157000))]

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
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (2,4,7) true,
   Bracket.fact (2,4,8) false, Bracket.fact (3,5,8) false, Bracket.fact (0,7,9) true,
   Bracket.fact (1,4,7) true, Bracket.fact (4,8,9) false, Bracket.fact (1,5,8) false,
   Bracket.fact (4,7,9) true, Bracket.fact (0,2,8) true, Bracket.fact (0,8,9) false,
   Bracket.fact (0,2,7) true, Bracket.fact (5,7,9) true, Bracket.fact (3,5,7) true,
   Bracket.fact (1,5,7) false, Bracket.fact (1,4,8) false, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(828340151/1000000000)⟩, ⟨areaIndex (3,4,9),false,(347/500)⟩, ⟨areaIndex (3,4,5),false,(584057/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(881867/1000000)⟩, ⟨areaIndex (2,3,4),false,(869571287/1000000000)⟩, ⟨areaIndex (1,4,5),false,(881867/1000000)⟩,
   ⟨areaIndex (0,2,9),false,(347/500)⟩, ⟨areaIndex (0,2,3),false,(179872185911/200000000000)⟩, ⟨areaIndex (0,1,4),false,(16716544867/20000000000)⟩,
   ⟨areaIndex (0,1,3),false,(176095620581/200000000000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(279/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,5,8),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(415943/1000000)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩,
   ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,5,7),true,(93/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(279/1000)⟩, ⟨areaIndex (1,3,5),true,(415943/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(279/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(93/1000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,5),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(279/1000)⟩, ⟨areaIndex (0,2,9),true,(279/1000)⟩,
   ⟨areaIndex (0,2,8),true,(279/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(279/1000)⟩,
   ⟨areaIndex (0,1,8),true,(279/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (828340151/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (3,4,9) true (347/500) (by decide) (by decide +kernel) (by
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
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (881867/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (881867/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (16716544867/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (415943/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (415943/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .plucker ⟨2,0,3,4,9⟩

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨3,1,4,5,8⟩

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨3,2,4,5,8⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .six 1 7 2 3 4 5

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .six 5 8 2 3 4 9

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .affine (1,3,4,8)

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .affine (2,3,4,8)

def clause6 : Clause := [(relation6.index facts true).getD []]

def terms7 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause7 : Clause := [(terms7.index facts).getD []]

theorem clause7_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause7).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms7 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms7,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms8 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause8 : Clause := [(terms8.index facts).getD []]

theorem clause8_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause8).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms8 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms8,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms9 : SignedPoly := [((-1),[(2,5,9),(2,4,5)]), ((1156/625),[(2,5,9)]), ((-1156/625),[(2,4,9)])]

def clause9 : Clause := [(terms9.index facts).getD []]

theorem clause9_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause9).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms9 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 2) (b := 9)
        (c := 3) (d := 4) (e := 5) (by decide +kernel)
      have he0 := UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (2,3,9) false hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((38/125) : ℝ)^2 ≤ sarea (W 2) (W 9) (W 3) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (3,4,9) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((66/125) : ℝ)^2 ≤ sarea (W 9) (W 3) (W 4) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((66/125) : ℝ)^2 ≤ sarea (W 3) (W 4) (W 5) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (38/125)) (v := (66/125))
        (w := (66/125)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms9,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation10 : Relation := .fan (0,1,8) 7

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .fan (0,2,3) 7

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .fan (0,2,9) 7

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .fan (1,3,4) 8

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .fan (1,4,5) 7

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .fan (2,3,4) 8

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .fan (2,4,5) 7

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .fan (2,5,8) 7

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .fan (2,5,9) 7

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 0 7 2 3 4 5

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 2 5 1 3 4 7

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 1 7 2 5 8 9

def clause21 : Clause := [(relation21.index facts true).getD []]

def terms22 : SignedPoly := [((1),[(3,4,7),(2,3,4)]), ((-1023/1000),[(3,4,7)]), ((1023/1000),[(2,4,7)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 4) (b := 7) (c := 1) (d := 2) (e := 3) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation23 : Relation := .affine (0,1,3,7)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (0,1,4,7)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (0,1,7,9)

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .six 4 8 2 3 5 9

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .plucker ⟨3,0,2,4,9⟩

def clause27 : Clause := [(relation27.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   clause7_holds S hs,
   clause8_holds S hs,
   clause9_holds S hs,
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   clause22_holds S hs,
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[50, 24, 47, 26, 7],⟨areaIndex (2,4,9),true,(115401/1000000)⟩⟩, .regular ⟨.polynomial 1,[34, 15, 33, 17, 3],⟨areaIndex (1,3,8),true,(1729/15625)⟩⟩,
   .regular ⟨.polynomial 2,[28, 16, 27, 18, 4],⟨areaIndex (2,3,8),true,(1729/15625)⟩⟩, .regular ⟨.polynomial 3,[29, 31, 20, 39, 28, 33, 6],⟨areaIndex (1,3,7),true,(10271/100000)⟩⟩,
   .regular ⟨.polynomial 4,[19, 23, 3, 18, 28, 16, 8],⟨areaIndex (5,8,9),true,(27951/250000)⟩⟩, .regular ⟨.polynomial 5,[3, 34, 21],⟨areaIndex (1,3,4),true,(18541/62500)⟩⟩,
   .regular ⟨.polynomial 6,[3, 27, 22],⟨areaIndex (2,3,4),true,(18541/62500)⟩⟩, .regular ⟨.polynomial 7,[24],⟨areaIndex (2,3,5),false,(721/1000)⟩⟩,
   .regular ⟨.polynomial 8,[1],⟨areaIndex (2,4,5),false,(43959/62500)⟩⟩, .regular ⟨.polynomial 8,[32],⟨areaIndex (2,3,4),false,(721/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[19, 6, 55, 62, 54, 41, 27],⟨areaIndex (4,5,7),true,(33073/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,8, false⟩,[19, 41, 54, 63, 59, 46, 32],⟨areaIndex (2,7,8),true,(22739/200000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(22739/200000)⟩, ⟨areaIndex (4,5,7),true,(33073/250000)⟩, ⟨areaIndex (2,3,4),false,(721/1000)⟩,
   ⟨areaIndex (2,4,5),false,(43959/62500)⟩, ⟨areaIndex (2,3,5),false,(721/1000)⟩, ⟨areaIndex (2,3,4),true,(18541/62500)⟩,
   ⟨areaIndex (1,3,4),true,(18541/62500)⟩, ⟨areaIndex (5,8,9),true,(27951/250000)⟩, ⟨areaIndex (1,3,7),true,(10271/100000)⟩,
   ⟨areaIndex (2,3,8),true,(1729/15625)⟩, ⟨areaIndex (1,3,8),true,(1729/15625)⟩, ⟨areaIndex (2,4,9),true,(115401/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 7,2,9, false⟩,[20, 42, 55, 64, 59, 46, 11],⟨areaIndex (2,7,9),true,(29047/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[19, 0, 52, 62, 59, 6, 28],⟨areaIndex (3,4,7),true,(140683/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[20, 1, 53, 63, 55, 33, 9],⟨areaIndex (5,7,8),true,(30111/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[20, 4, 43, 45, 53, 8, 40],⟨areaIndex (2,3,7),true,(74267/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,2,5, false⟩,[6, 32, 37, 13, 8, 7],⟨areaIndex (2,5,8),false,(625291/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[0, 2, 5, 37, 71, 70, 68],⟨areaIndex (0,1,7),true,(120663/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,1,3, false⟩,[20, 30, 32, 34, 12, 50],⟨areaIndex (1,3,8),true,(113467/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, false⟩,[21, 31, 33, 35, 12, 44],⟨areaIndex (2,3,8),true,(113467/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[22, 32, 34, 36, 12, 11],⟨areaIndex (2,5,8),false,(75423/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,1,7, true⟩,[22, 32, 34, 37, 17, 51, 48],⟨areaIndex (1,7,8),true,(94301/1000000)⟩⟩,
   .support 9 ⟨areaIndex (2,5,9), areaIndex (2,4,5), areaIndex (2,4,9), (1156/625)⟩ [40, 13] ⟨areaIndex (2,4,9),true,(34581/200000)⟩, .regular ⟨.polynomial 10,[5, 63, 1],⟨areaIndex (0,1,8),true,(76991/250000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(76991/250000)⟩, ⟨areaIndex (2,4,9),true,(34581/200000)⟩, ⟨areaIndex (1,7,8),true,(94301/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(75423/125000)⟩, ⟨areaIndex (2,3,8),true,(113467/1000000)⟩, ⟨areaIndex (1,3,8),true,(113467/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(120663/1000000)⟩, ⟨areaIndex (2,5,8),false,(625291/1000000)⟩, ⟨areaIndex (2,3,7),true,(74267/500000)⟩,
   ⟨areaIndex (5,7,8),true,(30111/250000)⟩, ⟨areaIndex (3,4,7),true,(140683/500000)⟩, ⟨areaIndex (2,7,9),true,(29047/250000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 11,[73, 69, 8],⟨areaIndex (0,2,3),true,(167267/500000)⟩⟩, .regular ⟨.polynomial 12,[74, 64, 12],⟨areaIndex (0,2,9),true,(75547/250000)⟩⟩,
   .regular ⟨.polynomial 13,[7, 55, 42],⟨areaIndex (1,3,4),true,(299467/1000000)⟩⟩, .regular ⟨.polynomial 14,[57, 55, 16],⟨areaIndex (1,4,5),true,(79573/250000)⟩⟩,
   .regular ⟨.polynomial 15,[8, 49, 44],⟨areaIndex (2,3,4),true,(299467/1000000)⟩⟩, .regular ⟨.polynomial 16,[51, 49, 18],⟨areaIndex (2,4,5),true,(79573/250000)⟩⟩,
   .regular ⟨.polynomial 17,[50, 18, 15],⟨areaIndex (2,5,8),true,(327139/1000000)⟩⟩, .regular ⟨.polynomial 18,[51, 18, 41],⟨areaIndex (2,5,9),true,(75547/250000)⟩⟩,
   .regular ⟨.polynomial 1,[5, 46, 64, 48, 34],⟨areaIndex (1,3,8),true,(22783/200000)⟩⟩, .regular ⟨.polynomial 2,[4, 47, 58, 49, 35],⟨areaIndex (2,3,8),true,(22783/200000)⟩⟩,
   .regular ⟨.polynomial 19,[5, 76, 51, 83, 4, 79, 26],⟨areaIndex (0,4,7),true,(11567/100000)⟩⟩, .regular ⟨.polynomial 20,[8, 55, 21, 72, 65, 60, 26],⟨areaIndex (1,3,7),true,(131799/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(131799/1000000)⟩, ⟨areaIndex (0,4,7),true,(11567/100000)⟩, ⟨areaIndex (2,3,8),true,(22783/200000)⟩,
   ⟨areaIndex (1,3,8),true,(22783/200000)⟩, ⟨areaIndex (2,5,9),true,(75547/250000)⟩, ⟨areaIndex (2,5,8),true,(327139/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(79573/250000)⟩, ⟨areaIndex (2,3,4),true,(299467/1000000)⟩, ⟨areaIndex (1,4,5),true,(79573/250000)⟩,
   ⟨areaIndex (1,3,4),true,(299467/1000000)⟩, ⟨areaIndex (0,2,9),true,(75547/250000)⟩, ⟨areaIndex (0,2,3),true,(167267/500000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 4,[51, 5, 13, 50, 60, 48, 26],⟨areaIndex (5,8,9),true,(20111/125000)⟩⟩, .regular ⟨.polynomial 5,[4, 66, 53],⟨areaIndex (1,3,4),true,(59983/200000)⟩⟩,
   .regular ⟨.polynomial 6,[4, 59, 54],⟨areaIndex (2,3,4),true,(59983/200000)⟩⟩, .regular ⟨.polynomial 8,[0],⟨areaIndex (2,4,5),false,(140017/200000)⟩⟩,
   .regular ⟨.polynomial 8,[10],⟨areaIndex (2,3,4),false,(170427/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[50, 5, 86, 23, 85, 13, 58],⟨areaIndex (4,5,7),true,(71143/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,3, false⟩,[50, 72, 7, 24, 17, 80, 3],⟨areaIndex (2,3,7),true,(29949/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,9, false⟩,[51, 73, 8, 25, 17, 77, 20],⟨areaIndex (2,7,9),true,(127811/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[50, 0, 83, 93, 90, 5, 59],⟨areaIndex (3,4,7),true,(140901/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[51, 1, 84, 94, 86, 14, 8],⟨areaIndex (5,7,8),true,(133473/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,8, false⟩,[51, 4, 74, 76, 81, 67, 15],⟨areaIndex (2,7,8),true,(117691/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[6, 63, 68, 13, 83, 11, 77],⟨areaIndex (1,7,8),true,(98293/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(98293/1000000)⟩, ⟨areaIndex (2,7,8),true,(117691/1000000)⟩, ⟨areaIndex (5,7,8),true,(133473/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(140901/500000)⟩, ⟨areaIndex (2,7,9),true,(127811/1000000)⟩, ⟨areaIndex (2,3,7),true,(29949/200000)⟩,
   ⟨areaIndex (4,5,7),true,(71143/500000)⟩, ⟨areaIndex (2,3,4),false,(170427/250000)⟩, ⟨areaIndex (2,4,5),false,(140017/200000)⟩,
   ⟨areaIndex (2,3,4),true,(59983/200000)⟩, ⟨areaIndex (1,3,4),true,(59983/200000)⟩, ⟨areaIndex (5,8,9),true,(20111/125000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[27, 2, 1, 68, 102, 101, 24],⟨areaIndex (0,1,7),true,(31533/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[51, 61, 63, 65, 94, 14, 91],⟨areaIndex (0,7,8),true,(96609/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,1,3, false⟩,[52, 62, 64, 66, 12, 82],⟨areaIndex (1,3,8),true,(56993/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, false⟩,[53, 63, 65, 67, 12, 76],⟨areaIndex (2,3,8),true,(56993/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[54, 64, 66, 68, 44, 12],⟨areaIndex (2,5,8),false,(120573/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,9, false⟩,[55, 65, 67, 69, 77, 30, 21],⟨areaIndex (2,8,9),true,(17379/125000)⟩⟩,
   .support 9 ⟨areaIndex (2,5,9), areaIndex (2,4,5), areaIndex (2,4,9), (1156/625)⟩ [22, 14] ⟨areaIndex (2,4,9),true,(187807/1000000)⟩, .regular ⟨.polynomial 10,[6, 5, 7],⟨areaIndex (0,1,8),true,(160517/500000)⟩⟩,
   .regular ⟨.polynomial 11,[105, 101, 13],⟨areaIndex (0,2,3),true,(67149/200000)⟩⟩, .regular ⟨.polynomial 12,[106, 96, 13],⟨areaIndex (0,2,9),true,(313811/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[7, 87, 74],⟨areaIndex (1,3,4),true,(149993/500000)⟩⟩, .regular ⟨.polynomial 14,[89, 87, 17],⟨areaIndex (1,4,5),true,(164143/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(164143/500000)⟩, ⟨areaIndex (1,3,4),true,(149993/500000)⟩, ⟨areaIndex (0,2,9),true,(313811/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(67149/200000)⟩, ⟨areaIndex (0,1,8),true,(160517/500000)⟩, ⟨areaIndex (2,4,9),true,(187807/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(17379/125000)⟩, ⟨areaIndex (2,5,8),false,(120573/200000)⟩, ⟨areaIndex (2,3,8),true,(56993/500000)⟩,
   ⟨areaIndex (1,3,8),true,(56993/500000)⟩, ⟨areaIndex (0,7,8),true,(96609/1000000)⟩, ⟨areaIndex (0,1,7),true,(31533/250000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 15,[8, 81, 76],⟨areaIndex (2,3,4),true,(149993/500000)⟩⟩, .regular ⟨.polynomial 16,[83, 81, 19],⟨areaIndex (2,4,5),true,(164143/500000)⟩⟩,
   .regular ⟨.polynomial 17,[82, 15, 16],⟨areaIndex (2,5,8),true,(86041/250000)⟩⟩, .regular ⟨.polynomial 18,[83, 19, 73],⟨areaIndex (2,5,9),true,(313811/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[5, 78, 96, 80, 66],⟨areaIndex (1,3,8),true,(56999/500000)⟩⟩, .regular ⟨.polynomial 2,[4, 79, 90, 81, 67],⟨areaIndex (2,3,8),true,(56999/500000)⟩⟩,
   .regular ⟨.polynomial 19,[5, 108, 83, 115, 4, 111, 58],⟨areaIndex (0,4,7),true,(58513/500000)⟩⟩, .regular ⟨.polynomial 21,[30, 103, 13, 95, 3, 19, 14],⟨areaIndex (1,7,9),true,(97431/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[9, 88, 23, 105, 98, 93, 28],⟨areaIndex (1,3,7),true,(132539/1000000)⟩⟩, .regular ⟨.polynomial 4,[84, 6, 14, 83, 93, 81, 28],⟨areaIndex (5,8,9),true,(89581/500000)⟩⟩,
   .regular ⟨.polynomial 5,[5, 99, 86],⟨areaIndex (1,3,4),true,(149999/500000)⟩⟩, .regular ⟨.polynomial 6,[5, 92, 87],⟨areaIndex (2,3,4),true,(149999/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(149999/500000)⟩, ⟨areaIndex (1,3,4),true,(149999/500000)⟩, ⟨areaIndex (5,8,9),true,(89581/500000)⟩,
   ⟨areaIndex (1,3,7),true,(132539/1000000)⟩, ⟨areaIndex (1,7,9),true,(97431/1000000)⟩, ⟨areaIndex (0,4,7),true,(58513/500000)⟩,
   ⟨areaIndex (2,3,8),true,(56999/500000)⟩, ⟨areaIndex (1,3,8),true,(56999/500000)⟩, ⟨areaIndex (2,5,9),true,(313811/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(86041/250000)⟩, ⟨areaIndex (2,4,5),true,(164143/500000)⟩, ⟨areaIndex (2,3,4),true,(149993/500000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.support 22 ⟨areaIndex (3,4,7), areaIndex (2,3,4), areaIndex (2,4,7), (1023/1000)⟩ [27, 31] ⟨areaIndex (2,4,7),true,(47007/500000)⟩, .regular ⟨.polynomial 8,[1],⟨areaIndex (2,4,5),false,(350001/500000)⟩⟩,
   .regular ⟨.polynomial 8,[12],⟨areaIndex (2,3,4),false,(335857/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[84, 6, 120, 26, 119, 15, 92],⟨areaIndex (4,5,7),true,(144497/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,3, false⟩,[84, 106, 9, 27, 19, 114, 4],⟨areaIndex (2,3,7),true,(75623/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,9, false⟩,[85, 107, 10, 28, 19, 111, 22],⟨areaIndex (2,7,9),true,(211/1600)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[84, 0, 117, 127, 124, 6, 93],⟨areaIndex (3,4,7),true,(281813/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[85, 1, 118, 128, 120, 16, 9],⟨areaIndex (5,7,8),true,(138203/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,8, false⟩,[85, 4, 108, 110, 115, 101, 17],⟨areaIndex (2,7,8),true,(119487/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[28, 1, 0, 101, 135, 134, 25],⟨areaIndex (0,1,7),true,(128177/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[84, 94, 96, 98, 127, 15, 124],⟨areaIndex (0,7,8),true,(3873/40000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,3, false⟩,[85, 95, 97, 99, 12, 115],⟨areaIndex (1,3,8),true,(57/500)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(57/500)⟩, ⟨areaIndex (0,7,8),true,(3873/40000)⟩, ⟨areaIndex (0,1,7),true,(128177/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(119487/1000000)⟩, ⟨areaIndex (5,7,8),true,(138203/1000000)⟩, ⟨areaIndex (3,4,7),true,(281813/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(211/1600)⟩, ⟨areaIndex (2,3,7),true,(75623/500000)⟩, ⟨areaIndex (4,5,7),true,(144497/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(335857/500000)⟩, ⟨areaIndex (2,4,5),false,(350001/500000)⟩, ⟨areaIndex (2,4,7),true,(47007/500000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,2,3, false⟩,[86, 96, 98, 100, 12, 109],⟨areaIndex (2,3,8),true,(57/500)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[87, 97, 99, 101, 77, 11],⟨areaIndex (2,5,8),false,(602851/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,9, false⟩,[88, 98, 100, 102, 110, 31, 22],⟨areaIndex (2,8,9),true,(17907/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,1,7, true⟩,[88, 98, 100, 103, 18, 117, 19],⟨areaIndex (1,7,8),true,(24723/250000)⟩⟩,
   .support 9 ⟨areaIndex (2,5,9), areaIndex (2,4,5), areaIndex (2,4,9), (1156/625)⟩ [24, 14] ⟨areaIndex (2,4,9),true,(39009/200000)⟩, .regular ⟨.polynomial 10,[7, 6, 1],⟨areaIndex (0,1,8),true,(161947/500000)⟩⟩,
   .regular ⟨.polynomial 11,[139, 135, 13],⟨areaIndex (0,2,3),true,(168623/500000)⟩⟩, .regular ⟨.polynomial 12,[140, 130, 13],⟨areaIndex (0,2,9),true,(2543/8000)⟩⟩,
   .regular ⟨.polynomial 13,[8, 121, 108],⟨areaIndex (1,3,4),true,(3/10)⟩⟩, .regular ⟨.polynomial 14,[123, 121, 17],⟨areaIndex (1,4,5),true,(330497/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[9, 115, 110],⟨areaIndex (2,3,4),true,(3/10)⟩⟩, .regular ⟨.polynomial 16,[22, 115, 19],⟨areaIndex (2,4,5),true,(331511/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(331511/1000000)⟩, ⟨areaIndex (2,3,4),true,(3/10)⟩, ⟨areaIndex (1,4,5),true,(330497/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(3/10)⟩, ⟨areaIndex (0,2,9),true,(2543/8000)⟩, ⟨areaIndex (0,2,3),true,(168623/500000)⟩,
   ⟨areaIndex (0,1,8),true,(161947/500000)⟩, ⟨areaIndex (2,4,9),true,(39009/200000)⟩, ⟨areaIndex (1,7,8),true,(24723/250000)⟩,
   ⟨areaIndex (2,8,9),true,(17907/125000)⟩, ⟨areaIndex (2,5,8),false,(602851/1000000)⟩, ⟨areaIndex (2,3,8),true,(57/500)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 17,[116, 15, 16],⟨areaIndex (2,5,8),true,(35069/100000)⟩⟩, .regular ⟨.polynomial 18,[117, 19, 107],⟨areaIndex (2,5,9),true,(2543/8000)⟩⟩,
   .regular ⟨.polynomial 19,[3, 140, 115, 147, 2, 143, 90],⟨areaIndex (0,4,7),true,(29361/250000)⟩⟩, .regular ⟨.polynomial 21,[29, 135, 12, 127, 1, 11, 13],⟨areaIndex (1,7,9),true,(50941/500000)⟩⟩,
   .regular ⟨.polynomial 20,[7, 120, 21, 137, 130, 125, 26],⟨areaIndex (1,3,7),true,(66279/500000)⟩⟩, .regular ⟨.polynomial 4,[116, 4, 12, 115, 125, 113, 26],⟨areaIndex (5,8,9),true,(185541/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[20, 147, 1],⟨areaIndex (0,1,3),true,(70747/200000)⟩⟩, .regular ⟨.polynomial 24,[21, 4, 133],⟨areaIndex (0,1,4),true,(338621/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[22, 143, 4],⟨areaIndex (0,1,9),true,(323059/1000000)⟩⟩, .support 22 ⟨areaIndex (3,4,7), areaIndex (2,3,4), areaIndex (2,4,7), (1023/1000)⟩ [26, 30] ⟨areaIndex (2,4,7),true,(96771/1000000)⟩,
   .regular ⟨.polynomial 8,[11],⟨areaIndex (2,4,5),false,(7/10)⟩⟩, .regular ⟨.polynomial 8,[11],⟨areaIndex (2,3,4),false,(668489/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(668489/1000000)⟩, ⟨areaIndex (2,4,5),false,(7/10)⟩, ⟨areaIndex (2,4,7),true,(96771/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(323059/1000000)⟩, ⟨areaIndex (0,1,4),true,(338621/1000000)⟩, ⟨areaIndex (0,1,3),true,(70747/200000)⟩,
   ⟨areaIndex (5,8,9),true,(185541/1000000)⟩, ⟨areaIndex (1,3,7),true,(66279/500000)⟩, ⟨areaIndex (1,7,9),true,(50941/500000)⟩,
   ⟨areaIndex (0,4,7),true,(29361/250000)⟩, ⟨areaIndex (2,5,9),true,(2543/8000)⟩, ⟨areaIndex (2,5,8),true,(35069/100000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[117, 7, 153, 26, 152, 14, 125],⟨areaIndex (4,5,7),true,(72581/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,3, false⟩,[117, 139, 10, 27, 18, 147, 14],⟨areaIndex (2,3,7),true,(1899/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,9, false⟩,[118, 140, 11, 28, 18, 144, 21],⟨areaIndex (2,7,9),true,(13367/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[117, 0, 150, 160, 157, 16, 126],⟨areaIndex (3,4,7),true,(140907/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[118, 1, 151, 161, 153, 15, 10],⟨areaIndex (5,7,8),true,(34983/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,8, false⟩,[118, 4, 141, 143, 148, 134, 16],⟨areaIndex (2,7,8),true,(4807/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[28, 1, 0, 134, 168, 167, 24],⟨areaIndex (0,1,7),true,(128619/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,9, false⟩,[117, 127, 129, 131, 139, 26, 17],⟨areaIndex (2,8,9),true,(29011/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,0,1, false⟩,[117, 127, 129, 132, 13, 12, 11],⟨areaIndex (0,1,8),true,(65851/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,1,7, true⟩,[118, 128, 130, 133, 16, 147, 17],⟨areaIndex (1,7,8),true,(99491/1000000)⟩⟩,
   .support 9 ⟨areaIndex (2,5,9), areaIndex (2,4,5), areaIndex (2,4,9), (1156/625)⟩ [20, 11] ⟨areaIndex (2,4,9),true,(197571/1000000)⟩, .regular ⟨.polynomial 11,[168, 164, 9],⟨areaIndex (0,2,3),true,(1056/3125)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(1056/3125)⟩, ⟨areaIndex (2,4,9),true,(197571/1000000)⟩, ⟨areaIndex (1,7,8),true,(99491/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(65851/200000)⟩, ⟨areaIndex (2,8,9),true,(29011/200000)⟩, ⟨areaIndex (0,1,7),true,(128619/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(4807/40000)⟩, ⟨areaIndex (5,7,8),true,(34983/250000)⟩, ⟨areaIndex (3,4,7),true,(140907/500000)⟩,
   ⟨areaIndex (2,7,9),true,(13367/100000)⟩, ⟨areaIndex (2,3,7),true,(1899/12500)⟩, ⟨areaIndex (4,5,7),true,(72581/500000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 12,[169, 159, 9],⟨areaIndex (0,2,9),true,(31967/100000)⟩⟩, .regular ⟨.polynomial 14,[151, 149, 12],⟨areaIndex (1,4,5),true,(165581/500000)⟩⟩,
   .regular ⟨.polynomial 16,[16, 142, 13],⟨areaIndex (2,4,5),true,(334933/1000000)⟩⟩, .regular ⟨.polynomial 17,[143, 9, 10],⟨areaIndex (2,5,8),true,(353107/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[144, 13, 134],⟨areaIndex (2,5,9),true,(31967/100000)⟩⟩, .regular ⟨.polynomial 19,[30, 167, 142, 174, 2, 170, 117],⟨areaIndex (0,4,7),true,(23577/200000)⟩⟩,
   .regular ⟨.polynomial 21,[24, 162, 10, 154, 1, 8, 40],⟨areaIndex (1,7,9),true,(25939/250000)⟩⟩, .regular ⟨.polynomial 20,[34, 147, 15, 164, 157, 152, 20],⟨areaIndex (1,3,7),true,(132559/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[153, 139, 3, 144, 152, 140, 128],⟨areaIndex (2,4,8),true,(9303/100000)⟩⟩, .regular ⟨.polynomial 4,[144, 5, 10, 143, 153, 141, 21],⟨areaIndex (5,8,9),true,(46949/250000)⟩⟩,
   .regular ⟨.polynomial 23,[15, 175, 2],⟨areaIndex (0,1,3),true,(177089/500000)⟩⟩, .regular ⟨.polynomial 24,[16, 5, 161],⟨areaIndex (0,1,4),true,(21219/62500)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(21219/62500)⟩, ⟨areaIndex (0,1,3),true,(177089/500000)⟩, ⟨areaIndex (5,8,9),true,(46949/250000)⟩,
   ⟨areaIndex (2,4,8),true,(9303/100000)⟩, ⟨areaIndex (1,3,7),true,(132559/1000000)⟩, ⟨areaIndex (1,7,9),true,(25939/250000)⟩,
   ⟨areaIndex (0,4,7),true,(23577/200000)⟩, ⟨areaIndex (2,5,9),true,(31967/100000)⟩, ⟨areaIndex (2,5,8),true,(353107/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(334933/1000000)⟩, ⟨areaIndex (1,4,5),true,(165581/500000)⟩, ⟨areaIndex (0,2,9),true,(31967/100000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 25,[17, 171, 5],⟨areaIndex (0,1,9),true,(2603/8000)⟩⟩, .regular ⟨.polynomial 6,[48, 4, 149],⟨areaIndex (2,3,4),true,(30003/100000)⟩⟩,
   .support 22 ⟨areaIndex (3,4,7), areaIndex (2,3,4), areaIndex (2,4,7), (1023/1000)⟩ [22, 26] ⟨areaIndex (2,4,7),true,(97659/1000000)⟩, .regular ⟨.polynomial 8,[1],⟨areaIndex (2,4,5),false,(69997/100000)⟩⟩,
   .regular ⟨.polynomial 8,[13],⟨areaIndex (2,3,4),false,(665067/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[146, 9, 182, 22, 181, 15, 154],⟨areaIndex (4,5,7),true,(72663/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,3, false⟩,[146, 168, 12, 23, 18, 176, 4],⟨areaIndex (2,3,7),true,(152109/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,9, false⟩,[147, 169, 13, 24, 18, 173, 20],⟨areaIndex (2,7,9),true,(16789/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[146, 0, 179, 189, 186, 6, 155],⟨areaIndex (3,4,7),true,(140909/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[147, 1, 180, 190, 182, 17, 11],⟨areaIndex (5,7,8),true,(140559/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,8, false⟩,[147, 4, 170, 172, 177, 13, 18],⟨areaIndex (2,7,8),true,(120433/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[57, 1, 0, 163, 197, 196, 26],⟨areaIndex (0,1,7),true,(64723/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(64723/500000)⟩, ⟨areaIndex (2,7,8),true,(120433/1000000)⟩, ⟨areaIndex (5,7,8),true,(140559/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(140909/500000)⟩, ⟨areaIndex (2,7,9),true,(16789/125000)⟩, ⟨areaIndex (2,3,7),true,(152109/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(72663/500000)⟩, ⟨areaIndex (2,3,4),false,(665067/1000000)⟩, ⟨areaIndex (2,4,5),false,(69997/100000)⟩,
   ⟨areaIndex (2,4,7),true,(97659/1000000)⟩, ⟨areaIndex (2,3,4),true,(30003/100000)⟩, ⟨areaIndex (0,1,9),true,(2603/8000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,2,3, false⟩,[146, 156, 158, 160, 10, 169],⟨areaIndex (2,3,8),true,(22801/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[147, 157, 159, 161, 137, 9],⟨areaIndex (2,5,8),false,(301423/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,9, false⟩,[148, 158, 160, 162, 170, 27, 21],⟨areaIndex (2,8,9),true,(145743/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,0,1, false⟩,[148, 158, 160, 163, 16, 15, 14],⟨areaIndex (0,1,8),true,(41391/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,1,7, true⟩,[149, 159, 161, 164, 20, 178, 21],⟨areaIndex (1,7,8),true,(49871/500000)⟩⟩, .support 9 ⟨areaIndex (2,5,9), areaIndex (2,4,5), areaIndex (2,4,9), (1156/625)⟩ [24, 13] ⟨areaIndex (2,4,9),true,(49673/250000)⟩,
   .regular ⟨.polynomial 11,[199, 195, 11],⟨areaIndex (0,2,3),true,(338109/1000000)⟩⟩, .regular ⟨.polynomial 12,[200, 190, 11],⟨areaIndex (0,2,9),true,(40039/125000)⟩⟩,
   .regular ⟨.polynomial 14,[182, 180, 14],⟨areaIndex (1,4,5),true,(165663/500000)⟩⟩, .regular ⟨.polynomial 15,[8, 24, 169],⟨areaIndex (2,3,4),true,(60007/200000)⟩⟩,
   .regular ⟨.polynomial 16,[19, 174, 16],⟨areaIndex (2,4,5),true,(67197/200000)⟩⟩, .regular ⟨.polynomial 17,[175, 12, 13],⟨areaIndex (2,5,8),true,(44249/125000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(44249/125000)⟩, ⟨areaIndex (2,4,5),true,(67197/200000)⟩, ⟨areaIndex (2,3,4),true,(60007/200000)⟩,
   ⟨areaIndex (1,4,5),true,(165663/500000)⟩, ⟨areaIndex (0,2,9),true,(40039/125000)⟩, ⟨areaIndex (0,2,3),true,(338109/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(49673/250000)⟩, ⟨areaIndex (1,7,8),true,(49871/500000)⟩, ⟨areaIndex (0,1,8),true,(41391/125000)⟩,
   ⟨areaIndex (2,8,9),true,(145743/1000000)⟩, ⟨areaIndex (2,5,8),false,(301423/500000)⟩, ⟨areaIndex (2,3,8),true,(22801/200000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 18,[176, 16, 166],⟨areaIndex (2,5,9),true,(40039/125000)⟩⟩, .regular ⟨.polynomial 19,[3, 199, 174, 206, 2, 202, 149],⟨areaIndex (0,4,7),true,(59013/500000)⟩⟩,
   .regular ⟨.polynomial 21,[28, 194, 11, 186, 1, 9, 12],⟨areaIndex (1,7,9),true,(2089/20000)⟩⟩, .regular ⟨.polynomial 20,[66, 179, 18, 196, 189, 184, 23],⟨areaIndex (1,3,7),true,(26513/200000)⟩⟩,
   .regular ⟨.polynomial 26,[185, 171, 3, 176, 184, 172, 160],⟨areaIndex (2,4,8),true,(46551/500000)⟩⟩, .regular ⟨.polynomial 4,[176, 5, 11, 175, 185, 173, 24],⟨areaIndex (5,8,9),true,(18929/100000)⟩⟩,
   .regular ⟨.polynomial 23,[18, 207, 2],⟨areaIndex (0,1,3),true,(355011/1000000)⟩⟩, .regular ⟨.polynomial 24,[19, 5, 193],⟨areaIndex (0,1,4),true,(42559/125000)⟩⟩,
   .regular ⟨.polynomial 25,[20, 203, 5],⟨areaIndex (0,1,9),true,(20431/62500)⟩⟩, .regular ⟨.polynomial 6,[20, 4, 181],⟨areaIndex (2,3,4),true,(300107/1000000)⟩⟩,
   .support 22 ⟨areaIndex (3,4,7), areaIndex (2,3,4), areaIndex (2,4,7), (1023/1000)⟩ [25, 29] ⟨areaIndex (2,4,7),true,(24651/250000)⟩, .regular ⟨.polynomial 8,[1],⟨areaIndex (2,4,5),false,(699893/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(699893/1000000)⟩, ⟨areaIndex (2,4,7),true,(24651/250000)⟩, ⟨areaIndex (2,3,4),true,(300107/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(20431/62500)⟩, ⟨areaIndex (0,1,4),true,(42559/125000)⟩, ⟨areaIndex (0,1,3),true,(355011/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(18929/100000)⟩, ⟨areaIndex (2,4,8),true,(46551/500000)⟩, ⟨areaIndex (1,3,7),true,(26513/200000)⟩,
   ⟨areaIndex (1,7,9),true,(2089/20000)⟩, ⟨areaIndex (0,4,7),true,(59013/500000)⟩, ⟨areaIndex (2,5,9),true,(40039/125000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 8,[13],⟨areaIndex (2,3,4),false,(132803/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[178, 9, 214, 25, 213, 16, 186],⟨areaIndex (4,5,7),true,(72759/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,3, false⟩,[178, 200, 12, 26, 19, 208, 4],⟨areaIndex (2,3,7),true,(152347/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,9, false⟩,[179, 201, 13, 27, 19, 205, 21],⟨areaIndex (2,7,9),true,(134661/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[178, 0, 211, 221, 218, 6, 187],⟨areaIndex (3,4,7),true,(70457/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[179, 1, 212, 222, 214, 17, 11],⟨areaIndex (5,7,8),true,(140877/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,8, false⟩,[179, 4, 202, 204, 209, 13, 18],⟨areaIndex (2,7,8),true,(60267/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[29, 1, 0, 195, 229, 228, 27],⟨areaIndex (0,1,7),true,(25947/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, false⟩,[178, 188, 190, 192, 10, 201],⟨areaIndex (2,3,8),true,(114017/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[179, 189, 191, 193, 169, 9],⟨areaIndex (2,5,8),false,(301417/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,9, false⟩,[180, 190, 192, 194, 202, 28, 21],⟨areaIndex (2,8,9),true,(18253/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,0,1, false⟩,[180, 190, 192, 195, 16, 15, 14],⟨areaIndex (0,1,8),true,(166241/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(166241/500000)⟩, ⟨areaIndex (2,8,9),true,(18253/125000)⟩, ⟨areaIndex (2,5,8),false,(301417/500000)⟩,
   ⟨areaIndex (2,3,8),true,(114017/1000000)⟩, ⟨areaIndex (0,1,7),true,(25947/200000)⟩, ⟨areaIndex (2,7,8),true,(60267/500000)⟩,
   ⟨areaIndex (5,7,8),true,(140877/1000000)⟩, ⟨areaIndex (3,4,7),true,(70457/250000)⟩, ⟨areaIndex (2,7,9),true,(134661/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(152347/1000000)⟩, ⟨areaIndex (4,5,7),true,(72759/500000)⟩, ⟨areaIndex (2,3,4),false,(132803/200000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 8,1,7, true⟩,[181, 191, 193, 196, 20, 210, 21],⟨areaIndex (1,7,8),true,(24959/250000)⟩⟩, .support 9 ⟨areaIndex (2,5,9), areaIndex (2,4,5), areaIndex (2,4,9), (1156/625)⟩ [24, 13] ⟨areaIndex (2,4,9),true,(39821/200000)⟩,
   .regular ⟨.polynomial 11,[231, 227, 11],⟨areaIndex (0,2,3),true,(338347/1000000)⟩⟩, .regular ⟨.polynomial 12,[232, 222, 11],⟨areaIndex (0,2,9),true,(320661/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[214, 212, 14],⟨areaIndex (1,4,5),true,(165759/500000)⟩⟩, .regular ⟨.polynomial 15,[8, 24, 201],⟨areaIndex (2,3,4),true,(300119/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[19, 206, 16],⟨areaIndex (2,4,5),true,(168561/500000)⟩⟩, .regular ⟨.polynomial 17,[207, 12, 13],⟨areaIndex (2,5,8),true,(354411/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[208, 16, 198],⟨areaIndex (2,5,9),true,(320661/1000000)⟩⟩, .regular ⟨.polynomial 2,[3, 203, 214, 205, 191],⟨areaIndex (2,3,8),true,(114019/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[4, 232, 207, 239, 3, 235, 182],⟨areaIndex (0,4,7),true,(118183/1000000)⟩⟩, .regular ⟨.polynomial 21,[29, 227, 12, 219, 2, 10, 13],⟨areaIndex (1,7,9),true,(52417/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(52417/500000)⟩, ⟨areaIndex (0,4,7),true,(118183/1000000)⟩, ⟨areaIndex (2,3,8),true,(114019/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(320661/1000000)⟩, ⟨areaIndex (2,5,8),true,(354411/1000000)⟩, ⟨areaIndex (2,4,5),true,(168561/500000)⟩,
   ⟨areaIndex (2,3,4),true,(300119/1000000)⟩, ⟨areaIndex (1,4,5),true,(165759/500000)⟩, ⟨areaIndex (0,2,9),true,(320661/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(338347/1000000)⟩, ⟨areaIndex (2,4,9),true,(39821/200000)⟩, ⟨areaIndex (1,7,8),true,(24959/250000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 20,[99, 212, 19, 229, 222, 217, 24],⟨areaIndex (1,3,7),true,(132581/1000000)⟩⟩, .regular ⟨.polynomial 26,[218, 204, 4, 209, 217, 205, 193],⟨areaIndex (2,4,8),true,(93141/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[209, 6, 12, 208, 218, 206, 25],⟨areaIndex (5,8,9),true,(2966/15625)⟩⟩, .regular ⟨.polynomial 23,[19, 240, 2],⟨areaIndex (0,1,3),true,(88829/250000)⟩⟩,
   .regular ⟨.polynomial 24,[20, 5, 226],⟨areaIndex (0,1,4),true,(170459/500000)⟩⟩, .regular ⟨.polynomial 25,[21, 236, 5],⟨areaIndex (0,1,9),true,(327569/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[8, 4, 214],⟨areaIndex (2,3,4),true,(938/3125)⟩⟩, .support 22 ⟨areaIndex (3,4,7), areaIndex (2,3,4), areaIndex (2,4,7), (1023/1000)⟩ [26, 30] ⟨areaIndex (2,4,7),true,(98897/1000000)⟩,
   .regular ⟨.polynomial 8,[1],⟨areaIndex (2,4,5),false,(2187/3125)⟩⟩, .regular ⟨.polynomial 8,[14],⟨areaIndex (2,3,4),false,(331439/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[211, 9, 247, 26, 246, 17, 219],⟨areaIndex (4,5,7),true,(145599/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,3, false⟩,[211, 233, 12, 27, 20, 241, 4],⟨areaIndex (2,3,7),true,(152453/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(152453/1000000)⟩, ⟨areaIndex (4,5,7),true,(145599/1000000)⟩, ⟨areaIndex (2,3,4),false,(331439/500000)⟩,
   ⟨areaIndex (2,4,5),false,(2187/3125)⟩, ⟨areaIndex (2,4,7),true,(98897/1000000)⟩, ⟨areaIndex (2,3,4),true,(938/3125)⟩,
   ⟨areaIndex (0,1,9),true,(327569/1000000)⟩, ⟨areaIndex (0,1,4),true,(170459/500000)⟩, ⟨areaIndex (0,1,3),true,(88829/250000)⟩,
   ⟨areaIndex (5,8,9),true,(2966/15625)⟩, ⟨areaIndex (2,4,8),true,(93141/1000000)⟩, ⟨areaIndex (1,3,7),true,(132581/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 7,2,9, false⟩,[212, 234, 13, 28, 20, 238, 22],⟨areaIndex (2,7,9),true,(337/2500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[211, 0, 244, 254, 251, 6, 220],⟨areaIndex (3,4,7),true,(56367/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[212, 1, 245, 255, 247, 18, 11],⟨areaIndex (5,7,8),true,(28201/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,8, false⟩,[212, 4, 235, 237, 242, 13, 19],⟨areaIndex (2,7,8),true,(60291/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[30, 1, 0, 228, 262, 261, 28],⟨areaIndex (0,1,7),true,(25989/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, false⟩,[211, 221, 223, 225, 10, 234],⟨areaIndex (2,3,8),true,(4561/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[212, 222, 224, 226, 202, 9],⟨areaIndex (2,5,8),false,(301413/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,0,1, false⟩,[212, 222, 224, 227, 15, 14, 13],⟨areaIndex (0,1,8),true,(83269/250000)⟩⟩,
   .support 9 ⟨areaIndex (2,5,9), areaIndex (2,4,5), areaIndex (2,4,9), (1156/625)⟩ [23, 11] ⟨areaIndex (2,4,9),true,(199331/1000000)⟩, .regular ⟨.polynomial 11,[262, 258, 9],⟨areaIndex (0,2,3),true,(338453/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[263, 253, 9],⟨areaIndex (0,2,9),true,(401/1250)⟩⟩, .regular ⟨.polynomial 14,[245, 243, 12],⟨areaIndex (1,4,5),true,(331599/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(331599/1000000)⟩, ⟨areaIndex (0,2,9),true,(401/1250)⟩, ⟨areaIndex (0,2,3),true,(338453/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(199331/1000000)⟩, ⟨areaIndex (0,1,8),true,(83269/250000)⟩, ⟨areaIndex (2,5,8),false,(301413/500000)⟩,
   ⟨areaIndex (2,3,8),true,(4561/40000)⟩, ⟨areaIndex (0,1,7),true,(25989/200000)⟩, ⟨areaIndex (2,7,8),true,(60291/500000)⟩,
   ⟨areaIndex (5,7,8),true,(28201/200000)⟩, ⟨areaIndex (3,4,7),true,(56367/200000)⟩, ⟨areaIndex (2,7,9),true,(337/2500)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 15,[6, 22, 232],⟨areaIndex (2,3,4),true,(150083/500000)⟩⟩, .regular ⟨.polynomial 16,[17, 237, 14],⟨areaIndex (2,4,5),true,(42187/125000)⟩⟩,
   .regular ⟨.polynomial 17,[238, 10, 11],⟨areaIndex (2,5,8),true,(354587/1000000)⟩⟩, .regular ⟨.polynomial 18,[239, 14, 229],⟨areaIndex (2,5,9),true,(401/1250)⟩⟩,
   .regular ⟨.polynomial 2,[3, 234, 245, 236, 222],⟨areaIndex (2,3,8),true,(57013/500000)⟩⟩, .regular ⟨.polynomial 19,[4, 263, 238, 270, 3, 266, 213],⟨areaIndex (0,4,7),true,(118237/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[129, 242, 16, 259, 252, 247, 21],⟨areaIndex (1,3,7),true,(8287/62500)⟩⟩, .regular ⟨.polynomial 26,[248, 234, 3, 239, 247, 235, 223],⟨areaIndex (2,4,8),true,(93157/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[239, 5, 11, 238, 248, 236, 22],⟨areaIndex (5,8,9),true,(11891/62500)⟩⟩, .regular ⟨.polynomial 6,[4, 1, 241],⟨areaIndex (2,3,4),true,(300183/1000000)⟩⟩,
   .support 22 ⟨areaIndex (3,4,7), areaIndex (2,3,4), areaIndex (2,4,7), (1023/1000)⟩ [20, 24] ⟨areaIndex (2,4,7),true,(99213/1000000)⟩, .regular ⟨.polynomial 8,[1],⟨areaIndex (2,4,5),false,(699817/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(699817/1000000)⟩, ⟨areaIndex (2,4,7),true,(99213/1000000)⟩, ⟨areaIndex (2,3,4),true,(300183/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(11891/62500)⟩, ⟨areaIndex (2,4,8),true,(93157/1000000)⟩, ⟨areaIndex (1,3,7),true,(8287/62500)⟩,
   ⟨areaIndex (0,4,7),true,(118237/1000000)⟩, ⟨areaIndex (2,3,8),true,(57013/500000)⟩, ⟨areaIndex (2,5,9),true,(401/1250)⟩,
   ⟨areaIndex (2,5,8),true,(354587/1000000)⟩, ⟨areaIndex (2,4,5),true,(42187/125000)⟩, ⟨areaIndex (2,3,4),true,(150083/500000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[237, 5, 273, 19, 272, 12, 245],⟨areaIndex (4,5,7),true,(36413/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,3, false⟩,[237, 259, 7, 20, 15, 267, 3],⟨areaIndex (2,3,7),true,(152521/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,9, false⟩,[238, 260, 8, 21, 15, 264, 17],⟨areaIndex (2,7,9),true,(134877/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[237, 0, 270, 280, 272, 12, 6],⟨areaIndex (5,7,8),true,(141087/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,8, false⟩,[237, 3, 260, 262, 267, 8, 13],⟨areaIndex (2,7,8),true,(120603/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[22, 1, 0, 253, 287, 286, 21],⟨areaIndex (0,1,7),true,(130037/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, false⟩,[236, 246, 248, 250, 8, 259],⟨areaIndex (2,3,8),true,(114029/1000000)⟩⟩, .support 9 ⟨areaIndex (2,5,9), areaIndex (2,4,5), areaIndex (2,4,9), (1156/625)⟩ [15, 7] ⟨areaIndex (2,4,9),true,(199421/1000000)⟩,
   .regular ⟨.polynomial 11,[285, 281, 6],⟨areaIndex (0,2,3),true,(338521/1000000)⟩⟩, .regular ⟨.polynomial 12,[286, 276, 6],⟨areaIndex (0,2,9),true,(320877/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[3, 14, 254],⟨areaIndex (2,3,4),true,(150093/500000)⟩⟩, .regular ⟨.polynomial 16,[12, 259, 10],⟨areaIndex (2,4,5),true,(67573/200000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(67573/200000)⟩, ⟨areaIndex (2,3,4),true,(150093/500000)⟩, ⟨areaIndex (0,2,9),true,(320877/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(338521/1000000)⟩, ⟨areaIndex (2,4,9),true,(199421/1000000)⟩, ⟨areaIndex (2,3,8),true,(114029/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(130037/1000000)⟩, ⟨areaIndex (2,7,8),true,(120603/1000000)⟩, ⟨areaIndex (5,7,8),true,(141087/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(134877/1000000)⟩, ⟨areaIndex (2,3,7),true,(152521/1000000)⟩, ⟨areaIndex (4,5,7),true,(36413/250000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 18,[260, 9, 250],⟨areaIndex (2,5,9),true,(320877/1000000)⟩⟩, .regular ⟨.polynomial 19,[2, 283, 258, 290, 1, 286, 233],⟨areaIndex (0,4,7),true,(7393/62500)⟩⟩,
   .regular ⟨.polynomial 26,[267, 253, 1, 258, 266, 254, 242],⟨areaIndex (2,4,8),true,(46583/500000)⟩⟩, .regular ⟨.polynomial 6,[8, 0, 259],⟨areaIndex (2,3,4),true,(60039/200000)⟩⟩,
   .regular ⟨.polynomial 8,[4],⟨areaIndex (2,3,4),false,(132427/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,3, false⟩,[253, 275, 3, 11, 8, 283, 1],⟨areaIndex (2,3,7),true,(152553/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,9, false⟩,[254, 276, 4, 12, 8, 280, 10],⟨areaIndex (2,7,9),true,(2108/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[253, 0, 286, 296, 293, 3, 262],⟨areaIndex (3,4,7),true,(3523/12500)⟩⟩,
   .regular ⟨.polynomial 11,[297, 293, 2],⟨areaIndex (0,2,3),true,(338553/1000000)⟩⟩, .regular ⟨.polynomial 18,[269, 2, 259],⟨areaIndex (2,5,9),true,(20057/62500)⟩⟩,
   .regular ⟨.polynomial 27,[1, 265, 296, 274, 5],⟨areaIndex (0,3,9),true,(2273/12500)⟩⟩, .regular ⟨.polynomial 26,[276, 262, 1, 267, 275, 263, 251],⟨areaIndex (2,4,8),true,(9317/100000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(9317/100000)⟩, ⟨areaIndex (0,3,9),true,(2273/12500)⟩, ⟨areaIndex (2,5,9),true,(20057/62500)⟩,
   ⟨areaIndex (0,2,3),true,(338553/1000000)⟩, ⟨areaIndex (3,4,7),true,(3523/12500)⟩, ⟨areaIndex (2,7,9),true,(2108/15625)⟩,
   ⟨areaIndex (2,3,7),true,(152553/1000000)⟩, ⟨areaIndex (2,3,4),false,(132427/200000)⟩, ⟨areaIndex (2,3,4),true,(60039/200000)⟩,
   ⟨areaIndex (2,4,8),true,(46583/500000)⟩, ⟨areaIndex (0,4,7),true,(7393/62500)⟩, ⟨areaIndex (2,5,9),true,(320877/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.support 22 ⟨areaIndex (3,4,7), areaIndex (2,3,4), areaIndex (2,4,7), (1023/1000)⟩ [4, 7] ⟨areaIndex (2,4,7),true,(99419/1000000)⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(99419/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(2273/12500)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(99419/1000000)⟩, ⟨areaIndex (2,4,8),true,(9317/100000)⟩,
   ⟨areaIndex (3,4,9),true,(279/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩]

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
  have hsub : exported.all (state21.contains) = true := by decide +kernel
  intro e he
  exact hb22 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmppmmppmStage0
