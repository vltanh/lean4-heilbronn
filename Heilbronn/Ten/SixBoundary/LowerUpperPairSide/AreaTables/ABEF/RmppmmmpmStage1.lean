module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage AB_EF/rmppmmmpm-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmppmmmpmStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(836417/1000000)), ((21139/200000),(589857/1000000)), ((93/250),(881577/1000000)), ((83193/200000),(907/1000)), ((21139/200000),(135963/200000)), ((83193/200000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((105659/1000000),(35459/62500)), ((212863/1000000),(156709/200000)), ((137607/500000),(907/1000)), ((508943/1000000),(907/1000)), ((71/100),(1)), ((119863/1000000),(229/400))]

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
   Bracket.fact (2,4,8) false, Bracket.fact (3,5,8) false, Bracket.fact (0,7,9) false,
   Bracket.fact (1,4,7) true, Bracket.fact (4,8,9) false, Bracket.fact (0,2,8) true,
   Bracket.fact (1,5,8) false, Bracket.fact (0,8,9) false, Bracket.fact (0,2,7) true,
   Bracket.fact (3,5,7) true, Bracket.fact (1,5,7) false, Bracket.fact (1,4,8) false,
   Bracket.fact (4,7,9) true, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,4,9),false,(347/500)⟩, ⟨areaIndex (3,4,5),false,(116807/200000)⟩, ⟨areaIndex (2,4,5),false,(79765106967/100000000000)⟩,
   ⟨areaIndex (1,4,5),false,(135963/200000)⟩, ⟨areaIndex (0,2,3),false,(898641349391/1000000000000)⟩, ⟨areaIndex (0,1,4),false,(332549700243/500000000000)⟩,
   ⟨areaIndex (0,1,3),false,(878050876631/1000000000000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(279/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(279/1000)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,3,5),true,(83193/200000)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,5,8),true,(279/1000)⟩, ⟨areaIndex (1,5,7),true,(93/1000)⟩, ⟨areaIndex (1,4,9),true,(93/1000)⟩,
   ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(279/1000)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(83193/200000)⟩, ⟨areaIndex (1,3,4),true,(164275547/500000000)⟩, ⟨areaIndex (1,2,8),true,(93/1000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,5),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,2,8),true,(279/1000)⟩,
   ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,1,8),true,(279/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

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
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (116807/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (79765106967/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (135963/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (898641349391/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (332549700243/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (878050876631/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (83193/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (83193/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (164275547/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .plucker ⟨3,2,4,5,8⟩

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .plucker ⟨5,0,1,3,4⟩

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .six 1 4 0 3 7 9

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .six 2 5 1 3 4 7

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .affine (0,3,7,9)

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .affine (2,3,4,8)

def clause5 : Clause := [(relation5.index facts true).getD []]

def terms6 : SignedPoly := [((1),[(3,4,7),(3,4,5)]), ((-1023/1000),[(3,4,7)]), ((1023/1000),[(3,5,7)])]

def clause6 : Clause := [(terms6.index facts).getD []]

theorem clause6_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause6).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms6 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 7) (c := 0) (d := 5) (e := 4) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms6,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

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

def relation9 : Relation := .fan (0,1,8) 7

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .fan (0,2,3) 7

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .fan (0,3,9) 7

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .fan (1,4,5) 7

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .fan (2,3,4) 8

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .fan (2,4,5) 7

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .fan (2,5,8) 7

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 0 7 2 3 4 5

def clause16 : Clause := [(relation16.index facts false).getD []]

def terms17 : SignedPoly := [((1),[(3,4,7),(2,3,4)]), ((-1023/1000),[(3,4,7)]), ((1023/1000),[(2,4,7)])]

def clause17 : Clause := [(terms17.index facts).getD []]

theorem clause17_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause17).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms17 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 4) (b := 7) (c := 1) (d := 2) (e := 3) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms17,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   clause6_holds S hs,
   clause7_holds S hs,
   clause8_holds S hs,
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   clause17_holds S hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[22, 12, 21, 14, 1],⟨areaIndex (2,3,8),true,(13833/125000)⟩⟩, .regular ⟨.polynomial 1,[49, 17, 42, 31, 4],⟨areaIndex (0,3,5),true,(2971/31250)⟩⟩,
   .regular ⟨.polynomial 2,[45, 28, 38, 33, 44, 29, 7],⟨areaIndex (3,7,9),true,(97957/1000000)⟩⟩, .regular ⟨.polynomial 3,[34, 20, 18, 37, 30, 24, 5],⟨areaIndex (1,3,7),true,(59667/500000)⟩⟩,
   .regular ⟨.polynomial 4,[47, 40, 1],⟨areaIndex (0,3,9),true,(283957/1000000)⟩⟩, .regular ⟨.polynomial 5,[4, 23, 19],⟨areaIndex (2,3,4),true,(37083/125000)⟩⟩,
   .support 6 ⟨areaIndex (3,4,7), areaIndex (3,4,5), areaIndex (3,5,7), (1023/1000)⟩ [21, 7] ⟨areaIndex (3,5,7),true,(119717/1000000)⟩, .regular ⟨.polynomial 7,[23],⟨areaIndex (2,3,5),false,(721/1000)⟩⟩,
   .regular ⟨.polynomial 8,[2],⟨areaIndex (2,4,5),false,(87917/125000)⟩⟩, .regular ⟨.polynomial 8,[29],⟨areaIndex (2,3,4),false,(721/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[16, 6, 53, 57, 51, 38, 26],⟨areaIndex (4,5,7),true,(331/2500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,5,8, true⟩,[17, 7, 54, 58, 49, 35, 23],⟨areaIndex (5,7,8),true,(1127/10000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(1127/10000)⟩, ⟨areaIndex (4,5,7),true,(331/2500)⟩, ⟨areaIndex (2,3,4),false,(721/1000)⟩,
   ⟨areaIndex (2,4,5),false,(87917/125000)⟩, ⟨areaIndex (2,3,5),false,(721/1000)⟩, ⟨areaIndex (3,5,7),true,(119717/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(37083/125000)⟩, ⟨areaIndex (0,3,9),true,(283957/1000000)⟩, ⟨areaIndex (1,3,7),true,(59667/500000)⟩,
   ⟨areaIndex (3,7,9),true,(97957/1000000)⟩, ⟨areaIndex (0,3,5),true,(2971/31250)⟩, ⟨areaIndex (2,3,8),true,(13833/125000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 7,2,8, false⟩,[17, 39, 52, 59, 56, 44, 30],⟨areaIndex (2,7,8),true,(3719/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,3,9, true⟩,[18, 40, 53, 60, 8, 42, 26],⟨areaIndex (3,7,9),true,(145709/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[17, 3, 39, 41, 49, 8, 35],⟨areaIndex (2,3,7),true,(165043/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,2,5, false⟩,[5, 29, 33, 14, 7, 6],⟨areaIndex (2,5,8),false,(625289/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[8, 9, 33, 1, 6, 17],⟨areaIndex (3,4,7),false,(74581/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[1, 5, 4, 34, 66, 65, 63],⟨areaIndex (0,1,7),true,(15083/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, false⟩,[19, 27, 30, 32, 12, 39],⟨areaIndex (2,3,8),true,(28369/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[20, 28, 31, 33, 11, 10],⟨areaIndex (2,5,8),false,(301689/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[3, 28, 31, 34, 18, 61, 59],⟨areaIndex (0,5,8),true,(46661/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,1,7, true⟩,[21, 28, 31, 35, 17, 48, 44],⟨areaIndex (1,7,8),true,(6033/62500)⟩⟩,
   .regular ⟨.polynomial 9,[4, 59, 0],⟨areaIndex (0,1,8),true,(19387/62500)⟩⟩, .regular ⟨.polynomial 10,[68, 66, 8],⟨areaIndex (0,2,3),true,(351043/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(351043/1000000)⟩, ⟨areaIndex (0,1,8),true,(19387/62500)⟩, ⟨areaIndex (1,7,8),true,(6033/62500)⟩,
   ⟨areaIndex (0,5,8),true,(46661/500000)⟩, ⟨areaIndex (2,5,8),false,(301689/500000)⟩, ⟨areaIndex (2,3,8),true,(28369/250000)⟩,
   ⟨areaIndex (0,1,7),true,(15083/125000)⟩, ⟨areaIndex (3,4,7),false,(74581/125000)⟩, ⟨areaIndex (2,5,8),false,(625289/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(165043/1000000)⟩, ⟨areaIndex (3,7,9),true,(145709/1000000)⟩, ⟨areaIndex (2,7,8),true,(3719/31250)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 11,[67, 60, 10],⟨areaIndex (0,3,9),true,(331709/1000000)⟩⟩, .regular ⟨.polynomial 12,[52, 50, 14],⟨areaIndex (1,4,5),true,(199/625)⟩⟩,
   .regular ⟨.polynomial 13,[7, 44, 40],⟨areaIndex (2,3,4),true,(74869/250000)⟩⟩, .regular ⟨.polynomial 14,[46, 44, 16],⟨areaIndex (2,4,5),true,(199/625)⟩⟩,
   .regular ⟨.polynomial 15,[45, 15, 16],⟨areaIndex (2,5,8),true,(81177/250000)⟩⟩, .regular ⟨.polynomial 0,[2, 41, 50, 43, 30],⟨areaIndex (2,3,8),true,(28481/250000)⟩⟩,
   .regular ⟨.polynomial 16,[3, 69, 46, 75, 2, 73, 22],⟨areaIndex (0,4,7),true,(23137/200000)⟩⟩, .regular ⟨.polynomial 3,[62, 48, 46, 65, 58, 52, 22],⟨areaIndex (1,3,7),true,(16917/125000)⟩⟩,
   .regular ⟨.polynomial 5,[2, 50, 46],⟨areaIndex (2,3,4),true,(74981/250000)⟩⟩, .regular ⟨.polynomial 8,[0],⟨areaIndex (2,4,5),false,(175019/250000)⟩⟩,
   .regular ⟨.polynomial 8,[6],⟨areaIndex (2,3,4),false,(426/625)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[41, 3, 78, 17, 76, 9, 51],⟨areaIndex (4,5,7),true,(71217/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(71217/500000)⟩, ⟨areaIndex (2,3,4),false,(426/625)⟩, ⟨areaIndex (2,4,5),false,(175019/250000)⟩,
   ⟨areaIndex (2,3,4),true,(74981/250000)⟩, ⟨areaIndex (1,3,7),true,(16917/125000)⟩, ⟨areaIndex (0,4,7),true,(23137/200000)⟩,
   ⟨areaIndex (2,3,8),true,(28481/250000)⟩, ⟨areaIndex (2,5,8),true,(81177/250000)⟩, ⟨areaIndex (2,4,5),true,(199/625)⟩,
   ⟨areaIndex (2,3,4),true,(74869/250000)⟩, ⟨areaIndex (1,4,5),true,(199/625)⟩, ⟨areaIndex (0,3,9),true,(331709/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 7,2,3, false⟩,[41, 63, 5, 18, 12, 71, 3],⟨areaIndex (2,3,7),true,(83311/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,3,9, true⟩,[42, 64, 6, 19, 12, 66, 50],⟨areaIndex (3,7,9),true,(80061/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[42, 1, 81, 83, 17, 9, 50],⟨areaIndex (5,7,8),true,(117039/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,8, false⟩,[42, 3, 64, 66, 71, 57, 10],⟨areaIndex (2,7,8),true,(62349/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[5, 54, 58, 10, 73, 8, 67],⟨areaIndex (1,7,8),true,(12347/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[33, 34, 58, 4, 6, 42],⟨areaIndex (3,4,7),false,(114227/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[22, 3, 2, 59, 91, 90, 19],⟨areaIndex (0,1,7),true,(31619/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[44, 52, 55, 57, 86, 12, 82],⟨areaIndex (0,7,8),true,(24153/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, false⟩,[45, 53, 56, 58, 11, 65],⟨areaIndex (2,3,8),true,(28499/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[46, 54, 57, 59, 37, 11],⟨areaIndex (2,5,8),false,(602859/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[4, 54, 57, 60, 44, 87, 85],⟨areaIndex (0,5,8),true,(93337/1000000)⟩⟩, .regular ⟨.polynomial 9,[4, 3, 6],⟨areaIndex (0,1,8),true,(40233/125000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(40233/125000)⟩, ⟨areaIndex (0,5,8),true,(93337/1000000)⟩, ⟨areaIndex (2,5,8),false,(602859/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(28499/250000)⟩, ⟨areaIndex (0,7,8),true,(24153/250000)⟩, ⟨areaIndex (0,1,7),true,(31619/250000)⟩,
   ⟨areaIndex (3,4,7),false,(114227/200000)⟩, ⟨areaIndex (1,7,8),true,(12347/125000)⟩, ⟨areaIndex (2,7,8),true,(62349/500000)⟩,
   ⟨areaIndex (5,7,8),true,(117039/1000000)⟩, ⟨areaIndex (3,7,9),true,(80061/500000)⟩, ⟨areaIndex (2,3,7),true,(83311/500000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 10,[93, 91, 11],⟨areaIndex (0,2,3),true,(176311/500000)⟩⟩, .regular ⟨.polynomial 11,[92, 85, 11],⟨areaIndex (0,3,9),true,(173061/500000)⟩⟩,
   .regular ⟨.polynomial 12,[77, 75, 14],⟨areaIndex (1,4,5),true,(164217/500000)⟩⟩, .regular ⟨.polynomial 13,[6, 69, 65],⟨areaIndex (2,3,4),true,(74999/250000)⟩⟩,
   .regular ⟨.polynomial 14,[71, 69, 16],⟨areaIndex (2,4,5),true,(164217/500000)⟩⟩, .regular ⟨.polynomial 15,[70, 13, 14],⟨areaIndex (2,5,8),true,(334737/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[2, 66, 75, 68, 55],⟨areaIndex (2,3,8),true,(114007/1000000)⟩⟩, .regular ⟨.polynomial 16,[3, 94, 71, 100, 2, 98, 47],⟨areaIndex (0,4,7),true,(117047/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[87, 73, 71, 90, 83, 77, 22],⟨areaIndex (1,3,7),true,(67983/500000)⟩⟩, .regular ⟨.polynomial 5,[2, 75, 71],⟨areaIndex (2,3,4),true,(300007/1000000)⟩⟩,
   .support 17 ⟨areaIndex (3,4,7), areaIndex (2,3,4), areaIndex (2,4,7), (1023/1000)⟩ [73, 23] ⟨areaIndex (2,4,7),true,(93109/1000000)⟩, .regular ⟨.polynomial 8,[1],⟨areaIndex (2,4,5),false,(699993/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(699993/1000000)⟩, ⟨areaIndex (2,4,7),true,(93109/1000000)⟩, ⟨areaIndex (2,3,4),true,(300007/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(67983/500000)⟩, ⟨areaIndex (0,4,7),true,(117047/1000000)⟩, ⟨areaIndex (2,3,8),true,(114007/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(334737/1000000)⟩, ⟨areaIndex (2,4,5),true,(164217/500000)⟩, ⟨areaIndex (2,3,4),true,(74999/250000)⟩,
   ⟨areaIndex (1,4,5),true,(164217/500000)⟩, ⟨areaIndex (0,3,9),true,(173061/500000)⟩, ⟨areaIndex (0,2,3),true,(176311/500000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 8,[7],⟨areaIndex (2,3,4),false,(335783/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[67, 4, 104, 18, 102, 10, 77],⟨areaIndex (4,5,7),true,(18091/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,3, false⟩,[67, 89, 6, 19, 13, 97, 4],⟨areaIndex (2,3,7),true,(168667/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,3,9, true⟩,[68, 90, 7, 20, 13, 92, 76],⟨areaIndex (3,7,9),true,(163763/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[68, 1, 107, 109, 17, 10, 76],⟨areaIndex (5,7,8),true,(369/3125)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,8, false⟩,[68, 3, 90, 92, 97, 83, 11],⟨areaIndex (2,7,8),true,(12607/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[5, 80, 84, 11, 99, 9, 93],⟨areaIndex (1,7,8),true,(1979/20000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[59, 60, 84, 4, 6, 68],⟨areaIndex (3,4,7),false,(282233/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[22, 3, 2, 85, 117, 116, 20],⟨areaIndex (0,1,7),true,(25661/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[70, 78, 81, 83, 112, 13, 108],⟨areaIndex (0,7,8),true,(96829/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, false⟩,[71, 79, 82, 84, 12, 91],⟨areaIndex (2,3,8),true,(114009/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[72, 80, 83, 85, 63, 11],⟨areaIndex (2,5,8),false,(301423/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(301423/500000)⟩, ⟨areaIndex (2,3,8),true,(114009/1000000)⟩, ⟨areaIndex (0,7,8),true,(96829/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(25661/200000)⟩, ⟨areaIndex (3,4,7),false,(282233/500000)⟩, ⟨areaIndex (1,7,8),true,(1979/20000)⟩,
   ⟨areaIndex (2,7,8),true,(12607/100000)⟩, ⟨areaIndex (5,7,8),true,(369/3125)⟩, ⟨areaIndex (3,7,9),true,(163763/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(168667/1000000)⟩, ⟨areaIndex (4,5,7),true,(18091/125000)⟩, ⟨areaIndex (2,3,4),false,(335783/500000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[4, 80, 83, 86, 70, 113, 111],⟨areaIndex (0,5,8),true,(93341/1000000)⟩⟩, .regular ⟨.polynomial 9,[4, 3, 6],⟨areaIndex (0,1,8),true,(81021/250000)⟩⟩,
   .regular ⟨.polynomial 10,[119, 117, 11],⟨areaIndex (0,2,3),true,(354667/1000000)⟩⟩, .regular ⟨.polynomial 11,[118, 111, 11],⟨areaIndex (0,3,9),true,(349763/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[103, 101, 14],⟨areaIndex (1,4,5),true,(41341/125000)⟩⟩, .regular ⟨.polynomial 13,[6, 95, 91],⟨areaIndex (2,3,4),true,(300009/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[19, 95, 16],⟨areaIndex (2,4,5),true,(330837/1000000)⟩⟩, .regular ⟨.polynomial 15,[96, 13, 14],⟨areaIndex (2,5,8),true,(6743/20000)⟩⟩,
   .regular ⟨.polynomial 16,[2, 119, 96, 125, 1, 123, 72],⟨areaIndex (0,4,7),true,(58679/500000)⟩⟩, .regular ⟨.polynomial 3,[112, 98, 96, 115, 108, 102, 21],⟨areaIndex (1,3,7),true,(67991/500000)⟩⟩,
   .support 17 ⟨areaIndex (3,4,7), areaIndex (2,3,4), areaIndex (2,4,7), (1023/1000)⟩ [97, 21] ⟨areaIndex (2,4,7),true,(19169/200000)⟩, .regular ⟨.polynomial 8,[5],⟨areaIndex (2,4,5),false,(699991/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(699991/1000000)⟩, ⟨areaIndex (2,4,7),true,(19169/200000)⟩, ⟨areaIndex (1,3,7),true,(67991/500000)⟩,
   ⟨areaIndex (0,4,7),true,(58679/500000)⟩, ⟨areaIndex (2,5,8),true,(6743/20000)⟩, ⟨areaIndex (2,4,5),true,(330837/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(300009/1000000)⟩, ⟨areaIndex (1,4,5),true,(41341/125000)⟩, ⟨areaIndex (0,3,9),true,(349763/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(354667/1000000)⟩, ⟨areaIndex (0,1,8),true,(81021/250000)⟩, ⟨areaIndex (0,5,8),true,(93341/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 8,[5],⟨areaIndex (2,3,4),false,(669163/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[91, 3, 128, 16, 126, 8, 101],⟨areaIndex (4,5,7),true,(72679/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,3, false⟩,[91, 113, 5, 17, 11, 121, 8],⟨areaIndex (2,3,7),true,(84761/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,3,9, true⟩,[92, 114, 6, 18, 11, 116, 100],⟨areaIndex (3,7,9),true,(10299/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[92, 1, 131, 133, 15, 8, 100],⟨areaIndex (5,7,8),true,(118331/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,8, false⟩,[92, 3, 114, 116, 121, 107, 9],⟨areaIndex (2,7,8),true,(79/625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[5, 104, 108, 19, 123, 8, 117],⟨areaIndex (1,7,8),true,(98973/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[83, 84, 108, 4, 6, 92],⟨areaIndex (3,4,7),false,(281417/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[20, 3, 2, 109, 141, 140, 18],⟨areaIndex (0,1,7),true,(16081/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[94, 102, 105, 107, 136, 12, 132],⟨areaIndex (0,7,8),true,(48439/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[95, 103, 106, 108, 86, 10],⟨areaIndex (2,5,8),false,(120569/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[3, 103, 106, 109, 93, 136, 134],⟨areaIndex (0,5,8),true,(46671/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(46671/500000)⟩, ⟨areaIndex (2,5,8),false,(120569/200000)⟩, ⟨areaIndex (0,7,8),true,(48439/500000)⟩,
   ⟨areaIndex (0,1,7),true,(16081/125000)⟩, ⟨areaIndex (3,4,7),false,(281417/500000)⟩, ⟨areaIndex (1,7,8),true,(98973/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(79/625)⟩, ⟨areaIndex (5,7,8),true,(118331/1000000)⟩, ⟨areaIndex (3,7,9),true,(10299/62500)⟩,
   ⟨areaIndex (2,3,7),true,(84761/500000)⟩, ⟨areaIndex (4,5,7),true,(72679/500000)⟩, ⟨areaIndex (2,3,4),false,(669163/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 9,[3, 2, 5],⟨areaIndex (0,1,8),true,(324499/1000000)⟩⟩, .regular ⟨.polynomial 10,[142, 140, 10],⟨areaIndex (0,2,3),true,(177761/500000)⟩⟩,
   .regular ⟨.polynomial 11,[141, 134, 10],⟨areaIndex (0,3,9),true,(5481/15625)⟩⟩, .regular ⟨.polynomial 12,[126, 124, 13],⟨areaIndex (1,4,5),true,(165679/500000)⟩⟩,
   .regular ⟨.polynomial 14,[17, 117, 14],⟨areaIndex (2,4,5),true,(334203/1000000)⟩⟩, .regular ⟨.polynomial 15,[118, 11, 12],⟨areaIndex (2,5,8),true,(337731/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[24, 141, 118, 147, 1, 145, 94],⟨areaIndex (0,4,7),true,(3681/31250)⟩⟩, .regular ⟨.polynomial 3,[134, 120, 118, 137, 130, 124, 19],⟨areaIndex (1,3,7),true,(135983/1000000)⟩⟩,
   .support 17 ⟨areaIndex (3,4,7), areaIndex (2,3,4), areaIndex (2,4,7), (1023/1000)⟩ [119, 19] ⟨areaIndex (2,4,7),true,(96501/1000000)⟩, .regular ⟨.polynomial 8,[4],⟨areaIndex (2,3,4),false,(665797/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[112, 2, 149, 13, 147, 6, 122],⟨areaIndex (4,5,7),true,(145497/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,3, false⟩,[112, 134, 4, 14, 9, 142, 29],⟨areaIndex (2,3,7),true,(169749/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(169749/1000000)⟩, ⟨areaIndex (4,5,7),true,(145497/1000000)⟩, ⟨areaIndex (2,3,4),false,(665797/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(96501/1000000)⟩, ⟨areaIndex (1,3,7),true,(135983/1000000)⟩, ⟨areaIndex (0,4,7),true,(3681/31250)⟩,
   ⟨areaIndex (2,5,8),true,(337731/1000000)⟩, ⟨areaIndex (2,4,5),true,(334203/1000000)⟩, ⟨areaIndex (1,4,5),true,(165679/500000)⟩,
   ⟨areaIndex (0,3,9),true,(5481/15625)⟩, ⟨areaIndex (0,2,3),true,(177761/500000)⟩, ⟨areaIndex (0,1,8),true,(324499/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 7,3,9, true⟩,[113, 135, 5, 15, 9, 137, 121],⟨areaIndex (3,7,9),true,(82511/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[113, 1, 152, 154, 13, 7, 121],⟨areaIndex (5,7,8),true,(118391/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,8, false⟩,[113, 3, 135, 137, 142, 128, 8],⟨areaIndex (2,7,8),true,(126479/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[5, 125, 129, 40, 144, 7, 138],⟨areaIndex (1,7,8),true,(99003/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[104, 105, 129, 4, 6, 113],⟨areaIndex (3,4,7),false,(140167/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[18, 3, 2, 130, 162, 161, 16],⟨areaIndex (0,1,7),true,(128713/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[115, 123, 126, 128, 157, 11, 153],⟨areaIndex (0,7,8),true,(96947/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[2, 123, 126, 129, 113, 156, 154],⟨areaIndex (0,5,8),true,(93343/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[2, 1, 4],⟨areaIndex (0,1,8),true,(324663/1000000)⟩⟩, .regular ⟨.polynomial 10,[162, 160, 9],⟨areaIndex (0,2,3),true,(355749/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[161, 154, 9],⟨areaIndex (0,3,9),true,(175511/500000)⟩⟩, .regular ⟨.polynomial 12,[146, 144, 12],⟨areaIndex (1,4,5),true,(331497/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(331497/1000000)⟩, ⟨areaIndex (0,3,9),true,(175511/500000)⟩, ⟨areaIndex (0,2,3),true,(355749/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(324663/1000000)⟩, ⟨areaIndex (0,5,8),true,(93343/1000000)⟩, ⟨areaIndex (0,7,8),true,(96947/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(128713/1000000)⟩, ⟨areaIndex (3,4,7),false,(140167/250000)⟩, ⟨areaIndex (1,7,8),true,(99003/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(126479/1000000)⟩, ⟨areaIndex (5,7,8),true,(118391/1000000)⟩, ⟨areaIndex (3,7,9),true,(82511/500000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 14,[15, 137, 13],⟨areaIndex (2,4,5),true,(167499/500000)⟩⟩, .regular ⟨.polynomial 15,[138, 10, 11],⟨areaIndex (2,5,8),true,(33787/100000)⟩⟩,
   .regular ⟨.polynomial 16,[44, 161, 138, 167, 1, 165, 114],⟨areaIndex (0,4,7),true,(23579/200000)⟩⟩, .support 17 ⟨areaIndex (3,4,7), areaIndex (2,3,4), areaIndex (2,4,7), (1023/1000)⟩ [138, 17] ⟨areaIndex (2,4,7),true,(97419/1000000)⟩,
   .regular ⟨.polynomial 8,[3],⟨areaIndex (2,3,4),false,(332501/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[131, 21, 168, 11, 166, 5, 141],⟨areaIndex (4,5,7),true,(72763/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,3, false⟩,[131, 153, 3, 12, 8, 161, 48],⟨areaIndex (2,3,7),true,(169801/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,3,9, true⟩,[132, 154, 4, 13, 8, 156, 140],⟨areaIndex (3,7,9),true,(82537/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[132, 1, 171, 173, 12, 6, 140],⟨areaIndex (5,7,8),true,(59203/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,8, false⟩,[132, 3, 154, 156, 161, 147, 7],⟨areaIndex (2,7,8),true,(63249/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[5, 144, 148, 59, 163, 26, 157],⟨areaIndex (1,7,8),true,(99011/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[123, 124, 148, 4, 6, 132],⟨areaIndex (3,4,7),false,(560157/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(560157/1000000)⟩, ⟨areaIndex (1,7,8),true,(99011/1000000)⟩, ⟨areaIndex (2,7,8),true,(63249/500000)⟩,
   ⟨areaIndex (5,7,8),true,(59203/500000)⟩, ⟨areaIndex (3,7,9),true,(82537/500000)⟩, ⟨areaIndex (2,3,7),true,(169801/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(72763/500000)⟩, ⟨areaIndex (2,3,4),false,(332501/500000)⟩, ⟨areaIndex (2,4,7),true,(97419/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(23579/200000)⟩, ⟨areaIndex (2,5,8),true,(33787/100000)⟩, ⟨areaIndex (2,4,5),true,(167499/500000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[37, 3, 2, 149, 181, 180, 15],⟨areaIndex (0,1,7),true,(64369/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[134, 142, 145, 147, 176, 10, 172],⟨areaIndex (0,7,8),true,(24241/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[2, 142, 145, 148, 132, 175, 173],⟨areaIndex (0,5,8),true,(2917/31250)⟩⟩, .regular ⟨.polynomial 9,[2, 1, 4],⟨areaIndex (0,1,8),true,(324713/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[181, 179, 9],⟨areaIndex (0,2,3),true,(355801/1000000)⟩⟩, .regular ⟨.polynomial 11,[180, 173, 9],⟨areaIndex (0,3,9),true,(175537/500000)⟩⟩,
   .regular ⟨.polynomial 12,[165, 163, 12],⟨areaIndex (1,4,5),true,(165763/500000)⟩⟩, .regular ⟨.polynomial 14,[15, 156, 13],⟨areaIndex (2,4,5),true,(67189/200000)⟩⟩,
   .regular ⟨.polynomial 15,[157, 10, 11],⟨areaIndex (2,5,8),true,(21119/62500)⟩⟩, .regular ⟨.polynomial 16,[63, 180, 157, 186, 1, 184, 133],⟨areaIndex (0,4,7),true,(118017/1000000)⟩⟩,
   .support 17 ⟨areaIndex (3,4,7), areaIndex (2,3,4), areaIndex (2,4,7), (1023/1000)⟩ [157, 17] ⟨areaIndex (2,4,7),true,(19527/200000)⟩, .regular ⟨.polynomial 8,[3],⟨areaIndex (2,3,4),false,(132811/200000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(132811/200000)⟩, ⟨areaIndex (2,4,7),true,(19527/200000)⟩, ⟨areaIndex (0,4,7),true,(118017/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(21119/62500)⟩, ⟨areaIndex (2,4,5),true,(67189/200000)⟩, ⟨areaIndex (1,4,5),true,(165763/500000)⟩,
   ⟨areaIndex (0,3,9),true,(175537/500000)⟩, ⟨areaIndex (0,2,3),true,(355801/1000000)⟩, ⟨areaIndex (0,1,8),true,(324713/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(2917/31250)⟩, ⟨areaIndex (0,7,8),true,(24241/250000)⟩, ⟨areaIndex (0,1,7),true,(64369/500000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[150, 40, 187, 11, 185, 5, 160],⟨areaIndex (4,5,7),true,(72767/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,3, false⟩,[150, 172, 3, 12, 8, 180, 67],⟨areaIndex (2,3,7),true,(21227/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,3,9, true⟩,[151, 173, 4, 13, 8, 175, 159],⟨areaIndex (3,7,9),true,(5159/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[151, 1, 190, 192, 12, 6, 159],⟨areaIndex (5,7,8),true,(11841/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,8, false⟩,[151, 3, 173, 175, 180, 166, 7],⟨areaIndex (2,7,8),true,(126503/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[5, 163, 167, 78, 182, 45, 176],⟨areaIndex (1,7,8),true,(99019/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[55, 2, 1, 167, 199, 198, 14],⟨areaIndex (0,1,7),true,(64373/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[152, 160, 163, 165, 194, 9, 190],⟨areaIndex (0,7,8),true,(96983/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[1, 0, 2],⟨areaIndex (0,1,8),true,(81187/250000)⟩⟩, .regular ⟨.polynomial 11,[196, 189, 6],⟨areaIndex (0,3,9),true,(21943/62500)⟩⟩,
   .regular ⟨.polynomial 12,[181, 179, 9],⟨areaIndex (1,4,5),true,(165767/500000)⟩⟩, .regular ⟨.polynomial 14,[12, 172, 10],⟨areaIndex (2,4,5),true,(336169/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(336169/1000000)⟩, ⟨areaIndex (1,4,5),true,(165767/500000)⟩, ⟨areaIndex (0,3,9),true,(21943/62500)⟩,
   ⟨areaIndex (0,1,8),true,(81187/250000)⟩, ⟨areaIndex (0,7,8),true,(96983/1000000)⟩, ⟨areaIndex (0,1,7),true,(64373/500000)⟩,
   ⟨areaIndex (1,7,8),true,(99019/1000000)⟩, ⟨areaIndex (2,7,8),true,(126503/1000000)⟩, ⟨areaIndex (5,7,8),true,(11841/100000)⟩,
   ⟨areaIndex (3,7,9),true,(5159/31250)⟩, ⟨areaIndex (2,3,7),true,(21227/125000)⟩, ⟨areaIndex (4,5,7),true,(72767/500000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 15,[173, 7, 8],⟨areaIndex (2,5,8),true,(337913/1000000)⟩⟩, .regular ⟨.polynomial 16,[79, 196, 173, 202, 1, 200, 149],⟨areaIndex (0,4,7),true,(59023/500000)⟩⟩,
   .support 17 ⟨areaIndex (3,4,7), areaIndex (2,3,4), areaIndex (2,4,7), (1023/1000)⟩ [173, 14] ⟨areaIndex (2,4,7),true,(48947/500000)⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[165, 55, 202, 8, 200, 4, 175],⟨areaIndex (4,5,7),true,(145537/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,3,9, true⟩,[165, 187, 2, 9, 6, 189, 173],⟨areaIndex (3,7,9),true,(41273/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,8, false⟩,[164, 1, 186, 188, 193, 179, 4],⟨areaIndex (2,7,8),true,(15813/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[67, 14, 0, 179, 211, 210, 9],⟨areaIndex (0,1,7),true,(128751/1000000)⟩⟩, .regular ⟨.polynomial 11,[206, 199, 2],⟨areaIndex (0,3,9),true,(87773/250000)⟩⟩,
   .regular ⟨.polynomial 14,[5, 181, 4],⟨areaIndex (2,4,5),true,(336431/1000000)⟩⟩, .regular ⟨.polynomial 16,[87, 204, 181, 210, 0, 208, 157],⟨areaIndex (0,4,7),true,(369/3125)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,3,9, true⟩,[171, 193, 0, 3, 2, 195, 179],⟨areaIndex (3,7,9),true,(82547/500000)⟩⟩, .regular ⟨.polynomial 11,[210, 203, 0],⟨areaIndex (0,3,9),true,(175547/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(175547/500000)⟩, ⟨areaIndex (3,7,9),true,(82547/500000)⟩, ⟨areaIndex (0,4,7),true,(369/3125)⟩,
   ⟨areaIndex (2,4,5),true,(336431/1000000)⟩, ⟨areaIndex (0,3,9),true,(87773/250000)⟩, ⟨areaIndex (0,1,7),true,(128751/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(15813/125000)⟩, ⟨areaIndex (3,7,9),true,(41273/250000)⟩, ⟨areaIndex (4,5,7),true,(145537/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(48947/500000)⟩, ⟨areaIndex (0,4,7),true,(59023/500000)⟩, ⟨areaIndex (2,5,8),true,(337913/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(175547/500000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩,
   ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩]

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


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmppmmmpmStage1
