module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay


/-! The scalar stage CS_FH/rmpmpppm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmpppmStage0

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(168467/200000)), ((21139/200000),(589857/1000000)), ((53829/125000),(881577/1000000)), ((83193/200000),(907/1000)), ((53829/125000),(881577/1000000)), ((83193/200000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((21133/200000),(788577/1000000)), ((119863/1000000),(800329/1000000)), ((21133/200000),(602577/1000000)), ((4883/20000),(907/1000)), ((71/100),(1)), ((119863/1000000),(45073/62500))]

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
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (0,4,8) false,
   Bracket.fact (1,3,7) true, Bracket.fact (2,4,7) true, Bracket.fact (3,5,8) true,
   Bracket.fact (0,7,9) false, Bracket.fact (0,4,7) false, Bracket.fact (1,7,9) false,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (3,5,7) true,
   Bracket.fact (0,8,9) false, Bracket.fact (2,4,8) true]

def seeds : List Endpoint :=
  [⟨areaIndex (2,4,9),false,(71171/125000)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (1,4,5),false,(881577/1000000)⟩,
   ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,3,4),false,(151828516159/200000000000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩,
   ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,2,9),false,(347/500)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩,
   ⟨areaIndex (0,1,3),false,(176095620581/200000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,7),true,(279/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,8,9),true,(279/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,9),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(279/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(118423/1000000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (1,3,9),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),true,(93/1000)⟩, ⟨areaIndex (0,8,9),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,7),true,(279/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩,
   ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(347/500)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (71171/125000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (198034073/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (151828516159/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (387941/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (0,2,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.acs_ceiling
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (118423/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def terms0 : SignedPoly := [((-10137/20000),[]), ((-1),[(0,4,9)]), ((1),[(4,7,8)]), ((1),[(7,8,9)])]

def clause0 : Clause := [(terms0.index facts).getD []]

theorem clause0_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause0).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms0 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 0 9 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms0,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation1 : Relation := .fan (0,2,4) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (0,4,9) 8

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨0,2,4,8,9⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨4,0,2,5,8⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨4,0,2,8,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨8,0,2,3,4⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨8,2,4,5,7⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .six 2 7 0 4 8 9

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .six 7 9 0 2 4 8

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .affine (0,2,4,8)

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .affine (0,3,4,8)

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .affine (0,4,7,9)

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .affine (0,4,8,9)

def clause13 : Clause := [(relation13.index facts true).getD []]

def terms14 : SignedPoly := [((1),[(2,8,9),(0,8,9)]), ((1023/1000),[(2,8,9)]), ((1023/1000),[(0,2,9)])]

def clause14 : Clause := [(terms14.index facts).getD []]

theorem clause14_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause14).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms14 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 9) (b := 2) (c := 1) (d := 0) (e := 8) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms14,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms15 : SignedPoly := [((-1),[(2,8,9),(2,4,8)]), ((1023/1000),[(2,8,9)]), ((-1023/1000),[(2,4,9)])]

def clause15 : Clause := [(terms15.index facts).getD []]

theorem clause15_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause15).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms15 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 2) (b := 9) (c := 3) (d := 4) (e := 8) (sg := true) (by decide) (by decide +kernel)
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

def relation18 : Relation := .fan (0,3,4) 8

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .fan (0,3,9) 7

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .fan (2,8,9) 7

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .plucker ⟨4,0,2,3,8⟩

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .plucker ⟨4,1,2,3,5⟩

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .six 0 4 2 5 7 8

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .affine (2,3,7,8)

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .plucker ⟨4,0,2,3,9⟩

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .six 7 8 0 2 4 5

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .affine (0,7,8,9)

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .affine (0,2,3,4)

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .plucker ⟨2,0,1,4,9⟩

def clause30 : Clause := [(relation30.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   clause14_holds S hs,
   clause15_holds S hs,
   clause16_holds S hs,
   clause17_holds S hs,
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[6, 10],⟨areaIndex (4,7,8),false,(280287/1000000)⟩⟩, .regular ⟨.polynomial 1,[9, 39, 23],⟨areaIndex (0,2,8),false,(509577/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[8, 40, 36],⟨areaIndex (4,8,9),false,(508137/1000000)⟩⟩, .regular ⟨.polynomial 3,[50, 37, 48, 41, 9],⟨areaIndex (0,2,8),true,(114911/500000)⟩⟩,
   .regular ⟨.polynomial 4,[44, 26, 42, 28, 12],⟨areaIndex (4,5,8),true,(25661/250000)⟩⟩, .regular ⟨.polynomial 5,[43, 26, 42, 27, 13],⟨areaIndex (4,8,9),true,(114723/500000)⟩⟩,
   .regular ⟨.polynomial 6,[48, 28, 44, 32, 4],⟨areaIndex (3,4,8),true,(101837/1000000)⟩⟩, .regular ⟨.polynomial 7,[29, 18, 27, 2, 6],⟨areaIndex (2,5,8),true,(12663/100000)⟩⟩,
   .regular ⟨.polynomial 8,[46, 27, 42, 31, 45, 28, 5],⟨areaIndex (0,2,7),true,(1951/10000)⟩⟩, .regular ⟨.polynomial 9,[56, 19, 31, 44, 47, 28, 7],⟨areaIndex (4,7,9),true,(194549/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[18, 6, 48],⟨areaIndex (2,4,8),false,(111751/200000)⟩⟩, .regular ⟨.polynomial 11,[53, 49, 4],⟨areaIndex (0,3,4),true,(287837/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(287837/1000000)⟩, ⟨areaIndex (2,4,8),false,(111751/200000)⟩, ⟨areaIndex (4,7,9),true,(194549/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(1951/10000)⟩, ⟨areaIndex (2,5,8),true,(12663/100000)⟩, ⟨areaIndex (3,4,8),true,(101837/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(114723/500000)⟩, ⟨areaIndex (4,5,8),true,(25661/250000)⟩, ⟨areaIndex (0,2,8),true,(114911/500000)⟩,
   ⟨areaIndex (4,8,9),false,(508137/1000000)⟩, ⟨areaIndex (0,2,8),false,(509577/1000000)⟩, ⟨areaIndex (4,7,8),false,(280287/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[18, 47, 2],⟨areaIndex (0,4,7),false,(148147/250000)⟩⟩, .regular ⟨.polynomial 13,[51, 19, 7],⟨areaIndex (0,8,9),false,(557691/1000000)⟩⟩,
   .support 14 ⟨areaIndex (2,8,9), areaIndex (0,8,9), areaIndex (0,2,9), (1023/1000)⟩ [32, 0] ⟨areaIndex (0,2,9),true,(63451/500000)⟩, .support 15 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [33, 4] ⟨areaIndex (2,4,9),true,(31653/250000)⟩,
   .regular ⟨.polynomial 16,[33],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 16,[44],⟨areaIndex (3,4,5),false,(153/500)⟩⟩,
   .regular ⟨.polynomial 17,[42],⟨areaIndex (2,3,4),false,(153/500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[27, 42, 58, 10, 60, 44, 35],⟨areaIndex (3,7,9),true,(112621/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,0,9, true⟩,[28, 42, 58, 16, 5, 26],⟨areaIndex (0,8,9),false,(247679/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,3,4, false⟩,[29, 43, 59, 17, 9, 49],⟨areaIndex (3,4,8),true,(51793/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,4,9, true⟩,[30, 44, 60, 18, 59, 6],⟨areaIndex (4,8,9),true,(7281/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,0,2, false⟩,[29, 0, 57, 61, 70, 8],⟨areaIndex (0,2,8),true,(58351/250000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(58351/250000)⟩, ⟨areaIndex (4,8,9),true,(7281/31250)⟩, ⟨areaIndex (3,4,8),true,(51793/500000)⟩,
   ⟨areaIndex (0,8,9),false,(247679/500000)⟩, ⟨areaIndex (3,7,9),true,(112621/1000000)⟩, ⟨areaIndex (2,3,4),false,(153/500)⟩,
   ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (2,4,9),true,(31653/250000)⟩,
   ⟨areaIndex (0,2,9),true,(63451/500000)⟩, ⟨areaIndex (0,8,9),false,(557691/1000000)⟩, ⟨areaIndex (0,4,7),false,(148147/250000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,4), 8,1,3, true⟩,[30, 1, 58, 62, 33, 28, 54],⟨areaIndex (1,3,8),false,(739153/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,2,4, true⟩,[31, 2, 59, 63, 33, 9],⟨areaIndex (2,4,8),false,(49559/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,2,9, true⟩,[32, 3, 60, 64, 33, 26],⟨areaIndex (2,8,9),false,(581161/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[2, 40, 56, 58, 59, 52, 45],⟨areaIndex (2,7,9),true,(58201/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[2, 40, 48, 51, 52, 20],⟨areaIndex (2,5,7),true,(30799/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,4, true⟩,[2, 39, 1, 49, 76, 67, 66],⟨areaIndex (0,4,7),true,(285349/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[72, 68, 8],⟨areaIndex (0,3,4),true,(144793/500000)⟩⟩, .regular ⟨.polynomial 19,[74, 66, 11],⟨areaIndex (0,3,9),true,(298621/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[52, 4, 42],⟨areaIndex (2,8,9),true,(151201/500000)⟩⟩, .regular ⟨.polynomial 21,[61, 4, 60, 56, 34],⟨areaIndex (2,3,7),true,(46949/500000)⟩⟩,
   .regular ⟨.polynomial 22,[3, 56, 72, 62, 42],⟨areaIndex (3,4,8),true,(5207/50000)⟩⟩, .regular ⟨.polynomial 23,[40, 17, 37, 16, 59],⟨areaIndex (1,3,4),false,(730811/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,3,4),false,(730811/1000000)⟩, ⟨areaIndex (3,4,8),true,(5207/50000)⟩, ⟨areaIndex (2,3,7),true,(46949/500000)⟩,
   ⟨areaIndex (2,8,9),true,(151201/500000)⟩, ⟨areaIndex (0,3,9),true,(298621/1000000)⟩, ⟨areaIndex (0,3,4),true,(144793/500000)⟩,
   ⟨areaIndex (0,4,7),true,(285349/1000000)⟩, ⟨areaIndex (2,5,7),true,(30799/200000)⟩, ⟨areaIndex (2,7,9),true,(58201/500000)⟩,
   ⟨areaIndex (2,8,9),false,(581161/1000000)⟩, ⟨areaIndex (2,4,8),false,(49559/100000)⟩, ⟨areaIndex (1,3,8),false,(739153/1000000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 24,[7, 74, 47, 83, 56, 76, 23],⟨areaIndex (2,5,8),true,(73839/500000)⟩⟩, .regular ⟨.polynomial 8,[75, 9, 71, 60, 74, 57, 34],⟨areaIndex (0,2,7),true,(199383/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[85, 48, 60, 73, 76, 10, 36],⟨areaIndex (4,7,9),true,(9941/50000)⟩⟩, .regular ⟨.polynomial 11,[81, 77, 4],⟨areaIndex (0,3,4),true,(14507/50000)⟩⟩,
   .regular ⟨.polynomial 12,[46, 75, 1],⟨areaIndex (0,4,7),false,(588317/1000000)⟩⟩, .regular ⟨.polynomial 25,[7, 61, 54],⟨areaIndex (2,3,8),true,(139949/500000)⟩⟩,
   .support 14 ⟨areaIndex (2,8,9), areaIndex (0,8,9), areaIndex (0,2,9), (1023/1000)⟩ [9, 21] ⟨areaIndex (0,2,9),true,(38993/250000)⟩, .support 15 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [10, 17] ⟨areaIndex (2,4,9),true,(2436/15625)⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[52, 67, 14, 6, 12, 69, 60],⟨areaIndex (3,7,9),true,(114691/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,0,9, true⟩,[53, 67, 83, 21, 2, 51],⟨areaIndex (0,8,9),false,(492291/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,3,4, false⟩,[54, 68, 84, 22, 6, 74],⟨areaIndex (3,4,8),true,(20863/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,4,9, true⟩,[55, 69, 85, 23, 84, 3],⟨areaIndex (4,8,9),true,(118041/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(118041/500000)⟩, ⟨areaIndex (3,4,8),true,(20863/200000)⟩, ⟨areaIndex (0,8,9),false,(492291/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(114691/1000000)⟩, ⟨areaIndex (2,4,9),true,(2436/15625)⟩, ⟨areaIndex (0,2,9),true,(38993/250000)⟩,
   ⟨areaIndex (2,3,8),true,(139949/500000)⟩, ⟨areaIndex (0,4,7),false,(588317/1000000)⟩, ⟨areaIndex (0,3,4),true,(14507/50000)⟩,
   ⟨areaIndex (4,7,9),true,(9941/50000)⟩, ⟨areaIndex (0,2,7),true,(199383/1000000)⟩, ⟨areaIndex (2,5,8),true,(73839/500000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,4), 8,0,2, false⟩,[54, 0, 82, 86, 95, 5],⟨areaIndex (0,2,8),true,(59119/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,3, true⟩,[55, 1, 83, 87, 58, 13, 79],⟨areaIndex (1,3,8),false,(182543/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,2,4, true⟩,[56, 2, 84, 88, 58, 6],⟨areaIndex (2,4,8),false,(98499/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[1, 64, 80, 82, 83, 76, 18],⟨areaIndex (2,7,9),true,(11967/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[35, 66, 15, 10, 85, 55],⟨areaIndex (1,3,8),false,(717887/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[2, 65, 73, 76, 77, 16],⟨areaIndex (2,5,7),true,(158937/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[96, 92, 7],⟨areaIndex (0,3,4),true,(58063/200000)⟩⟩, .regular ⟨.polynomial 19,[98, 90, 10],⟨areaIndex (0,3,9),true,(300691/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[76, 4, 66],⟨areaIndex (2,8,9),true,(30567/100000)⟩⟩, .regular ⟨.polynomial 21,[85, 3, 84, 80, 58],⟨areaIndex (2,3,7),true,(47281/500000)⟩⟩,
   .regular ⟨.polynomial 22,[3, 80, 96, 86, 66],⟨areaIndex (3,4,8),true,(104371/1000000)⟩⟩, .regular ⟨.polynomial 26,[106, 75, 4, 15, 65],⟨areaIndex (2,3,4),true,(124757/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(124757/1000000)⟩, ⟨areaIndex (3,4,8),true,(104371/1000000)⟩, ⟨areaIndex (2,3,7),true,(47281/500000)⟩,
   ⟨areaIndex (2,8,9),true,(30567/100000)⟩, ⟨areaIndex (0,3,9),true,(300691/1000000)⟩, ⟨areaIndex (0,3,4),true,(58063/200000)⟩,
   ⟨areaIndex (2,5,7),true,(158937/1000000)⟩, ⟨areaIndex (1,3,8),false,(717887/1000000)⟩, ⟨areaIndex (2,7,9),true,(11967/100000)⟩,
   ⟨areaIndex (2,4,8),false,(98499/200000)⟩, ⟨areaIndex (1,3,8),false,(182543/250000)⟩, ⟨areaIndex (0,2,8),true,(59119/250000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 24,[6, 98, 71, 107, 80, 100, 19],⟨areaIndex (2,5,8),true,(149531/1000000)⟩⟩, .regular ⟨.polynomial 8,[99, 9, 95, 84, 98, 81, 58],⟨areaIndex (0,2,7),true,(99991/500000)⟩⟩,
   .regular ⟨.polynomial 9,[109, 72, 84, 97, 100, 10, 60],⟨areaIndex (4,7,9),true,(24927/125000)⟩⟩, .regular ⟨.polynomial 11,[105, 101, 4],⟨areaIndex (0,3,4),true,(290371/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[70, 99, 1],⟨areaIndex (0,4,7),false,(587721/1000000)⟩⟩, .regular ⟨.polynomial 25,[7, 85, 78],⟨areaIndex (2,3,8),true,(140281/500000)⟩⟩,
   .support 14 ⟨areaIndex (2,8,9), areaIndex (0,8,9), areaIndex (0,2,9), (1023/1000)⟩ [9, 20] ⟨areaIndex (0,2,9),true,(79287/500000)⟩, .support 15 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [10, 16] ⟨areaIndex (2,4,9),true,(158513/1000000)⟩,
   .regular ⟨.polynomial 17,[8],⟨areaIndex (2,4,5),false,(875243/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[77, 92, 39, 7, 13, 94, 85],⟨areaIndex (3,7,9),true,(114909/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,0,9, true⟩,[78, 92, 108, 21, 3, 76],⟨areaIndex (0,8,9),false,(492017/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,3,4, false⟩,[79, 93, 109, 22, 7, 11],⟨areaIndex (3,4,8),true,(105057/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(105057/1000000)⟩, ⟨areaIndex (0,8,9),false,(492017/1000000)⟩, ⟨areaIndex (3,7,9),true,(114909/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(875243/1000000)⟩, ⟨areaIndex (2,4,9),true,(158513/1000000)⟩, ⟨areaIndex (0,2,9),true,(79287/500000)⟩,
   ⟨areaIndex (2,3,8),true,(140281/500000)⟩, ⟨areaIndex (0,4,7),false,(587721/1000000)⟩, ⟨areaIndex (0,3,4),true,(290371/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(24927/125000)⟩, ⟨areaIndex (0,2,7),true,(99991/500000)⟩, ⟨areaIndex (2,5,8),true,(149531/1000000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,4), 8,4,9, true⟩,[80, 94, 110, 23, 109, 4],⟨areaIndex (4,8,9),true,(236357/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,0,2, false⟩,[79, 0, 107, 111, 120, 6],⟨areaIndex (0,2,8),true,(236751/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,2,4, true⟩,[80, 1, 108, 112, 82, 6],⟨areaIndex (2,4,8),false,(24611/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[22, 88, 104, 106, 107, 100, 18],⟨areaIndex (2,7,9),true,(2411/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[59, 90, 15, 10, 109, 79],⟨areaIndex (1,3,8),false,(89483/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[2, 89, 97, 100, 101, 16],⟨areaIndex (2,5,7),true,(9961/62500)⟩⟩,
   .regular ⟨.polynomial 18,[120, 116, 6],⟨areaIndex (0,3,4),true,(291057/1000000)⟩⟩, .regular ⟨.polynomial 19,[122, 114, 9],⟨areaIndex (0,3,9),true,(300909/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[100, 4, 90],⟨areaIndex (2,8,9),true,(6131/20000)⟩⟩, .regular ⟨.polynomial 21,[21, 3, 108, 104, 12],⟨areaIndex (2,3,7),true,(96459/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[3, 104, 120, 22, 90],⟨areaIndex (3,4,8),true,(52637/500000)⟩⟩, .regular ⟨.polynomial 26,[130, 99, 4, 15, 89],⟨areaIndex (2,3,4),true,(125751/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(125751/1000000)⟩, ⟨areaIndex (3,4,8),true,(52637/500000)⟩, ⟨areaIndex (2,3,7),true,(96459/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(6131/20000)⟩, ⟨areaIndex (0,3,9),true,(300909/1000000)⟩, ⟨areaIndex (0,3,4),true,(291057/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(9961/62500)⟩, ⟨areaIndex (1,3,8),false,(89483/125000)⟩, ⟨areaIndex (2,7,9),true,(2411/20000)⟩,
   ⟨areaIndex (2,4,8),false,(24611/50000)⟩, ⟨areaIndex (0,2,8),true,(236751/1000000)⟩, ⟨areaIndex (4,8,9),true,(236357/1000000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 24,[6, 122, 95, 131, 104, 124, 19],⟨areaIndex (2,5,8),true,(18719/125000)⟩⟩, .regular ⟨.polynomial 8,[123, 9, 119, 108, 122, 105, 82],⟨areaIndex (0,2,7),true,(200143/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[133, 97, 126, 106, 132, 98, 17],⟨areaIndex (0,7,8),true,(18701/200000)⟩⟩, .regular ⟨.polynomial 9,[134, 97, 109, 122, 125, 11, 85],⟨areaIndex (4,7,9),true,(199577/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[130, 126, 5],⟨areaIndex (0,3,4),true,(145637/500000)⟩⟩, .regular ⟨.polynomial 12,[95, 124, 1],⟨areaIndex (0,4,7),false,(14689/25000)⟩⟩,
   .regular ⟨.polynomial 28,[3, 125, 100],⟨areaIndex (0,8,9),true,(55901/200000)⟩⟩, .regular ⟨.polynomial 25,[9, 111, 104],⟨areaIndex (2,3,8),true,(282459/1000000)⟩⟩,
   .support 14 ⟨areaIndex (2,8,9), areaIndex (0,8,9), areaIndex (0,2,9), (1023/1000)⟩ [11, 21] ⟨areaIndex (0,2,9),true,(159113/1000000)⟩, .support 15 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [12, 18] ⟨areaIndex (2,4,9),true,(39763/250000)⟩,
   .regular ⟨.polynomial 17,[10],⟨areaIndex (2,4,5),false,(874249/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[103, 118, 65, 9, 15, 120, 111],⟨areaIndex (3,7,9),true,(28733/250000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(28733/250000)⟩, ⟨areaIndex (2,4,5),false,(874249/1000000)⟩, ⟨areaIndex (2,4,9),true,(39763/250000)⟩,
   ⟨areaIndex (0,2,9),true,(159113/1000000)⟩, ⟨areaIndex (2,3,8),true,(282459/1000000)⟩, ⟨areaIndex (0,8,9),true,(55901/200000)⟩,
   ⟨areaIndex (0,4,7),false,(14689/25000)⟩, ⟨areaIndex (0,3,4),true,(145637/500000)⟩, ⟨areaIndex (4,7,9),true,(199577/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(18701/200000)⟩, ⟨areaIndex (0,2,7),true,(200143/1000000)⟩, ⟨areaIndex (2,5,8),true,(18719/125000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,4), 8,0,9, true⟩,[104, 118, 134, 22, 3, 102],⟨areaIndex (0,8,9),false,(12299/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,3,4, false⟩,[105, 119, 135, 23, 8, 13],⟨areaIndex (3,4,8),true,(105447/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,4,9, true⟩,[106, 120, 136, 24, 135, 4],⟨areaIndex (4,8,9),true,(118207/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,0,2, false⟩,[105, 0, 8, 137, 146, 6],⟨areaIndex (0,2,8),true,(118603/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,2,4, true⟩,[106, 1, 9, 138, 108, 6],⟨areaIndex (2,4,8),false,(491657/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,2,9, true⟩,[107, 2, 10, 139, 108, 101],⟨areaIndex (2,8,9),false,(581089/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,4,9, false⟩,[108, 3, 11, 140, 108],⟨areaIndex (4,8,9),false,(31727/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[26, 116, 132, 134, 135, 128, 22],⟨areaIndex (2,7,9),true,(60371/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[87, 118, 19, 12, 137, 107],⟨areaIndex (1,3,8),false,(715623/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[4, 117, 125, 128, 129, 20],⟨areaIndex (2,5,7),true,(399/2500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,4, true⟩,[4, 116, 2, 126, 153, 144, 143],⟨areaIndex (0,4,7),true,(285373/1000000)⟩⟩, .regular ⟨.polynomial 18,[149, 145, 9],⟨areaIndex (0,3,4),true,(291447/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(291447/1000000)⟩, ⟨areaIndex (0,4,7),true,(285373/1000000)⟩, ⟨areaIndex (2,5,7),true,(399/2500)⟩,
   ⟨areaIndex (1,3,8),false,(715623/1000000)⟩, ⟨areaIndex (2,7,9),true,(60371/500000)⟩, ⟨areaIndex (4,8,9),false,(31727/62500)⟩,
   ⟨areaIndex (2,8,9),false,(581089/1000000)⟩, ⟨areaIndex (2,4,8),false,(491657/1000000)⟩, ⟨areaIndex (0,2,8),true,(118603/500000)⟩,
   ⟨areaIndex (4,8,9),true,(118207/500000)⟩, ⟨areaIndex (3,4,8),true,(105447/1000000)⟩, ⟨areaIndex (0,8,9),false,(12299/25000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 19,[151, 143, 12],⟨areaIndex (0,3,9),true,(75233/250000)⟩⟩, .regular ⟨.polynomial 20,[129, 5, 119],⟨areaIndex (2,8,9),true,(153371/500000)⟩⟩,
   .regular ⟨.polynomial 21,[26, 4, 137, 133, 15],⟨areaIndex (2,3,7),true,(48391/500000)⟩⟩, .regular ⟨.polynomial 22,[3, 133, 149, 27, 119],⟨areaIndex (3,4,8),true,(52751/500000)⟩⟩,
   .regular ⟨.polynomial 26,[159, 128, 4, 18, 118],⟨areaIndex (2,3,4),true,(125999/1000000)⟩⟩, .regular ⟨.polynomial 24,[7, 151, 124, 160, 133, 153, 23],⟨areaIndex (2,5,8),true,(149829/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[152, 10, 23, 137, 151, 134, 11],⟨areaIndex (0,2,7),true,(200469/1000000)⟩⟩, .regular ⟨.polynomial 27,[162, 126, 155, 135, 161, 127, 20],⟨areaIndex (0,7,8),true,(93611/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[163, 126, 138, 151, 154, 12, 114],⟨areaIndex (4,7,9),true,(49903/250000)⟩⟩, .regular ⟨.polynomial 11,[159, 155, 5],⟨areaIndex (0,3,4),true,(145751/500000)⟩⟩,
   .regular ⟨.polynomial 12,[124, 153, 1],⟨areaIndex (0,4,7),false,(23501/40000)⟩⟩, .regular ⟨.polynomial 28,[3, 154, 129],⟨areaIndex (0,8,9),true,(279611/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(279611/1000000)⟩, ⟨areaIndex (0,4,7),false,(23501/40000)⟩, ⟨areaIndex (0,3,4),true,(145751/500000)⟩,
   ⟨areaIndex (4,7,9),true,(49903/250000)⟩, ⟨areaIndex (0,7,8),true,(93611/1000000)⟩, ⟨areaIndex (0,2,7),true,(200469/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(149829/1000000)⟩, ⟨areaIndex (2,3,4),true,(125999/1000000)⟩, ⟨areaIndex (3,4,8),true,(52751/500000)⟩,
   ⟨areaIndex (2,3,7),true,(48391/500000)⟩, ⟨areaIndex (2,8,9),true,(153371/500000)⟩, ⟨areaIndex (0,3,9),true,(75233/250000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 25,[9, 140, 133],⟨areaIndex (2,3,8),true,(141391/500000)⟩⟩, .support 14 ⟨areaIndex (2,8,9), areaIndex (0,8,9), areaIndex (0,2,9), (1023/1000)⟩ [11, 24] ⟨areaIndex (0,2,9),true,(159229/1000000)⟩,
   .support 15 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [12, 21] ⟨areaIndex (2,4,9),true,(3983/25000)⟩, .regular ⟨.polynomial 17,[10],⟨areaIndex (2,4,5),false,(874001/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[132, 147, 17, 9, 15, 149, 140],⟨areaIndex (3,7,9),true,(22987/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,0,9, true⟩,[133, 147, 163, 25, 3, 131],⟨areaIndex (0,8,9),false,(122987/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,3,4, false⟩,[134, 148, 164, 26, 8, 13],⟨areaIndex (3,4,8),true,(52773/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,4,9, true⟩,[135, 149, 165, 27, 164, 4],⟨areaIndex (4,8,9),true,(236443/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,0,2, false⟩,[134, 0, 8, 166, 175, 6],⟨areaIndex (0,2,8),true,(118651/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,2,4, true⟩,[135, 1, 9, 167, 137, 6],⟨areaIndex (2,4,8),false,(245761/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[25, 143, 159, 161, 162, 155, 20],⟨areaIndex (2,7,9),true,(120777/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[114, 145, 17, 10, 164, 134],⟨areaIndex (1,3,8),false,(715539/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,3,8),false,(715539/1000000)⟩, ⟨areaIndex (2,7,9),true,(120777/1000000)⟩, ⟨areaIndex (2,4,8),false,(245761/500000)⟩,
   ⟨areaIndex (0,2,8),true,(118651/500000)⟩, ⟨areaIndex (4,8,9),true,(236443/1000000)⟩, ⟨areaIndex (3,4,8),true,(52773/500000)⟩,
   ⟨areaIndex (0,8,9),false,(122987/250000)⟩, ⟨areaIndex (3,7,9),true,(22987/200000)⟩, ⟨areaIndex (2,4,5),false,(874001/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(3983/25000)⟩, ⟨areaIndex (0,2,9),true,(159229/1000000)⟩, ⟨areaIndex (2,3,8),true,(141391/500000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[2, 144, 152, 155, 156, 18],⟨areaIndex (2,5,7),true,(159659/1000000)⟩⟩, .regular ⟨.polynomial 18,[175, 171, 6],⟨areaIndex (0,3,4),true,(145773/500000)⟩⟩,
   .regular ⟨.polynomial 19,[177, 169, 9],⟨areaIndex (0,3,9),true,(60187/200000)⟩⟩, .regular ⟨.polynomial 20,[155, 4, 145],⟨areaIndex (2,8,9),true,(306777/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[23, 3, 163, 159, 12],⟨areaIndex (2,3,7),true,(96863/1000000)⟩⟩, .regular ⟨.polynomial 22,[3, 159, 175, 24, 145],⟨areaIndex (3,4,8),true,(105559/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[185, 154, 4, 15, 144],⟨areaIndex (2,3,4),true,(63053/500000)⟩⟩, .regular ⟨.polynomial 24,[6, 177, 150, 186, 159, 179, 20],⟨areaIndex (2,5,8),true,(149847/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[187, 151, 180, 160, 186, 152, 16],⟨areaIndex (0,7,8),true,(46819/500000)⟩⟩, .regular ⟨.polynomial 11,[183, 179, 3],⟨areaIndex (0,3,4),true,(291559/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[1, 177, 152],⟨areaIndex (0,8,9),true,(139819/500000)⟩⟩, .regular ⟨.polynomial 25,[6, 163, 156],⟨areaIndex (2,3,8),true,(282863/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(282863/1000000)⟩, ⟨areaIndex (0,8,9),true,(139819/500000)⟩, ⟨areaIndex (0,3,4),true,(291559/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(46819/500000)⟩, ⟨areaIndex (2,5,8),true,(149847/1000000)⟩, ⟨areaIndex (2,3,4),true,(63053/500000)⟩,
   ⟨areaIndex (3,4,8),true,(105559/1000000)⟩, ⟨areaIndex (2,3,7),true,(96863/1000000)⟩, ⟨areaIndex (2,8,9),true,(306777/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(60187/200000)⟩, ⟨areaIndex (0,3,4),true,(145773/500000)⟩, ⟨areaIndex (2,5,7),true,(159659/1000000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.support 14 ⟨areaIndex (2,8,9), areaIndex (0,8,9), areaIndex (0,2,9), (1023/1000)⟩ [8, 18] ⟨areaIndex (0,2,9),true,(159251/1000000)⟩, .support 15 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [9, 15] ⟨areaIndex (2,4,9),true,(159379/1000000)⟩,
   .regular ⟨.polynomial 17,[7],⟨areaIndex (2,4,5),false,(436947/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,0,9, true⟩,[155, 169, 185, 18, 2, 153],⟨areaIndex (0,8,9),false,(98389/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,3,4, false⟩,[156, 170, 186, 19, 6, 9],⟨areaIndex (3,4,8),true,(4223/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,4,9, true⟩,[157, 171, 187, 20, 186, 3],⟨areaIndex (4,8,9),true,(236449/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,0,2, false⟩,[156, 0, 7, 188, 197, 5],⟨areaIndex (0,2,8),true,(9493/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,2,4, true⟩,[157, 1, 8, 189, 159, 5],⟨areaIndex (2,4,8),false,(491489/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,2,9, true⟩,[158, 2, 9, 190, 159, 152],⟨areaIndex (2,8,9),false,(581071/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[21, 166, 182, 184, 185, 178, 17],⟨areaIndex (2,7,9),true,(24157/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[137, 168, 14, 10, 187, 157],⟨areaIndex (1,3,8),false,(715519/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[3, 167, 175, 178, 179, 15],⟨areaIndex (2,5,7),true,(159673/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(159673/1000000)⟩, ⟨areaIndex (1,3,8),false,(715519/1000000)⟩, ⟨areaIndex (2,7,9),true,(24157/200000)⟩,
   ⟨areaIndex (2,8,9),false,(581071/1000000)⟩, ⟨areaIndex (2,4,8),false,(491489/1000000)⟩, ⟨areaIndex (0,2,8),true,(9493/40000)⟩,
   ⟨areaIndex (4,8,9),true,(236449/1000000)⟩, ⟨areaIndex (3,4,8),true,(4223/40000)⟩, ⟨areaIndex (0,8,9),false,(98389/200000)⟩,
   ⟨areaIndex (2,4,5),false,(436947/500000)⟩, ⟨areaIndex (2,4,9),true,(159379/1000000)⟩, ⟨areaIndex (0,2,9),true,(159251/1000000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,8), 7,0,4, true⟩,[3, 166, 2, 176, 203, 194, 193],⟨areaIndex (0,4,7),true,(285379/1000000)⟩⟩, .regular ⟨.polynomial 18,[199, 195, 8],⟨areaIndex (0,3,4),true,(11663/40000)⟩⟩,
   .regular ⟨.polynomial 20,[178, 4, 168],⟨areaIndex (2,8,9),true,(61357/200000)⟩⟩, .regular ⟨.polynomial 21,[20, 3, 186, 182, 12],⟨areaIndex (2,3,7),true,(96897/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[2, 182, 198, 21, 168],⟨areaIndex (3,4,8),true,(5279/50000)⟩⟩, .regular ⟨.polynomial 26,[208, 177, 3, 15, 167],⟨areaIndex (2,3,4),true,(126131/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[209, 173, 202, 182, 208, 174, 15],⟨areaIndex (0,7,8),true,(93649/1000000)⟩⟩, .regular ⟨.polynomial 9,[210, 173, 185, 198, 201, 9, 161],⟨areaIndex (4,7,9),true,(9981/50000)⟩⟩,
   .regular ⟨.polynomial 29,[172, 6, 145],⟨areaIndex (0,2,3),false,(448001/500000)⟩⟩, .regular ⟨.polynomial 11,[207, 203, 4],⟨areaIndex (0,3,4),true,(14579/50000)⟩⟩,
   .regular ⟨.polynomial 28,[3, 201, 176],⟨areaIndex (0,8,9),true,(279649/1000000)⟩⟩, .support 14 ⟨areaIndex (2,8,9), areaIndex (0,8,9), areaIndex (0,2,9), (1023/1000)⟩ [8, 19] ⟨areaIndex (0,2,9),true,(19907/125000)⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(19907/125000)⟩, ⟨areaIndex (0,8,9),true,(279649/1000000)⟩, ⟨areaIndex (0,3,4),true,(14579/50000)⟩,
   ⟨areaIndex (0,2,3),false,(448001/500000)⟩, ⟨areaIndex (4,7,9),true,(9981/50000)⟩, ⟨areaIndex (0,7,8),true,(93649/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(126131/1000000)⟩, ⟨areaIndex (3,4,8),true,(5279/50000)⟩, ⟨areaIndex (2,3,7),true,(96897/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(61357/200000)⟩, ⟨areaIndex (0,3,4),true,(11663/40000)⟩, ⟨areaIndex (0,4,7),true,(285379/1000000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.support 15 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [9, 16] ⟨areaIndex (2,4,9),true,(159393/1000000)⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,3,4, false⟩,[177, 191, 207, 18, 3, 7],⟨areaIndex (3,4,8),true,(6599/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,4,9, true⟩,[178, 192, 208, 19, 207, 1],⟨areaIndex (4,8,9),true,(4729/20000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,0,2, false⟩,[177, 0, 4, 209, 218, 3],⟨areaIndex (0,2,8),true,(118667/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,2,3, true⟩,[178, 1, 5, 210, 7, 153, 197],⟨areaIndex (2,3,8),false,(151009/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,2,4, true⟩,[179, 2, 6, 211, 181, 4],⟨areaIndex (2,4,8),false,(122869/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[19, 187, 203, 205, 206, 199, 15],⟨areaIndex (2,7,9),true,(60393/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[2, 188, 195, 15, 221, 219, 211],⟨areaIndex (0,5,7),true,(121637/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[218, 214, 6],⟨areaIndex (0,3,4),true,(4556/15625)⟩⟩, .regular ⟨.polynomial 20,[197, 2, 187],⟨areaIndex (2,8,9),true,(153393/500000)⟩⟩,
   .regular ⟨.polynomial 26,[225, 194, 1, 9, 184],⟨areaIndex (2,3,4),true,(126137/1000000)⟩⟩, .support 14 ⟨areaIndex (2,8,9), areaIndex (0,8,9), areaIndex (0,2,9), (1023/1000)⟩ [1, 31] ⟨areaIndex (0,2,9),true,(159257/1000000)⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(159257/1000000)⟩, ⟨areaIndex (2,3,4),true,(126137/1000000)⟩, ⟨areaIndex (2,8,9),true,(153393/500000)⟩,
   ⟨areaIndex (0,3,4),true,(4556/15625)⟩, ⟨areaIndex (0,5,7),true,(121637/1000000)⟩, ⟨areaIndex (2,7,9),true,(60393/500000)⟩,
   ⟨areaIndex (2,4,8),false,(122869/250000)⟩, ⟨areaIndex (2,3,8),false,(151009/250000)⟩, ⟨areaIndex (0,2,8),true,(118667/500000)⟩,
   ⟨areaIndex (4,8,9),true,(4729/20000)⟩, ⟨areaIndex (3,4,8),true,(6599/62500)⟩, ⟨areaIndex (2,4,9),true,(159393/1000000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.support 15 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [2, 6] ⟨areaIndex (2,4,9),true,(159397/1000000)⟩, .regular ⟨.polynomial 17,[2],⟨areaIndex (2,4,5),false,(873863/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,4,9, true⟩,[190, 204, 220, 10, 219, 1],⟨areaIndex (4,8,9),true,(236451/1000000)⟩⟩, .regular ⟨.polynomial 30,[231, 2, 230, 215, 190],⟨areaIndex (1,2,4),true,(2859/25000)⟩⟩,
   .regular ⟨.polynomial 27,[231, 195, 224, 204, 230, 196, 2],⟨areaIndex (0,7,8),true,(93653/1000000)⟩⟩, .regular ⟨.polynomial 28,[0, 220, 195],⟨areaIndex (0,8,9),true,(279653/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[192, 22, 221, 29, 234, 2, 218],⟨areaIndex (1,2,7),true,(95257/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,0,2, false⟩,[193, 4, 1, 225, 234, 7],⟨areaIndex (0,2,8),true,(118669/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(118669/500000)⟩, ⟨areaIndex (1,2,7),true,(95257/1000000)⟩, ⟨areaIndex (0,8,9),true,(279653/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(93653/1000000)⟩, ⟨areaIndex (1,2,4),true,(2859/25000)⟩, ⟨areaIndex (4,8,9),true,(236451/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(873863/1000000)⟩, ⟨areaIndex (2,4,9),true,(159397/1000000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(118669/500000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,9),true,(60187/200000)⟩, ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,5,7),true,(121637/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,8,9),true,(279653/1000000)⟩, ⟨areaIndex (1,2,7),true,(95257/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(279/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩]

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
  have hsub : exported.all (state15.contains) = true := by decide +kernel
  intro e he
  exact hb16 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmpppmStage0
