module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay


/-! The scalar stage CS_FH/rmpmppmm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmppmmStage0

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
   Bracket.fact (1,3,7) true, Bracket.fact (2,4,7) true, Bracket.fact (3,5,8) false,
   Bracket.fact (0,7,9) false, Bracket.fact (0,4,7) false, Bracket.fact (1,7,9) false,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (3,5,7) true,
   Bracket.fact (0,8,9) false, Bracket.fact (5,8,9) false, Bracket.fact (2,4,8) true]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(422535856427/500000000000)⟩, ⟨areaIndex (3,4,5),false,(116807/200000)⟩, ⟨areaIndex (2,4,9),false,(71171/125000)⟩,
   ⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (1,3,4),false,(151828516159/200000000000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩,
   ⟨areaIndex (0,2,9),false,(347/500)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (0,2,3),false,(179868435341/200000000000)⟩,
   ⟨areaIndex (0,1,3),false,(176095620581/200000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(279/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(279/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,8),true,(279/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(83193/200000)⟩,
   ⟨areaIndex (2,3,4),true,(118423/1000000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (0,8,9),true,(279/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩,
   ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(279/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,5),true,(93/1000)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩,
   ⟨areaIndex (0,2,4),true,(347/500)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (422535856427/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (116807/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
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
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (151828516159/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (179868435341/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (83193/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,4,9) 8

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .fan (2,4,5) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨0,2,4,8,9⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨4,0,2,5,8⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨4,0,2,8,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨5,2,3,4,8⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨8,2,3,4,5⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .six 2 4 0 3 5 8

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .six 2 7 0 4 8 9

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .affine (0,2,4,8)

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .affine (0,3,4,8)

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .affine (0,4,8,9)

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .affine (3,4,5,8)

def clause12 : Clause := [(relation12.index facts true).getD []]

def terms13 : SignedPoly := [((1),[(2,8,9),(0,8,9)]), ((1023/1000),[(2,8,9)]), ((1023/1000),[(0,2,9)])]

def clause13 : Clause := [(terms13.index facts).getD []]

theorem clause13_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause13).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms13 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 9) (b := 2) (c := 1) (d := 0) (e := 8) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms13,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms14 : SignedPoly := [((-1),[(2,8,9),(2,4,8)]), ((1023/1000),[(2,8,9)]), ((-1023/1000),[(2,4,9)])]

def clause14 : Clause := [(terms14.index facts).getD []]

theorem clause14_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause14).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms14 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 2) (b := 9) (c := 3) (d := 4) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms14,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms15 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause15 : Clause := [(terms15.index facts).getD []]

theorem clause15_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause15).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms15 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms15,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms16 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause16 : Clause := [(terms16.index facts).getD []]

theorem clause16_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause16).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms16 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms16,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms17 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,4)]), ((-1),[(0,7,8)]), ((-1),[(2,7,8)])]

def clause17 : Clause := [(terms17.index facts).getD []]

theorem clause17_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause17).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms17 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 0 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms17,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms18 : SignedPoly := [((-10137/20000),[]), ((1),[(2,4,5)]), ((-1),[(2,7,8)]), ((-1),[(5,7,8)])]

def clause18 : Clause := [(terms18.index facts).getD []]

theorem clause18_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause18).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms18 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 5 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms18,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation19 : Relation := .fan (0,3,4) 8

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .fan (0,3,9) 7

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .fan (0,4,7) 8

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .fan (0,8,9) 7

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .fan (2,8,9) 7

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .fan (3,4,5) 8

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .plucker ⟨2,0,3,4,5⟩

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .plucker ⟨4,2,3,5,9⟩

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .plucker ⟨5,0,2,3,8⟩

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .six 2 7 0 3 4 9

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .plucker ⟨4,0,2,3,8⟩

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .plucker ⟨4,0,2,3,9⟩

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .six 2 4 0 3 5 7

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .six 3 5 2 4 7 8

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .affine (0,4,7,8)

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .affine (2,4,7,8)

def clause34 : Clause := [(relation34.index facts false).getD []]

def terms35 : SignedPoly := [((-10137/20000),[]), ((-1),[(0,4,9)]), ((1),[(4,7,8)]), ((1),[(7,8,9)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 0 9 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation36 : Relation := .affine (0,2,3,4)

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .six 3 7 0 2 4 5

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .plucker ⟨2,0,1,4,9⟩

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .six 7 9 0 2 4 8

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .affine (4,5,7,8)

def clause40 : Clause := [(relation40.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   clause13_holds S hs,
   clause14_holds S hs,
   clause15_holds S hs,
   clause16_holds S hs,
   clause17_holds S hs,
   clause18_holds S hs,
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   clause35_holds S hs,
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[5, 37, 32],⟨areaIndex (4,8,9),false,(508137/1000000)⟩⟩, .regular ⟨.polynomial 1,[4, 21, 13],⟨areaIndex (2,5,8),false,(509577/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[47, 34, 45, 39, 7],⟨areaIndex (0,2,8),true,(114911/500000)⟩⟩, .regular ⟨.polynomial 3,[42, 23, 40, 25, 10],⟨areaIndex (4,5,8),true,(25661/250000)⟩⟩,
   .regular ⟨.polynomial 4,[41, 23, 40, 24, 11],⟨areaIndex (4,8,9),true,(114723/500000)⟩⟩, .regular ⟨.polynomial 5,[31, 1, 27, 19, 6],⟨areaIndex (2,5,8),true,(2869/15625)⟩⟩,
   .regular ⟨.polynomial 6,[30, 2, 26, 20, 4],⟨areaIndex (3,4,8),true,(107117/1000000)⟩⟩, .regular ⟨.polynomial 7,[49, 27, 21, 52, 41, 34, 10],⟨areaIndex (0,3,8),true,(115137/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[45, 25, 40, 29, 44, 26, 7],⟨areaIndex (0,2,7),true,(1951/10000)⟩⟩, .regular ⟨.polynomial 9,[16, 6, 46],⟨areaIndex (2,4,8),false,(111751/200000)⟩⟩,
   .regular ⟨.polynomial 10,[2, 47, 3],⟨areaIndex (0,3,4),true,(157627/500000)⟩⟩, .regular ⟨.polynomial 11,[48, 16, 6],⟨areaIndex (0,8,9),false,(557691/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,8,9),false,(557691/1000000)⟩, ⟨areaIndex (0,3,4),true,(157627/500000)⟩, ⟨areaIndex (2,4,8),false,(111751/200000)⟩,
   ⟨areaIndex (0,2,7),true,(1951/10000)⟩, ⟨areaIndex (0,3,8),true,(115137/1000000)⟩, ⟨areaIndex (3,4,8),true,(107117/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(2869/15625)⟩, ⟨areaIndex (4,8,9),true,(114723/500000)⟩, ⟨areaIndex (4,5,8),true,(25661/250000)⟩,
   ⟨areaIndex (0,2,8),true,(114911/500000)⟩, ⟨areaIndex (2,5,8),false,(509577/1000000)⟩, ⟨areaIndex (4,8,9),false,(508137/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[5, 26, 8],⟨areaIndex (3,4,5),true,(302761/1000000)⟩⟩, .support 13 ⟨areaIndex (2,8,9), areaIndex (0,8,9), areaIndex (0,2,9), (1023/1000)⟩ [29, 1] ⟨areaIndex (0,2,9),true,(63451/500000)⟩,
   .support 14 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [30, 4] ⟨areaIndex (2,4,9),true,(31653/250000)⟩, .regular ⟨.polynomial 15,[2],⟨areaIndex (2,3,5),false,(697239/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[38],⟨areaIndex (2,3,4),false,(153/500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[25, 42, 58, 8, 51, 11, 31],⟨areaIndex (5,7,8),true,(10237/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[25, 39, 56, 9, 58, 41, 33],⟨areaIndex (3,7,9),true,(112621/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,0,9, true⟩,[26, 39, 56, 16, 5, 24],⟨areaIndex (0,8,9),false,(247679/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,2,5, false⟩,[27, 40, 57, 17, 64, 23],⟨areaIndex (2,5,8),false,(96029/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,3,4, false⟩,[28, 41, 58, 18, 10, 48],⟨areaIndex (3,4,8),true,(112263/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,4,9, true⟩,[29, 42, 59, 19, 58, 7],⟨areaIndex (4,8,9),true,(7281/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,3, true⟩,[28, 0, 55, 60, 32, 27, 52],⟨areaIndex (1,3,8),false,(739153/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,3,8),false,(739153/1000000)⟩, ⟨areaIndex (4,8,9),true,(7281/31250)⟩, ⟨areaIndex (3,4,8),true,(112263/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(96029/200000)⟩, ⟨areaIndex (0,8,9),false,(247679/500000)⟩, ⟨areaIndex (3,7,9),true,(112621/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(10237/100000)⟩, ⟨areaIndex (2,3,4),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(697239/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(31653/250000)⟩, ⟨areaIndex (0,2,9),true,(63451/500000)⟩, ⟨areaIndex (3,4,5),true,(302761/1000000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,4), 8,2,4, true⟩,[29, 1, 56, 61, 31, 9],⟨areaIndex (2,4,8),false,(49559/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,2,9, true⟩,[30, 2, 57, 62, 31, 27],⟨areaIndex (2,8,9),false,(581161/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[2, 39, 54, 56, 57, 49, 42],⟨areaIndex (2,7,9),true,(58201/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,4, true⟩,[1, 37, 0, 45, 72, 64, 63],⟨areaIndex (0,4,7),true,(285349/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[29, 24, 42, 6, 69, 0, 63],⟨areaIndex (0,7,8),true,(123629/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[30, 25, 43, 7, 12, 13],⟨areaIndex (2,3,8),false,(1281/2500)⟩⟩,
   .regular ⟨.polynomial 17,[1, 48],⟨areaIndex (0,2,4),true,(723479/1000000)⟩⟩, .regular ⟨.polynomial 18,[49, 13],⟨areaIndex (2,4,5),true,(35111/50000)⟩⟩,
   .regular ⟨.polynomial 19,[24, 69, 10],⟨areaIndex (0,3,4),true,(801/2500)⟩⟩, .regular ⟨.polynomial 20,[74, 66, 14],⟨areaIndex (0,3,9),true,(298621/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[71, 5, 45],⟨areaIndex (0,4,7),true,(309629/1000000)⟩⟩, .regular ⟨.polynomial 22,[6, 68, 45],⟨areaIndex (0,8,9),true,(309629/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(309629/1000000)⟩, ⟨areaIndex (0,4,7),true,(309629/1000000)⟩, ⟨areaIndex (0,3,9),true,(298621/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(801/2500)⟩, ⟨areaIndex (2,4,5),true,(35111/50000)⟩, ⟨areaIndex (0,2,4),true,(723479/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(1281/2500)⟩, ⟨areaIndex (0,7,8),true,(123629/1000000)⟩, ⟨areaIndex (0,4,7),true,(285349/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(58201/500000)⟩, ⟨areaIndex (2,8,9),false,(581161/1000000)⟩, ⟨areaIndex (2,4,8),false,(49559/100000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 23,[54, 9, 46],⟨areaIndex (2,8,9),true,(151201/500000)⟩⟩, .regular ⟨.polynomial 24,[15, 51, 33],⟨areaIndex (3,4,5),true,(307907/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[7, 2, 24, 75, 43],⟨areaIndex (0,2,8),true,(133963/500000)⟩⟩, .regular ⟨.polynomial 25,[46, 23, 83, 66, 7],⟨areaIndex (0,2,3),false,(859641/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[79, 60, 77, 8, 47],⟨areaIndex (4,5,8),true,(103511/1000000)⟩⟩, .regular ⟨.polynomial 26,[9, 56, 26, 3, 41],⟨areaIndex (2,3,4),true,(123411/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[86, 56, 76, 68, 21],⟨areaIndex (0,3,5),true,(49291/500000)⟩⟩, .regular ⟨.polynomial 5,[69, 2, 11, 57, 44],⟨areaIndex (2,5,8),true,(92771/500000)⟩⟩,
   .regular ⟨.polynomial 6,[68, 3, 64, 58, 23],⟨areaIndex (3,4,8),true,(114187/1000000)⟩⟩, .regular ⟨.polynomial 7,[2, 65, 59, 14, 79, 3, 48],⟨areaIndex (0,3,8),true,(120539/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[13, 19, 61, 37, 12, 67, 51],⟨areaIndex (2,3,7),true,(94543/1000000)⟩⟩, .regular ⟨.polynomial 8,[84, 20, 11, 68, 83, 65, 46],⟨areaIndex (0,2,7),true,(204989/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(204989/1000000)⟩, ⟨areaIndex (2,3,7),true,(94543/1000000)⟩, ⟨areaIndex (0,3,8),true,(120539/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(114187/1000000)⟩, ⟨areaIndex (2,5,8),true,(92771/500000)⟩, ⟨areaIndex (0,3,5),true,(49291/500000)⟩,
   ⟨areaIndex (2,3,4),true,(123411/1000000)⟩, ⟨areaIndex (4,5,8),true,(103511/1000000)⟩, ⟨areaIndex (0,2,3),false,(859641/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(133963/500000)⟩, ⟨areaIndex (3,4,5),true,(307907/1000000)⟩, ⟨areaIndex (2,8,9),true,(151201/500000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 10,[2, 85, 3],⟨areaIndex (0,3,4),true,(163863/500000)⟩⟩, .regular ⟨.polynomial 11,[86, 54, 13],⟨areaIndex (4,8,9),false,(119377/250000)⟩⟩,
   .regular ⟨.polynomial 12,[5, 64, 9],⟨areaIndex (3,4,5),true,(155349/500000)⟩⟩, .support 13 ⟨areaIndex (2,8,9), areaIndex (0,8,9), areaIndex (0,2,9), (1023/1000)⟩ [14, 31] ⟨areaIndex (0,2,9),true,(38993/250000)⟩,
   .support 14 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [15, 27] ⟨areaIndex (2,4,9),true,(2436/15625)⟩, .regular ⟨.polynomial 15,[2],⟨areaIndex (2,3,5),false,(344651/500000)⟩⟩,
   .regular ⟨.polynomial 16,[12],⟨areaIndex (2,4,5),false,(876589/1000000)⟩⟩, .regular ⟨.polynomial 16,[23],⟨areaIndex (2,3,4),false,(14889/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[16, 9, 97, 8, 90, 12, 70],⟨areaIndex (5,7,8),true,(103011/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[64, 78, 22, 9, 23, 80, 72],⟨areaIndex (3,7,9),true,(114691/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,0,9, true⟩,[65, 78, 95, 19, 6, 63],⟨areaIndex (0,8,9),false,(492291/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,2,5, false⟩,[66, 79, 96, 20, 103, 4],⟨areaIndex (2,5,8),false,(238631/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(238631/500000)⟩, ⟨areaIndex (0,8,9),false,(492291/1000000)⟩, ⟨areaIndex (3,7,9),true,(114691/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(103011/1000000)⟩, ⟨areaIndex (2,3,4),false,(14889/50000)⟩, ⟨areaIndex (2,4,5),false,(876589/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(344651/500000)⟩, ⟨areaIndex (2,4,9),true,(2436/15625)⟩, ⟨areaIndex (0,2,9),true,(38993/250000)⟩,
   ⟨areaIndex (3,4,5),true,(155349/500000)⟩, ⟨areaIndex (4,8,9),false,(119377/250000)⟩, ⟨areaIndex (0,3,4),true,(163863/500000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,4), 8,3,4, false⟩,[67, 80, 97, 21, 11, 18],⟨areaIndex (3,4,8),true,(116737/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,4,9, true⟩,[68, 81, 98, 22, 97, 8],⟨areaIndex (4,8,9),true,(118041/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,1,3, true⟩,[67, 0, 26, 99, 71, 66, 91],⟨areaIndex (1,3,8),false,(73493/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,2,4, true⟩,[68, 1, 27, 100, 70, 10],⟨areaIndex (2,4,8),false,(57727/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[1, 77, 92, 94, 95, 87, 27],⟨areaIndex (2,7,9),true,(59749/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[35, 78, 83, 18, 109, 22, 99],⟨areaIndex (0,5,7),true,(94013/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[67, 25, 80, 5, 107, 31, 0],⟨areaIndex (0,7,8),true,(127697/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[68, 26, 81, 6, 11, 13],⟨areaIndex (2,3,8),false,(50479/100000)⟩⟩,
   .regular ⟨.polynomial 17,[1, 86],⟨areaIndex (0,2,4),true,(727547/1000000)⟩⟩, .regular ⟨.polynomial 18,[87, 12],⟨areaIndex (2,4,5),true,(702861/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[24, 107, 9],⟨areaIndex (0,3,4),true,(82569/250000)⟩⟩, .regular ⟨.polynomial 20,[112, 104, 13],⟨areaIndex (0,3,9),true,(300691/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(300691/1000000)⟩, ⟨areaIndex (0,3,4),true,(82569/250000)⟩, ⟨areaIndex (2,4,5),true,(702861/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(727547/1000000)⟩, ⟨areaIndex (2,3,8),false,(50479/100000)⟩, ⟨areaIndex (0,7,8),true,(127697/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(94013/1000000)⟩, ⟨areaIndex (2,7,9),true,(59749/500000)⟩, ⟨areaIndex (2,4,8),false,(57727/125000)⟩,
   ⟨areaIndex (1,3,8),false,(73493/100000)⟩, ⟨areaIndex (4,8,9),true,(118041/500000)⟩, ⟨areaIndex (3,4,8),true,(116737/1000000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 22,[5, 105, 82],⟨areaIndex (0,8,9),true,(313697/1000000)⟩⟩, .regular ⟨.polynomial 23,[91, 8, 83],⟨areaIndex (2,8,9),true,(152749/500000)⟩⟩,
   .regular ⟨.polynomial 24,[13, 88, 33],⟨areaIndex (3,4,5),true,(9789/31250)⟩⟩, .regular ⟨.polynomial 2,[6, 2, 23, 112, 80],⟨areaIndex (0,2,8),true,(275791/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[83, 22, 120, 34, 6],⟨areaIndex (0,2,3),false,(424121/500000)⟩⟩, .regular ⟨.polynomial 29,[6, 97, 114, 35, 84],⟨areaIndex (3,4,8),true,(14693/125000)⟩⟩,
   .regular ⟨.polynomial 30,[9, 93, 7, 25, 83],⟨areaIndex (2,3,4),true,(6769/50000)⟩⟩, .regular ⟨.polynomial 3,[118, 99, 116, 9, 86],⟨areaIndex (4,5,8),true,(103579/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[124, 94, 114, 106, 20],⟨areaIndex (0,3,5),true,(99177/1000000)⟩⟩, .regular ⟨.polynomial 5,[107, 1, 11, 95, 82],⟨areaIndex (2,5,8),true,(185693/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[1, 103, 16, 3, 123, 12, 89],⟨areaIndex (3,5,7),true,(49523/500000)⟩⟩, .regular ⟨.polynomial 7,[2, 103, 97, 14, 117, 4, 28],⟨areaIndex (0,3,8),true,(30779/250000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(30779/250000)⟩, ⟨areaIndex (3,5,7),true,(49523/500000)⟩, ⟨areaIndex (2,5,8),true,(185693/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(99177/1000000)⟩, ⟨areaIndex (4,5,8),true,(103579/1000000)⟩, ⟨areaIndex (2,3,4),true,(6769/50000)⟩,
   ⟨areaIndex (3,4,8),true,(14693/125000)⟩, ⟨areaIndex (0,2,3),false,(424121/500000)⟩, ⟨areaIndex (0,2,8),true,(275791/1000000)⟩,
   ⟨areaIndex (3,4,5),true,(9789/31250)⟩, ⟨areaIndex (2,8,9),true,(152749/500000)⟩, ⟨areaIndex (0,8,9),true,(313697/1000000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 28,[13, 19, 99, 36, 12, 105, 89],⟨areaIndex (2,3,7),true,(3931/40000)⟩⟩, .regular ⟨.polynomial 8,[122, 20, 12, 106, 121, 103, 35],⟨areaIndex (0,2,7),true,(219533/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[107, 100, 104, 11, 106, 3, 32],⟨areaIndex (4,7,8),true,(949/10000)⟩⟩, .regular ⟨.polynomial 10,[3, 124, 9],⟨areaIndex (0,3,4),true,(16683/50000)⟩⟩,
   .regular ⟨.polynomial 33,[125, 21, 1],⟨areaIndex (0,4,7),true,(315597/1000000)⟩⟩, .regular ⟨.polynomial 11,[126, 94, 16],⟨areaIndex (4,8,9),false,(2959/6250)⟩⟩,
   .regular ⟨.polynomial 34,[111, 108, 3],⟨areaIndex (2,4,8),true,(2809/10000)⟩⟩, .regular ⟨.polynomial 12,[13, 105, 11],⟨areaIndex (3,4,5),true,(314123/1000000)⟩⟩,
   .support 13 ⟨areaIndex (2,8,9), areaIndex (0,8,9), areaIndex (0,2,9), (1023/1000)⟩ [18, 33] ⟨areaIndex (0,2,9),true,(31697/200000)⟩, .support 14 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [19, 29] ⟨areaIndex (2,4,9),true,(83793/500000)⟩,
   .regular ⟨.polynomial 15,[2],⟨areaIndex (2,3,5),false,(685877/1000000)⟩⟩, .regular ⟨.polynomial 16,[16],⟨areaIndex (2,4,5),false,(43231/50000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(43231/50000)⟩, ⟨areaIndex (2,3,5),false,(685877/1000000)⟩, ⟨areaIndex (2,4,9),true,(83793/500000)⟩,
   ⟨areaIndex (0,2,9),true,(31697/200000)⟩, ⟨areaIndex (3,4,5),true,(314123/1000000)⟩, ⟨areaIndex (2,4,8),true,(2809/10000)⟩,
   ⟨areaIndex (4,8,9),false,(2959/6250)⟩, ⟨areaIndex (0,4,7),true,(315597/1000000)⟩, ⟨areaIndex (0,3,4),true,(16683/50000)⟩,
   ⟨areaIndex (4,7,8),true,(949/10000)⟩, ⟨areaIndex (0,2,7),true,(219533/1000000)⟩, ⟨areaIndex (2,3,7),true,(3931/40000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 16,[26],⟨areaIndex (2,3,4),false,(297139/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[20, 12, 138, 11, 131, 15, 111],⟨areaIndex (5,7,8),true,(51581/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[105, 119, 9, 12, 26, 121, 113],⟨areaIndex (3,7,9),true,(114909/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,0,9, true⟩,[106, 8, 136, 23, 6, 104],⟨areaIndex (0,8,9),false,(490129/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,2,5, false⟩,[107, 9, 137, 24, 144, 4],⟨areaIndex (2,5,8),false,(468279/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,3,4, false⟩,[108, 10, 138, 25, 13, 22],⟨areaIndex (3,4,8),true,(30149/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,4,5, false⟩,[109, 11, 139, 26, 141, 32],⟨areaIndex (4,5,8),true,(103779/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,4,9, true⟩,[110, 12, 140, 27, 139, 9],⟨areaIndex (4,8,9),true,(23881/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,1,3, true⟩,[109, 0, 31, 141, 113, 108, 133],⟨areaIndex (1,3,8),false,(734369/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,2,4, true⟩,[110, 1, 32, 142, 112, 11],⟨areaIndex (2,4,8),false,(456507/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[1, 119, 134, 136, 137, 129, 32],⟨areaIndex (2,7,9),true,(11991/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[39, 120, 125, 22, 151, 26, 141],⟨areaIndex (0,5,7),true,(47069/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(47069/500000)⟩, ⟨areaIndex (2,7,9),true,(11991/100000)⟩, ⟨areaIndex (2,4,8),false,(456507/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(734369/1000000)⟩, ⟨areaIndex (4,8,9),true,(23881/100000)⟩, ⟨areaIndex (4,5,8),true,(103779/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(30149/250000)⟩, ⟨areaIndex (2,5,8),false,(468279/1000000)⟩, ⟨areaIndex (0,8,9),false,(490129/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(114909/1000000)⟩, ⟨areaIndex (5,7,8),true,(51581/500000)⟩, ⟨areaIndex (2,3,4),false,(297139/1000000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[109, 5, 122, 6, 149, 19, 0],⟨areaIndex (0,7,8),true,(3217/25000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[110, 6, 123, 7, 12, 14],⟨areaIndex (2,3,8),false,(5021/10000)⟩⟩,
   .regular ⟨.polynomial 17,[1, 128],⟨areaIndex (0,2,4),true,(72853/100000)⟩⟩, .regular ⟨.polynomial 35,[24, 121],⟨areaIndex (0,4,9),true,(2779/4000)⟩⟩,
   .regular ⟨.polynomial 18,[130, 14],⟨areaIndex (2,4,5),true,(175753/250000)⟩⟩, .regular ⟨.polynomial 19,[29, 150, 11],⟨areaIndex (0,3,4),true,(42089/125000)⟩⟩,
   .regular ⟨.polynomial 20,[155, 147, 15],⟨areaIndex (0,3,9),true,(300909/1000000)⟩⟩, .regular ⟨.polynomial 22,[6, 148, 125],⟨areaIndex (0,8,9),true,(7867/25000)⟩⟩,
   .regular ⟨.polynomial 23,[134, 9, 126],⟨areaIndex (2,8,9),true,(30591/100000)⟩⟩, .regular ⟨.polynomial 24,[15, 131, 14],⟨areaIndex (3,4,5),true,(2539/8000)⟩⟩,
   .regular ⟨.polynomial 2,[7, 2, 25, 155, 123],⟨areaIndex (0,2,8),true,(277221/1000000)⟩⟩, .regular ⟨.polynomial 29,[5, 28, 156, 40, 126],⟨areaIndex (3,4,8),true,(121569/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(121569/1000000)⟩, ⟨areaIndex (0,2,8),true,(277221/1000000)⟩, ⟨areaIndex (3,4,5),true,(2539/8000)⟩,
   ⟨areaIndex (2,8,9),true,(30591/100000)⟩, ⟨areaIndex (0,8,9),true,(7867/25000)⟩, ⟨areaIndex (0,3,9),true,(300909/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(42089/125000)⟩, ⟨areaIndex (2,4,5),true,(175753/250000)⟩, ⟨areaIndex (0,4,9),true,(2779/4000)⟩,
   ⟨areaIndex (0,2,4),true,(72853/100000)⟩, ⟨areaIndex (2,3,8),false,(5021/10000)⟩, ⟨areaIndex (0,7,8),true,(3217/25000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 30,[9, 135, 6, 26, 125],⟨areaIndex (2,3,4),true,(141093/1000000)⟩⟩, .regular ⟨.polynomial 3,[160, 30, 158, 8, 128],⟨areaIndex (4,5,8),true,(20759/200000)⟩⟩,
   .regular ⟨.polynomial 27,[166, 136, 156, 148, 21],⟨areaIndex (0,3,5),true,(2527/25000)⟩⟩, .regular ⟨.polynomial 5,[149, 1, 10, 137, 124],⟨areaIndex (2,5,8),true,(185871/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[1, 145, 16, 3, 165, 11, 131],⟨areaIndex (3,5,7),true,(24973/250000)⟩⟩, .regular ⟨.polynomial 7,[2, 34, 139, 14, 159, 4, 29],⟨areaIndex (0,3,8),true,(126377/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[12, 19, 141, 40, 11, 147, 131],⟨areaIndex (2,3,7),true,(50433/500000)⟩⟩, .regular ⟨.polynomial 8,[164, 20, 11, 148, 15, 145, 37],⟨areaIndex (0,2,7),true,(221841/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[149, 142, 146, 10, 37, 3, 33],⟨areaIndex (4,7,8),true,(48277/500000)⟩⟩, .regular ⟨.polynomial 36,[136, 15, 32],⟨areaIndex (0,2,3),false,(210501/250000)⟩⟩,
   .regular ⟨.polynomial 10,[4, 167, 10],⟨areaIndex (0,3,4),true,(170473/500000)⟩⟩, .regular ⟨.polynomial 33,[168, 22, 2],⟨areaIndex (0,4,7),true,(159117/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(159117/500000)⟩, ⟨areaIndex (0,3,4),true,(170473/500000)⟩, ⟨areaIndex (0,2,3),false,(210501/250000)⟩,
   ⟨areaIndex (4,7,8),true,(48277/500000)⟩, ⟨areaIndex (0,2,7),true,(221841/1000000)⟩, ⟨areaIndex (2,3,7),true,(50433/500000)⟩,
   ⟨areaIndex (0,3,8),true,(126377/1000000)⟩, ⟨areaIndex (3,5,7),true,(24973/250000)⟩, ⟨areaIndex (2,5,8),true,(185871/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(2527/25000)⟩, ⟨areaIndex (4,5,8),true,(20759/200000)⟩, ⟨areaIndex (2,3,4),true,(141093/1000000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 11,[169, 137, 16],⟨areaIndex (4,8,9),false,(472457/1000000)⟩⟩, .regular ⟨.polynomial 34,[154, 151, 4],⟨areaIndex (2,4,8),true,(141277/500000)⟩⟩,
   .regular ⟨.polynomial 12,[14, 148, 12],⟨areaIndex (3,4,5),true,(79591/250000)⟩⟩, .support 13 ⟨areaIndex (2,8,9), areaIndex (0,8,9), areaIndex (0,2,9), (1023/1000)⟩ [18, 35] ⟨areaIndex (0,2,9),true,(31869/200000)⟩,
   .support 14 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [19, 30] ⟨areaIndex (2,4,9),true,(169399/1000000)⟩, .regular ⟨.polynomial 15,[2],⟨areaIndex (2,3,5),false,(170409/250000)⟩⟩,
   .regular ⟨.polynomial 16,[17],⟨areaIndex (2,4,5),false,(858907/1000000)⟩⟩, .regular ⟨.polynomial 16,[26],⟨areaIndex (2,3,4),false,(74247/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[10, 13, 181, 12, 174, 16, 154],⟨areaIndex (5,7,8),true,(103257/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[148, 162, 9, 13, 26, 164, 156],⟨areaIndex (3,7,9),true,(28733/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,0,9, true⟩,[149, 8, 179, 23, 6, 147],⟨areaIndex (0,8,9),false,(488387/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,2,5, false⟩,[150, 9, 180, 24, 187, 4],⟨areaIndex (2,5,8),false,(115801/250000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(115801/250000)⟩, ⟨areaIndex (0,8,9),false,(488387/1000000)⟩, ⟨areaIndex (3,7,9),true,(28733/250000)⟩,
   ⟨areaIndex (5,7,8),true,(103257/1000000)⟩, ⟨areaIndex (2,3,4),false,(74247/250000)⟩, ⟨areaIndex (2,4,5),false,(858907/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(170409/250000)⟩, ⟨areaIndex (2,4,9),true,(169399/1000000)⟩, ⟨areaIndex (0,2,9),true,(31869/200000)⟩,
   ⟨areaIndex (3,4,5),true,(79591/250000)⟩, ⟨areaIndex (2,4,8),true,(141277/500000)⟩, ⟨areaIndex (4,8,9),false,(472457/1000000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,4), 8,3,4, false⟩,[151, 10, 181, 25, 13, 23],⟨areaIndex (3,4,8),true,(388/3125)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,4,5, false⟩,[152, 11, 182, 26, 184, 32],⟨areaIndex (4,5,8),true,(10397/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,4,9, true⟩,[153, 12, 183, 27, 34, 9],⟨areaIndex (4,8,9),true,(7517/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,3, true⟩,[152, 0, 31, 184, 156, 151, 176],⟨areaIndex (1,3,8),false,(367117/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,2,4, true⟩,[153, 1, 32, 185, 155, 11],⟨areaIndex (2,4,8),false,(455331/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[1, 162, 177, 179, 180, 172, 32],⟨areaIndex (2,7,9),true,(119967/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[40, 163, 168, 23, 194, 27, 184],⟨areaIndex (0,5,7),true,(2953/31250)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[152, 5, 165, 6, 192, 19, 0],⟨areaIndex (0,7,8),true,(129183/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[153, 6, 166, 7, 12, 14],⟨areaIndex (2,3,8),false,(499041/1000000)⟩⟩, .regular ⟨.polynomial 17,[1, 171],⟨areaIndex (0,2,4),true,(729033/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[25, 164],⟨areaIndex (0,4,9),true,(174101/250000)⟩⟩, .regular ⟨.polynomial 18,[173, 14],⟨areaIndex (2,4,5),true,(703107/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(703107/1000000)⟩, ⟨areaIndex (0,4,9),true,(174101/250000)⟩, ⟨areaIndex (0,2,4),true,(729033/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(499041/1000000)⟩, ⟨areaIndex (0,7,8),true,(129183/1000000)⟩, ⟨areaIndex (0,5,7),true,(2953/31250)⟩,
   ⟨areaIndex (2,7,9),true,(119967/1000000)⟩, ⟨areaIndex (2,4,8),false,(455331/1000000)⟩, ⟨areaIndex (1,3,8),false,(367117/500000)⟩,
   ⟨areaIndex (4,8,9),true,(7517/31250)⟩, ⟨areaIndex (4,5,8),true,(10397/100000)⟩, ⟨areaIndex (3,4,8),true,(388/3125)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 19,[30, 193, 11],⟨areaIndex (0,3,4),true,(343537/1000000)⟩⟩, .regular ⟨.polynomial 20,[198, 190, 15],⟨areaIndex (0,3,9),true,(75233/250000)⟩⟩,
   .regular ⟨.polynomial 22,[6, 191, 168],⟨areaIndex (0,8,9),true,(315183/1000000)⟩⟩, .regular ⟨.polynomial 23,[177, 9, 169],⟨areaIndex (2,8,9),true,(305967/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[15, 174, 14],⟨areaIndex (3,4,5),true,(32113/100000)⟩⟩, .regular ⟨.polynomial 2,[7, 2, 25, 198, 166],⟨areaIndex (0,2,8),true,(69477/250000)⟩⟩,
   .regular ⟨.polynomial 29,[5, 28, 199, 41, 169],⟨areaIndex (3,4,8),true,(124991/1000000)⟩⟩, .regular ⟨.polynomial 30,[9, 178, 6, 26, 168],⟨areaIndex (2,3,4),true,(143153/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[203, 30, 201, 8, 171],⟨areaIndex (4,5,8),true,(5199/50000)⟩⟩, .regular ⟨.polynomial 27,[209, 179, 199, 191, 21],⟨areaIndex (0,3,5),true,(102187/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[192, 1, 10, 180, 167],⟨areaIndex (2,5,8),true,(186017/1000000)⟩⟩, .regular ⟨.polynomial 31,[1, 188, 16, 3, 208, 11, 174],⟨areaIndex (3,5,7),true,(100297/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(100297/1000000)⟩, ⟨areaIndex (2,5,8),true,(186017/1000000)⟩, ⟨areaIndex (0,3,5),true,(102187/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(5199/50000)⟩, ⟨areaIndex (2,3,4),true,(143153/1000000)⟩, ⟨areaIndex (3,4,8),true,(124991/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(69477/250000)⟩, ⟨areaIndex (3,4,5),true,(32113/100000)⟩, ⟨areaIndex (2,8,9),true,(305967/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(315183/1000000)⟩, ⟨areaIndex (0,3,9),true,(75233/250000)⟩, ⟨areaIndex (0,3,4),true,(343537/1000000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 7,[2, 34, 182, 14, 202, 4, 29],⟨areaIndex (0,3,8),true,(64027/500000)⟩⟩, .regular ⟨.polynomial 28,[12, 19, 184, 41, 11, 190, 174],⟨areaIndex (2,3,7),true,(6379/62500)⟩⟩,
   .regular ⟨.polynomial 8,[207, 20, 11, 191, 15, 188, 37],⟨areaIndex (0,2,7),true,(111369/500000)⟩⟩, .regular ⟨.polynomial 32,[192, 185, 189, 10, 37, 3, 33],⟨areaIndex (4,7,8),true,(98077/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[179, 15, 32],⟨areaIndex (0,2,3),false,(208757/250000)⟩⟩, .regular ⟨.polynomial 10,[4, 210, 10],⟨areaIndex (0,3,4),true,(69209/200000)⟩⟩,
   .regular ⟨.polynomial 33,[211, 22, 2],⟨areaIndex (0,4,7),true,(16013/50000)⟩⟩, .regular ⟨.polynomial 11,[212, 180, 16],⟨areaIndex (4,8,9),false,(235977/500000)⟩⟩,
   .regular ⟨.polynomial 34,[197, 194, 4],⟨areaIndex (2,4,8),true,(284077/1000000)⟩⟩, .regular ⟨.polynomial 12,[14, 191, 12],⟨areaIndex (3,4,5),true,(321971/1000000)⟩⟩,
   .support 13 ⟨areaIndex (2,8,9), areaIndex (0,8,9), areaIndex (0,2,9), (1023/1000)⟩ [18, 35] ⟨areaIndex (0,2,9),true,(19987/125000)⟩, .support 14 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [19, 30] ⟨areaIndex (2,4,9),true,(84891/500000)⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(84891/500000)⟩, ⟨areaIndex (0,2,9),true,(19987/125000)⟩, ⟨areaIndex (3,4,5),true,(321971/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(284077/1000000)⟩, ⟨areaIndex (4,8,9),false,(235977/500000)⟩, ⟨areaIndex (0,4,7),true,(16013/50000)⟩,
   ⟨areaIndex (0,3,4),true,(69209/200000)⟩, ⟨areaIndex (0,2,3),false,(208757/250000)⟩, ⟨areaIndex (4,7,8),true,(98077/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(111369/500000)⟩, ⟨areaIndex (2,3,7),true,(6379/62500)⟩, ⟨areaIndex (0,3,8),true,(64027/500000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 15,[2],⟨areaIndex (2,3,5),false,(678029/1000000)⟩⟩, .regular ⟨.polynomial 16,[17],⟨areaIndex (2,4,5),false,(856847/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[26],⟨areaIndex (2,3,4),false,(296893/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[10, 13, 224, 12, 217, 16, 197],⟨areaIndex (5,7,8),true,(103359/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[191, 205, 9, 13, 26, 207, 199],⟨areaIndex (3,7,9),true,(22987/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,0,9, true⟩,[192, 8, 222, 23, 6, 190],⟨areaIndex (0,8,9),false,(486809/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,2,5, false⟩,[193, 9, 223, 24, 230, 4],⟨areaIndex (2,5,8),false,(23019/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,3,4, false⟩,[194, 10, 224, 25, 13, 23],⟨areaIndex (3,4,8),true,(12661/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,4,5, false⟩,[195, 11, 225, 26, 227, 32],⟨areaIndex (4,5,8),true,(5207/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,4,9, true⟩,[196, 12, 226, 27, 34, 9],⟨areaIndex (4,8,9),true,(121159/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,1,3, true⟩,[195, 0, 31, 227, 199, 194, 219],⟨areaIndex (1,3,8),false,(146833/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,2,4, true⟩,[196, 1, 32, 228, 198, 11],⟨areaIndex (2,4,8),false,(454787/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(454787/1000000)⟩, ⟨areaIndex (1,3,8),false,(146833/200000)⟩, ⟨areaIndex (4,8,9),true,(121159/500000)⟩,
   ⟨areaIndex (4,5,8),true,(5207/50000)⟩, ⟨areaIndex (3,4,8),true,(12661/100000)⟩, ⟨areaIndex (2,5,8),false,(23019/50000)⟩,
   ⟨areaIndex (0,8,9),false,(486809/1000000)⟩, ⟨areaIndex (3,7,9),true,(22987/200000)⟩, ⟨areaIndex (5,7,8),true,(103359/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(296893/1000000)⟩, ⟨areaIndex (2,4,5),false,(856847/1000000)⟩, ⟨areaIndex (2,3,5),false,(678029/1000000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[1, 205, 220, 222, 223, 215, 32],⟨areaIndex (2,7,9),true,(119977/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[40, 206, 211, 23, 237, 27, 227],⟨areaIndex (0,5,7),true,(11839/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[195, 5, 208, 6, 235, 19, 0],⟨areaIndex (0,7,8),true,(129559/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[196, 6, 209, 7, 12, 14],⟨areaIndex (2,3,8),false,(248219/500000)⟩⟩,
   .regular ⟨.polynomial 17,[1, 214],⟨areaIndex (0,2,4),true,(729409/1000000)⟩⟩, .regular ⟨.polynomial 35,[25, 207],⟨areaIndex (0,4,9),true,(697927/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[216, 14],⟨areaIndex (2,4,5),true,(703209/1000000)⟩⟩, .regular ⟨.polynomial 19,[30, 236, 11],⟨areaIndex (0,3,4),true,(21729/62500)⟩⟩,
   .regular ⟨.polynomial 20,[241, 233, 15],⟨areaIndex (0,3,9),true,(60187/200000)⟩⟩, .regular ⟨.polynomial 22,[6, 234, 211],⟨areaIndex (0,8,9),true,(315559/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[220, 9, 212],⟨areaIndex (2,8,9),true,(305977/1000000)⟩⟩, .regular ⟨.polynomial 24,[15, 217, 14],⟨areaIndex (3,4,5),true,(259/800)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (3,4,5),true,(259/800)⟩, ⟨areaIndex (2,8,9),true,(305977/1000000)⟩, ⟨areaIndex (0,8,9),true,(315559/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(60187/200000)⟩, ⟨areaIndex (0,3,4),true,(21729/62500)⟩, ⟨areaIndex (2,4,5),true,(703209/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(697927/1000000)⟩, ⟨areaIndex (0,2,4),true,(729409/1000000)⟩, ⟨areaIndex (2,3,8),false,(248219/500000)⟩,
   ⟨areaIndex (0,7,8),true,(129559/1000000)⟩, ⟨areaIndex (0,5,7),true,(11839/125000)⟩, ⟨areaIndex (2,7,9),true,(119977/1000000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 2,[7, 2, 25, 241, 209],⟨areaIndex (0,2,8),true,(278413/1000000)⟩⟩, .regular ⟨.polynomial 29,[5, 28, 242, 41, 212],⟨areaIndex (3,4,8),true,(127131/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[9, 221, 6, 26, 211],⟨areaIndex (2,3,4),true,(144139/1000000)⟩⟩, .regular ⟨.polynomial 3,[246, 30, 244, 8, 214],⟨areaIndex (4,5,8),true,(104151/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[252, 222, 242, 234, 21],⟨areaIndex (0,3,5),true,(51407/500000)⟩⟩, .regular ⟨.polynomial 5,[235, 1, 10, 223, 210],⟨areaIndex (2,5,8),true,(37231/200000)⟩⟩,
   .regular ⟨.polynomial 31,[1, 231, 16, 3, 251, 11, 217],⟨areaIndex (3,5,7),true,(20103/200000)⟩⟩, .regular ⟨.polynomial 7,[2, 34, 225, 14, 245, 4, 29],⟨areaIndex (0,3,8),true,(128899/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[12, 19, 227, 41, 11, 233, 217],⟨areaIndex (2,3,7),true,(51363/500000)⟩⟩, .regular ⟨.polynomial 8,[250, 20, 11, 234, 15, 231, 37],⟨areaIndex (0,2,7),true,(27919/125000)⟩⟩,
   .regular ⟨.polynomial 32,[235, 228, 232, 10, 37, 3, 33],⟨areaIndex (4,7,8),true,(3971/40000)⟩⟩, .regular ⟨.polynomial 36,[222, 15, 32],⟨areaIndex (0,2,3),false,(415403/500000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,2,3),false,(415403/500000)⟩, ⟨areaIndex (4,7,8),true,(3971/40000)⟩, ⟨areaIndex (0,2,7),true,(27919/125000)⟩,
   ⟨areaIndex (2,3,7),true,(51363/500000)⟩, ⟨areaIndex (0,3,8),true,(128899/1000000)⟩, ⟨areaIndex (3,5,7),true,(20103/200000)⟩,
   ⟨areaIndex (2,5,8),true,(37231/200000)⟩, ⟨areaIndex (0,3,5),true,(51407/500000)⟩, ⟨areaIndex (4,5,8),true,(104151/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(144139/1000000)⟩, ⟨areaIndex (3,4,8),true,(127131/1000000)⟩, ⟨areaIndex (0,2,8),true,(278413/1000000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 10,[4, 253, 10],⟨areaIndex (0,3,4),true,(34903/100000)⟩⟩, .regular ⟨.polynomial 33,[254, 22, 2],⟨areaIndex (0,4,7),true,(160917/500000)⟩⟩,
   .regular ⟨.polynomial 11,[255, 223, 16],⟨areaIndex (4,8,9),false,(235789/500000)⟩⟩, .regular ⟨.polynomial 34,[240, 237, 4],⟨areaIndex (2,4,8),true,(11411/40000)⟩⟩,
   .regular ⟨.polynomial 12,[14, 234, 12],⟨areaIndex (3,4,5),true,(162141/500000)⟩⟩, .support 13 ⟨areaIndex (2,8,9), areaIndex (0,8,9), areaIndex (0,2,9), (1023/1000)⟩ [18, 35] ⟨areaIndex (0,2,9),true,(160373/1000000)⟩,
   .support 14 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [19, 30] ⟨areaIndex (2,4,9),true,(169951/1000000)⟩, .regular ⟨.polynomial 15,[2],⟨areaIndex (2,3,5),false,(337859/500000)⟩⟩,
   .regular ⟨.polynomial 16,[17],⟨areaIndex (2,4,5),false,(855861/1000000)⟩⟩, .regular ⟨.polynomial 16,[26],⟨areaIndex (2,3,4),false,(296791/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[10, 13, 267, 12, 260, 16, 240],⟨areaIndex (5,7,8),true,(103427/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,0,9, true⟩,[234, 7, 264, 22, 5, 232],⟨areaIndex (0,8,9),false,(242781/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,8,9),false,(242781/500000)⟩, ⟨areaIndex (5,7,8),true,(103427/1000000)⟩, ⟨areaIndex (2,3,4),false,(296791/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(855861/1000000)⟩, ⟨areaIndex (2,3,5),false,(337859/500000)⟩, ⟨areaIndex (2,4,9),true,(169951/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(160373/1000000)⟩, ⟨areaIndex (3,4,5),true,(162141/500000)⟩, ⟨areaIndex (2,4,8),true,(11411/40000)⟩,
   ⟨areaIndex (4,8,9),false,(235789/500000)⟩, ⟨areaIndex (0,4,7),true,(160917/500000)⟩, ⟨areaIndex (0,3,4),true,(34903/100000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,4), 8,2,5, false⟩,[235, 8, 265, 23, 272, 3],⟨areaIndex (2,5,8),false,(458527/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,3,4, false⟩,[236, 9, 266, 24, 12, 22],⟨areaIndex (3,4,8),true,(2563/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,4,5, false⟩,[237, 10, 267, 25, 269, 31],⟨areaIndex (4,5,8),true,(104277/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,4,9, true⟩,[238, 11, 268, 26, 33, 8],⟨areaIndex (4,8,9),true,(9751/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,1,3, true⟩,[237, 0, 30, 269, 241, 236, 261],⟨areaIndex (1,3,8),false,(734113/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,2,4, true⟩,[238, 1, 31, 270, 240, 10],⟨areaIndex (2,4,8),false,(56799/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[6, 244, 267, 39, 17, 4, 249],⟨areaIndex (3,4,7),true,(148769/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[2, 248, 263, 265, 266, 258, 32],⟨areaIndex (2,7,9),true,(5999/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[40, 249, 254, 23, 280, 27, 270],⟨areaIndex (0,5,7),true,(47419/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[238, 6, 251, 7, 278, 19, 0],⟨areaIndex (0,7,8),true,(64921/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[239, 7, 252, 8, 12, 14],⟨areaIndex (2,3,8),false,(494733/1000000)⟩⟩, .regular ⟨.polynomial 17,[1, 257],⟨areaIndex (0,2,4),true,(182423/250000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(182423/250000)⟩, ⟨areaIndex (2,3,8),false,(494733/1000000)⟩, ⟨areaIndex (0,7,8),true,(64921/500000)⟩,
   ⟨areaIndex (0,5,7),true,(47419/500000)⟩, ⟨areaIndex (2,7,9),true,(5999/50000)⟩, ⟨areaIndex (3,4,7),true,(148769/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(56799/125000)⟩, ⟨areaIndex (1,3,8),false,(734113/1000000)⟩, ⟨areaIndex (4,8,9),true,(9751/40000)⟩,
   ⟨areaIndex (4,5,8),true,(104277/1000000)⟩, ⟨areaIndex (3,4,8),true,(2563/20000)⟩, ⟨areaIndex (2,5,8),false,(458527/1000000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 35,[25, 250],⟨areaIndex (0,4,9),true,(5593/8000)⟩⟩, .regular ⟨.polynomial 18,[259, 14],⟨areaIndex (2,4,5),true,(703277/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[30, 279, 12],⟨areaIndex (0,3,4),true,(350049/1000000)⟩⟩, .regular ⟨.polynomial 22,[5, 276, 253],⟨areaIndex (0,8,9),true,(157921/500000)⟩⟩,
   .regular ⟨.polynomial 23,[262, 8, 254],⟨areaIndex (2,8,9),true,(15299/50000)⟩⟩, .regular ⟨.polynomial 24,[15, 259, 14],⟨areaIndex (3,4,5),true,(325427/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[6, 2, 24, 283, 251],⟨areaIndex (0,2,8),true,(278799/1000000)⟩⟩, .regular ⟨.polynomial 25,[254, 23, 291, 40, 5],⟨areaIndex (0,2,3),false,(827971/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[5, 28, 285, 41, 255],⟨areaIndex (3,4,8),true,(803/6250)⟩⟩, .regular ⟨.polynomial 30,[9, 264, 6, 26, 254],⟨areaIndex (2,3,4),true,(18087/125000)⟩⟩,
   .regular ⟨.polynomial 3,[289, 30, 287, 8, 257],⟨areaIndex (4,5,8),true,(20857/200000)⟩⟩, .regular ⟨.polynomial 27,[295, 265, 285, 277, 22],⟨areaIndex (0,3,5),true,(10323/100000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(10323/100000)⟩, ⟨areaIndex (4,5,8),true,(20857/200000)⟩, ⟨areaIndex (2,3,4),true,(18087/125000)⟩,
   ⟨areaIndex (3,4,8),true,(803/6250)⟩, ⟨areaIndex (0,2,3),false,(827971/1000000)⟩, ⟨areaIndex (0,2,8),true,(278799/1000000)⟩,
   ⟨areaIndex (3,4,5),true,(325427/1000000)⟩, ⟨areaIndex (2,8,9),true,(15299/50000)⟩, ⟨areaIndex (0,8,9),true,(157921/500000)⟩,
   ⟨areaIndex (0,3,4),true,(350049/1000000)⟩, ⟨areaIndex (2,4,5),true,(703277/1000000)⟩, ⟨areaIndex (0,4,9),true,(5593/8000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 5,[278, 1, 10, 266, 253],⟨areaIndex (2,5,8),true,(93131/500000)⟩⟩, .regular ⟨.polynomial 31,[1, 274, 16, 3, 294, 11, 260],⟨areaIndex (3,5,7),true,(50323/500000)⟩⟩,
   .regular ⟨.polynomial 7,[2, 34, 268, 14, 288, 4, 29],⟨areaIndex (0,3,8),true,(129421/1000000)⟩⟩, .regular ⟨.polynomial 28,[12, 19, 270, 41, 54, 276, 260],⟨areaIndex (2,3,7),true,(103117/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[293, 20, 12, 277, 15, 274, 37],⟨areaIndex (0,2,7),true,(223823/1000000)⟩⟩, .regular ⟨.polynomial 32,[278, 271, 275, 11, 37, 3, 33],⟨areaIndex (4,7,8),true,(100079/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[16, 299, 297, 2, 302, 23, 265],⟨areaIndex (3,5,7),true,(50381/500000)⟩⟩, .regular ⟨.polynomial 10,[4, 296, 10],⟨areaIndex (0,3,4),true,(350901/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[297, 22, 2],⟨areaIndex (0,4,7),true,(322921/1000000)⟩⟩, .regular ⟨.polynomial 11,[298, 266, 17],⟨areaIndex (4,8,9),false,(94259/200000)⟩⟩,
   .regular ⟨.polynomial 34,[283, 280, 4],⟨areaIndex (2,4,8),true,(286079/1000000)⟩⟩, .regular ⟨.polynomial 12,[14, 277, 12],⟨areaIndex (3,4,5),true,(65153/200000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (3,4,5),true,(65153/200000)⟩, ⟨areaIndex (2,4,8),true,(286079/1000000)⟩, ⟨areaIndex (4,8,9),false,(94259/200000)⟩,
   ⟨areaIndex (0,4,7),true,(322921/1000000)⟩, ⟨areaIndex (0,3,4),true,(350901/1000000)⟩, ⟨areaIndex (3,5,7),true,(50381/500000)⟩,
   ⟨areaIndex (4,7,8),true,(100079/1000000)⟩, ⟨areaIndex (0,2,7),true,(223823/1000000)⟩, ⟨areaIndex (2,3,7),true,(103117/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(129421/1000000)⟩, ⟨areaIndex (3,5,7),true,(50323/500000)⟩, ⟨areaIndex (2,5,8),true,(93131/500000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.support 13 ⟨areaIndex (2,8,9), areaIndex (0,8,9), areaIndex (0,2,9), (1023/1000)⟩ [19, 36] ⟨areaIndex (0,2,9),true,(40187/250000)⟩, .support 14 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [20, 31] ⟨areaIndex (2,4,9),true,(170071/1000000)⟩,
   .regular ⟨.polynomial 15,[2],⟨areaIndex (2,3,5),false,(134847/200000)⟩⟩, .regular ⟨.polynomial 16,[17],⟨areaIndex (2,4,5),false,(106913/125000)⟩⟩,
   .regular ⟨.polynomial 16,[26],⟨areaIndex (2,3,4),false,(296723/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[21, 13, 310, 12, 303, 16, 283],⟨areaIndex (5,7,8),true,(4139/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,0,9, true⟩,[277, 7, 307, 23, 5, 275],⟨areaIndex (0,8,9),false,(6059/12500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,2,5, false⟩,[278, 8, 308, 24, 315, 3],⟨areaIndex (2,5,8),false,(7146/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,3,4, false⟩,[279, 9, 309, 25, 12, 22],⟨areaIndex (3,4,8),true,(64567/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,4,5, false⟩,[280, 10, 310, 26, 312, 31],⟨areaIndex (4,5,8),true,(104369/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,4,9, true⟩,[281, 11, 311, 27, 33, 8],⟨areaIndex (4,8,9),true,(244813/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,3, true⟩,[280, 0, 31, 312, 284, 279, 304],⟨areaIndex (1,3,8),false,(367037/500000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (1,3,8),false,(367037/500000)⟩, ⟨areaIndex (4,8,9),true,(244813/1000000)⟩, ⟨areaIndex (4,5,8),true,(104369/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(64567/500000)⟩, ⟨areaIndex (2,5,8),false,(7146/15625)⟩, ⟨areaIndex (0,8,9),false,(6059/12500)⟩,
   ⟨areaIndex (5,7,8),true,(4139/40000)⟩, ⟨areaIndex (2,3,4),false,(296723/1000000)⟩, ⟨areaIndex (2,4,5),false,(106913/125000)⟩,
   ⟨areaIndex (2,3,5),false,(134847/200000)⟩, ⟨areaIndex (2,4,9),true,(170071/1000000)⟩, ⟨areaIndex (0,2,9),true,(40187/250000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,4), 8,2,4, true⟩,[281, 1, 32, 313, 283, 10],⟨areaIndex (2,4,8),false,(28381/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[6, 287, 310, 39, 17, 4, 292],⟨areaIndex (3,4,7),true,(74707/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[2, 291, 306, 308, 309, 301, 33],⟨areaIndex (2,7,9),true,(59991/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[40, 292, 297, 23, 323, 27, 313],⟨areaIndex (0,5,7),true,(94923/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[281, 6, 294, 7, 321, 19, 0],⟨areaIndex (0,7,8),true,(130037/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[282, 7, 295, 8, 12, 14],⟨areaIndex (2,3,8),false,(246817/500000)⟩⟩,
   .regular ⟨.polynomial 17,[1, 300],⟨areaIndex (0,2,4),true,(729887/1000000)⟩⟩, .regular ⟨.polynomial 35,[25, 293],⟨areaIndex (0,4,9),true,(699929/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[302, 14],⟨areaIndex (2,4,5),true,(28133/40000)⟩⟩, .regular ⟨.polynomial 19,[30, 322, 12],⟨areaIndex (0,3,4),true,(70311/200000)⟩⟩,
   .regular ⟨.polynomial 22,[5, 319, 296],⟨areaIndex (0,8,9),true,(316037/1000000)⟩⟩, .regular ⟨.polynomial 23,[305, 8, 297],⟨areaIndex (2,8,9),true,(152991/500000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(152991/500000)⟩, ⟨areaIndex (0,8,9),true,(316037/1000000)⟩, ⟨areaIndex (0,3,4),true,(70311/200000)⟩,
   ⟨areaIndex (2,4,5),true,(28133/40000)⟩, ⟨areaIndex (0,4,9),true,(699929/1000000)⟩, ⟨areaIndex (0,2,4),true,(729887/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(246817/500000)⟩, ⟨areaIndex (0,7,8),true,(130037/1000000)⟩, ⟨areaIndex (0,5,7),true,(94923/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(59991/500000)⟩, ⟨areaIndex (3,4,7),true,(74707/500000)⟩, ⟨areaIndex (2,4,8),false,(28381/62500)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 24,[15, 302, 14],⟨areaIndex (3,4,5),true,(326503/1000000)⟩⟩, .regular ⟨.polynomial 2,[6, 2, 24, 326, 294],⟨areaIndex (0,2,8),true,(279071/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[297, 23, 334, 40, 5],⟨areaIndex (0,2,3),false,(412991/500000)⟩⟩, .regular ⟨.polynomial 29,[5, 28, 328, 41, 298],⟨areaIndex (3,4,8),true,(64673/500000)⟩⟩,
   .regular ⟨.polynomial 30,[9, 307, 6, 26, 297],⟨areaIndex (2,3,4),true,(29011/200000)⟩⟩, .regular ⟨.polynomial 3,[332, 30, 330, 8, 300],⟨areaIndex (4,5,8),true,(52187/500000)⟩⟩,
   .regular ⟨.polynomial 27,[338, 308, 328, 320, 22],⟨areaIndex (0,3,5),true,(103497/1000000)⟩⟩, .regular ⟨.polynomial 5,[321, 1, 10, 309, 296],⟨areaIndex (2,5,8),true,(186333/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[1, 33, 310, 13, 330, 3, 28],⟨areaIndex (0,3,8),true,(16219/125000)⟩⟩, .regular ⟨.polynomial 28,[11, 18, 312, 40, 96, 318, 302],⟨areaIndex (2,3,7),true,(103373/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[335, 19, 11, 319, 14, 316, 36],⟨areaIndex (0,2,7),true,(44831/200000)⟩⟩, .regular ⟨.polynomial 32,[320, 313, 317, 10, 36, 40, 32],⟨areaIndex (4,7,8),true,(100617/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(100617/1000000)⟩, ⟨areaIndex (0,2,7),true,(44831/200000)⟩, ⟨areaIndex (2,3,7),true,(103373/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(16219/125000)⟩, ⟨areaIndex (2,5,8),true,(186333/1000000)⟩, ⟨areaIndex (0,3,5),true,(103497/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(52187/500000)⟩, ⟨areaIndex (2,3,4),true,(29011/200000)⟩, ⟨areaIndex (3,4,8),true,(64673/500000)⟩,
   ⟨areaIndex (0,2,3),false,(412991/500000)⟩, ⟨areaIndex (0,2,8),true,(279071/1000000)⟩, ⟨areaIndex (3,4,5),true,(326503/1000000)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 37,[15, 341, 339, 2, 344, 22, 307],⟨areaIndex (3,5,7),true,(50431/500000)⟩⟩, .regular ⟨.polynomial 10,[4, 338, 9],⟨areaIndex (0,3,4),true,(176049/500000)⟩⟩,
   .regular ⟨.polynomial 33,[339, 21, 2],⟨areaIndex (0,4,7),true,(161827/500000)⟩⟩, .regular ⟨.polynomial 11,[340, 308, 16],⟨areaIndex (4,8,9),false,(4711/10000)⟩⟩,
   .regular ⟨.polynomial 34,[325, 322, 4],⟨areaIndex (2,4,8),true,(286617/1000000)⟩⟩, .regular ⟨.polynomial 12,[13, 319, 11],⟨areaIndex (3,4,5),true,(1021/3125)⟩⟩,
   .support 13 ⟨areaIndex (2,8,9), areaIndex (0,8,9), areaIndex (0,2,9), (1023/1000)⟩ [18, 35] ⟨areaIndex (0,2,9),true,(161/1000)⟩, .support 14 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [19, 30] ⟨areaIndex (2,4,9),true,(2127/12500)⟩,
   .regular ⟨.polynomial 15,[2],⟨areaIndex (2,3,5),false,(2104/3125)⟩⟩, .regular ⟨.polynomial 16,[16],⟨areaIndex (2,4,5),false,(170989/200000)⟩⟩,
   .regular ⟨.polynomial 16,[25],⟨areaIndex (2,3,4),false,(11867/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[20, 13, 352, 12, 345, 15, 325],⟨areaIndex (5,7,8),true,(25877/250000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(25877/250000)⟩, ⟨areaIndex (2,3,4),false,(11867/40000)⟩, ⟨areaIndex (2,4,5),false,(170989/200000)⟩,
   ⟨areaIndex (2,3,5),false,(2104/3125)⟩, ⟨areaIndex (2,4,9),true,(2127/12500)⟩, ⟨areaIndex (0,2,9),true,(161/1000)⟩,
   ⟨areaIndex (3,4,5),true,(1021/3125)⟩, ⟨areaIndex (2,4,8),true,(286617/1000000)⟩, ⟨areaIndex (4,8,9),false,(4711/10000)⟩,
   ⟨areaIndex (0,4,7),true,(161827/500000)⟩, ⟨areaIndex (0,3,4),true,(176049/500000)⟩, ⟨areaIndex (3,5,7),true,(50431/500000)⟩] ++ state24

theorem steps25_checked : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,4), 8,0,9, true⟩,[319, 7, 349, 22, 5, 317],⟨areaIndex (0,8,9),false,(121039/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,2,5, false⟩,[320, 8, 350, 23, 357, 3],⟨areaIndex (2,5,8),false,(456561/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,3,4, false⟩,[321, 9, 351, 24, 12, 21],⟨areaIndex (3,4,8),true,(5191/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,4,5, false⟩,[322, 10, 352, 25, 354, 30],⟨areaIndex (4,5,8),true,(104431/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,4,9, true⟩,[323, 11, 353, 26, 32, 8],⟨areaIndex (4,8,9),true,(24551/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,3, true⟩,[322, 0, 30, 354, 326, 321, 346],⟨areaIndex (1,3,8),false,(734047/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,2,4, true⟩,[323, 1, 31, 355, 325, 10],⟨areaIndex (2,4,8),false,(453891/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[6, 329, 352, 38, 17, 4, 334],⟨areaIndex (3,4,7),true,(149833/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[2, 333, 348, 350, 351, 343, 32],⟨areaIndex (2,7,9),true,(119983/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[39, 334, 339, 23, 365, 26, 355],⟨areaIndex (0,5,7),true,(94977/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[323, 6, 336, 7, 363, 19, 0],⟨areaIndex (0,7,8),true,(130167/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[324, 7, 337, 8, 12, 14],⟨areaIndex (2,3,8),false,(246461/500000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(246461/500000)⟩, ⟨areaIndex (0,7,8),true,(130167/1000000)⟩, ⟨areaIndex (0,5,7),true,(94977/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(119983/1000000)⟩, ⟨areaIndex (3,4,7),true,(149833/1000000)⟩, ⟨areaIndex (2,4,8),false,(453891/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(734047/1000000)⟩, ⟨areaIndex (4,8,9),true,(24551/100000)⟩, ⟨areaIndex (4,5,8),true,(104431/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(5191/40000)⟩, ⟨areaIndex (2,5,8),false,(456561/1000000)⟩, ⟨areaIndex (0,8,9),false,(121039/250000)⟩] ++ state25

theorem steps26_checked : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 17,[1, 342],⟨areaIndex (0,2,4),true,(730017/1000000)⟩⟩, .regular ⟨.polynomial 35,[25, 335],⟨areaIndex (0,4,9),true,(700467/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[344, 14],⟨areaIndex (2,4,5),true,(351679/500000)⟩⟩, .regular ⟨.polynomial 19,[30, 364, 12],⟨areaIndex (0,3,4),true,(352527/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[5, 361, 338],⟨areaIndex (0,8,9),true,(316167/1000000)⟩⟩, .regular ⟨.polynomial 23,[347, 8, 339],⟨areaIndex (2,8,9),true,(305983/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[15, 344, 14],⟨areaIndex (3,4,5),true,(163603/500000)⟩⟩, .regular ⟨.polynomial 2,[6, 2, 24, 368, 336],⟨areaIndex (0,2,8),true,(69813/250000)⟩⟩,
   .regular ⟨.polynomial 25,[339, 23, 376, 39, 5],⟨areaIndex (0,2,3),false,(824699/1000000)⟩⟩, .regular ⟨.polynomial 29,[5, 28, 370, 40, 340],⟨areaIndex (3,4,8),true,(25983/200000)⟩⟩,
   .regular ⟨.polynomial 30,[9, 349, 6, 26, 339],⟨areaIndex (2,3,4),true,(36323/250000)⟩⟩, .regular ⟨.polynomial 3,[374, 30, 372, 8, 342],⟨areaIndex (4,5,8),true,(20887/200000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(20887/200000)⟩, ⟨areaIndex (2,3,4),true,(36323/250000)⟩, ⟨areaIndex (3,4,8),true,(25983/200000)⟩,
   ⟨areaIndex (0,2,3),false,(824699/1000000)⟩, ⟨areaIndex (0,2,8),true,(69813/250000)⟩, ⟨areaIndex (3,4,5),true,(163603/500000)⟩,
   ⟨areaIndex (2,8,9),true,(305983/1000000)⟩, ⟨areaIndex (0,8,9),true,(316167/1000000)⟩, ⟨areaIndex (0,3,4),true,(352527/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(351679/500000)⟩, ⟨areaIndex (0,4,9),true,(700467/1000000)⟩, ⟨areaIndex (0,2,4),true,(730017/1000000)⟩] ++ state26

theorem steps27_checked : replayFast facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 27,[380, 350, 370, 362, 22],⟨areaIndex (0,3,5),true,(51837/500000)⟩⟩, .regular ⟨.polynomial 5,[363, 1, 10, 351, 338],⟨areaIndex (2,5,8),true,(186381/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[1, 33, 352, 13, 372, 3, 28],⟨areaIndex (0,3,8),true,(129971/1000000)⟩⟩, .regular ⟨.polynomial 28,[11, 18, 354, 40, 138, 360, 344],⟨areaIndex (2,3,7),true,(103541/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[377, 19, 11, 361, 14, 358, 36],⟨areaIndex (0,2,7),true,(224379/1000000)⟩⟩, .regular ⟨.polynomial 32,[362, 355, 359, 10, 36, 40, 32],⟨areaIndex (4,7,8),true,(5049/50000)⟩⟩,
   .regular ⟨.polynomial 37,[15, 383, 381, 2, 386, 22, 349],⟨areaIndex (3,5,7),true,(1577/15625)⟩⟩, .regular ⟨.polynomial 10,[4, 380, 9],⟨areaIndex (0,3,4),true,(176443/500000)⟩⟩,
   .regular ⟨.polynomial 33,[381, 21, 2],⟨areaIndex (0,4,7),true,(324147/1000000)⟩⟩, .regular ⟨.polynomial 34,[366, 363, 3],⟨areaIndex (2,4,8),true,(14349/50000)⟩⟩,
   .regular ⟨.polynomial 12,[12, 360, 10],⟨areaIndex (3,4,5),true,(6547/20000)⟩⟩, .support 13 ⟨areaIndex (2,8,9), areaIndex (0,8,9), areaIndex (0,2,9), (1023/1000)⟩ [17, 34] ⟨areaIndex (0,2,9),true,(16117/100000)⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(16117/100000)⟩, ⟨areaIndex (3,4,5),true,(6547/20000)⟩, ⟨areaIndex (2,4,8),true,(14349/50000)⟩,
   ⟨areaIndex (0,4,7),true,(324147/1000000)⟩, ⟨areaIndex (0,3,4),true,(176443/500000)⟩, ⟨areaIndex (3,5,7),true,(1577/15625)⟩,
   ⟨areaIndex (4,7,8),true,(5049/50000)⟩, ⟨areaIndex (0,2,7),true,(224379/1000000)⟩, ⟨areaIndex (2,3,7),true,(103541/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(129971/1000000)⟩, ⟨areaIndex (2,5,8),true,(186381/1000000)⟩, ⟨areaIndex (0,3,5),true,(51837/500000)⟩] ++ state27

theorem steps28_checked : replayFast facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.support 14 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [18, 29] ⟨areaIndex (2,4,9),true,(85111/500000)⟩, .regular ⟨.polynomial 15,[2],⟨areaIndex (2,3,5),false,(13453/20000)⟩⟩,
   .regular ⟨.polynomial 16,[15],⟨areaIndex (2,4,5),false,(213677/250000)⟩⟩, .regular ⟨.polynomial 16,[24],⟨areaIndex (2,3,4),false,(148321/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[19, 12, 393, 11, 386, 14, 366],⟨areaIndex (5,7,8),true,(10353/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,0,2, true⟩,[360, 7, 390, 21, 360],⟨areaIndex (0,2,8),false,(501597/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,0,9, true⟩,[361, 8, 391, 22, 6, 359],⟨areaIndex (0,8,9),false,(7559/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,2,5, false⟩,[362, 9, 392, 23, 399, 4],⟨areaIndex (2,5,8),false,(91207/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,3,4, false⟩,[363, 10, 393, 24, 12, 21],⟨areaIndex (3,4,8),true,(65101/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,4,5, false⟩,[364, 11, 394, 25, 396, 30],⟨areaIndex (4,5,8),true,(104473/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,4,9, true⟩,[365, 12, 395, 26, 32, 9],⟨areaIndex (4,8,9),true,(12299/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,3, true⟩,[364, 0, 30, 396, 368, 363, 388],⟨areaIndex (1,3,8),false,(734029/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (1,3,8),false,(734029/1000000)⟩, ⟨areaIndex (4,8,9),true,(12299/50000)⟩, ⟨areaIndex (4,5,8),true,(104473/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(65101/500000)⟩, ⟨areaIndex (2,5,8),false,(91207/200000)⟩, ⟨areaIndex (0,8,9),false,(7559/15625)⟩,
   ⟨areaIndex (0,2,8),false,(501597/1000000)⟩, ⟨areaIndex (5,7,8),true,(10353/100000)⟩, ⟨areaIndex (2,3,4),false,(148321/500000)⟩,
   ⟨areaIndex (2,4,5),false,(213677/250000)⟩, ⟨areaIndex (2,3,5),false,(13453/20000)⟩, ⟨areaIndex (2,4,9),true,(85111/500000)⟩] ++ state28

theorem steps29_checked : replayFast facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,4), 8,2,4, true⟩,[365, 1, 31, 397, 367, 11],⟨areaIndex (2,4,8),false,(226877/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[1, 374, 389, 391, 392, 384, 31],⟨areaIndex (2,7,9),true,(7499/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[38, 375, 380, 22, 406, 25, 396],⟨areaIndex (0,5,7),true,(95013/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[364, 5, 377, 6, 404, 18, 0],⟨areaIndex (0,7,8),true,(26051/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[365, 6, 378, 7, 12, 14],⟨areaIndex (2,3,8),false,(123113/250000)⟩⟩, .regular ⟨.polynomial 17,[1, 383],⟨areaIndex (0,2,4),true,(146021/200000)⟩⟩,
   .regular ⟨.polynomial 35,[24, 376],⟨areaIndex (0,4,9),true,(70083/100000)⟩⟩, .regular ⟨.polynomial 18,[385, 14],⟨areaIndex (2,4,5),true,(35169/50000)⟩⟩,
   .regular ⟨.polynomial 19,[29, 405, 11],⟨areaIndex (0,3,4),true,(353173/1000000)⟩⟩, .regular ⟨.polynomial 22,[5, 402, 379],⟨areaIndex (0,8,9),true,(63251/200000)⟩⟩,
   .regular ⟨.polynomial 23,[388, 8, 380],⟨areaIndex (2,8,9),true,(4781/15625)⟩⟩, .regular ⟨.polynomial 24,[14, 385, 13],⟨areaIndex (3,4,5),true,(13107/40000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (3,4,5),true,(13107/40000)⟩, ⟨areaIndex (2,8,9),true,(4781/15625)⟩, ⟨areaIndex (0,8,9),true,(63251/200000)⟩,
   ⟨areaIndex (0,3,4),true,(353173/1000000)⟩, ⟨areaIndex (2,4,5),true,(35169/50000)⟩, ⟨areaIndex (0,4,9),true,(70083/100000)⟩,
   ⟨areaIndex (0,2,4),true,(146021/200000)⟩, ⟨areaIndex (2,3,8),false,(123113/250000)⟩, ⟨areaIndex (0,7,8),true,(26051/200000)⟩,
   ⟨areaIndex (0,5,7),true,(95013/1000000)⟩, ⟨areaIndex (2,7,9),true,(7499/62500)⟩, ⟨areaIndex (2,4,8),false,(226877/500000)⟩] ++ state29

theorem steps30_checked : replayFast facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 2,[6, 2, 24, 409, 377],⟨areaIndex (0,2,8),true,(139687/500000)⟩⟩, .regular ⟨.polynomial 38,[419, 24, 7, 404, 379],⟨areaIndex (1,2,4),true,(120649/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[8, 389, 5, 25, 379],⟨areaIndex (2,3,4),true,(145451/1000000)⟩⟩, .regular ⟨.polynomial 3,[414, 29, 412, 7, 382],⟨areaIndex (4,5,8),true,(4179/40000)⟩⟩,
   .regular ⟨.polynomial 27,[420, 390, 410, 402, 20],⟨areaIndex (0,3,5),true,(51897/500000)⟩⟩, .regular ⟨.polynomial 28,[8, 15, 392, 36, 176, 398, 382],⟨areaIndex (2,3,7),true,(103653/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[399, 392, 396, 6, 32, 35, 28],⟨areaIndex (4,7,8),true,(50611/500000)⟩⟩, .regular ⟨.polynomial 39,[13, 389, 33, 412, 416, 17, 25],⟨areaIndex (4,7,9),true,(210821/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[417, 16, 1],⟨areaIndex (0,4,7),true,(324477/1000000)⟩⟩, .regular ⟨.polynomial 34,[402, 399, 2],⟨areaIndex (2,4,8),true,(143611/500000)⟩⟩,
   .regular ⟨.polynomial 40,[6, 3, 29],⟨areaIndex (4,5,7),true,(309227/1000000)⟩⟩, .support 13 ⟨areaIndex (2,8,9), areaIndex (0,8,9), areaIndex (0,2,9), (1023/1000)⟩ [12, 28] ⟨areaIndex (0,2,9),true,(40321/250000)⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(40321/250000)⟩, ⟨areaIndex (4,5,7),true,(309227/1000000)⟩, ⟨areaIndex (2,4,8),true,(143611/500000)⟩,
   ⟨areaIndex (0,4,7),true,(324477/1000000)⟩, ⟨areaIndex (4,7,9),true,(210821/1000000)⟩, ⟨areaIndex (4,7,8),true,(50611/500000)⟩,
   ⟨areaIndex (2,3,7),true,(103653/1000000)⟩, ⟨areaIndex (0,3,5),true,(51897/500000)⟩, ⟨areaIndex (4,5,8),true,(4179/40000)⟩,
   ⟨areaIndex (2,3,4),true,(145451/1000000)⟩, ⟨areaIndex (1,2,4),true,(120649/1000000)⟩, ⟨areaIndex (0,2,8),true,(139687/500000)⟩] ++ state30

theorem steps31_checked : replayFast facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.support 14 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [13, 23] ⟨areaIndex (2,4,9),true,(21283/125000)⟩, .regular ⟨.polynomial 16,[17],⟨areaIndex (2,3,4),false,(14831/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,4,9, true⟩,[393, 4, 423, 13, 19, 1],⟨areaIndex (4,8,9),true,(49259/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[392, 7, 420, 6, 433, 13, 418],⟨areaIndex (1,2,7),true,(95921/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,0,2, false⟩,[393, 1, 18, 425, 22, 4],⟨areaIndex (0,2,8),true,(139693/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,2,4, true⟩,[394, 2, 19, 426, 396, 4],⟨areaIndex (2,4,8),false,(226831/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[25, 403, 408, 12, 434, 13, 424],⟨areaIndex (0,5,7),true,(47519/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,2,4, true⟩,[26, 404, 409, 13, 16, 1],⟨areaIndex (2,4,7),false,(50969/200000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (2,4,7),false,(50969/200000)⟩, ⟨areaIndex (0,5,7),true,(47519/500000)⟩, ⟨areaIndex (2,4,8),false,(226831/500000)⟩,
   ⟨areaIndex (0,2,8),true,(139693/500000)⟩, ⟨areaIndex (1,2,7),true,(95921/1000000)⟩, ⟨areaIndex (4,8,9),true,(49259/200000)⟩,
   ⟨areaIndex (2,3,4),false,(14831/50000)⟩, ⟨areaIndex (2,4,9),true,(21283/125000)⟩] ++ state31

theorem steps32_checked : replayFast facts clauses state31 steps32 = some state32 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(139693/500000)⟩, ⟨areaIndex (0,3,9),true,(60187/200000)⟩, ⟨areaIndex (0,4,9),true,(70083/100000)⟩,
   ⟨areaIndex (0,5,7),true,(47519/500000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(95921/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(14831/50000)⟩, ⟨areaIndex (2,4,7),false,(50969/200000)⟩, ⟨areaIndex (2,4,8),true,(143611/500000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(309227/1000000)⟩]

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
  have hb17 := replayFast_sound hs hx hr hb16 steps16_checked
  have hb18 := replayFast_sound hs hx hr hb17 steps17_checked
  have hb19 := replayFast_sound hs hx hr hb18 steps18_checked
  have hb20 := replayFast_sound hs hx hr hb19 steps19_checked
  have hb21 := replayFast_sound hs hx hr hb20 steps20_checked
  have hb22 := replayFast_sound hs hx hr hb21 steps21_checked
  have hb23 := replayFast_sound hs hx hr hb22 steps22_checked
  have hb24 := replayFast_sound hs hx hr hb23 steps23_checked
  have hb25 := replayFast_sound hs hx hr hb24 steps24_checked
  have hb26 := replayFast_sound hs hx hr hb25 steps25_checked
  have hb27 := replayFast_sound hs hx hr hb26 steps26_checked
  have hb28 := replayFast_sound hs hx hr hb27 steps27_checked
  have hb29 := replayFast_sound hs hx hr hb28 steps28_checked
  have hb30 := replayFast_sound hs hx hr hb29 steps29_checked
  have hb31 := replayFast_sound hs hx hr hb30 steps30_checked
  have hb32 := replayFast_sound hs hx hr hb31 steps31_checked
  have hb33 := replayFast_sound hs hx hr hb32 steps32_checked
  have hsub : exported.all (state32.contains) = true := by decide +kernel
  intro e he
  exact hb33 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmppmmStage0
