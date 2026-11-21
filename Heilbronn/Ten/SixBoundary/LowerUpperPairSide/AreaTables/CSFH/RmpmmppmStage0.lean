module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay


/-! The scalar stage CS_FH/rmpmmppm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmmppmStage0

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(7689/10000)), ((21139/200000),(201211/500000)), ((22883/40000),(881577/1000000)), ((606061/1000000),(907/1000)), ((22883/40000),(881577/1000000)), ((606061/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((20401/62500),(788577/1000000)), ((119863/1000000),(117717/200000)), ((21133/200000),(602577/1000000)), ((264237/1000000),(55223/62500)), ((365581/500000),(1)), ((119863/1000000),(689673/1000000))]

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
   Bracket.fact (1,3,7) false, Bracket.fact (2,4,7) true, Bracket.fact (3,5,8) true,
   Bracket.fact (0,7,9) false, Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false,
   Bracket.fact (3,5,7) true, Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true,
   Bracket.fact (2,4,8) true, Bracket.fact (1,7,9) false, Bracket.fact (0,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,4,9),false,(17117/40000)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (1,4,9),false,(41920164703/50000000000)⟩,
   ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩,
   ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (0,1,4),false,(1541688559/2000000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(279/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(279/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,8),true,(279/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(118423/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,4),true,(32596883/200000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,8,9),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(279/1000)⟩,
   ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(347/500)⟩, ⟨areaIndex (0,1,8),true,(93/1000)⟩,
   ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(8079835297/50000000000)⟩,
   ⟨areaIndex (0,1,3),true,(17125169761/100000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (17117/40000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (41920164703/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,9) false false
      [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3])] (140788110957/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (787137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (1541688559/2000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (32596883/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (8079835297/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (17125169761/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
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

def relation2 : Relation := .plucker ⟨0,1,2,4,5⟩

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

def relation8 : Relation := .six 1 7 0 3 4 9

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 7 8 0 2 4 5

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 7 9 0 2 4 8

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .affine (0,2,4,8)

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .affine (0,2,4,9)

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .affine (0,3,4,8)

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (0,4,7,8)

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .affine (0,4,7,9)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (0,4,8,9)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (0,7,8,9)

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .affine (1,2,4,7)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (2,4,5,8)

def clause19 : Clause := [(relation19.index facts true).getD []]

def terms20 : SignedPoly := [((1),[(2,8,9),(0,8,9)]), ((1023/1000),[(2,8,9)]), ((1023/1000),[(0,2,9)])]

def clause20 : Clause := [(terms20.index facts).getD []]

theorem clause20_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause20).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms20 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 9) (b := 2) (c := 1) (d := 0) (e := 8) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms20,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms21 : SignedPoly := [((-1),[(2,8,9),(2,4,8)]), ((1023/1000),[(2,8,9)]), ((-1023/1000),[(2,4,9)])]

def clause21 : Clause := [(terms21.index facts).getD []]

theorem clause21_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause21).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms21 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 2) (b := 9) (c := 3) (d := 4) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms21,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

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

def terms24 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,4)]), ((-1),[(0,7,8)]), ((-1),[(2,7,8)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 0 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation25 : Relation := .fan (0,3,4) 8

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .fan (0,8,9) 7

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .fan (2,4,5) 7

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .fan (2,4,8) 7

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .plucker ⟨4,0,2,3,8⟩

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .plucker ⟨7,2,4,8,9⟩

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .plucker ⟨8,2,4,7,9⟩

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .six 0 4 2 5 7 8

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .six 2 5 1 3 4 7

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .six 2 7 0 4 8 9

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .six 4 9 0 1 3 7

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .affine (0,3,7,9)

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .affine (1,2,3,7)

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .affine (2,4,7,8)

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .affine (2,7,8,9)

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .affine (4,5,7,8)

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .plucker ⟨4,0,2,3,9⟩

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .affine (0,2,4,7)

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .affine (1,4,7,9)

def clause44 : Clause := [(relation44.index facts true).getD []]

def terms45 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause45 : Clause := [(terms45.index facts).getD []]

theorem clause45_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause45).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms45 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms45,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation46 : Relation := .plucker ⟨4,0,1,3,9⟩

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .plucker ⟨7,0,2,8,9⟩

def clause47 : Clause := [(relation47.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47]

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
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   clause20_holds S hs,
   clause21_holds S hs,
   clause22_holds S hs,
   clause23_holds S hs,
   clause24_holds S hs,
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   clause45_holds S hs,
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[5, 9],⟨areaIndex (4,7,8),false,(280287/1000000)⟩⟩, .regular ⟨.polynomial 1,[8, 38, 21],⟨areaIndex (0,2,8),false,(509577/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[51, 40, 48, 45, 10],⟨areaIndex (0,2,5),true,(94949/1000000)⟩⟩, .regular ⟨.polynomial 3,[46, 37, 45, 40, 8],⟨areaIndex (0,2,8),true,(114911/500000)⟩⟩,
   .regular ⟨.polynomial 4,[42, 24, 41, 26, 11],⟨areaIndex (4,5,8),true,(25661/250000)⟩⟩, .regular ⟨.polynomial 5,[42, 24, 41, 25, 12],⟨areaIndex (4,8,9),true,(114723/500000)⟩⟩,
   .regular ⟨.polynomial 6,[45, 26, 43, 30, 4],⟨areaIndex (3,4,8),true,(101837/1000000)⟩⟩, .regular ⟨.polynomial 7,[27, 17, 25, 2, 6],⟨areaIndex (2,5,8),true,(12663/100000)⟩⟩,
   .regular ⟨.polynomial 8,[49, 35, 22, 53, 44, 37, 14],⟨areaIndex (1,4,7),true,(125947/1000000)⟩⟩, .regular ⟨.polynomial 9,[52, 19, 47, 27, 6, 20, 10],⟨areaIndex (0,7,8),true,(93039/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[53, 19, 30, 45, 47, 27, 8],⟨areaIndex (4,7,9),true,(194549/1000000)⟩⟩, .regular ⟨.polynomial 11,[18, 7, 48],⟨areaIndex (2,4,8),false,(111751/200000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(111751/200000)⟩, ⟨areaIndex (4,7,9),true,(194549/1000000)⟩, ⟨areaIndex (0,7,8),true,(93039/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(125947/1000000)⟩, ⟨areaIndex (2,5,8),true,(12663/100000)⟩, ⟨areaIndex (3,4,8),true,(101837/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(114723/500000)⟩, ⟨areaIndex (4,5,8),true,(25661/250000)⟩, ⟨areaIndex (0,2,8),true,(114911/500000)⟩,
   ⟨areaIndex (0,2,5),true,(94949/1000000)⟩, ⟨areaIndex (0,2,8),false,(509577/1000000)⟩, ⟨areaIndex (4,7,8),false,(280287/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[19, 48, 12],⟨areaIndex (0,2,9),false,(307751/500000)⟩⟩, .regular ⟨.polynomial 13,[52, 50, 6],⟨areaIndex (0,3,4),true,(287837/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[51, 4, 25],⟨areaIndex (0,4,7),true,(279039/1000000)⟩⟩, .regular ⟨.polynomial 15,[20, 50, 4],⟨areaIndex (0,4,7),false,(148147/250000)⟩⟩,
   .regular ⟨.polynomial 16,[53, 21, 10],⟨areaIndex (0,8,9),false,(557691/1000000)⟩⟩, .regular ⟨.polynomial 17,[7, 52, 26],⟨areaIndex (0,8,9),true,(279039/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[50, 9, 39],⟨areaIndex (1,2,4),true,(311947/1000000)⟩⟩, .regular ⟨.polynomial 19,[20, 39, 11],⟨areaIndex (4,5,8),false,(475947/1000000)⟩⟩,
   .support 20 ⟨areaIndex (2,8,9), areaIndex (0,8,9), areaIndex (0,2,9), (1023/1000)⟩ [36, 3] ⟨areaIndex (0,2,9),true,(63451/500000)⟩, .support 21 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [37, 9] ⟨areaIndex (2,4,9),true,(31653/250000)⟩,
   .regular ⟨.polynomial 22,[55],⟨areaIndex (1,2,5),true,(279/1000)⟩⟩, .regular ⟨.polynomial 23,[38],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(279/1000)⟩, ⟨areaIndex (2,4,9),true,(31653/250000)⟩,
   ⟨areaIndex (0,2,9),true,(63451/500000)⟩, ⟨areaIndex (4,5,8),false,(475947/1000000)⟩, ⟨areaIndex (1,2,4),true,(311947/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(279039/1000000)⟩, ⟨areaIndex (0,8,9),false,(557691/1000000)⟩, ⟨areaIndex (0,4,7),false,(148147/250000)⟩,
   ⟨areaIndex (0,4,7),true,(279039/1000000)⟩, ⟨areaIndex (0,3,4),true,(287837/1000000)⟩, ⟨areaIndex (0,2,9),false,(307751/500000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,4), 8,0,9, true⟩,[31, 44, 61, 20, 3, 29],⟨areaIndex (0,8,9),false,(247679/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,3,4, false⟩,[32, 45, 62, 21, 11, 51],⟨areaIndex (3,4,8),true,(51793/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,4,9, true⟩,[33, 46, 63, 22, 62, 4],⟨areaIndex (4,8,9),true,(7281/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[32, 16, 62, 12, 76, 8, 58],⟨areaIndex (1,2,7),true,(23227/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,2,4, true⟩,[33, 1, 10, 65, 35, 6],⟨areaIndex (2,4,8),false,(495551/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,2,9, true⟩,[34, 2, 11, 66, 16, 29],⟨areaIndex (2,8,9),false,(122749/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,4,9, false⟩,[35, 3, 12, 67, 35],⟨areaIndex (4,8,9),false,(254049/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[6, 40, 66, 21, 17, 5, 45],⟨areaIndex (3,4,7),true,(65783/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,3,9, true⟩,[36, 53, 23, 4, 60, 55, 46],⟨areaIndex (3,7,9),true,(57647/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[36, 0, 60, 62, 77, 72, 15],⟨areaIndex (0,7,8),true,(58789/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[10, 47, 26, 58, 83, 82, 80],⟨areaIndex (0,1,8),true,(4157/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,5, true⟩,[36, 30, 27, 55, 11, 50],⟨areaIndex (3,5,8),false,(238157/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,5,8),false,(238157/500000)⟩, ⟨areaIndex (0,1,8),true,(4157/40000)⟩, ⟨areaIndex (0,7,8),true,(58789/500000)⟩,
   ⟨areaIndex (3,7,9),true,(57647/500000)⟩, ⟨areaIndex (3,4,7),true,(65783/500000)⟩, ⟨areaIndex (4,8,9),false,(254049/500000)⟩,
   ⟨areaIndex (2,8,9),false,(122749/250000)⟩, ⟨areaIndex (2,4,8),false,(495551/1000000)⟩, ⟨areaIndex (1,2,7),true,(23227/200000)⟩,
   ⟨areaIndex (4,8,9),true,(7281/31250)⟩, ⟨areaIndex (3,4,8),true,(51793/500000)⟩, ⟨areaIndex (0,8,9),false,(247679/500000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,8), 7,0,1, false⟩,[7, 47, 54, 57, 85, 83, 1],⟨areaIndex (0,1,7),true,(107923/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[8, 48, 55, 58, 59, 29],⟨areaIndex (2,5,7),true,(154007/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,5, true⟩,[9, 49, 56, 59, 14, 53, 2],⟨areaIndex (3,5,7),false,(79813/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,4,5, true⟩,[10, 50, 57, 60, 40, 19],⟨areaIndex (4,5,7),false,(80001/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,4, true⟩,[10, 49, 57, 58, 83, 77, 76],⟨areaIndex (0,4,7),true,(320671/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,4,8, false⟩,[11, 50, 58, 59, 61, 14],⟨areaIndex (4,7,8),true,(6061/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[3, 52, 54, 55, 90, 88, 5],⟨areaIndex (0,1,8),true,(106571/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,5, true⟩,[3, 53, 1, 38, 58, 4],⟨areaIndex (3,5,8),false,(435461/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[10, 62],⟨areaIndex (0,2,4),true,(179357/250000)⟩⟩, .regular ⟨.polynomial 0,[3, 54],⟨areaIndex (0,4,9),true,(348413/500000)⟩⟩,
   .regular ⟨.polynomial 25,[85, 83, 20],⟨areaIndex (0,3,4),true,(144793/500000)⟩⟩, .regular ⟨.polynomial 26,[13, 82, 56],⟨areaIndex (0,8,9),true,(151789/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(151789/500000)⟩, ⟨areaIndex (0,3,4),true,(144793/500000)⟩, ⟨areaIndex (0,4,9),true,(348413/500000)⟩,
   ⟨areaIndex (0,2,4),true,(179357/250000)⟩, ⟨areaIndex (3,5,8),false,(435461/1000000)⟩, ⟨areaIndex (0,1,8),true,(106571/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(6061/62500)⟩, ⟨areaIndex (0,4,7),true,(320671/1000000)⟩, ⟨areaIndex (4,5,7),false,(80001/125000)⟩,
   ⟨areaIndex (3,5,7),false,(79813/125000)⟩, ⟨areaIndex (2,5,7),true,(154007/1000000)⟩, ⟨areaIndex (0,1,7),true,(107923/1000000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 27,[49, 69, 10],⟨areaIndex (4,5,7),false,(63457/100000)⟩⟩, .regular ⟨.polynomial 28,[70, 67, 7],⟨areaIndex (2,4,8),true,(8843/31250)⟩⟩,
   .regular ⟨.polynomial 3,[5, 2, 29, 87, 55],⟨areaIndex (0,2,8),true,(52173/200000)⟩⟩, .regular ⟨.polynomial 29,[77, 13, 76, 72, 52],⟨areaIndex (2,3,7),true,(93899/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[5, 2, 89, 78, 59],⟨areaIndex (3,4,8),true,(52723/500000)⟩⟩, .regular ⟨.polynomial 5,[90, 31, 7, 3, 60],⟨areaIndex (4,8,9),true,(237029/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[75, 63, 72, 43, 53],⟨areaIndex (2,7,9),true,(95409/1000000)⟩⟩, .regular ⟨.polynomial 32,[5, 64, 73, 1, 25],⟨areaIndex (4,7,8),true,(49247/500000)⟩⟩,
   .regular ⟨.polynomial 33,[18, 93, 66, 11, 74, 94, 40],⟨areaIndex (2,5,8),true,(151357/1000000)⟩⟩, .regular ⟨.polynomial 34,[87, 19, 25, 34, 86, 79, 33],⟨areaIndex (1,4,7),true,(27861/200000)⟩⟩,
   .regular ⟨.polynomial 35,[95, 3, 10, 79, 12, 76, 27],⟨areaIndex (0,2,7),true,(50143/250000)⟩⟩, .regular ⟨.polynomial 36,[107, 48, 88, 13, 22, 73, 61],⟨areaIndex (0,3,7),true,(25801/200000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(25801/200000)⟩, ⟨areaIndex (0,2,7),true,(50143/250000)⟩, ⟨areaIndex (1,4,7),true,(27861/200000)⟩,
   ⟨areaIndex (2,5,8),true,(151357/1000000)⟩, ⟨areaIndex (4,7,8),true,(49247/500000)⟩, ⟨areaIndex (2,7,9),true,(95409/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(237029/1000000)⟩, ⟨areaIndex (3,4,8),true,(52723/500000)⟩, ⟨areaIndex (2,3,7),true,(93899/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(52173/200000)⟩, ⟨areaIndex (2,4,8),true,(8843/31250)⟩, ⟨areaIndex (4,5,7),false,(63457/100000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 10,[15, 69, 10, 95, 97, 5, 58],⟨areaIndex (4,7,9),true,(19999/100000)⟩⟩, .regular ⟨.polynomial 12,[68, 15, 61],⟨areaIndex (0,2,9),false,(153169/250000)⟩⟩,
   .regular ⟨.polynomial 13,[101, 99, 9],⟨areaIndex (0,3,4),true,(145723/500000)⟩⟩, .regular ⟨.polynomial 37,[3, 98, 30],⟨areaIndex (0,3,9),true,(337299/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[69, 99, 3],⟨areaIndex (0,4,7),false,(587147/1000000)⟩⟩, .regular ⟨.polynomial 16,[102, 70, 17],⟨areaIndex (4,8,9),false,(483559/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[38, 95, 14],⟨areaIndex (1,2,3),true,(151517/500000)⟩⟩, .regular ⟨.polynomial 18,[39, 9, 88],⟨areaIndex (1,2,4),true,(8711/25000)⟩⟩,
   .regular ⟨.polynomial 39,[89, 86, 12],⟨areaIndex (2,4,8),true,(142247/500000)⟩⟩, .regular ⟨.polynomial 40,[87, 14, 78],⟨areaIndex (2,8,9),true,(281409/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[21, 14, 80],⟨areaIndex (4,5,8),false,(110769/250000)⟩⟩, .support 20 ⟨areaIndex (2,8,9), areaIndex (0,8,9), areaIndex (0,2,9), (1023/1000)⟩ [1, 46] ⟨areaIndex (0,2,9),true,(18143/125000)⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(18143/125000)⟩, ⟨areaIndex (4,5,8),false,(110769/250000)⟩, ⟨areaIndex (2,8,9),true,(281409/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(142247/500000)⟩, ⟨areaIndex (1,2,4),true,(8711/25000)⟩, ⟨areaIndex (1,2,3),true,(151517/500000)⟩,
   ⟨areaIndex (4,8,9),false,(483559/1000000)⟩, ⟨areaIndex (0,4,7),false,(587147/1000000)⟩, ⟨areaIndex (0,3,9),true,(337299/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(145723/500000)⟩, ⟨areaIndex (0,2,9),false,(153169/250000)⟩, ⟨areaIndex (4,7,9),true,(19999/100000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.support 21 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [2, 43] ⟨areaIndex (2,4,9),true,(145091/1000000)⟩, .regular ⟨.polynomial 22,[6],⟨areaIndex (1,2,5),true,(151517/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[81, 95, 33, 15, 10, 97, 88],⟨areaIndex (3,7,9),true,(118771/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,0,2, true⟩,[82, 6, 112, 24, 82],⟨areaIndex (0,2,8),false,(504083/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,0,9, true⟩,[83, 7, 113, 25, 4, 81],⟨areaIndex (0,8,9),false,(121987/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,3,4, false⟩,[84, 8, 114, 26, 14, 103],⟨areaIndex (3,4,8),true,(21309/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,4,5, false⟩,[85, 9, 115, 27, 116, 100],⟨areaIndex (4,5,8),true,(12903/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,4,9, true⟩,[86, 10, 116, 28, 33, 6],⟨areaIndex (4,8,9),true,(120089/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[85, 19, 115, 39, 129, 12, 111],⟨areaIndex (1,2,7),true,(119991/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,2,4, true⟩,[86, 1, 33, 118, 88, 8],⟨areaIndex (2,4,8),false,(23451/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,2,9, true⟩,[87, 2, 34, 119, 20, 82],⟨areaIndex (2,8,9),false,(484213/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[6, 92, 118, 49, 20, 5, 97],⟨areaIndex (3,4,7),true,(33351/250000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(33351/250000)⟩, ⟨areaIndex (2,8,9),false,(484213/1000000)⟩, ⟨areaIndex (2,4,8),false,(23451/50000)⟩,
   ⟨areaIndex (1,2,7),true,(119991/1000000)⟩, ⟨areaIndex (4,8,9),true,(120089/500000)⟩, ⟨areaIndex (4,5,8),true,(12903/125000)⟩,
   ⟨areaIndex (3,4,8),true,(21309/200000)⟩, ⟨areaIndex (0,8,9),false,(121987/250000)⟩, ⟨areaIndex (0,2,8),false,(504083/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(118771/1000000)⟩, ⟨areaIndex (1,2,5),true,(151517/500000)⟩, ⟨areaIndex (2,4,9),true,(145091/1000000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[87, 9, 111, 113, 41, 123, 36],⟨areaIndex (0,7,8),true,(123109/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,0,1, false⟩,[3, 29, 103, 106, 134, 132, 42],⟨areaIndex (0,1,7),true,(27323/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[4, 30, 104, 107, 108, 29],⟨areaIndex (2,5,7),true,(83811/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,5, true⟩,[5, 31, 105, 108, 63, 102, 43],⟨areaIndex (3,5,7),false,(123043/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,4,5, true⟩,[6, 32, 106, 109, 89, 17],⟨areaIndex (4,5,7),false,(24793/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,4,9, false⟩,[7, 33, 107, 110, 89, 23],⟨areaIndex (4,7,9),false,(187997/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,4, true⟩,[7, 99, 35, 108, 45, 127, 44],⟨areaIndex (0,4,7),true,(328903/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,4,8, false⟩,[8, 100, 36, 109, 22, 11],⟨areaIndex (4,7,8),true,(10077/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[4, 102, 104, 105, 140, 138, 6],⟨areaIndex (0,1,8),true,(107291/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,5, true⟩,[4, 103, 1, 14, 108, 5],⟨areaIndex (3,5,8),false,(408933/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[9, 112],⟨areaIndex (0,2,4),true,(722959/1000000)⟩⟩, .regular ⟨.polynomial 0,[3, 104],⟨areaIndex (0,4,9),true,(35031/50000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(35031/50000)⟩, ⟨areaIndex (0,2,4),true,(722959/1000000)⟩, ⟨areaIndex (3,5,8),false,(408933/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(107291/1000000)⟩, ⟨areaIndex (4,7,8),true,(10077/100000)⟩, ⟨areaIndex (0,4,7),true,(328903/1000000)⟩,
   ⟨areaIndex (4,7,9),false,(187997/500000)⟩, ⟨areaIndex (4,5,7),false,(24793/40000)⟩, ⟨areaIndex (3,5,7),false,(123043/200000)⟩,
   ⟨areaIndex (2,5,7),true,(83811/500000)⟩, ⟨areaIndex (0,1,7),true,(27323/250000)⟩, ⟨areaIndex (0,7,8),true,(123109/1000000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 25,[135, 133, 18],⟨areaIndex (0,3,4),true,(58509/200000)⟩⟩, .regular ⟨.polynomial 26,[12, 132, 106],⟨areaIndex (0,8,9),true,(309109/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[119, 116, 6],⟨areaIndex (2,4,8),true,(28677/100000)⟩⟩, .regular ⟨.polynomial 29,[125, 12, 124, 120, 100],⟨areaIndex (2,3,7),true,(5983/62500)⟩⟩,
   .regular ⟨.polynomial 30,[3, 1, 137, 126, 107],⟨areaIndex (3,4,8),true,(21531/200000)⟩⟩, .regular ⟨.polynomial 42,[6, 115, 4, 28, 106],⟨areaIndex (2,3,4),true,(124617/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[139, 29, 6, 3, 109],⟨areaIndex (4,8,9),true,(60803/250000)⟩⟩, .regular ⟨.polynomial 31,[124, 112, 121, 42, 102],⟨areaIndex (2,7,9),true,(48607/500000)⟩⟩,
   .regular ⟨.polynomial 32,[5, 113, 122, 1, 21],⟨areaIndex (4,7,8),true,(10179/100000)⟩⟩, .regular ⟨.polynomial 33,[18, 142, 115, 10, 123, 143, 40],⟨areaIndex (2,5,8),true,(9737/62500)⟩⟩,
   .regular ⟨.polynomial 34,[136, 19, 22, 32, 135, 128, 82],⟨areaIndex (1,4,7),true,(145851/1000000)⟩⟩, .regular ⟨.polynomial 35,[144, 3, 9, 128, 11, 125, 41],⟨areaIndex (0,2,7),true,(212891/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(212891/1000000)⟩, ⟨areaIndex (1,4,7),true,(145851/1000000)⟩, ⟨areaIndex (2,5,8),true,(9737/62500)⟩,
   ⟨areaIndex (4,7,8),true,(10179/100000)⟩, ⟨areaIndex (2,7,9),true,(48607/500000)⟩, ⟨areaIndex (4,8,9),true,(60803/250000)⟩,
   ⟨areaIndex (2,3,4),true,(124617/1000000)⟩, ⟨areaIndex (3,4,8),true,(21531/200000)⟩, ⟨areaIndex (2,3,7),true,(5983/62500)⟩,
   ⟨areaIndex (2,4,8),true,(28677/100000)⟩, ⟨areaIndex (0,8,9),true,(309109/1000000)⟩, ⟨areaIndex (0,3,4),true,(58509/200000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 36,[156, 47, 137, 12, 22, 122, 110],⟨areaIndex (0,3,7),true,(130689/1000000)⟩⟩, .regular ⟨.polynomial 10,[14, 118, 10, 144, 146, 5, 19],⟨areaIndex (0,2,8),true,(68449/250000)⟩⟩,
   .regular ⟨.polynomial 10,[15, 119, 11, 145, 147, 6, 34],⟨areaIndex (4,7,9),true,(204223/1000000)⟩⟩, .regular ⟨.polynomial 43,[118, 3, 132],⟨areaIndex (0,4,7),false,(287843/500000)⟩⟩,
   .regular ⟨.polynomial 12,[119, 16, 112],⟨areaIndex (0,2,9),false,(304441/500000)⟩⟩, .regular ⟨.polynomial 13,[152, 150, 12],⟨areaIndex (0,3,4),true,(58731/200000)⟩⟩,
   .regular ⟨.polynomial 37,[5, 149, 39],⟨areaIndex (0,3,9),true,(17123/50000)⟩⟩, .regular ⟨.polynomial 16,[152, 120, 17],⟨areaIndex (4,8,9),false,(119507/250000)⟩⟩,
   .regular ⟨.polynomial 38,[35, 145, 16],⟨areaIndex (1,2,3),true,(308719/1000000)⟩⟩, .regular ⟨.polynomial 18,[36, 10, 138],⟨areaIndex (1,2,4),true,(179421/500000)⟩⟩,
   .regular ⟨.polynomial 44,[11, 145, 7],⟨areaIndex (1,4,9),true,(221537/500000)⟩⟩, .regular ⟨.polynomial 39,[140, 137, 14],⟨areaIndex (2,4,8),true,(28779/100000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(28779/100000)⟩, ⟨areaIndex (1,4,9),true,(221537/500000)⟩, ⟨areaIndex (1,2,4),true,(179421/500000)⟩,
   ⟨areaIndex (1,2,3),true,(308719/1000000)⟩, ⟨areaIndex (4,8,9),false,(119507/250000)⟩, ⟨areaIndex (0,3,9),true,(17123/50000)⟩,
   ⟨areaIndex (0,3,4),true,(58731/200000)⟩, ⟨areaIndex (0,2,9),false,(304441/500000)⟩, ⟨areaIndex (0,4,7),false,(287843/500000)⟩,
   ⟨areaIndex (4,7,9),true,(204223/1000000)⟩, ⟨areaIndex (0,2,8),true,(68449/250000)⟩, ⟨areaIndex (0,3,7),true,(130689/1000000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 40,[138, 16, 129],⟨areaIndex (2,8,9),true,(141607/500000)⟩⟩, .regular ⟨.polynomial 41,[32, 16, 131],⟨areaIndex (4,5,8),false,(85007/200000)⟩⟩,
   .support 20 ⟨areaIndex (2,8,9), areaIndex (0,8,9), areaIndex (0,2,9), (1023/1000)⟩ [1, 45] ⟨areaIndex (0,2,9),true,(148127/1000000)⟩, .support 21 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [2, 41] ⟨areaIndex (2,4,9),true,(153367/1000000)⟩,
   .regular ⟨.polynomial 22,[7],⟨areaIndex (1,2,5),true,(308719/1000000)⟩⟩, .regular ⟨.polynomial 45,[23],⟨areaIndex (2,4,5),false,(875383/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[133, 147, 35, 18, 11, 149, 140],⟨areaIndex (3,7,9),true,(29829/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,0,2, true⟩,[134, 7, 164, 17, 134],⟨areaIndex (0,2,8),false,(500787/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,0,9, true⟩,[135, 8, 165, 18, 5, 133],⟨areaIndex (0,8,9),false,(484343/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,3,4, false⟩,[136, 9, 166, 19, 15, 27],⟨areaIndex (3,4,8),true,(109009/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,4,5, false⟩,[137, 10, 167, 20, 168, 152],⟨areaIndex (4,5,8),true,(103571/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,4,9, true⟩,[138, 11, 168, 21, 35, 7],⟨areaIndex (4,8,9),true,(48979/200000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(48979/200000)⟩, ⟨areaIndex (4,5,8),true,(103571/1000000)⟩, ⟨areaIndex (3,4,8),true,(109009/1000000)⟩,
   ⟨areaIndex (0,8,9),false,(484343/1000000)⟩, ⟨areaIndex (0,2,8),false,(500787/1000000)⟩, ⟨areaIndex (3,7,9),true,(29829/250000)⟩,
   ⟨areaIndex (2,4,5),false,(875383/1000000)⟩, ⟨areaIndex (1,2,5),true,(308719/1000000)⟩, ⟨areaIndex (2,4,9),true,(153367/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(148127/1000000)⟩, ⟨areaIndex (4,5,8),false,(85007/200000)⟩, ⟨areaIndex (2,8,9),true,(141607/500000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[137, 21, 167, 41, 181, 14, 163],⟨areaIndex (1,2,7),true,(12109/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,2,4, true⟩,[138, 1, 35, 170, 140, 9],⟨areaIndex (2,4,8),false,(92521/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,2,9, true⟩,[139, 2, 36, 171, 21, 134],⟨areaIndex (2,8,9),false,(15031/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[6, 144, 170, 50, 21, 5, 149],⟨areaIndex (3,4,7),true,(67301/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[139, 9, 163, 165, 43, 175, 38],⟨areaIndex (0,7,8),true,(123973/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,0,1, false⟩,[3, 32, 155, 158, 186, 184, 44],⟨areaIndex (0,1,7),true,(109663/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,0,8, false⟩,[4, 33, 156, 159, 10, 175],⟨areaIndex (0,7,8),false,(280739/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[5, 34, 157, 160, 161, 33],⟨areaIndex (2,5,7),true,(85419/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,5, true⟩,[6, 35, 158, 161, 116, 155, 46],⟨areaIndex (3,5,7),false,(151459/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,4,5, true⟩,[7, 36, 159, 162, 15, 19],⟨areaIndex (4,5,7),false,(121773/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,4,9, false⟩,[8, 37, 160, 163, 142, 26],⟨areaIndex (4,7,9),false,(370903/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,4, true⟩,[8, 152, 39, 161, 48, 180, 47],⟨areaIndex (0,4,7),true,(166143/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(166143/500000)⟩, ⟨areaIndex (4,7,9),false,(370903/1000000)⟩, ⟨areaIndex (4,5,7),false,(121773/200000)⟩,
   ⟨areaIndex (3,5,7),false,(151459/250000)⟩, ⟨areaIndex (2,5,7),true,(85419/500000)⟩, ⟨areaIndex (0,7,8),false,(280739/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(109663/1000000)⟩, ⟨areaIndex (0,7,8),true,(123973/1000000)⟩, ⟨areaIndex (3,4,7),true,(67301/500000)⟩,
   ⟨areaIndex (2,8,9),false,(15031/31250)⟩, ⟨areaIndex (2,4,8),false,(92521/200000)⟩, ⟨areaIndex (1,2,7),true,(12109/100000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,8), 7,4,8, false⟩,[9, 153, 40, 162, 24, 12],⟨areaIndex (4,7,8),true,(51497/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[4, 155, 157, 158, 193, 191, 7],⟨areaIndex (0,1,8),true,(10757/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,5, true⟩,[4, 156, 1, 15, 161, 5],⟨areaIndex (3,5,8),false,(99153/250000)⟩⟩, .regular ⟨.polynomial 24,[10, 165],⟨areaIndex (0,2,4),true,(723823/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[3, 157],⟨areaIndex (0,4,9),true,(175711/250000)⟩⟩, .regular ⟨.polynomial 25,[188, 186, 19],⟨areaIndex (0,3,4),true,(295009/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[13, 185, 159],⟨areaIndex (0,8,9),true,(309973/1000000)⟩⟩, .regular ⟨.polynomial 28,[172, 169, 6],⟨areaIndex (2,4,8),true,(144497/500000)⟩⟩,
   .regular ⟨.polynomial 29,[50, 12, 177, 173, 26],⟨areaIndex (2,3,7),true,(1961/20000)⟩⟩, .regular ⟨.polynomial 46,[200, 167, 3, 34, 158],⟨areaIndex (1,3,4),true,(165587/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[4, 2, 191, 52, 161],⟨areaIndex (3,4,8),true,(54927/500000)⟩⟩, .regular ⟨.polynomial 42,[7, 169, 5, 31, 160],⟨areaIndex (2,3,4),true,(127889/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(127889/1000000)⟩, ⟨areaIndex (3,4,8),true,(54927/500000)⟩, ⟨areaIndex (1,3,4),true,(165587/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(1961/20000)⟩, ⟨areaIndex (2,4,8),true,(144497/500000)⟩, ⟨areaIndex (0,8,9),true,(309973/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(295009/1000000)⟩, ⟨areaIndex (0,4,9),true,(175711/250000)⟩, ⟨areaIndex (0,2,4),true,(723823/1000000)⟩,
   ⟨areaIndex (3,5,8),false,(99153/250000)⟩, ⟨areaIndex (0,1,8),true,(10757/100000)⟩, ⟨areaIndex (4,7,8),true,(51497/500000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 5,[193, 32, 7, 4, 163],⟨areaIndex (4,8,9),true,(246581/1000000)⟩⟩, .regular ⟨.polynomial 47,[49, 166, 192, 175, 18],⟨areaIndex (2,7,9),true,(25333/250000)⟩⟩,
   .regular ⟨.polynomial 32,[6, 167, 176, 1, 23],⟨areaIndex (4,7,8),true,(103553/1000000)⟩⟩, .regular ⟨.polynomial 33,[19, 196, 169, 11, 177, 197, 47],⟨areaIndex (2,5,8),true,(159553/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[6, 20, 24, 35, 189, 182, 136],⟨areaIndex (1,4,7),true,(148163/1000000)⟩⟩, .regular ⟨.polynomial 35,[198, 3, 10, 182, 12, 179, 45],⟨areaIndex (0,2,7),true,(54189/250000)⟩⟩,
   .regular ⟨.polynomial 36,[210, 51, 191, 13, 24, 176, 164],⟨areaIndex (0,3,7),true,(131841/1000000)⟩⟩, .regular ⟨.polynomial 10,[15, 172, 11, 198, 200, 5, 20],⟨areaIndex (0,2,8),true,(279361/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[16, 173, 12, 199, 201, 6, 36],⟨areaIndex (4,7,9),true,(103453/500000)⟩⟩, .regular ⟨.polynomial 43,[172, 3, 186],⟨areaIndex (0,4,7),false,(571821/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[173, 17, 166],⟨areaIndex (0,2,9),false,(303329/500000)⟩⟩, .regular ⟨.polynomial 13,[206, 204, 12],⟨areaIndex (0,3,4),true,(147927/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(147927/500000)⟩, ⟨areaIndex (0,2,9),false,(303329/500000)⟩, ⟨areaIndex (0,4,7),false,(571821/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(103453/500000)⟩, ⟨areaIndex (0,2,8),true,(279361/1000000)⟩, ⟨areaIndex (0,3,7),true,(131841/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(54189/250000)⟩, ⟨areaIndex (1,4,7),true,(148163/1000000)⟩, ⟨areaIndex (2,5,8),true,(159553/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(103553/1000000)⟩, ⟨areaIndex (2,7,9),true,(25333/250000)⟩, ⟨areaIndex (4,8,9),true,(246581/1000000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 37,[5, 203, 41],⟨areaIndex (0,3,9),true,(344157/1000000)⟩⟩, .regular ⟨.polynomial 16,[206, 174, 18],⟨areaIndex (4,8,9),false,(119291/250000)⟩⟩,
   .regular ⟨.polynomial 38,[37, 199, 17],⟨areaIndex (1,2,3),true,(15607/50000)⟩⟩, .regular ⟨.polynomial 18,[38, 10, 192],⟨areaIndex (1,2,4),true,(362253/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[11, 199, 7],⟨areaIndex (1,4,9),true,(448069/1000000)⟩⟩, .regular ⟨.polynomial 39,[194, 191, 14],⟨areaIndex (2,4,8),true,(289553/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[192, 16, 183],⟨areaIndex (2,8,9),true,(71833/250000)⟩⟩, .regular ⟨.polynomial 41,[33, 16, 185],⟨areaIndex (4,5,8),false,(51539/125000)⟩⟩,
   .support 20 ⟨areaIndex (2,8,9), areaIndex (0,8,9), areaIndex (0,2,9), (1023/1000)⟩ [1, 47] ⟨areaIndex (0,2,9),true,(151293/1000000)⟩, .support 21 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [2, 43] ⟨areaIndex (2,4,9),true,(157399/1000000)⟩,
   .regular ⟨.polynomial 22,[7],⟨areaIndex (1,2,5),true,(15607/50000)⟩⟩, .regular ⟨.polynomial 45,[23],⟨areaIndex (2,4,5),false,(872111/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(872111/1000000)⟩, ⟨areaIndex (1,2,5),true,(15607/50000)⟩, ⟨areaIndex (2,4,9),true,(157399/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(151293/1000000)⟩, ⟨areaIndex (4,5,8),false,(51539/125000)⟩, ⟨areaIndex (2,8,9),true,(71833/250000)⟩,
   ⟨areaIndex (2,4,8),true,(289553/1000000)⟩, ⟨areaIndex (1,4,9),true,(448069/1000000)⟩, ⟨areaIndex (1,2,4),true,(362253/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(15607/50000)⟩, ⟨areaIndex (4,8,9),false,(119291/250000)⟩, ⟨areaIndex (0,3,9),true,(344157/1000000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[187, 201, 36, 18, 11, 203, 194],⟨areaIndex (3,7,9),true,(23899/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,0,2, true⟩,[188, 7, 218, 17, 188],⟨areaIndex (0,2,8),false,(31189/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,0,9, true⟩,[189, 8, 219, 18, 5, 187],⟨areaIndex (0,8,9),false,(482249/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,3,4, false⟩,[190, 9, 220, 19, 15, 27],⟨areaIndex (3,4,8),true,(13833/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,4,5, false⟩,[191, 10, 221, 20, 222, 206],⟨areaIndex (4,5,8),true,(103757/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,4,9, true⟩,[192, 11, 222, 21, 36, 7],⟨areaIndex (4,8,9),true,(61863/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[191, 21, 221, 42, 235, 14, 217],⟨areaIndex (1,2,7),true,(2429/20000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,2,4, true⟩,[192, 1, 36, 224, 194, 9],⟨areaIndex (2,4,8),false,(230657/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,2,9, true⟩,[193, 2, 37, 225, 21, 188],⟨areaIndex (2,8,9),false,(59951/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[6, 198, 224, 52, 21, 5, 203],⟨areaIndex (3,4,7),true,(67763/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[193, 9, 217, 219, 44, 229, 39],⟨areaIndex (0,7,8),true,(62069/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,0,1, false⟩,[3, 32, 209, 212, 240, 238, 45],⟨areaIndex (0,1,7),true,(54883/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(54883/500000)⟩, ⟨areaIndex (0,7,8),true,(62069/500000)⟩, ⟨areaIndex (3,4,7),true,(67763/500000)⟩,
   ⟨areaIndex (2,8,9),false,(59951/125000)⟩, ⟨areaIndex (2,4,8),false,(230657/500000)⟩, ⟨areaIndex (1,2,7),true,(2429/20000)⟩,
   ⟨areaIndex (4,8,9),true,(61863/250000)⟩, ⟨areaIndex (4,5,8),true,(103757/1000000)⟩, ⟨areaIndex (3,4,8),true,(13833/125000)⟩,
   ⟨areaIndex (0,8,9),false,(482249/1000000)⟩, ⟨areaIndex (0,2,8),false,(31189/62500)⟩, ⟨areaIndex (3,7,9),true,(23899/200000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,8), 7,0,8, false⟩,[4, 33, 210, 213, 10, 229],⟨areaIndex (0,7,8),false,(279071/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[5, 34, 211, 214, 215, 33],⟨areaIndex (2,5,7),true,(86037/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,5, true⟩,[6, 35, 212, 215, 170, 209, 47],⟨areaIndex (3,5,7),false,(602509/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,4,5, true⟩,[7, 36, 213, 216, 15, 19],⟨areaIndex (4,5,7),false,(603601/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,4,9, false⟩,[8, 37, 214, 217, 196, 26],⟨areaIndex (4,7,9),false,(92479/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,4, true⟩,[8, 206, 39, 215, 49, 234, 48],⟨areaIndex (0,4,7),true,(13343/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,4,8, false⟩,[9, 207, 40, 216, 24, 12],⟨areaIndex (4,7,8),true,(104129/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[4, 209, 211, 212, 247, 245, 7],⟨areaIndex (0,1,8),true,(53833/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,5, true⟩,[4, 210, 1, 15, 215, 5],⟨areaIndex (3,5,8),false,(24463/62500)⟩⟩, .regular ⟨.polynomial 24,[10, 219],⟨areaIndex (0,2,4),true,(180997/250000)⟩⟩,
   .regular ⟨.polynomial 0,[3, 211],⟨areaIndex (0,4,9),true,(703979/1000000)⟩⟩, .regular ⟨.polynomial 25,[242, 240, 19],⟨areaIndex (0,3,4),true,(37083/125000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(37083/125000)⟩, ⟨areaIndex (0,4,9),true,(703979/1000000)⟩, ⟨areaIndex (0,2,4),true,(180997/250000)⟩,
   ⟨areaIndex (3,5,8),false,(24463/62500)⟩, ⟨areaIndex (0,1,8),true,(53833/500000)⟩, ⟨areaIndex (4,7,8),true,(104129/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(13343/40000)⟩, ⟨areaIndex (4,7,9),false,(92479/250000)⟩, ⟨areaIndex (4,5,7),false,(603601/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(602509/1000000)⟩, ⟨areaIndex (2,5,7),true,(86037/500000)⟩, ⟨areaIndex (0,7,8),false,(279071/1000000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 26,[13, 239, 213],⟨areaIndex (0,8,9),true,(155069/500000)⟩⟩, .regular ⟨.polynomial 28,[226, 223, 6],⟨areaIndex (2,4,8),true,(290129/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[50, 12, 231, 227, 26],⟨areaIndex (2,3,7),true,(2481/25000)⟩⟩, .regular ⟨.polynomial 46,[254, 221, 3, 34, 212],⟨areaIndex (1,3,4),true,(168103/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[4, 2, 245, 52, 215],⟨areaIndex (3,4,8),true,(27781/250000)⟩⟩, .regular ⟨.polynomial 42,[7, 223, 5, 31, 214],⟨areaIndex (2,3,4),true,(64777/500000)⟩⟩,
   .regular ⟨.polynomial 5,[247, 32, 7, 4, 217],⟨areaIndex (4,8,9),true,(49657/200000)⟩⟩, .regular ⟨.polynomial 47,[49, 220, 246, 229, 18],⟨areaIndex (2,7,9),true,(4129/40000)⟩⟩,
   .regular ⟨.polynomial 32,[6, 221, 230, 1, 23],⟨areaIndex (4,7,8),true,(52201/500000)⟩⟩, .regular ⟨.polynomial 33,[19, 250, 223, 11, 231, 251, 47],⟨areaIndex (2,5,8),true,(160859/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[6, 20, 24, 35, 243, 236, 190],⟨areaIndex (1,4,7),true,(37423/250000)⟩⟩, .regular ⟨.polynomial 35,[252, 3, 10, 236, 12, 233, 45],⟨areaIndex (0,2,7),true,(217771/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(217771/1000000)⟩, ⟨areaIndex (1,4,7),true,(37423/250000)⟩, ⟨areaIndex (2,5,8),true,(160859/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(52201/500000)⟩, ⟨areaIndex (2,7,9),true,(4129/40000)⟩, ⟨areaIndex (4,8,9),true,(49657/200000)⟩,
   ⟨areaIndex (2,3,4),true,(64777/500000)⟩, ⟨areaIndex (3,4,8),true,(27781/250000)⟩, ⟨areaIndex (1,3,4),true,(168103/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(2481/25000)⟩, ⟨areaIndex (2,4,8),true,(290129/1000000)⟩, ⟨areaIndex (0,8,9),true,(155069/500000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 36,[264, 51, 245, 13, 24, 230, 218],⟨areaIndex (0,3,7),true,(132527/1000000)⟩⟩, .regular ⟨.polynomial 10,[15, 226, 11, 252, 254, 5, 20],⟨areaIndex (0,2,8),true,(280909/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[16, 227, 12, 253, 255, 6, 36],⟨areaIndex (4,7,9),true,(26029/125000)⟩⟩, .regular ⟨.polynomial 43,[226, 3, 240],⟨areaIndex (0,4,7),false,(285403/500000)⟩⟩,
   .regular ⟨.polynomial 12,[227, 17, 220],⟨areaIndex (0,2,9),false,(605523/1000000)⟩⟩, .regular ⟨.polynomial 13,[260, 258, 12],⟨areaIndex (0,3,4),true,(74281/250000)⟩⟩,
   .regular ⟨.polynomial 37,[5, 257, 41],⟨areaIndex (0,3,9),true,(172511/500000)⟩⟩, .regular ⟨.polynomial 16,[260, 228, 18],⟨areaIndex (4,8,9),false,(476999/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[37, 253, 17],⟨areaIndex (1,2,3),true,(31369/100000)⟩⟩, .regular ⟨.polynomial 18,[38, 10, 246],⟨areaIndex (1,2,4),true,(182071/500000)⟩⟩,
   .regular ⟨.polynomial 44,[11, 253, 7],⟨areaIndex (1,4,9),true,(112731/250000)⟩⟩, .regular ⟨.polynomial 39,[248, 245, 14],⟨areaIndex (2,4,8),true,(145201/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(145201/500000)⟩, ⟨areaIndex (1,4,9),true,(112731/250000)⟩, ⟨areaIndex (1,2,4),true,(182071/500000)⟩,
   ⟨areaIndex (1,2,3),true,(31369/100000)⟩, ⟨areaIndex (4,8,9),false,(476999/1000000)⟩, ⟨areaIndex (0,3,9),true,(172511/500000)⟩,
   ⟨areaIndex (0,3,4),true,(74281/250000)⟩, ⟨areaIndex (0,2,9),false,(605523/1000000)⟩, ⟨areaIndex (0,4,7),false,(285403/500000)⟩,
   ⟨areaIndex (4,7,9),true,(26029/125000)⟩, ⟨areaIndex (0,2,8),true,(280909/1000000)⟩, ⟨areaIndex (0,3,7),true,(132527/1000000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 40,[246, 16, 237],⟨areaIndex (2,8,9),true,(11569/40000)⟩⟩, .regular ⟨.polynomial 41,[33, 16, 239],⟨areaIndex (4,5,8),false,(406199/1000000)⟩⟩,
   .support 20 ⟨areaIndex (2,8,9), areaIndex (0,8,9), areaIndex (0,2,9), (1023/1000)⟩ [1, 47] ⟨areaIndex (0,2,9),true,(76441/500000)⟩, .support 21 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [2, 43] ⟨areaIndex (2,4,9),true,(158801/1000000)⟩,
   .regular ⟨.polynomial 22,[7],⟨areaIndex (1,2,5),true,(31369/100000)⟩⟩, .regular ⟨.polynomial 45,[23],⟨areaIndex (2,4,5),false,(435223/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[241, 255, 36, 18, 11, 257, 248],⟨areaIndex (3,7,9),true,(59793/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,0,2, true⟩,[242, 7, 272, 17, 242],⟨areaIndex (0,2,8),false,(19927/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,0,9, true⟩,[243, 8, 273, 18, 5, 241],⟨areaIndex (0,8,9),false,(240617/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,3,4, false⟩,[244, 9, 274, 19, 15, 27],⟨areaIndex (3,4,8),true,(111543/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,4,5, false⟩,[245, 10, 275, 20, 276, 260],⟨areaIndex (4,5,8),true,(103847/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,4,9, true⟩,[246, 11, 276, 21, 36, 7],⟨areaIndex (4,8,9),true,(248651/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(248651/1000000)⟩, ⟨areaIndex (4,5,8),true,(103847/1000000)⟩, ⟨areaIndex (3,4,8),true,(111543/1000000)⟩,
   ⟨areaIndex (0,8,9),false,(240617/500000)⟩, ⟨areaIndex (0,2,8),false,(19927/40000)⟩, ⟨areaIndex (3,7,9),true,(59793/500000)⟩,
   ⟨areaIndex (2,4,5),false,(435223/500000)⟩, ⟨areaIndex (1,2,5),true,(31369/100000)⟩, ⟨areaIndex (2,4,9),true,(158801/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(76441/500000)⟩, ⟨areaIndex (4,5,8),false,(406199/1000000)⟩, ⟨areaIndex (2,8,9),true,(11569/40000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[245, 21, 275, 42, 289, 14, 271],⟨areaIndex (1,2,7),true,(2433/20000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,2,4, true⟩,[246, 1, 36, 278, 248, 9],⟨areaIndex (2,4,8),false,(461/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,2,9, true⟩,[247, 2, 37, 279, 21, 242],⟨areaIndex (2,8,9),false,(5987/12500)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[6, 252, 278, 52, 21, 5, 257],⟨areaIndex (3,4,7),true,(136031/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[247, 9, 271, 273, 44, 283, 39],⟨areaIndex (0,7,8),true,(62089/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,0,1, false⟩,[3, 32, 263, 266, 294, 292, 45],⟨areaIndex (0,1,7),true,(109797/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,0,8, false⟩,[4, 33, 264, 267, 10, 283],⟨areaIndex (0,7,8),false,(55683/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[5, 34, 265, 268, 269, 33],⟨areaIndex (2,5,7),true,(34491/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,5, true⟩,[6, 35, 266, 269, 224, 263, 47],⟨areaIndex (3,5,7),false,(150313/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,4,5, true⟩,[7, 36, 267, 270, 15, 19],⟨areaIndex (4,5,7),false,(75149/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,4,9, false⟩,[8, 37, 268, 271, 250, 26],⟨areaIndex (4,7,9),false,(184829/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,4, true⟩,[8, 260, 39, 269, 49, 288, 48],⟨areaIndex (0,4,7),true,(334153/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(334153/1000000)⟩, ⟨areaIndex (4,7,9),false,(184829/500000)⟩, ⟨areaIndex (4,5,7),false,(75149/125000)⟩,
   ⟨areaIndex (3,5,7),false,(150313/250000)⟩, ⟨areaIndex (2,5,7),true,(34491/200000)⟩, ⟨areaIndex (0,7,8),false,(55683/200000)⟩,
   ⟨areaIndex (0,1,7),true,(109797/1000000)⟩, ⟨areaIndex (0,7,8),true,(62089/500000)⟩, ⟨areaIndex (3,4,7),true,(136031/1000000)⟩,
   ⟨areaIndex (2,8,9),false,(5987/12500)⟩, ⟨areaIndex (2,4,8),false,(461/1000)⟩, ⟨areaIndex (1,2,7),true,(2433/20000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,8), 7,4,8, false⟩,[9, 261, 40, 270, 24, 12],⟨areaIndex (4,7,8),true,(26167/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[4, 263, 265, 266, 301, 299, 7],⟨areaIndex (0,1,8),true,(107701/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,5, true⟩,[4, 264, 1, 15, 269, 5],⟨areaIndex (3,5,8),false,(194589/500000)⟩⟩, .regular ⟨.polynomial 24,[10, 273],⟨areaIndex (0,2,4),true,(181007/250000)⟩⟩,
   .regular ⟨.polynomial 0,[3, 265],⟨areaIndex (0,4,9),true,(352259/500000)⟩⟩, .regular ⟨.polynomial 25,[296, 294, 19],⟨areaIndex (0,3,4),true,(297543/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[13, 293, 267],⟨areaIndex (0,8,9),true,(155089/500000)⟩⟩, .regular ⟨.polynomial 28,[280, 277, 6],⟨areaIndex (2,4,8),true,(72667/250000)⟩⟩,
   .regular ⟨.polynomial 29,[50, 12, 285, 281, 26],⟨areaIndex (2,3,7),true,(19963/200000)⟩⟩, .regular ⟨.polynomial 46,[308, 275, 3, 34, 266],⟨areaIndex (1,3,4),true,(42379/250000)⟩⟩,
   .regular ⟨.polynomial 30,[4, 2, 299, 52, 269],⟨areaIndex (3,4,8),true,(111771/1000000)⟩⟩, .regular ⟨.polynomial 42,[7, 277, 5, 31, 268],⟨areaIndex (2,3,4),true,(130189/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(130189/1000000)⟩, ⟨areaIndex (3,4,8),true,(111771/1000000)⟩, ⟨areaIndex (1,3,4),true,(42379/250000)⟩,
   ⟨areaIndex (2,3,7),true,(19963/200000)⟩, ⟨areaIndex (2,4,8),true,(72667/250000)⟩, ⟨areaIndex (0,8,9),true,(155089/500000)⟩,
   ⟨areaIndex (0,3,4),true,(297543/1000000)⟩, ⟨areaIndex (0,4,9),true,(352259/500000)⟩, ⟨areaIndex (0,2,4),true,(181007/250000)⟩,
   ⟨areaIndex (3,5,8),false,(194589/500000)⟩, ⟨areaIndex (0,1,8),true,(107701/1000000)⟩, ⟨areaIndex (4,7,8),true,(26167/250000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 5,[301, 32, 7, 4, 271],⟨areaIndex (4,8,9),true,(249041/1000000)⟩⟩, .regular ⟨.polynomial 47,[49, 274, 300, 283, 18],⟨areaIndex (2,7,9),true,(103807/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[6, 275, 284, 1, 23],⟨areaIndex (4,7,8),true,(20959/200000)⟩⟩, .regular ⟨.polynomial 33,[19, 304, 277, 11, 285, 305, 47],⟨areaIndex (2,5,8),true,(80607/500000)⟩⟩,
   .regular ⟨.polynomial 34,[6, 20, 24, 35, 297, 290, 244],⟨areaIndex (1,4,7),true,(75219/500000)⟩⟩, .regular ⟨.polynomial 35,[306, 3, 10, 290, 12, 287, 45],⟨areaIndex (0,2,7),true,(218073/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[318, 51, 299, 13, 24, 284, 272],⟨areaIndex (0,3,7),true,(132861/1000000)⟩⟩, .regular ⟨.polynomial 10,[15, 280, 11, 306, 308, 5, 20],⟨areaIndex (0,2,8),true,(281397/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[16, 281, 12, 307, 309, 6, 36],⟨areaIndex (4,7,9),true,(208803/1000000)⟩⟩, .regular ⟨.polynomial 43,[280, 3, 294],⟨areaIndex (0,4,7),false,(71313/125000)⟩⟩,
   .regular ⟨.polynomial 12,[281, 17, 274],⟨areaIndex (0,2,9),false,(75623/125000)⟩⟩, .regular ⟨.polynomial 13,[314, 312, 12],⟨areaIndex (0,3,4),true,(297771/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(297771/1000000)⟩, ⟨areaIndex (0,2,9),false,(75623/125000)⟩, ⟨areaIndex (0,4,7),false,(71313/125000)⟩,
   ⟨areaIndex (4,7,9),true,(208803/1000000)⟩, ⟨areaIndex (0,2,8),true,(281397/1000000)⟩, ⟨areaIndex (0,3,7),true,(132861/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(218073/1000000)⟩, ⟨areaIndex (1,4,7),true,(75219/500000)⟩, ⟨areaIndex (2,5,8),true,(80607/500000)⟩,
   ⟨areaIndex (4,7,8),true,(20959/200000)⟩, ⟨areaIndex (2,7,9),true,(103807/1000000)⟩, ⟨areaIndex (4,8,9),true,(249041/1000000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 37,[5, 311, 41],⟨areaIndex (0,3,9),true,(345447/1000000)⟩⟩, .regular ⟨.polynomial 16,[314, 282, 18],⟨areaIndex (4,8,9),false,(476959/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[37, 307, 17],⟨areaIndex (1,2,3),true,(62893/200000)⟩⟩, .regular ⟨.polynomial 18,[38, 10, 300],⟨areaIndex (1,2,4),true,(11409/31250)⟩⟩,
   .regular ⟨.polynomial 44,[11, 307, 7],⟨areaIndex (1,4,9),true,(452241/1000000)⟩⟩, .regular ⟨.polynomial 39,[302, 299, 14],⟨areaIndex (2,4,8),true,(58159/200000)⟩⟩,
   .regular ⟨.polynomial 40,[300, 16, 291],⟨areaIndex (2,8,9),true,(289807/1000000)⟩⟩, .regular ⟨.polynomial 41,[33, 16, 293],⟨areaIndex (4,5,8),false,(403397/1000000)⟩⟩,
   .support 20 ⟨areaIndex (2,8,9), areaIndex (0,8,9), areaIndex (0,2,9), (1023/1000)⟩ [1, 47] ⟨areaIndex (0,2,9),true,(153477/1000000)⟩, .support 21 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [2, 43] ⟨areaIndex (2,4,9),true,(159209/1000000)⟩,
   .regular ⟨.polynomial 22,[7],⟨areaIndex (1,2,5),true,(62893/200000)⟩⟩, .regular ⟨.polynomial 45,[23],⟨areaIndex (2,4,5),false,(869811/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(869811/1000000)⟩, ⟨areaIndex (1,2,5),true,(62893/200000)⟩, ⟨areaIndex (2,4,9),true,(159209/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(153477/1000000)⟩, ⟨areaIndex (4,5,8),false,(403397/1000000)⟩, ⟨areaIndex (2,8,9),true,(289807/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(58159/200000)⟩, ⟨areaIndex (1,4,9),true,(452241/1000000)⟩, ⟨areaIndex (1,2,4),true,(11409/31250)⟩,
   ⟨areaIndex (1,2,3),true,(62893/200000)⟩, ⟨areaIndex (4,8,9),false,(476959/1000000)⟩, ⟨areaIndex (0,3,9),true,(345447/1000000)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[295, 309, 36, 18, 11, 311, 302],⟨areaIndex (3,7,9),true,(119631/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,0,2, true⟩,[296, 7, 326, 17, 296],⟨areaIndex (0,2,8),false,(248891/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,0,9, true⟩,[297, 8, 327, 18, 5, 295],⟨areaIndex (0,8,9),false,(480779/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,3,4, false⟩,[298, 9, 328, 19, 15, 27],⟨areaIndex (3,4,8),true,(27989/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,4,5, false⟩,[299, 10, 329, 20, 330, 314],⟨areaIndex (4,5,8),true,(6493/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,4,9, true⟩,[300, 11, 330, 21, 36, 7],⟨areaIndex (4,8,9),true,(124593/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[299, 21, 329, 42, 343, 14, 325],⟨areaIndex (1,2,7),true,(487/4000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,2,4, true⟩,[300, 1, 36, 332, 302, 9],⟨areaIndex (2,4,8),false,(460917/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,2,9, true⟩,[301, 2, 37, 333, 21, 296],⟨areaIndex (2,8,9),false,(478659/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[6, 306, 332, 52, 21, 5, 311],⟨areaIndex (3,4,7),true,(34069/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[301, 9, 325, 327, 44, 337, 39],⟨areaIndex (0,7,8),true,(12419/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,0,1, false⟩,[3, 32, 317, 320, 348, 346, 45],⟨areaIndex (0,1,7),true,(109807/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(109807/1000000)⟩, ⟨areaIndex (0,7,8),true,(12419/100000)⟩, ⟨areaIndex (3,4,7),true,(34069/250000)⟩,
   ⟨areaIndex (2,8,9),false,(478659/1000000)⟩, ⟨areaIndex (2,4,8),false,(460917/1000000)⟩, ⟨areaIndex (1,2,7),true,(487/4000)⟩,
   ⟨areaIndex (4,8,9),true,(124593/500000)⟩, ⟨areaIndex (4,5,8),true,(6493/62500)⟩, ⟨areaIndex (3,4,8),true,(27989/250000)⟩,
   ⟨areaIndex (0,8,9),false,(480779/1000000)⟩, ⟨areaIndex (0,2,8),false,(248891/500000)⟩, ⟨areaIndex (3,7,9),true,(119631/1000000)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,8), 7,0,8, false⟩,[4, 33, 318, 321, 10, 337],⟨areaIndex (0,7,8),false,(278141/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[5, 34, 319, 322, 323, 33],⟨areaIndex (2,5,7),true,(172557/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,5, true⟩,[6, 35, 320, 323, 278, 317, 47],⟨areaIndex (3,5,7),false,(600747/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,4,5, true⟩,[7, 36, 321, 324, 15, 19],⟨areaIndex (4,5,7),false,(600199/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,4,9, false⟩,[8, 37, 322, 325, 304, 26],⟨areaIndex (4,7,9),false,(184787/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,4, true⟩,[8, 314, 39, 323, 49, 342, 48],⟨areaIndex (0,4,7),true,(334417/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,4,8, false⟩,[9, 315, 40, 324, 24, 12],⟨areaIndex (4,7,8),true,(52457/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[4, 317, 319, 320, 355, 353, 7],⟨areaIndex (0,1,8),true,(21543/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,5, true⟩,[4, 318, 1, 15, 323, 5],⟨areaIndex (3,5,8),false,(388243/1000000)⟩⟩, .regular ⟨.polynomial 24,[10, 327],⟨areaIndex (0,2,4),true,(18101/25000)⟩⟩,
   .regular ⟨.polynomial 0,[3, 319],⟨areaIndex (0,4,9),true,(176191/250000)⟩⟩, .regular ⟨.polynomial 25,[350, 348, 19],⟨areaIndex (0,3,4),true,(74489/250000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(74489/250000)⟩, ⟨areaIndex (0,4,9),true,(176191/250000)⟩, ⟨areaIndex (0,2,4),true,(18101/25000)⟩,
   ⟨areaIndex (3,5,8),false,(388243/1000000)⟩, ⟨areaIndex (0,1,8),true,(21543/200000)⟩, ⟨areaIndex (4,7,8),true,(52457/500000)⟩,
   ⟨areaIndex (0,4,7),true,(334417/1000000)⟩, ⟨areaIndex (4,7,9),false,(184787/500000)⟩, ⟨areaIndex (4,5,7),false,(600199/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(600747/1000000)⟩, ⟨areaIndex (2,5,7),true,(172557/1000000)⟩, ⟨areaIndex (0,7,8),false,(278141/1000000)⟩] ++ state24

theorem steps25_checked : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 26,[13, 347, 321],⟨areaIndex (0,8,9),true,(31019/100000)⟩⟩, .regular ⟨.polynomial 28,[334, 331, 6],⟨areaIndex (2,4,8),true,(145457/500000)⟩⟩,
   .regular ⟨.polynomial 29,[50, 12, 339, 335, 26],⟨areaIndex (2,3,7),true,(100029/1000000)⟩⟩, .regular ⟨.polynomial 46,[362, 329, 3, 34, 320],⟨areaIndex (1,3,4),true,(170173/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[4, 2, 353, 52, 323],⟨areaIndex (3,4,8),true,(112057/1000000)⟩⟩, .regular ⟨.polynomial 42,[7, 331, 5, 31, 322],⟨areaIndex (2,3,4),true,(130403/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[355, 32, 7, 4, 325],⟨areaIndex (4,8,9),true,(124681/500000)⟩⟩, .regular ⟨.polynomial 47,[49, 328, 354, 337, 18],⟨areaIndex (2,7,9),true,(104011/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[6, 329, 338, 1, 23],⟨areaIndex (4,7,8),true,(104971/1000000)⟩⟩, .regular ⟨.polynomial 33,[19, 358, 331, 11, 339, 359, 47],⟨areaIndex (2,5,8),true,(161317/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[6, 20, 24, 35, 351, 344, 298],⟨areaIndex (1,4,7),true,(150783/1000000)⟩⟩, .regular ⟨.polynomial 35,[360, 3, 10, 344, 12, 341, 45],⟨areaIndex (0,2,7),true,(218181/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(218181/1000000)⟩, ⟨areaIndex (1,4,7),true,(150783/1000000)⟩, ⟨areaIndex (2,5,8),true,(161317/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(104971/1000000)⟩, ⟨areaIndex (2,7,9),true,(104011/1000000)⟩, ⟨areaIndex (4,8,9),true,(124681/500000)⟩,
   ⟨areaIndex (2,3,4),true,(130403/1000000)⟩, ⟨areaIndex (3,4,8),true,(112057/1000000)⟩, ⟨areaIndex (1,3,4),true,(170173/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(100029/1000000)⟩, ⟨areaIndex (2,4,8),true,(145457/500000)⟩, ⟨areaIndex (0,8,9),true,(31019/100000)⟩] ++ state25

theorem steps26_checked : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 36,[372, 51, 353, 13, 24, 338, 326],⟨areaIndex (0,3,7),true,(66503/500000)⟩⟩, .regular ⟨.polynomial 10,[15, 334, 11, 360, 362, 5, 20],⟨areaIndex (0,2,8),true,(281577/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[16, 335, 12, 361, 363, 6, 36],⟨areaIndex (4,7,9),true,(104527/500000)⟩⟩, .regular ⟨.polynomial 43,[334, 3, 348],⟨areaIndex (0,4,7),false,(142599/250000)⟩⟩,
   .regular ⟨.polynomial 12,[335, 17, 328],⟨areaIndex (0,2,9),false,(302369/500000)⟩⟩, .regular ⟨.polynomial 13,[368, 366, 12],⟨areaIndex (0,3,4),true,(298057/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[5, 365, 41],⟨areaIndex (0,3,9),true,(345637/1000000)⟩⟩, .regular ⟨.polynomial 16,[368, 336, 18],⟨areaIndex (4,8,9),false,(476947/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[37, 361, 17],⟨areaIndex (1,2,3),true,(314779/1000000)⟩⟩, .regular ⟨.polynomial 18,[38, 10, 354],⟨areaIndex (1,2,4),true,(365533/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[11, 361, 7],⟨areaIndex (1,4,9),true,(452837/1000000)⟩⟩, .regular ⟨.polynomial 39,[356, 353, 14],⟨areaIndex (2,4,8),true,(290971/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(290971/1000000)⟩, ⟨areaIndex (1,4,9),true,(452837/1000000)⟩, ⟨areaIndex (1,2,4),true,(365533/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(314779/1000000)⟩, ⟨areaIndex (4,8,9),false,(476947/1000000)⟩, ⟨areaIndex (0,3,9),true,(345637/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(298057/1000000)⟩, ⟨areaIndex (0,2,9),false,(302369/500000)⟩, ⟨areaIndex (0,4,7),false,(142599/250000)⟩,
   ⟨areaIndex (4,7,9),true,(104527/500000)⟩, ⟨areaIndex (0,2,8),true,(281577/1000000)⟩, ⟨areaIndex (0,3,7),true,(66503/500000)⟩] ++ state26

theorem steps27_checked : replayFast facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 40,[354, 16, 345],⟨areaIndex (2,8,9),true,(290011/1000000)⟩⟩, .regular ⟨.polynomial 41,[33, 16, 347],⟨areaIndex (4,5,8),false,(100557/250000)⟩⟩,
   .support 20 ⟨areaIndex (2,8,9), areaIndex (0,8,9), areaIndex (0,2,9), (1023/1000)⟩ [1, 47] ⟨areaIndex (0,2,9),true,(76857/500000)⟩, .support 21 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [2, 43] ⟨areaIndex (2,4,9),true,(31869/200000)⟩,
   .regular ⟨.polynomial 22,[7],⟨areaIndex (1,2,5),true,(314779/1000000)⟩⟩, .regular ⟨.polynomial 45,[23],⟨areaIndex (2,4,5),false,(869597/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[349, 363, 36, 18, 11, 365, 356],⟨areaIndex (3,7,9),true,(119651/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,0,2, true⟩,[350, 7, 380, 17, 350],⟨areaIndex (0,2,8),false,(248803/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,0,9, true⟩,[351, 8, 381, 18, 5, 349],⟨areaIndex (0,8,9),false,(240289/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,3,4, false⟩,[352, 9, 382, 19, 15, 27],⟨areaIndex (3,4,8),true,(28033/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,4,5, false⟩,[353, 10, 383, 20, 384, 368],⟨areaIndex (4,5,8),true,(103907/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,4,9, true⟩,[354, 11, 384, 21, 36, 7],⟨areaIndex (4,8,9),true,(124711/500000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(124711/500000)⟩, ⟨areaIndex (4,5,8),true,(103907/1000000)⟩, ⟨areaIndex (3,4,8),true,(28033/250000)⟩,
   ⟨areaIndex (0,8,9),false,(240289/500000)⟩, ⟨areaIndex (0,2,8),false,(248803/500000)⟩, ⟨areaIndex (3,7,9),true,(119651/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(869597/1000000)⟩, ⟨areaIndex (1,2,5),true,(314779/1000000)⟩, ⟨areaIndex (2,4,9),true,(31869/200000)⟩,
   ⟨areaIndex (0,2,9),true,(76857/500000)⟩, ⟨areaIndex (4,5,8),false,(100557/250000)⟩, ⟨areaIndex (2,8,9),true,(290011/1000000)⟩] ++ state27

theorem steps28_checked : replayFast facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[353, 21, 383, 42, 397, 14, 379],⟨areaIndex (1,2,7),true,(121797/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,2,4, true⟩,[354, 1, 36, 386, 356, 9],⟨areaIndex (2,4,8),false,(460891/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,2,9, true⟩,[355, 2, 37, 387, 21, 350],⟨areaIndex (2,8,9),false,(119631/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[6, 360, 386, 52, 21, 5, 365],⟨areaIndex (3,4,7),true,(2131/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[355, 9, 379, 381, 44, 391, 39],⟨areaIndex (0,7,8),true,(62097/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,0,1, false⟩,[3, 32, 371, 374, 402, 400, 45],⟨areaIndex (0,1,7),true,(10981/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,0,8, false⟩,[4, 33, 372, 375, 10, 391],⟨areaIndex (0,7,8),false,(34753/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[5, 34, 373, 376, 377, 33],⟨areaIndex (2,5,7),true,(43147/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,5, true⟩,[6, 35, 374, 377, 332, 371, 47],⟨areaIndex (3,5,7),false,(600541/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,4,5, true⟩,[7, 36, 375, 378, 15, 19],⟨areaIndex (4,5,7),false,(29991/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,4,9, false⟩,[8, 37, 376, 379, 358, 26],⟨areaIndex (4,7,9),false,(369543/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,4, true⟩,[8, 368, 39, 377, 49, 396, 48],⟨areaIndex (0,4,7),true,(66907/200000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(66907/200000)⟩, ⟨areaIndex (4,7,9),false,(369543/1000000)⟩, ⟨areaIndex (4,5,7),false,(29991/50000)⟩,
   ⟨areaIndex (3,5,7),false,(600541/1000000)⟩, ⟨areaIndex (2,5,7),true,(43147/250000)⟩, ⟨areaIndex (0,7,8),false,(34753/125000)⟩,
   ⟨areaIndex (0,1,7),true,(10981/100000)⟩, ⟨areaIndex (0,7,8),true,(62097/500000)⟩, ⟨areaIndex (3,4,7),true,(2131/15625)⟩,
   ⟨areaIndex (2,8,9),false,(119631/250000)⟩, ⟨areaIndex (2,4,8),false,(460891/1000000)⟩, ⟨areaIndex (1,2,7),true,(121797/1000000)⟩] ++ state28

theorem steps29_checked : replayFast facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,8), 7,4,8, false⟩,[9, 369, 40, 378, 24, 12],⟨areaIndex (4,7,8),true,(1641/15625)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[4, 371, 373, 374, 409, 407, 7],⟨areaIndex (0,1,8),true,(107721/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,5, true⟩,[4, 372, 1, 15, 377, 5],⟨areaIndex (3,5,8),false,(19393/50000)⟩⟩, .regular ⟨.polynomial 24,[10, 381],⟨areaIndex (0,2,4),true,(181011/250000)⟩⟩,
   .regular ⟨.polynomial 0,[3, 373],⟨areaIndex (0,4,9),true,(352437/500000)⟩⟩, .regular ⟨.polynomial 25,[404, 402, 19],⟨areaIndex (0,3,4),true,(74533/250000)⟩⟩,
   .regular ⟨.polynomial 26,[13, 401, 375],⟨areaIndex (0,8,9),true,(155097/500000)⟩⟩, .regular ⟨.polynomial 28,[388, 385, 6],⟨areaIndex (2,4,8),true,(18189/62500)⟩⟩,
   .regular ⟨.polynomial 29,[50, 12, 393, 389, 26],⟨areaIndex (2,3,7),true,(100101/1000000)⟩⟩, .regular ⟨.polynomial 46,[416, 383, 3, 34, 374],⟨areaIndex (1,3,4),true,(85233/500000)⟩⟩,
   .regular ⟨.polynomial 30,[4, 2, 407, 52, 377],⟨areaIndex (3,4,8),true,(4487/40000)⟩⟩, .regular ⟨.polynomial 42,[7, 385, 5, 31, 376],⟨areaIndex (2,3,4),true,(130481/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(130481/1000000)⟩, ⟨areaIndex (3,4,8),true,(4487/40000)⟩, ⟨areaIndex (1,3,4),true,(85233/500000)⟩,
   ⟨areaIndex (2,3,7),true,(100101/1000000)⟩, ⟨areaIndex (2,4,8),true,(18189/62500)⟩, ⟨areaIndex (0,8,9),true,(155097/500000)⟩,
   ⟨areaIndex (0,3,4),true,(74533/250000)⟩, ⟨areaIndex (0,4,9),true,(352437/500000)⟩, ⟨areaIndex (0,2,4),true,(181011/250000)⟩,
   ⟨areaIndex (3,5,8),false,(19393/50000)⟩, ⟨areaIndex (0,1,8),true,(107721/1000000)⟩, ⟨areaIndex (4,7,8),true,(1641/15625)⟩] ++ state29

theorem steps30_checked : replayFast facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 5,[409, 32, 7, 4, 379],⟨areaIndex (4,8,9),true,(499/2000)⟩⟩, .regular ⟨.polynomial 47,[49, 382, 408, 391, 18],⟨areaIndex (2,7,9),true,(104091/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[6, 383, 392, 1, 23],⟨areaIndex (4,7,8),true,(105049/1000000)⟩⟩, .regular ⟨.polynomial 33,[19, 412, 385, 11, 393, 413, 47],⟨areaIndex (2,5,8),true,(80677/500000)⟩⟩,
   .regular ⟨.polynomial 34,[6, 20, 24, 35, 405, 398, 352],⟨areaIndex (1,4,7),true,(150929/1000000)⟩⟩, .regular ⟨.polynomial 35,[414, 3, 10, 398, 12, 395, 45],⟨areaIndex (0,2,7),true,(8729/40000)⟩⟩,
   .regular ⟨.polynomial 36,[426, 51, 407, 13, 24, 392, 380],⟨areaIndex (0,3,7),true,(13307/100000)⟩⟩, .regular ⟨.polynomial 10,[15, 388, 11, 414, 416, 5, 20],⟨areaIndex (0,2,8),true,(5633/20000)⟩⟩,
   .regular ⟨.polynomial 10,[16, 389, 12, 415, 417, 6, 36],⟨areaIndex (4,7,9),true,(41833/200000)⟩⟩, .regular ⟨.polynomial 43,[388, 3, 402],⟨areaIndex (0,4,7),false,(35647/62500)⟩⟩,
   .regular ⟨.polynomial 12,[389, 17, 382],⟨areaIndex (0,2,9),false,(151157/250000)⟩⟩, .regular ⟨.polynomial 13,[422, 420, 12],⟨areaIndex (0,3,4),true,(11927/40000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(11927/40000)⟩, ⟨areaIndex (0,2,9),false,(151157/250000)⟩, ⟨areaIndex (0,4,7),false,(35647/62500)⟩,
   ⟨areaIndex (4,7,9),true,(41833/200000)⟩, ⟨areaIndex (0,2,8),true,(5633/20000)⟩, ⟨areaIndex (0,3,7),true,(13307/100000)⟩,
   ⟨areaIndex (0,2,7),true,(8729/40000)⟩, ⟨areaIndex (1,4,7),true,(150929/1000000)⟩, ⟨areaIndex (2,5,8),true,(80677/500000)⟩,
   ⟨areaIndex (4,7,8),true,(105049/1000000)⟩, ⟨areaIndex (2,7,9),true,(104091/1000000)⟩, ⟨areaIndex (4,8,9),true,(499/2000)⟩] ++ state30

theorem steps31_checked : replayFast facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 37,[5, 419, 41],⟨areaIndex (0,3,9),true,(345721/1000000)⟩⟩, .regular ⟨.polynomial 16,[422, 390, 18],⟨areaIndex (4,8,9),false,(476943/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[37, 415, 17],⟨areaIndex (1,2,3),true,(157449/500000)⟩⟩, .regular ⟨.polynomial 18,[38, 10, 408],⟨areaIndex (1,2,4),true,(182863/500000)⟩⟩,
   .regular ⟨.polynomial 44,[11, 415, 7],⟨areaIndex (1,4,9),true,(226547/500000)⟩⟩, .regular ⟨.polynomial 39,[410, 407, 14],⟨areaIndex (2,4,8),true,(291049/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[408, 16, 399],⟨areaIndex (2,8,9),true,(290091/1000000)⟩⟩, .support 20 ⟨areaIndex (2,8,9), areaIndex (0,8,9), areaIndex (0,2,9), (1023/1000)⟩ [0, 46] ⟨areaIndex (0,2,9),true,(76907/500000)⟩,
   .support 21 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [1, 42] ⟨areaIndex (2,4,9),true,(39849/250000)⟩, .regular ⟨.polynomial 22,[6],⟨areaIndex (1,2,5),true,(157449/500000)⟩⟩,
   .regular ⟨.polynomial 45,[22],⟨areaIndex (2,4,5),false,(869519/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[402, 416, 35, 17, 10, 418, 409],⟨areaIndex (3,7,9),true,(5983/50000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(5983/50000)⟩, ⟨areaIndex (2,4,5),false,(869519/1000000)⟩, ⟨areaIndex (1,2,5),true,(157449/500000)⟩,
   ⟨areaIndex (2,4,9),true,(39849/250000)⟩, ⟨areaIndex (0,2,9),true,(76907/500000)⟩, ⟨areaIndex (2,8,9),true,(290091/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(291049/1000000)⟩, ⟨areaIndex (1,4,9),true,(226547/500000)⟩, ⟨areaIndex (1,2,4),true,(182863/500000)⟩,
   ⟨areaIndex (1,2,3),true,(157449/500000)⟩, ⟨areaIndex (4,8,9),false,(476943/1000000)⟩, ⟨areaIndex (0,3,9),true,(345721/1000000)⟩] ++ state31

theorem steps32_checked : replayFast facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,4), 8,0,2, true⟩,[403, 6, 433, 16, 403],⟨areaIndex (0,2,8),false,(62191/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,0,9, true⟩,[404, 7, 434, 17, 5, 402],⟨areaIndex (0,8,9),false,(48049/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,3,4, false⟩,[405, 8, 435, 18, 14, 26],⟨areaIndex (3,4,8),true,(56103/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,4,9, true⟩,[406, 9, 436, 19, 34, 6],⟨areaIndex (4,8,9),true,(124763/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[405, 19, 435, 40, 449, 12, 431],⟨areaIndex (1,2,7),true,(121817/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,2,4, true⟩,[406, 1, 34, 438, 408, 8],⟨areaIndex (2,4,8),false,(460881/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,2,9, true⟩,[407, 2, 35, 439, 19, 402],⟨areaIndex (2,8,9),false,(478463/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[5, 412, 438, 50, 19, 4, 417],⟨areaIndex (3,4,7),true,(136429/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[407, 8, 431, 433, 42, 443, 37],⟨areaIndex (0,7,8),true,(31049/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,0,1, false⟩,[3, 30, 423, 426, 454, 452, 43],⟨areaIndex (0,1,7),true,(27453/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,0,8, false⟩,[4, 31, 424, 427, 9, 443],⟨areaIndex (0,7,8),false,(69493/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[5, 32, 425, 428, 429, 31],⟨areaIndex (2,5,7),true,(172599/1000000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(172599/1000000)⟩, ⟨areaIndex (0,7,8),false,(69493/250000)⟩, ⟨areaIndex (0,1,7),true,(27453/250000)⟩,
   ⟨areaIndex (0,7,8),true,(31049/250000)⟩, ⟨areaIndex (3,4,7),true,(136429/1000000)⟩, ⟨areaIndex (2,8,9),false,(478463/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(460881/1000000)⟩, ⟨areaIndex (1,2,7),true,(121817/1000000)⟩, ⟨areaIndex (4,8,9),true,(124763/500000)⟩,
   ⟨areaIndex (3,4,8),true,(56103/500000)⟩, ⟨areaIndex (0,8,9),false,(48049/100000)⟩, ⟨areaIndex (0,2,8),false,(62191/125000)⟩] ++ state32

theorem steps33_checked : replayFast facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,8), 7,3,5, true⟩,[6, 33, 426, 429, 384, 423, 45],⟨areaIndex (3,5,7),false,(600457/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,4,9, false⟩,[7, 34, 427, 430, 409, 23],⟨areaIndex (4,7,9),false,(36953/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,4, true⟩,[7, 419, 36, 428, 46, 447, 45],⟨areaIndex (0,4,7),true,(83647/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,4,8, false⟩,[8, 420, 37, 429, 21, 11],⟨areaIndex (4,7,8),true,(6567/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[3, 422, 424, 425, 460, 458, 6],⟨areaIndex (0,1,8),true,(107723/1000000)⟩⟩, .regular ⟨.polynomial 24,[8, 431],⟨areaIndex (0,2,4),true,(362023/500000)⟩⟩,
   .regular ⟨.polynomial 0,[2, 423],⟨areaIndex (0,4,9),true,(352461/500000)⟩⟩, .regular ⟨.polynomial 25,[454, 452, 16],⟨areaIndex (0,3,4),true,(149103/500000)⟩⟩,
   .regular ⟨.polynomial 26,[11, 451, 425],⟨areaIndex (0,8,9),true,(77549/250000)⟩⟩, .regular ⟨.polynomial 28,[438, 435, 5],⟨areaIndex (2,4,8),true,(4548/15625)⟩⟩,
   .regular ⟨.polynomial 29,[46, 10, 443, 439, 23],⟨areaIndex (2,3,7),true,(100127/1000000)⟩⟩, .regular ⟨.polynomial 46,[466, 433, 3, 30, 424],⟨areaIndex (1,3,4),true,(170591/1000000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(170591/1000000)⟩, ⟨areaIndex (2,3,7),true,(100127/1000000)⟩, ⟨areaIndex (2,4,8),true,(4548/15625)⟩,
   ⟨areaIndex (0,8,9),true,(77549/250000)⟩, ⟨areaIndex (0,3,4),true,(149103/500000)⟩, ⟨areaIndex (0,4,9),true,(352461/500000)⟩,
   ⟨areaIndex (0,2,4),true,(362023/500000)⟩, ⟨areaIndex (0,1,8),true,(107723/1000000)⟩, ⟨areaIndex (4,7,8),true,(6567/62500)⟩,
   ⟨areaIndex (0,4,7),true,(83647/250000)⟩, ⟨areaIndex (4,7,9),false,(36953/100000)⟩, ⟨areaIndex (3,5,7),false,(600457/1000000)⟩] ++ state33

theorem steps34_checked : replayFast facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 30,[4, 2, 457, 48, 427],⟨areaIndex (3,4,8),true,(3507/31250)⟩⟩, .regular ⟨.polynomial 42,[7, 435, 5, 28, 426],⟨areaIndex (2,3,4),true,(8157/62500)⟩⟩,
   .regular ⟨.polynomial 5,[459, 29, 7, 4, 429],⟨areaIndex (4,8,9),true,(6239/25000)⟩⟩, .regular ⟨.polynomial 47,[45, 432, 458, 441, 16],⟨areaIndex (2,7,9),true,(833/8000)⟩⟩,
   .regular ⟨.polynomial 32,[6, 433, 442, 1, 21],⟨areaIndex (4,7,8),true,(105083/1000000)⟩⟩, .regular ⟨.polynomial 33,[17, 462, 435, 11, 443, 463, 43],⟨areaIndex (2,5,8),true,(20171/125000)⟩⟩,
   .regular ⟨.polynomial 34,[6, 18, 22, 32, 455, 448, 402],⟨areaIndex (1,4,7),true,(150989/1000000)⟩⟩, .regular ⟨.polynomial 35,[464, 3, 10, 448, 12, 445, 41],⟨areaIndex (0,2,7),true,(218243/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[476, 47, 457, 13, 22, 442, 430],⟨areaIndex (0,3,7),true,(66549/500000)⟩⟩, .regular ⟨.polynomial 10,[15, 438, 11, 464, 466, 5, 19],⟨areaIndex (0,2,8),true,(281681/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[16, 439, 12, 465, 467, 6, 33],⟨areaIndex (4,7,9),true,(209213/1000000)⟩⟩, .regular ⟨.polynomial 12,[438, 16, 431],⟨areaIndex (0,2,9),false,(30229/50000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (0,2,9),false,(30229/50000)⟩, ⟨areaIndex (4,7,9),true,(209213/1000000)⟩, ⟨areaIndex (0,2,8),true,(281681/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(66549/500000)⟩, ⟨areaIndex (0,2,7),true,(218243/1000000)⟩, ⟨areaIndex (1,4,7),true,(150989/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(20171/125000)⟩, ⟨areaIndex (4,7,8),true,(105083/1000000)⟩, ⟨areaIndex (2,7,9),true,(833/8000)⟩,
   ⟨areaIndex (4,8,9),true,(6239/25000)⟩, ⟨areaIndex (2,3,4),true,(8157/62500)⟩, ⟨areaIndex (3,4,8),true,(3507/31250)⟩] ++ state34

theorem steps35_checked : replayFast facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 13,[471, 469, 11],⟨areaIndex (0,3,4),true,(18639/62500)⟩⟩, .regular ⟨.polynomial 37,[4, 468, 37],⟨areaIndex (0,3,9),true,(172879/500000)⟩⟩,
   .regular ⟨.polynomial 16,[471, 439, 17],⟨areaIndex (4,8,9),false,(476941/1000000)⟩⟩, .regular ⟨.polynomial 38,[34, 464, 16],⟨areaIndex (1,2,3),true,(4921/15625)⟩⟩,
   .regular ⟨.polynomial 18,[35, 9, 457],⟨areaIndex (1,2,4),true,(182903/500000)⟩⟩, .regular ⟨.polynomial 44,[10, 464, 6],⟨areaIndex (1,4,9),true,(226601/500000)⟩⟩,
   .regular ⟨.polynomial 39,[459, 456, 13],⟨areaIndex (2,4,8),true,(291083/1000000)⟩⟩, .regular ⟨.polynomial 40,[457, 15, 448],⟨areaIndex (2,8,9),true,(2321/8000)⟩⟩,
   .support 20 ⟨areaIndex (2,8,9), areaIndex (0,8,9), areaIndex (0,2,9), (1023/1000)⟩ [0, 42] ⟨areaIndex (0,2,9),true,(153857/1000000)⟩, .support 21 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [1, 39] ⟨areaIndex (2,4,9),true,(79709/500000)⟩,
   .regular ⟨.polynomial 22,[6],⟨areaIndex (1,2,5),true,(4921/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[450, 464, 32, 15, 9, 466, 457],⟨areaIndex (3,7,9),true,(7479/62500)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(7479/62500)⟩, ⟨areaIndex (1,2,5),true,(4921/15625)⟩, ⟨areaIndex (2,4,9),true,(79709/500000)⟩,
   ⟨areaIndex (0,2,9),true,(153857/1000000)⟩, ⟨areaIndex (2,8,9),true,(2321/8000)⟩, ⟨areaIndex (2,4,8),true,(291083/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(226601/500000)⟩, ⟨areaIndex (1,2,4),true,(182903/500000)⟩, ⟨areaIndex (1,2,3),true,(4921/15625)⟩,
   ⟨areaIndex (4,8,9),false,(476941/1000000)⟩, ⟨areaIndex (0,3,9),true,(172879/500000)⟩, ⟨areaIndex (0,3,4),true,(18639/62500)⟩] ++ state35

theorem steps36_checked : replayFast facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,4), 8,0,2, true⟩,[451, 5, 481, 14, 451],⟨areaIndex (0,2,8),false,(248747/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,0,9, true⟩,[452, 6, 482, 15, 4, 450],⟨areaIndex (0,8,9),false,(480451/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,3,4, false⟩,[453, 7, 483, 16, 13, 24],⟨areaIndex (3,4,8),true,(28059/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,4,9, true⟩,[454, 8, 484, 17, 32, 5],⟨areaIndex (4,8,9),true,(249571/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[453, 17, 483, 37, 497, 11, 479],⟨areaIndex (1,2,7),true,(60913/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,2,4, true⟩,[454, 1, 32, 486, 456, 7],⟨areaIndex (2,4,8),false,(460877/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,2,9, true⟩,[455, 2, 33, 487, 18, 450],⟨areaIndex (2,8,9),false,(478437/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[5, 460, 486, 46, 18, 4, 465],⟨areaIndex (3,4,7),true,(2132/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[455, 8, 479, 481, 39, 491, 35],⟨areaIndex (0,7,8),true,(124197/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,0,1, false⟩,[3, 28, 471, 474, 502, 500, 40],⟨areaIndex (0,1,7),true,(109813/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,0,8, false⟩,[4, 29, 472, 475, 9, 491],⟨areaIndex (0,7,8),false,(5559/20000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[5, 30, 473, 476, 477, 29],⟨areaIndex (2,5,7),true,(43151/250000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(43151/250000)⟩, ⟨areaIndex (0,7,8),false,(5559/20000)⟩, ⟨areaIndex (0,1,7),true,(109813/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(124197/1000000)⟩, ⟨areaIndex (3,4,7),true,(2132/15625)⟩, ⟨areaIndex (2,8,9),false,(478437/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(460877/1000000)⟩, ⟨areaIndex (1,2,7),true,(60913/500000)⟩, ⟨areaIndex (4,8,9),true,(249571/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(28059/250000)⟩, ⟨areaIndex (0,8,9),false,(480451/1000000)⟩, ⟨areaIndex (0,2,8),false,(248747/500000)⟩] ++ state36

theorem steps37_checked : replayFast facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,8), 7,4,9, false⟩,[6, 31, 474, 477, 456, 21],⟨areaIndex (4,7,9),false,(92381/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,4, true⟩,[6, 466, 33, 475, 43, 494, 42],⟨areaIndex (0,4,7),true,(334611/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,4,8, false⟩,[7, 467, 34, 476, 19, 10],⟨areaIndex (4,7,8),true,(105093/1000000)⟩⟩, .regular ⟨.polynomial 24,[6, 477],⟨areaIndex (0,2,4),true,(724047/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[1, 469],⟨areaIndex (0,4,9),true,(704943/1000000)⟩⟩, .regular ⟨.polynomial 25,[500, 498, 14],⟨areaIndex (0,3,4),true,(74559/250000)⟩⟩,
   .regular ⟨.polynomial 26,[9, 497, 471],⟨areaIndex (0,8,9),true,(310197/1000000)⟩⟩, .regular ⟨.polynomial 28,[484, 481, 4],⟨areaIndex (2,4,8),true,(291093/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[511, 478, 2, 26, 469],⟨areaIndex (1,3,4),true,(170643/1000000)⟩⟩, .regular ⟨.polynomial 4,[503, 1, 502, 487, 472],⟨areaIndex (4,5,8),true,(1299/12500)⟩⟩,
   .regular ⟨.polynomial 5,[503, 24, 5, 2, 473],⟨areaIndex (4,8,9),true,(124793/500000)⟩⟩, .regular ⟨.polynomial 47,[39, 476, 502, 485, 12],⟨areaIndex (2,7,9),true,(104139/1000000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(104139/1000000)⟩, ⟨areaIndex (4,8,9),true,(124793/500000)⟩, ⟨areaIndex (4,5,8),true,(1299/12500)⟩,
   ⟨areaIndex (1,3,4),true,(170643/1000000)⟩, ⟨areaIndex (2,4,8),true,(291093/1000000)⟩, ⟨areaIndex (0,8,9),true,(310197/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(74559/250000)⟩, ⟨areaIndex (0,4,9),true,(704943/1000000)⟩, ⟨areaIndex (0,2,4),true,(724047/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(105093/1000000)⟩, ⟨areaIndex (0,4,7),true,(334611/1000000)⟩, ⟨areaIndex (4,7,9),false,(92381/250000)⟩] ++ state37

theorem steps38_checked : replayFast facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 32,[4, 477, 486, 1, 17],⟨areaIndex (4,7,8),true,(52549/500000)⟩⟩, .regular ⟨.polynomial 34,[4, 13, 17, 26, 498, 491, 445],⟨areaIndex (1,4,7),true,(151013/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[518, 39, 499, 9, 16, 484, 472],⟨areaIndex (0,3,7),true,(13311/100000)⟩⟩, .regular ⟨.polynomial 10,[11, 480, 7, 506, 508, 3, 14],⟨areaIndex (0,2,8),true,(140847/500000)⟩⟩,
   .regular ⟨.polynomial 10,[12, 481, 8, 507, 509, 4, 27],⟨areaIndex (4,7,9),true,(104617/500000)⟩⟩, .regular ⟨.polynomial 37,[2, 508, 29],⟨areaIndex (0,3,9),true,(172887/500000)⟩⟩,
   .regular ⟨.polynomial 18,[25, 4, 495],⟨areaIndex (1,2,4),true,(365839/1000000)⟩⟩, .regular ⟨.polynomial 39,[496, 493, 6],⟨areaIndex (2,4,8),true,(145549/500000)⟩⟩,
   .regular ⟨.polynomial 40,[494, 8, 485],⟨areaIndex (2,8,9),true,(290139/1000000)⟩⟩, .support 21 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [0, 27] ⟨areaIndex (2,4,9),true,(79713/500000)⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,4,9, true⟩,[485, 2, 515, 6, 17, 0],⟨areaIndex (4,8,9),true,(249591/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[484, 6, 514, 21, 528, 4, 510],⟨areaIndex (1,2,7),true,(121829/1000000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(121829/1000000)⟩, ⟨areaIndex (4,8,9),true,(249591/1000000)⟩, ⟨areaIndex (2,4,9),true,(79713/500000)⟩,
   ⟨areaIndex (2,8,9),true,(290139/1000000)⟩, ⟨areaIndex (2,4,8),true,(145549/500000)⟩, ⟨areaIndex (1,2,4),true,(365839/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(172887/500000)⟩, ⟨areaIndex (4,7,9),true,(104617/500000)⟩, ⟨areaIndex (0,2,8),true,(140847/500000)⟩,
   ⟨areaIndex (0,3,7),true,(13311/100000)⟩, ⟨areaIndex (1,4,7),true,(151013/1000000)⟩, ⟨areaIndex (4,7,8),true,(52549/500000)⟩] ++ state38

theorem steps39_checked : replayFast facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,4), 8,2,4, true⟩,[485, 1, 17, 517, 487, 2],⟨areaIndex (2,4,8),false,(3687/8000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(3687/8000)⟩] ++ state39

theorem steps40_checked : replayFast facts clauses state39 steps40 = some state40 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(140847/500000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,3,9),true,(172887/500000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(704943/1000000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,8,9),true,(310197/1000000)⟩, ⟨areaIndex (1,2,7),true,(121829/1000000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(145549/500000)⟩, ⟨areaIndex (2,4,8),false,(3687/8000)⟩, ⟨areaIndex (2,4,9),true,(79713/500000)⟩,
   ⟨areaIndex (4,5,8),true,(1299/12500)⟩]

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
  have hb34 := replayFast_sound hs hx hr hb33 steps33_checked
  have hb35 := replayFast_sound hs hx hr hb34 steps34_checked
  have hb36 := replayFast_sound hs hx hr hb35 steps35_checked
  have hb37 := replayFast_sound hs hx hr hb36 steps36_checked
  have hb38 := replayFast_sound hs hx hr hb37 steps37_checked
  have hb39 := replayFast_sound hs hx hr hb38 steps38_checked
  have hb40 := replayFast_sound hs hx hr hb39 steps39_checked
  have hb41 := replayFast_sound hs hx hr hb40 steps40_checked
  have hsub : exported.all (state40.contains) = true := by decide +kernel
  intro e he
  exact hb41 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmmppmStage0
