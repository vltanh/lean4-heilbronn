module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay


/-! The scalar stage CS_FH/rmpmmmm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmmmmStage0

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(7689/10000)), ((21139/200000),(201211/500000)), ((206651/500000),(881577/1000000)), ((606061/1000000),(907/1000)), ((21139/200000),(87531/100000)), ((606061/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((20401/62500),(881851/1000000)), ((119863/1000000),(683183/1000000)), ((21133/200000),(33239/40000)), ((264237/1000000),(907/1000)), ((71/100),(1)), ((119863/1000000),(374243/500000))]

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
   Bracket.fact (1,3,7) false, Bracket.fact (2,4,7) false, Bracket.fact (2,4,8) false,
   Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false, Bracket.fact (3,5,7) true,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (1,4,8) false,
   Bracket.fact (0,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(393939/1000000)⟩, ⟨areaIndex (2,4,9),false,(408468766501/500000000000)⟩, ⟨areaIndex (2,3,4),false,(865697549/1000000000)⟩,
   ⟨areaIndex (1,4,9),false,(178861/200000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,3,4),false,(178861/200000)⟩,
   ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(82874830239/100000000000)⟩, ⟨areaIndex (0,2,9),false,(347/500)⟩, ⟨areaIndex (0,2,3),false,(8906457837/10000000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(347/500)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(606061/1000000)⟩, ⟨areaIndex (2,3,4),true,(347/500)⟩,
   ⟨areaIndex (1,4,7),true,(279/1000)⟩, ⟨areaIndex (1,4,5),true,(21139/200000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(606061/1000000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,2,4),true,(1767829777/10000000000)⟩, ⟨areaIndex (0,2,3),true,(80202401449/250000000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(21139/200000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (393939/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (408468766501/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (865697549/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (178861/200000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (178861/200000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cap_seed hs (1,2,3) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.1
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (82874830239/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (8906457837/10000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (606061/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (21139/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (606061/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (1767829777/10000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (80202401449/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (21139/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def terms0 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,4)]), ((1),[(3,7,8)]), ((1),[(4,7,8)])]

def clause0 : Clause := [(terms0.index facts).getD []]

theorem clause0_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause0).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms0 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 3 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms0,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation1 : Relation := .fan (2,3,4) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (2,3,4) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (2,4,9) 7

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .fan (2,4,9) 8

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨2,0,1,3,4⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨2,3,4,7,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨4,2,7,8,9⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨7,1,2,3,4⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 2 3 4 7 8 9

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 2 7 1 3 4 5

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 7 8 2 3 4 9

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 8 9 2 3 4 7

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (0,2,4,9)

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .affine (1,2,3,7)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (2,4,7,9)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (2,7,8,9)

def clause17 : Clause := [(relation17.index facts false).getD []]

def terms18 : SignedPoly := [((-1),[(4,5,7),(2,4,7)]), ((-1023/1000),[(4,5,7)]), ((1023/1000),[(2,4,5)])]

def clause18 : Clause := [(terms18.index facts).getD []]

theorem clause18_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause18).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms18 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 4) (b := 5) (c := 0) (d := 2) (e := 7) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms18,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms19 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause19 : Clause := [(terms19.index facts).getD []]

theorem clause19_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause19).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms19 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms19,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms20 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause20 : Clause := [(terms20.index facts).getD []]

theorem clause20_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause20).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms20 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms20,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms21 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause21 : Clause := [(terms21.index facts).getD []]

theorem clause21_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause21).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms21 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms21,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation22 : Relation := .fan (0,3,4) 8

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .fan (1,2,3) 7

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .fan (2,4,7) 8

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .plucker ⟨2,1,3,4,5⟩

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .plucker ⟨4,0,2,5,7⟩

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .plucker ⟨4,1,2,5,7⟩

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .plucker ⟨4,2,3,7,8⟩

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .plucker ⟨4,2,5,7,9⟩

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .plucker ⟨7,2,4,5,8⟩

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .six 1 5 0 2 3 4

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .six 4 8 0 2 3 7

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .six 4 8 1 2 3 5

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .six 4 8 1 2 3 7

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .six 7 8 2 3 4 5

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .affine (0,2,3,7)

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .affine (2,4,7,8)

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .fan (0,2,3) 7

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .plucker ⟨4,1,2,5,9⟩

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .plucker ⟨4,2,3,5,7⟩

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .plucker ⟨5,0,1,2,4⟩

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .plucker ⟨5,1,2,4,7⟩

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .six 4 8 1 2 5 7

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .six 7 8 0 2 4 5

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .six 7 8 1 2 4 5

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .affine (0,4,7,8)

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .affine (1,4,7,8)

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .fan (0,4,7) 8

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .plucker ⟨4,0,1,2,7⟩

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .plucker ⟨4,0,1,5,7⟩

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .plucker ⟨4,0,2,5,8⟩

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .plucker ⟨7,1,2,4,5⟩

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .plucker ⟨7,2,3,4,9⟩

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .six 3 7 1 2 4 5

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .affine (2,3,5,7)

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .fan (1,4,7) 8

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .plucker ⟨2,1,3,4,7⟩

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .plucker ⟨2,1,4,5,7⟩

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .plucker ⟨7,1,4,5,8⟩

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .six 7 8 0 1 4 5

def clause61 : Clause := [(relation61.index facts false).getD []]

def relation62 : Relation := .affine (1,2,4,5)

def clause62 : Clause := [(relation62.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   clause18_holds S hs,
   clause19_holds S hs,
   clause20_holds S hs,
   clause21_holds S hs,
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[2, 16],⟨areaIndex (3,7,8),false,(33231/125000)⟩⟩, .regular ⟨.polynomial 1,[3, 31, 29],⟨areaIndex (3,4,7),false,(246849/500000)⟩⟩,
   .regular ⟨.polynomial 2,[4, 29, 24],⟨areaIndex (2,3,8),false,(339849/500000)⟩⟩, .regular ⟨.polynomial 3,[4, 27, 18],⟨areaIndex (2,4,7),false,(315469/500000)⟩⟩,
   .regular ⟨.polynomial 4,[5, 31, 18],⟨areaIndex (2,8,9),false,(315469/500000)⟩⟩, .regular ⟨.polynomial 5,[51, 37, 47, 42, 16],⟨areaIndex (1,2,4),true,(31961/250000)⟩⟩,
   .regular ⟨.polynomial 6,[36, 32, 35, 34, 8],⟨areaIndex (2,7,9),true,(104527/1000000)⟩⟩, .regular ⟨.polynomial 7,[43, 37, 42, 38, 14],⟨areaIndex (3,5,7),true,(162431/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[35, 23, 34, 24, 4],⟨areaIndex (4,8,9),true,(116003/1000000)⟩⟩, .regular ⟨.polynomial 9,[44, 37, 42, 39, 7],⟨areaIndex (1,2,7),true,(13139/125000)⟩⟩,
   .regular ⟨.polynomial 10,[26, 39, 22, 42, 1, 40, 7],⟨areaIndex (4,7,9),true,(123553/1000000)⟩⟩, .regular ⟨.polynomial 11,[34, 1, 45, 41, 47, 39, 16],⟨areaIndex (2,5,7),true,(210997/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(210997/1000000)⟩, ⟨areaIndex (4,7,9),true,(123553/1000000)⟩, ⟨areaIndex (1,2,7),true,(13139/125000)⟩,
   ⟨areaIndex (4,8,9),true,(116003/1000000)⟩, ⟨areaIndex (3,5,7),true,(162431/1000000)⟩, ⟨areaIndex (2,7,9),true,(104527/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(31961/250000)⟩, ⟨areaIndex (2,8,9),false,(315469/500000)⟩, ⟨areaIndex (2,4,7),false,(315469/500000)⟩,
   ⟨areaIndex (2,3,8),false,(339849/500000)⟩, ⟨areaIndex (3,4,7),false,(246849/500000)⟩, ⟨areaIndex (3,7,8),false,(33231/125000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[44, 24, 33, 37, 41, 28, 13],⟨areaIndex (3,7,8),true,(100179/1000000)⟩⟩, .regular ⟨.polynomial 13,[45, 25, 41, 32, 43, 4, 8],⟨areaIndex (3,4,7),true,(80259/500000)⟩⟩,
   .regular ⟨.polynomial 14,[24, 22, 40],⟨areaIndex (0,2,4),false,(880137/1000000)⟩⟩, .regular ⟨.polynomial 15,[5, 50, 45],⟨areaIndex (1,2,3),true,(36389/125000)⟩⟩,
   .regular ⟨.polynomial 16,[17, 9, 5],⟨areaIndex (2,4,7),false,(294429/500000)⟩⟩, .regular ⟨.polynomial 17,[42, 10, 29],⟨areaIndex (2,8,9),true,(290527/1000000)⟩⟩,
   .support 18 ⟨areaIndex (4,5,7), areaIndex (2,4,7), areaIndex (2,4,5), (1023/1000)⟩ [36, 1] ⟨areaIndex (2,4,5),true,(59201/500000)⟩, .regular ⟨.polynomial 19,[3],⟨areaIndex (1,2,5),true,(36389/125000)⟩⟩,
   .regular ⟨.polynomial 20,[43],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 21,[53],⟨areaIndex (2,4,5),false,(153/500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,1,4, false⟩,[29, 52, 57, 12, 28, 27],⟨areaIndex (1,4,7),false,(379297/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,2, false⟩,[25, 9, 51, 53, 7, 17],⟨areaIndex (1,2,7),true,(53777/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(53777/500000)⟩, ⟨areaIndex (1,4,7),false,(379297/500000)⟩, ⟨areaIndex (2,4,5),false,(153/500)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(36389/125000)⟩, ⟨areaIndex (2,4,5),true,(59201/500000)⟩,
   ⟨areaIndex (2,8,9),true,(290527/1000000)⟩, ⟨areaIndex (2,4,7),false,(294429/500000)⟩, ⟨areaIndex (1,2,3),true,(36389/125000)⟩,
   ⟨areaIndex (0,2,4),false,(880137/1000000)⟩, ⟨areaIndex (3,4,7),true,(80259/500000)⟩, ⟨areaIndex (3,7,8),true,(100179/1000000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[26, 10, 52, 54, 2, 24],⟨areaIndex (4,5,7),false,(167657/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,4), 8,3,4, false⟩,[8, 41, 50, 52, 57, 11],⟨areaIndex (3,4,8),true,(33739/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,4), 8,4,9, true⟩,[9, 42, 51, 53, 52, 15],⟨areaIndex (4,8,9),true,(64559/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,4, false⟩,[28, 16, 20, 55, 12, 35],⟨areaIndex (0,4,7),false,(191881/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,2,3, true⟩,[29, 1, 10, 55, 30, 57],⟨areaIndex (2,3,8),false,(77467/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,2,9, true⟩,[30, 2, 11, 56, 30],⟨areaIndex (2,8,9),false,(29741/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[0, 42, 23, 55, 62, 4, 51],⟨areaIndex (3,4,7),true,(194339/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,4,9, true⟩,[1, 43, 24, 56, 57, 4],⟨areaIndex (4,7,9),true,(32799/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,7, false⟩,[7, 45, 48, 49, 60, 20],⟨areaIndex (2,7,8),true,(135901/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,4, true⟩,[8, 46, 49, 50, 33, 31],⟨areaIndex (3,4,8),false,(164551/500000)⟩⟩,
   .regular ⟨.polynomial 0,[21, 50],⟨areaIndex (2,3,4),true,(700029/1000000)⟩⟩, .regular ⟨.polynomial 22,[75, 73, 9],⟨areaIndex (0,3,4),true,(80239/250000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(80239/250000)⟩, ⟨areaIndex (2,3,4),true,(700029/1000000)⟩, ⟨areaIndex (3,4,8),false,(164551/500000)⟩,
   ⟨areaIndex (2,7,8),true,(135901/1000000)⟩, ⟨areaIndex (4,7,9),true,(32799/250000)⟩, ⟨areaIndex (3,4,7),true,(194339/1000000)⟩,
   ⟨areaIndex (2,8,9),false,(29741/50000)⟩, ⟨areaIndex (2,3,8),false,(77467/125000)⟩, ⟨areaIndex (0,4,7),false,(191881/250000)⟩,
   ⟨areaIndex (4,8,9),true,(64559/500000)⟩, ⟨areaIndex (3,4,8),true,(33739/250000)⟩, ⟨areaIndex (4,5,7),false,(167657/500000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 23,[12, 71, 66],⟨areaIndex (1,2,3),true,(146777/500000)⟩⟩, .regular ⟨.polynomial 1,[39, 67, 6],⟨areaIndex (2,4,7),false,(578359/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[65, 5, 54],⟨areaIndex (2,4,7),true,(321901/1000000)⟩⟩, .regular ⟨.polynomial 24,[1, 66, 55],⟨areaIndex (2,7,8),false,(392359/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[41, 1, 33],⟨areaIndex (4,7,9),false,(39051/100000)⟩⟩, .regular ⟨.polynomial 25,[4, 22, 21, 6, 20],⟨areaIndex (1,2,4),true,(263003/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[73, 3, 72, 23, 44],⟨areaIndex (2,5,7),true,(238077/1000000)⟩⟩, .regular ⟨.polynomial 6,[73, 69, 72, 4, 45],⟨areaIndex (2,7,9),true,(6821/62500)⟩⟩,
   .regular ⟨.polynomial 27,[16, 22, 83, 5, 62],⟨areaIndex (0,2,4),false,(734501/1000000)⟩⟩, .regular ⟨.polynomial 28,[3, 63, 79, 6, 22],⟨areaIndex (2,4,5),true,(141579/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[23, 24, 80, 7, 64],⟨areaIndex (1,2,4),false,(710059/1000000)⟩⟩, .regular ⟨.polynomial 29,[12, 63, 74, 16, 9],⟨areaIndex (3,4,8),true,(71907/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(71907/500000)⟩, ⟨areaIndex (1,2,4),false,(710059/1000000)⟩, ⟨areaIndex (2,4,5),true,(141579/1000000)⟩,
   ⟨areaIndex (0,2,4),false,(734501/1000000)⟩, ⟨areaIndex (2,7,9),true,(6821/62500)⟩, ⟨areaIndex (2,5,7),true,(238077/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(263003/1000000)⟩, ⟨areaIndex (4,7,9),false,(39051/100000)⟩, ⟨areaIndex (2,7,8),false,(392359/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(321901/1000000)⟩, ⟨areaIndex (2,4,7),false,(578359/1000000)⟩, ⟨areaIndex (1,2,3),true,(146777/500000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 30,[74, 66, 26, 7, 10],⟨areaIndex (4,5,9),true,(32043/250000)⟩⟩, .regular ⟨.polynomial 8,[76, 17, 75, 65, 11],⟨areaIndex (4,8,9),true,(132691/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[11, 63, 7, 66, 25],⟨areaIndex (2,7,8),true,(155311/1000000)⟩⟩, .regular ⟨.polynomial 32,[94, 85, 16, 95, 15, 31, 55],⟨areaIndex (0,2,4),true,(38871/200000)⟩⟩,
   .regular ⟨.polynomial 10,[68, 81, 64, 17, 2, 82, 23],⟨areaIndex (4,7,9),true,(138917/1000000)⟩⟩, .regular ⟨.polynomial 33,[96, 69, 83, 91, 94, 80, 19],⟨areaIndex (0,2,7),true,(143217/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[17, 71, 90, 81, 34, 6, 33],⟨areaIndex (1,4,8),true,(138401/1000000)⟩⟩, .regular ⟨.polynomial 35,[18, 71, 85, 0, 90, 82, 21],⟨areaIndex (1,2,7),true,(29669/200000)⟩⟩,
   .regular ⟨.polynomial 36,[21, 69, 87, 72, 34, 55, 16],⟨areaIndex (3,4,5),true,(20449/200000)⟩⟩, .regular ⟨.polynomial 12,[22, 69, 78, 6, 86, 73, 58],⟨areaIndex (3,7,8),true,(53979/500000)⟩⟩,
   .regular ⟨.polynomial 37,[4, 99, 88],⟨areaIndex (0,2,3),true,(329217/1000000)⟩⟩, .regular ⟨.polynomial 15,[3, 94, 89],⟨areaIndex (1,2,3),true,(66869/200000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(66869/200000)⟩, ⟨areaIndex (0,2,3),true,(329217/1000000)⟩, ⟨areaIndex (3,7,8),true,(53979/500000)⟩,
   ⟨areaIndex (3,4,5),true,(20449/200000)⟩, ⟨areaIndex (1,2,7),true,(29669/200000)⟩, ⟨areaIndex (1,4,8),true,(138401/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(143217/1000000)⟩, ⟨areaIndex (4,7,9),true,(138917/1000000)⟩, ⟨areaIndex (0,2,4),true,(38871/200000)⟩,
   ⟨areaIndex (2,7,8),true,(155311/1000000)⟩, ⟨areaIndex (4,8,9),true,(132691/1000000)⟩, ⟨areaIndex (4,5,9),true,(32043/250000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 38,[87, 9, 76],⟨areaIndex (2,4,7),true,(341311/1000000)⟩⟩, .regular ⟨.polynomial 16,[62, 17, 8],⟨areaIndex (2,4,7),false,(113777/200000)⟩⟩,
   .regular ⟨.polynomial 17,[11, 18, 74],⟨areaIndex (2,8,9),true,(357447/1000000)⟩⟩, .regular ⟨.polynomial 19,[3],⟨areaIndex (1,2,5),true,(66869/200000)⟩⟩,
   .regular ⟨.polynomial 20,[7],⟨areaIndex (2,3,5),false,(179551/200000)⟩⟩, .regular ⟨.polynomial 21,[30],⟨areaIndex (2,4,5),false,(299971/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[20],⟨areaIndex (2,3,4),false,(858421/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[0, 36, 6, 97, 8, 15],⟨areaIndex (0,2,7),true,(151953/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,2, false⟩,[1, 37, 7, 98, 8, 26],⟨areaIndex (1,2,7),true,(16143/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[2, 38, 8, 99, 100, 23],⟨areaIndex (2,5,7),true,(25631/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,9, false⟩,[3, 39, 9, 100, 99, 96],⟨areaIndex (2,7,9),true,(112163/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[4, 40, 10, 101, 4],⟨areaIndex (3,4,7),false,(42411/100000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(42411/100000)⟩, ⟨areaIndex (2,7,9),true,(112163/1000000)⟩, ⟨areaIndex (2,5,7),true,(25631/100000)⟩,
   ⟨areaIndex (1,2,7),true,(16143/100000)⟩, ⟨areaIndex (0,2,7),true,(151953/1000000)⟩, ⟨areaIndex (2,3,4),false,(858421/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(299971/1000000)⟩, ⟨areaIndex (2,3,5),false,(179551/200000)⟩, ⟨areaIndex (1,2,5),true,(66869/200000)⟩,
   ⟨areaIndex (2,8,9),true,(357447/1000000)⟩, ⟨areaIndex (2,4,7),false,(113777/200000)⟩, ⟨areaIndex (2,4,7),true,(341311/1000000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[5, 41, 11, 102, 6, 72],⟨areaIndex (4,5,7),false,(329987/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,4, false⟩,[8, 65, 3, 103, 28, 82, 112],⟨areaIndex (0,4,7),false,(716211/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,4), 8,3,4, false⟩,[12, 90, 23, 101, 39, 43],⟨areaIndex (3,4,8),true,(146209/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,4), 8,4,9, true⟩,[13, 91, 24, 102, 101, 22],⟨areaIndex (4,8,9),true,(136163/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,1,4, false⟩,[77, 23, 5, 15, 29, 79],⟨areaIndex (1,4,7),false,(74019/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,2,4, false⟩,[78, 24, 6, 16, 78],⟨areaIndex (2,4,7),false,(282929/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,2,3, true⟩,[79, 2, 15, 105, 11, 107],⟨areaIndex (2,3,8),false,(121407/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,2,9, true⟩,[80, 3, 16, 106, 80],⟨areaIndex (2,8,9),false,(23511/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[0, 92, 9, 29, 45, 5, 101],⟨areaIndex (3,4,7),true,(249/1250)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,4, false⟩,[8, 94, 97, 98, 115, 4],⟨areaIndex (1,4,8),false,(73297/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,7, false⟩,[9, 95, 98, 99, 21, 12],⟨areaIndex (2,7,8),true,(168427/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,4, true⟩,[10, 96, 99, 100, 83, 11],⟨areaIndex (3,4,8),false,(296081/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (3,4,8),false,(296081/1000000)⟩, ⟨areaIndex (2,7,8),true,(168427/1000000)⟩, ⟨areaIndex (1,4,8),false,(73297/250000)⟩,
   ⟨areaIndex (3,4,7),true,(249/1250)⟩, ⟨areaIndex (2,8,9),false,(23511/40000)⟩, ⟨areaIndex (2,3,8),false,(121407/200000)⟩,
   ⟨areaIndex (2,4,7),false,(282929/500000)⟩, ⟨areaIndex (1,4,7),false,(74019/100000)⟩, ⟨areaIndex (4,8,9),true,(136163/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(146209/1000000)⟩, ⟨areaIndex (0,4,7),false,(716211/1000000)⟩, ⟨areaIndex (4,5,7),false,(329987/1000000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 0,[26, 100],⟨areaIndex (2,3,4),true,(22119/31250)⟩⟩, .regular ⟨.polynomial 39,[17, 126, 115],⟨areaIndex (0,2,3),true,(337953/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[126, 124, 11],⟨areaIndex (0,3,4),true,(332209/1000000)⟩⟩, .regular ⟨.polynomial 23,[18, 122, 117],⟨areaIndex (1,2,3),true,(34743/100000)⟩⟩,
   .regular ⟨.polynomial 24,[115, 5, 104],⟨areaIndex (2,4,7),true,(354427/1000000)⟩⟩, .regular ⟨.polynomial 25,[1, 43, 25, 4, 24],⟨areaIndex (1,2,4),true,(63679/200000)⟩⟩,
   .regular ⟨.polynomial 26,[121, 1, 120, 44, 23],⟨areaIndex (2,5,7),true,(26557/100000)⟩⟩, .regular ⟨.polynomial 6,[121, 117, 120, 2, 24],⟨areaIndex (2,7,9),true,(7099/62500)⟩⟩,
   .regular ⟨.polynomial 27,[18, 26, 131, 3, 110],⟨areaIndex (0,2,4),false,(651903/1000000)⟩⟩, .regular ⟨.polynomial 28,[3, 111, 127, 4, 16],⟨areaIndex (2,4,5),true,(85311/500000)⟩⟩,
   .regular ⟨.polynomial 28,[17, 28, 128, 5, 112],⟨areaIndex (1,2,4),false,(661557/1000000)⟩⟩, .regular ⟨.polynomial 40,[98, 29, 5, 46, 121],⟨areaIndex (1,4,5),false,(327747/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,4,5),false,(327747/1000000)⟩, ⟨areaIndex (1,2,4),false,(661557/1000000)⟩, ⟨areaIndex (2,4,5),true,(85311/500000)⟩,
   ⟨areaIndex (0,2,4),false,(651903/1000000)⟩, ⟨areaIndex (2,7,9),true,(7099/62500)⟩, ⟨areaIndex (2,5,7),true,(26557/100000)⟩,
   ⟨areaIndex (1,2,4),true,(63679/200000)⟩, ⟨areaIndex (2,4,7),true,(354427/1000000)⟩, ⟨areaIndex (1,2,3),true,(34743/100000)⟩,
   ⟨areaIndex (0,3,4),true,(332209/1000000)⟩, ⟨areaIndex (0,2,3),true,(337953/1000000)⟩, ⟨areaIndex (2,3,4),true,(22119/31250)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 41,[11, 114, 30, 24, 18],⟨areaIndex (3,4,5),true,(124161/1000000)⟩⟩, .regular ⟨.polynomial 29,[12, 113, 124, 16, 19],⟨areaIndex (3,4,8),true,(37267/250000)⟩⟩,
   .regular ⟨.polynomial 8,[125, 45, 124, 114, 20],⟨areaIndex (4,8,9),true,(136891/1000000)⟩⟩, .regular ⟨.polynomial 42,[143, 5, 138, 35, 3],⟨areaIndex (0,2,5),true,(143287/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[36, 118, 134, 9, 34],⟨areaIndex (1,5,7),true,(6321/15625)⟩⟩, .regular ⟨.polynomial 31,[12, 114, 10, 117, 28],⟨areaIndex (2,7,8),true,(174733/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[16, 136, 17, 146, 15, 38, 106],⟨areaIndex (0,2,4),true,(214729/1000000)⟩⟩, .regular ⟨.polynomial 10,[119, 132, 115, 18, 4, 133, 24],⟨areaIndex (4,7,9),true,(71829/500000)⟩⟩,
   .regular ⟨.polynomial 33,[18, 120, 134, 142, 145, 131, 20],⟨areaIndex (0,2,7),true,(6583/40000)⟩⟩, .regular ⟨.polynomial 34,[17, 122, 141, 132, 41, 7, 40],⟨areaIndex (1,4,8),true,(15429/100000)⟩⟩,
   .regular ⟨.polynomial 35,[18, 122, 136, 0, 141, 133, 22],⟨areaIndex (1,2,7),true,(186803/1000000)⟩⟩, .regular ⟨.polynomial 44,[43, 123, 6, 134, 0, 124, 25],⟨areaIndex (2,5,7),true,(293631/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(293631/1000000)⟩, ⟨areaIndex (1,2,7),true,(186803/1000000)⟩, ⟨areaIndex (1,4,8),true,(15429/100000)⟩,
   ⟨areaIndex (0,2,7),true,(6583/40000)⟩, ⟨areaIndex (4,7,9),true,(71829/500000)⟩, ⟨areaIndex (0,2,4),true,(214729/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(174733/1000000)⟩, ⟨areaIndex (1,5,7),true,(6321/15625)⟩, ⟨areaIndex (0,2,5),true,(143287/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(136891/1000000)⟩, ⟨areaIndex (3,4,8),true,(37267/250000)⟩, ⟨areaIndex (3,4,5),true,(124161/1000000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 45,[5, 121, 147, 6, 8, 124, 42],⟨areaIndex (0,7,8),true,(10323/62500)⟩⟩, .regular ⟨.polynomial 46,[19, 122, 143, 7, 45, 125, 43],⟨areaIndex (1,7,8),true,(4124/15625)⟩⟩,
   .regular ⟨.polynomial 12,[25, 122, 131, 8, 139, 126, 111],⟨areaIndex (3,7,8),true,(22211/200000)⟩⟩, .regular ⟨.polynomial 37,[6, 152, 141],⟨areaIndex (0,2,3),true,(14023/40000)⟩⟩,
   .regular ⟨.polynomial 47,[150, 3, 128],⟨areaIndex (0,4,7),true,(5487/15625)⟩⟩, .regular ⟨.polynomial 15,[6, 148, 143],⟨areaIndex (1,2,3),true,(372803/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[8, 4, 130],⟨areaIndex (1,4,7),true,(255613/500000)⟩⟩, .regular ⟨.polynomial 38,[142, 13, 131],⟨areaIndex (2,4,7),true,(360733/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[14, 24, 128],⟨areaIndex (2,8,9),true,(381317/1000000)⟩⟩, .regular ⟨.polynomial 19,[3],⟨areaIndex (1,2,5),true,(372803/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[21],⟨areaIndex (2,3,5),false,(875839/1000000)⟩⟩, .regular ⟨.polynomial 21,[34],⟨areaIndex (2,4,5),false,(9131/31250)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(9131/31250)⟩, ⟨areaIndex (2,3,5),false,(875839/1000000)⟩, ⟨areaIndex (1,2,5),true,(372803/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(381317/1000000)⟩, ⟨areaIndex (2,4,7),true,(360733/1000000)⟩, ⟨areaIndex (1,4,7),true,(255613/500000)⟩,
   ⟨areaIndex (1,2,3),true,(372803/1000000)⟩, ⟨areaIndex (0,4,7),true,(5487/15625)⟩, ⟨areaIndex (0,2,3),true,(14023/40000)⟩,
   ⟨areaIndex (3,7,8),true,(22211/200000)⟩, ⟨areaIndex (1,7,8),true,(4124/15625)⟩, ⟨areaIndex (0,7,8),true,(10323/62500)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 21,[26],⟨areaIndex (2,3,4),false,(414689/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[0, 40, 5, 151, 9, 18],⟨areaIndex (0,2,7),true,(88279/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,4, false⟩,[1, 41, 6, 152, 29, 131],⟨areaIndex (0,4,7),false,(138669/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,2, false⟩,[2, 42, 7, 153, 9, 33],⟨areaIndex (1,2,7),true,(3957/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,4, false⟩,[3, 43, 8, 154, 29, 129],⟨areaIndex (1,4,7),false,(184531/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,4, false⟩,[4, 44, 9, 155, 4],⟨areaIndex (2,4,7),false,(268589/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,9, false⟩,[5, 45, 10, 156, 155, 152],⟨areaIndex (2,7,9),true,(118269/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[6, 46, 11, 157, 6],⟨areaIndex (3,4,7),false,(75129/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[7, 47, 12, 158, 8, 128],⟨areaIndex (4,5,7),false,(325329/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,4), 8,0,4, true⟩,[3, 145, 27, 156, 26, 16],⟨areaIndex (0,4,8),true,(24493/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,4), 8,1,7, true⟩,[4, 146, 28, 157, 6, 5],⟨areaIndex (1,7,8),false,(448293/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,4), 8,3,4, false⟩,[5, 147, 29, 158, 46, 50],⟨areaIndex (3,4,8),true,(157027/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(157027/1000000)⟩, ⟨areaIndex (1,7,8),false,(448293/1000000)⟩, ⟨areaIndex (0,4,8),true,(24493/250000)⟩,
   ⟨areaIndex (4,5,7),false,(325329/1000000)⟩, ⟨areaIndex (3,4,7),false,(75129/200000)⟩, ⟨areaIndex (2,7,9),true,(118269/1000000)⟩,
   ⟨areaIndex (2,4,7),false,(268589/500000)⟩, ⟨areaIndex (1,4,7),false,(184531/250000)⟩, ⟨areaIndex (1,2,7),true,(3957/20000)⟩,
   ⟨areaIndex (0,4,7),false,(138669/200000)⟩, ⟨areaIndex (0,2,7),true,(88279/500000)⟩, ⟨areaIndex (2,3,4),false,(414689/500000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,4), 8,4,9, true⟩,[6, 148, 30, 159, 158, 28],⟨areaIndex (4,8,9),true,(145021/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,1,4, false⟩,[134, 29, 6, 17, 38, 136],⟨areaIndex (1,4,7),false,(723907/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,2,3, true⟩,[135, 1, 17, 161, 13, 163],⟨areaIndex (2,3,8),false,(288573/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,2,9, true⟩,[136, 2, 18, 162, 136],⟨areaIndex (2,8,9),false,(578917/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[0, 148, 9, 34, 51, 4, 157],⟨areaIndex (3,4,7),true,(102423/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,4, false⟩,[8, 150, 153, 154, 171, 3],⟨areaIndex (1,4,8),false,(139907/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,7, false⟩,[9, 151, 154, 155, 22, 30],⟨areaIndex (2,7,8),true,(187059/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,4, true⟩,[10, 152, 155, 156, 139, 11],⟨areaIndex (3,4,8),false,(276097/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[29, 156],⟨areaIndex (2,3,4),true,(142181/200000)⟩⟩, .regular ⟨.polynomial 39,[19, 182, 171],⟨areaIndex (0,2,3),true,(181279/500000)⟩⟩,
   .regular ⟨.polynomial 49,[12, 33, 158],⟨areaIndex (0,4,7),true,(17807/50000)⟩⟩, .regular ⟨.polynomial 23,[19, 178, 173],⟨areaIndex (1,2,3),true,(7677/20000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(7677/20000)⟩, ⟨areaIndex (0,4,7),true,(17807/50000)⟩, ⟨areaIndex (0,2,3),true,(181279/500000)⟩,
   ⟨areaIndex (2,3,4),true,(142181/200000)⟩, ⟨areaIndex (3,4,8),false,(276097/1000000)⟩, ⟨areaIndex (2,7,8),true,(187059/1000000)⟩,
   ⟨areaIndex (1,4,8),false,(139907/500000)⟩, ⟨areaIndex (3,4,7),true,(102423/500000)⟩, ⟨areaIndex (2,8,9),false,(578917/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(288573/500000)⟩, ⟨areaIndex (1,4,7),false,(723907/1000000)⟩, ⟨areaIndex (4,8,9),true,(145021/1000000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 1,[23, 174, 7],⟨areaIndex (2,4,7),false,(132883/250000)⟩⟩, .regular ⟨.polynomial 24,[172, 6, 161],⟨areaIndex (2,4,7),true,(373059/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[2, 52, 28, 5, 27],⟨areaIndex (1,2,4),true,(11793/31250)⟩⟩, .regular ⟨.polynomial 50,[192, 1, 4, 0, 13],⟨areaIndex (0,2,4),true,(120063/500000)⟩⟩,
   .regular ⟨.polynomial 51,[193, 166, 187, 33, 25],⟨areaIndex (1,4,5),true,(111103/1000000)⟩⟩, .regular ⟨.polynomial 27,[26, 29, 188, 3, 167],⟨areaIndex (0,2,4),false,(37611/62500)⟩⟩,
   .regular ⟨.polynomial 52,[2, 167, 189, 177, 30],⟨areaIndex (0,4,8),true,(26507/250000)⟩⟩, .regular ⟨.polynomial 28,[4, 169, 2, 5, 17],⟨areaIndex (2,4,5),true,(202699/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[18, 32, 3, 6, 170],⟨areaIndex (1,2,4),false,(609577/1000000)⟩⟩, .regular ⟨.polynomial 41,[12, 171, 33, 25, 8],⟨areaIndex (3,4,5),true,(83327/500000)⟩⟩,
   .regular ⟨.polynomial 29,[13, 170, 181, 17, 9],⟨areaIndex (3,4,8),true,(6409/40000)⟩⟩, .regular ⟨.polynomial 8,[182, 51, 181, 171, 10],⟨areaIndex (4,8,9),true,(146561/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(146561/1000000)⟩, ⟨areaIndex (3,4,8),true,(6409/40000)⟩, ⟨areaIndex (3,4,5),true,(83327/500000)⟩,
   ⟨areaIndex (1,2,4),false,(609577/1000000)⟩, ⟨areaIndex (2,4,5),true,(202699/1000000)⟩, ⟨areaIndex (0,4,8),true,(26507/250000)⟩,
   ⟨areaIndex (0,2,4),false,(37611/62500)⟩, ⟨areaIndex (1,4,5),true,(111103/1000000)⟩, ⟨areaIndex (0,2,4),true,(120063/500000)⟩,
   ⟨areaIndex (1,2,4),true,(11793/31250)⟩, ⟨areaIndex (2,4,7),true,(373059/1000000)⟩, ⟨areaIndex (2,4,7),false,(132883/250000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 43,[38, 174, 7, 48, 36],⟨areaIndex (1,5,7),true,(467621/1000000)⟩⟩, .regular ⟨.polynomial 9,[192, 11, 42, 187, 29],⟨areaIndex (1,2,7),true,(109463/500000)⟩⟩,
   .regular ⟨.polynomial 53,[0, 176, 1, 12, 24],⟨areaIndex (2,5,7),true,(4067/12500)⟩⟩, .regular ⟨.polynomial 54,[189, 55, 13, 179, 31],⟨areaIndex (2,7,9),true,(5117/40000)⟩⟩,
   .regular ⟨.polynomial 31,[14, 173, 1, 176, 31],⟨areaIndex (2,7,8),true,(199653/1000000)⟩⟩, .regular ⟨.polynomial 10,[177, 190, 173, 20, 5, 191, 26],⟨areaIndex (4,7,9),true,(30631/200000)⟩⟩,
   .regular ⟨.polynomial 55,[10, 197, 13, 192, 44, 25, 9],⟨areaIndex (3,5,7),true,(86577/500000)⟩⟩, .regular ⟨.polynomial 33,[21, 179, 193, 12, 204, 190, 23],⟨areaIndex (0,2,7),true,(189163/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[20, 181, 200, 191, 46, 9, 45],⟨areaIndex (1,4,8),true,(2708/15625)⟩⟩, .regular ⟨.polynomial 35,[21, 181, 195, 0, 200, 192, 25],⟨areaIndex (1,2,7),true,(218999/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[48, 182, 9, 193, 0, 183, 28],⟨areaIndex (2,5,7),true,(352113/1000000)⟩⟩, .regular ⟨.polynomial 46,[20, 180, 18, 6, 49, 183, 36],⟨areaIndex (2,4,5),true,(51277/250000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(51277/250000)⟩, ⟨areaIndex (2,5,7),true,(352113/1000000)⟩, ⟨areaIndex (1,2,7),true,(218999/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(2708/15625)⟩, ⟨areaIndex (0,2,7),true,(189163/1000000)⟩, ⟨areaIndex (3,5,7),true,(86577/500000)⟩,
   ⟨areaIndex (4,7,9),true,(30631/200000)⟩, ⟨areaIndex (2,7,8),true,(199653/1000000)⟩, ⟨areaIndex (2,7,9),true,(5117/40000)⟩,
   ⟨areaIndex (2,5,7),true,(4067/12500)⟩, ⟨areaIndex (1,2,7),true,(109463/500000)⟩, ⟨areaIndex (1,5,7),true,(467621/1000000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 46,[21, 181, 19, 7, 50, 184, 48],⟨areaIndex (1,7,8),true,(62937/200000)⟩⟩, .regular ⟨.polynomial 37,[5, 210, 199],⟨areaIndex (0,2,3),true,(375163/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[4, 205, 200],⟨areaIndex (1,2,3),true,(404999/1000000)⟩⟩, .regular ⟨.polynomial 48,[6, 2, 187],⟨areaIndex (1,4,7),true,(580997/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[202, 5, 9],⟨areaIndex (2,3,5),true,(618267/1000000)⟩⟩, .regular ⟨.polynomial 38,[200, 12, 189],⟨areaIndex (2,4,7),true,(385653/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[0, 175, 12],⟨areaIndex (2,7,9),false,(27813/100000)⟩⟩, .regular ⟨.polynomial 19,[4],⟨areaIndex (1,2,5),true,(404999/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[22],⟨areaIndex (2,3,5),false,(416673/500000)⟩⟩, .regular ⟨.polynomial 20,[4],⟨areaIndex (3,4,5),false,(381733/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[37],⟨areaIndex (2,4,5),false,(57819/200000)⟩⟩, .regular ⟨.polynomial 21,[11],⟨areaIndex (2,3,4),false,(198723/250000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(198723/250000)⟩, ⟨areaIndex (2,4,5),false,(57819/200000)⟩, ⟨areaIndex (3,4,5),false,(381733/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(416673/500000)⟩, ⟨areaIndex (1,2,5),true,(404999/1000000)⟩, ⟨areaIndex (2,7,9),false,(27813/100000)⟩,
   ⟨areaIndex (2,4,7),true,(385653/1000000)⟩, ⟨areaIndex (2,3,5),true,(618267/1000000)⟩, ⟨areaIndex (1,4,7),true,(580997/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(404999/1000000)⟩, ⟨areaIndex (0,2,3),true,(375163/1000000)⟩, ⟨areaIndex (1,7,8),true,(62937/200000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[0, 43, 6, 210, 10, 32],⟨areaIndex (0,2,7),true,(210109/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,4, false⟩,[1, 44, 7, 211, 31, 190],⟨areaIndex (0,4,7),false,(42081/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,2, false⟩,[2, 45, 8, 212, 11, 35],⟨areaIndex (1,2,7),true,(120321/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,4, false⟩,[3, 46, 9, 213, 30, 188],⟨areaIndex (1,4,7),false,(716299/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,4, false⟩,[4, 47, 10, 214, 4],⟨areaIndex (2,4,7),false,(248523/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[5, 48, 11, 215, 5],⟨areaIndex (3,4,7),false,(316239/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[6, 49, 12, 216, 7, 8],⟨areaIndex (4,5,7),false,(313199/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,4), 8,0,7, true⟩,[2, 203, 26, 214, 6, 5],⟨areaIndex (0,7,8),false,(382029/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,4), 8,1,4, true⟩,[3, 204, 27, 215, 41, 16],⟨areaIndex (1,4,8),true,(44829/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,4), 8,1,7, true⟩,[4, 205, 28, 216, 6, 5],⟨areaIndex (1,7,8),false,(403227/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,4), 8,2,9, true⟩,[5, 206, 29, 217, 191, 15],⟨areaIndex (2,8,9),false,(563271/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,4), 8,3,4, false⟩,[6, 207, 30, 218, 50, 54],⟨areaIndex (3,4,8),true,(171341/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(171341/1000000)⟩, ⟨areaIndex (2,8,9),false,(563271/1000000)⟩, ⟨areaIndex (1,7,8),false,(403227/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(44829/250000)⟩, ⟨areaIndex (0,7,8),false,(382029/1000000)⟩, ⟨areaIndex (4,5,7),false,(313199/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(316239/1000000)⟩, ⟨areaIndex (2,4,7),false,(248523/500000)⟩, ⟨areaIndex (1,4,7),false,(716299/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(120321/500000)⟩, ⟨areaIndex (0,4,7),false,(42081/62500)⟩, ⟨areaIndex (0,2,7),true,(210109/1000000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,4), 7,1,4, false⟩,[193, 30, 32, 18, 39, 195],⟨areaIndex (1,4,7),false,(350443/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[2, 205, 33, 32, 52, 1, 214],⟨areaIndex (3,4,7),true,(53203/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,7, false⟩,[7, 207, 210, 211, 20, 27],⟨areaIndex (2,7,8),true,(219069/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,7, true⟩,[8, 208, 211, 212, 1, 32],⟨areaIndex (3,7,8),true,(114607/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[0, 212],⟨areaIndex (2,3,4),true,(714457/1000000)⟩⟩, .regular ⟨.polynomial 23,[14, 232, 227],⟨areaIndex (1,2,3),true,(213321/500000)⟩⟩,
   .regular ⟨.polynomial 57,[9, 29, 214],⟨areaIndex (1,4,7),true,(587001/1000000)⟩⟩, .regular ⟨.polynomial 24,[226, 4, 215],⟨areaIndex (2,4,7),true,(405069/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[2, 32, 24, 3, 23],⟨areaIndex (1,2,4),true,(452227/1000000)⟩⟩, .regular ⟨.polynomial 58,[3, 1, 0, 231, 21],⟨areaIndex (1,2,7),true,(270321/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[26, 2, 0, 34, 49],⟨areaIndex (2,5,7),true,(360081/1000000)⟩⟩, .regular ⟨.polynomial 51,[248, 221, 242, 4, 21],⟨areaIndex (1,4,5),true,(62439/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(62439/500000)⟩, ⟨areaIndex (2,5,7),true,(360081/1000000)⟩, ⟨areaIndex (1,2,7),true,(270321/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(452227/1000000)⟩, ⟨areaIndex (2,4,7),true,(405069/1000000)⟩, ⟨areaIndex (1,4,7),true,(587001/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(213321/500000)⟩, ⟨areaIndex (2,3,4),true,(714457/1000000)⟩, ⟨areaIndex (3,7,8),true,(114607/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(219069/1000000)⟩, ⟨areaIndex (3,4,7),true,(53203/250000)⟩, ⟨areaIndex (1,4,7),false,(350443/500000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 28,[3, 222, 0, 4, 25],⟨areaIndex (1,4,7),true,(611409/1000000)⟩⟩, .regular ⟨.polynomial 43,[29, 223, 1, 2, 26],⟨areaIndex (1,5,7),true,(546397/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[241, 6, 1, 236, 20],⟨areaIndex (1,2,7),true,(298927/1000000)⟩⟩, .regular ⟨.polynomial 53,[0, 225, 1, 7, 14],⟨areaIndex (2,5,7),true,(434777/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[3, 221, 2, 224, 21],⟨areaIndex (1,7,8),true,(171897/500000)⟩⟩, .regular ⟨.polynomial 31,[9, 222, 1, 225, 22],⟨areaIndex (2,7,8),true,(12469/50000)⟩⟩,
   .regular ⟨.polynomial 61,[255, 223, 249, 1, 254, 226, 22],⟨areaIndex (1,4,5),true,(132061/1000000)⟩⟩, .regular ⟨.polynomial 46,[32, 21, 0, 1, 35, 227, 224],⟨areaIndex (1,2,4),false,(49433/100000)⟩⟩,
   .regular ⟨.polynomial 46,[11, 225, 1, 2, 36, 228, 22],⟨areaIndex (2,4,5),true,(34923/125000)⟩⟩, .regular ⟨.polynomial 46,[34, 23, 12, 226, 37, 229, 3],⟨areaIndex (1,4,5),false,(147763/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[38, 0, 1],⟨areaIndex (1,2,4),true,(26831/50000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(26831/50000)⟩, ⟨areaIndex (1,4,5),false,(147763/1000000)⟩, ⟨areaIndex (2,4,5),true,(34923/125000)⟩,
   ⟨areaIndex (1,2,4),false,(49433/100000)⟩, ⟨areaIndex (1,4,5),true,(132061/1000000)⟩, ⟨areaIndex (2,7,8),true,(12469/50000)⟩,
   ⟨areaIndex (1,7,8),true,(171897/500000)⟩, ⟨areaIndex (2,5,7),true,(434777/1000000)⟩, ⟨areaIndex (1,2,7),true,(298927/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(546397/1000000)⟩, ⟨areaIndex (1,4,7),true,(611409/1000000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

theorem excluded (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : False := by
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
  exact false_of_endpoints (l := 0) (u := 3)
    (index := areaIndex (1,2,4)) (low := (26831/50000))
    (high := (49433/100000)) hb18
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmmmmStage0
