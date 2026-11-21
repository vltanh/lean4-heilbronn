module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay


/-! The scalar stage CS_FH/rmmppm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmmppmStage0

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(168467/200000)), ((21139/200000),(589857/1000000)), ((93/250),(881577/1000000)), ((83193/200000),(907/1000)), ((21139/200000),(881577/1000000)), ((83193/200000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((21133/200000),(907/1000)), ((119863/1000000),(448587/500000)), ((21133/200000),(907/1000)), ((119863/1000000),(907/1000)), ((71/100),(1)), ((119863/1000000),(119149/157000))]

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
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) false, Bracket.fact (1,3,7) true,
   Bracket.fact (2,4,7) true, Bracket.fact (0,7,9) false, Bracket.fact (0,4,7) false,
   Bracket.fact (1,7,9) false, Bracket.fact (0,4,8) false, Bracket.fact (1,8,9) false,
   Bracket.fact (1,3,8) true, Bracket.fact (3,5,7) true, Bracket.fact (3,5,8) true,
   Bracket.fact (0,8,9) false, Bracket.fact (2,4,8) true]

def seeds : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (2,3,9),false,(123580509/250000000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩,
   ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,2,9),false,(347/500)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩,
   ⟨areaIndex (0,2,3),false,(179868435341/200000000000)⟩, ⟨areaIndex (0,1,4),false,(4177914831/5000000000)⟩, ⟨areaIndex (0,1,3),false,(176095620581/200000000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(279/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(279/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(279/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,8),true,(279/1000)⟩, ⟨areaIndex (2,3,4),true,(118423/1000000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (1,3,8),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (0,8,9),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,9),true,(347/500)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(279/1000)⟩,
   ⟨areaIndex (0,3,5),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(20131564659/200000000000)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩,
   ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,2,3),true,(347/500)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,3),true,(347/500)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,9) false false
      [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3])] (123580509/250000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (4177914831/5000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (118423/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (20131564659/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def terms0 : SignedPoly := [((-10137/20000),[]), ((1),[(0,1,3)]), ((-1),[(0,7,8)]), ((-1),[(1,7,8)])]

def clause0 : Clause := [(terms0.index facts).getD []]

theorem clause0_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause0).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms0 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 0 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms0,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms1 : SignedPoly := [((-10137/20000),[]), ((-1),[(0,3,9)]), ((1),[(3,7,8)]), ((1),[(7,8,9)])]

def clause1 : Clause := [(terms1.index facts).getD []]

theorem clause1_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause1).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms1 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 0 9 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms1,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation2 : Relation := .fan (0,3,9) 8

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨0,2,3,8,9⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨0,3,4,8,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨2,0,1,3,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨3,0,1,2,7⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨3,0,1,2,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨3,0,1,5,8⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨3,0,1,8,9⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨4,0,2,8,9⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨7,0,3,8,9⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨7,2,3,5,8⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .plucker ⟨7,2,3,8,9⟩

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .plucker ⟨8,2,3,5,7⟩

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .plucker ⟨9,2,3,4,8⟩

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 0 3 2 4 8 9

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 1 3 0 2 7 8

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 2 4 0 3 8 9

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 2 7 0 3 4 9

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 2 7 0 3 8 9

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .six 7 8 0 3 4 9

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (0,3,8,9)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (0,4,7,8)

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .affine (2,3,7,8)

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .affine (2,4,5,7)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (2,7,8,9)

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .affine (4,5,7,8)

def clause27 : Clause := [(relation27.index facts true).getD []]

def terms28 : SignedPoly := [((1),[(2,8,9),(0,8,9)]), ((1023/1000),[(2,8,9)]), ((1023/1000),[(0,2,9)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 9) (b := 2) (c := 1) (d := 0) (e := 8) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms29 : SignedPoly := [((-1),[(2,8,9),(2,4,8)]), ((1023/1000),[(2,8,9)]), ((-1023/1000),[(2,4,9)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 2) (b := 9) (c := 3) (d := 4) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms30 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation31 : Relation := .fan (0,8,9) 7

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .fan (2,3,8) 7

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .fan (2,8,9) 7

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .plucker ⟨8,0,3,4,9⟩

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .plucker ⟨8,2,3,7,9⟩

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .six 7 8 0 1 2 3

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .six 7 9 0 2 3 8

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .affine (0,7,8,9)

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .affine (2,3,8,9)

def clause39 : Clause := [(relation39.index facts true).getD []]

def terms40 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,3)]), ((-1),[(0,7,8)]), ((-1),[(2,7,8)])]

def clause40 : Clause := [(terms40.index facts).getD []]

theorem clause40_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause40).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms40 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 0 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms40,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation41 : Relation := .fan (2,4,8) 7

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .plucker ⟨8,0,2,3,9⟩

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .plucker ⟨8,2,4,7,9⟩

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .affine (0,2,3,8)

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .affine (0,2,3,9)

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .affine (2,4,7,8)

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .affine (2,4,8,9)

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .fan (0,2,3) 7

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .six 2 7 3 4 8 9

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .affine (3,5,7,8)

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .fan (0,2,3) 8

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .fan (0,2,4) 8

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .plucker ⟨2,0,1,4,9⟩

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .plucker ⟨3,2,4,8,9⟩

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .six 3 8 0 2 4 5

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .six 7 9 0 2 4 8

def clause56 : Clause := [(relation56.index facts false).getD []]

def terms57 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause57 : Clause := [(terms57.index facts).getD []]

theorem clause57_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause57).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms57 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms57,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation58 : Relation := .fan (1,3,8) 7

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .plucker ⟨8,2,3,4,9⟩

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .plucker ⟨9,0,3,7,8⟩

def clause61 : Clause := [(relation61.index facts false).getD []]

def relation62 : Relation := .six 2 8 1 3 7 9

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .six 7 9 0 1 3 8

def clause63 : Clause := [(relation63.index facts false).getD []]

def relation64 : Relation := .affine (0,2,8,9)

def clause64 : Clause := [(relation64.index facts false).getD []]

def relation65 : Relation := .affine (0,3,7,8)

def clause65 : Clause := [(relation65.index facts false).getD []]

def relation66 : Relation := .affine (1,3,7,8)

def clause66 : Clause := [(relation66.index facts false).getD []]

def relation67 : Relation := .fan (0,1,3) 8

def clause67 : Clause := [(relation67.index facts true).getD []]

def relation68 : Relation := .fan (0,3,7) 8

def clause68 : Clause := [(relation68.index facts false).getD []]

def relation69 : Relation := .plucker ⟨8,0,2,3,4⟩

def clause69 : Clause := [(relation69.index facts false).getD []]

def relation70 : Relation := .plucker ⟨8,0,2,4,9⟩

def clause70 : Clause := [(relation70.index facts false).getD []]

def relation71 : Relation := .six 2 8 0 1 3 7

def clause71 : Clause := [(relation71.index facts true).getD []]

def relation72 : Relation := .six 4 8 0 2 3 9

def clause72 : Clause := [(relation72.index facts true).getD []]

def relation73 : Relation := .affine (1,3,7,9)

def clause73 : Clause := [(relation73.index facts true).getD []]

def relation74 : Relation := .affine (2,4,7,9)

def clause74 : Clause := [(relation74.index facts true).getD []]

def relation75 : Relation := .fan (0,1,3) 7

def clause75 : Clause := [(relation75.index facts true).getD []]

def relation76 : Relation := .affine (0,2,3,7)

def clause76 : Clause := [(relation76.index facts true).getD []]

def relation77 : Relation := .affine (0,2,7,9)

def clause77 : Clause := [(relation77.index facts true).getD []]

def relation78 : Relation := .affine (0,2,7,9)

def clause78 : Clause := [(relation78.index facts false).getD []]

def relation79 : Relation := .affine (0,4,8,9)

def clause79 : Clause := [(relation79.index facts true).getD []]

def relation80 : Relation := .affine (2,3,7,9)

def clause80 : Clause := [(relation80.index facts true).getD []]

def relation81 : Relation := .fan (0,4,9) 8

def clause81 : Clause := [(relation81.index facts false).getD []]

def relation82 : Relation := .plucker ⟨7,2,3,4,8⟩

def clause82 : Clause := [(relation82.index facts true).getD []]

def relation83 : Relation := .plucker ⟨8,0,2,4,7⟩

def clause83 : Clause := [(relation83.index facts false).getD []]

def relation84 : Relation := .plucker ⟨8,0,2,7,9⟩

def clause84 : Clause := [(relation84.index facts false).getD []]

def relation85 : Relation := .plucker ⟨8,0,4,7,9⟩

def clause85 : Clause := [(relation85.index facts true).getD []]

def relation86 : Relation := .six 2 7 0 4 8 9

def clause86 : Clause := [(relation86.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   clause1_holds S hs,
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   clause28_holds S hs,
   clause29_holds S hs,
   clause30_holds S hs,
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   clause40_holds S hs,
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   clause57_holds S hs,
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation86 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[8, 26],⟨areaIndex (0,7,8),false,(280629/1000000)⟩⟩, .regular ⟨.polynomial 1,[4, 10],⟨areaIndex (3,7,8),false,(187287/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[5, 39, 33],⟨areaIndex (3,8,9),false,(415137/1000000)⟩⟩, .regular ⟨.polynomial 3,[46, 34, 44, 40, 6],⟨areaIndex (0,2,8),true,(10279/40000)⟩⟩,
   .regular ⟨.polynomial 4,[44, 35, 41, 38, 7],⟨areaIndex (0,4,8),true,(117673/1000000)⟩⟩, .regular ⟨.polynomial 5,[51, 28, 48, 35, 9],⟨areaIndex (1,2,3),true,(52731/500000)⟩⟩,
   .regular ⟨.polynomial 6,[49, 34, 44, 0, 14],⟨areaIndex (2,3,7),true,(106721/1000000)⟩⟩, .regular ⟨.polynomial 7,[52, 30, 43, 1, 13],⟨areaIndex (1,3,9),true,(38287/250000)⟩⟩,
   .regular ⟨.polynomial 8,[47, 35, 45, 37, 16],⟨areaIndex (3,5,8),true,(25693/250000)⟩⟩, .regular ⟨.polynomial 9,[17, 6, 46, 1, 45],⟨areaIndex (1,3,8),false,(253081/500000)⟩⟩,
   .regular ⟨.polynomial 10,[5, 29, 44, 30, 15],⟨areaIndex (4,8,9),true,(232049/1000000)⟩⟩, .regular ⟨.polynomial 11,[49, 20, 43, 23, 10],⟨areaIndex (3,7,9),true,(1541/12500)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(1541/12500)⟩, ⟨areaIndex (4,8,9),true,(232049/1000000)⟩, ⟨areaIndex (1,3,8),false,(253081/500000)⟩,
   ⟨areaIndex (3,5,8),true,(25693/250000)⟩, ⟨areaIndex (1,3,9),true,(38287/250000)⟩, ⟨areaIndex (2,3,7),true,(106721/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(52731/500000)⟩, ⟨areaIndex (0,4,8),true,(117673/1000000)⟩, ⟨areaIndex (0,2,8),true,(10279/40000)⟩,
   ⟨areaIndex (3,8,9),false,(415137/1000000)⟩, ⟨areaIndex (3,7,8),false,(187287/1000000)⟩, ⟨areaIndex (0,7,8),false,(280629/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[5, 22, 30, 25, 10],⟨areaIndex (2,5,7),true,(38307/200000)⟩⟩, .regular ⟨.polynomial 13,[6, 22, 31, 1, 11],⟨areaIndex (2,7,9),true,(11421/100000)⟩⟩,
   .regular ⟨.polynomial 14,[38, 24, 32, 5, 12],⟨areaIndex (2,5,8),true,(94787/500000)⟩⟩, .regular ⟨.polynomial 15,[38, 4, 32, 29, 12],⟨areaIndex (2,4,9),true,(57243/500000)⟩⟩,
   .regular ⟨.polynomial 16,[36, 52, 33, 56, 0, 53, 22],⟨areaIndex (4,8,9),true,(129181/500000)⟩⟩, .regular ⟨.polynomial 17,[35, 62, 50, 11, 13, 45, 7],⟨areaIndex (0,2,7),true,(38821/200000)⟩⟩,
   .regular ⟨.polynomial 18,[55, 2, 49, 43, 54, 38, 23],⟨areaIndex (3,8,9),true,(269191/1000000)⟩⟩, .regular ⟨.polynomial 18,[16, 24, 56, 3, 50, 44, 55],⟨areaIndex (2,4,8),false,(58049/125000)⟩⟩,
   .regular ⟨.polynomial 19,[60, 6, 34, 2, 56, 41, 22],⟨areaIndex (2,3,7),true,(106903/1000000)⟩⟩, .regular ⟨.polynomial 20,[58, 7, 52, 0, 57, 39, 18],⟨areaIndex (0,2,7),true,(252903/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[62, 31, 36, 55, 58, 33, 24],⟨areaIndex (3,7,8),true,(46897/500000)⟩⟩, .regular ⟨.polynomial 22,[60, 26, 4],⟨areaIndex (0,8,9),false,(212473/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,8,9),false,(212473/500000)⟩, ⟨areaIndex (3,7,8),true,(46897/500000)⟩, ⟨areaIndex (0,2,7),true,(252903/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(106903/1000000)⟩, ⟨areaIndex (2,4,8),false,(58049/125000)⟩, ⟨areaIndex (3,8,9),true,(269191/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(38821/200000)⟩, ⟨areaIndex (4,8,9),true,(129181/500000)⟩, ⟨areaIndex (2,4,9),true,(57243/500000)⟩,
   ⟨areaIndex (2,5,8),true,(94787/500000)⟩, ⟨areaIndex (2,7,9),true,(11421/100000)⟩, ⟨areaIndex (2,5,7),true,(38307/200000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[19, 57, 35],⟨areaIndex (0,4,7),true,(303673/1000000)⟩⟩, .regular ⟨.polynomial 24,[4, 43, 2],⟨areaIndex (2,3,8),true,(293697/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[26, 47, 13],⟨areaIndex (4,5,7),false,(298521/500000)⟩⟩, .regular ⟨.polynomial 26,[45, 13, 36],⟨areaIndex (2,8,9),true,(30021/100000)⟩⟩,
   .regular ⟨.polynomial 27,[1, 39, 38],⟨areaIndex (4,5,8),false,(205521/500000)⟩⟩, .support 28 ⟨areaIndex (2,8,9), areaIndex (0,8,9), areaIndex (0,2,9), (1023/1000)⟩ [1, 5] ⟨areaIndex (0,2,9),true,(35101/200000)⟩,
   .support 29 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [2, 10] ⟨areaIndex (2,4,9),true,(163929/1000000)⟩, .regular ⟨.polynomial 30,[47],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[38, 6, 69, 28, 67, 54, 48],⟨areaIndex (4,5,8),true,(38787/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,2,3, false⟩,[38, 54, 8, 11, 76, 58],⟨areaIndex (2,3,7),true,(6699/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,3,9, true⟩,[39, 54, 29, 30, 70, 57, 48],⟨areaIndex (3,8,9),true,(283203/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,0,2, false⟩,[38, 0, 66, 72, 78, 5],⟨areaIndex (0,2,8),true,(266723/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(266723/1000000)⟩, ⟨areaIndex (3,8,9),true,(283203/1000000)⟩, ⟨areaIndex (2,3,7),true,(6699/62500)⟩,
   ⟨areaIndex (4,5,8),true,(38787/250000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (2,4,9),true,(163929/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(35101/200000)⟩, ⟨areaIndex (4,5,8),false,(205521/500000)⟩, ⟨areaIndex (2,8,9),true,(30021/100000)⟩,
   ⟨areaIndex (4,5,7),false,(298521/500000)⟩, ⟨areaIndex (2,3,8),true,(293697/1000000)⟩, ⟨areaIndex (0,4,7),true,(303673/1000000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,3), 8,0,9, true⟩,[39, 1, 67, 73, 39],⟨areaIndex (0,8,9),false,(205467/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,1,3, true⟩,[40, 2, 68, 74, 45, 29],⟨areaIndex (1,3,8),false,(446271/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,2,3, true⟩,[41, 3, 69, 75, 44, 61],⟨areaIndex (2,3,8),false,(463327/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,2,4, true⟩,[42, 4, 70, 76, 44, 64, 8],⟨areaIndex (2,4,8),false,(201801/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,2,9, true⟩,[43, 5, 71, 77, 44, 41],⟨areaIndex (2,8,9),false,(541229/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,3,9, true⟩,[4, 50, 73, 74, 77, 6],⟨areaIndex (3,7,9),true,(110577/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[4, 19, 68, 70, 72, 65, 14],⟨areaIndex (2,7,9),true,(136181/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,3,9, false⟩,[4, 20, 61, 9, 44, 40],⟨areaIndex (3,7,9),false,(376783/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,5, true⟩,[44, 11, 29, 64, 12, 60],⟨areaIndex (3,5,8),false,(80983/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,5, true⟩,[5, 56, 63, 66, 13, 61, 0],⟨areaIndex (3,5,7),false,(560883/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,4,5, true⟩,[6, 57, 64, 67, 46, 17],⟨areaIndex (4,5,7),false,(570017/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,3, true⟩,[6, 56, 4, 65, 90, 84, 83],⟨areaIndex (0,3,7),true,(299541/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(299541/1000000)⟩, ⟨areaIndex (4,5,7),false,(570017/1000000)⟩, ⟨areaIndex (3,5,7),false,(560883/1000000)⟩,
   ⟨areaIndex (3,5,8),false,(80983/200000)⟩, ⟨areaIndex (3,7,9),false,(376783/1000000)⟩, ⟨areaIndex (2,7,9),true,(136181/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(110577/500000)⟩, ⟨areaIndex (2,8,9),false,(541229/1000000)⟩, ⟨areaIndex (2,4,8),false,(201801/500000)⟩,
   ⟨areaIndex (2,3,8),false,(463327/1000000)⟩, ⟨areaIndex (1,3,8),false,(446271/1000000)⟩, ⟨areaIndex (0,8,9),false,(205467/500000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,8), 7,0,8, true⟩,[7, 57, 5, 66, 12, 79],⟨areaIndex (0,7,8),true,(23443/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,8, false⟩,[8, 58, 6, 67, 23, 14],⟨areaIndex (3,7,8),true,(99129/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,5, true⟩,[3, 60, 61, 17, 66, 4],⟨areaIndex (3,5,8),false,(362691/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,4,5, true⟩,[4, 61, 62, 18, 4],⟨areaIndex (4,5,8),false,(384017/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[2, 61],⟨areaIndex (0,3,9),true,(698979/1000000)⟩⟩, .regular ⟨.polynomial 31,[4, 85, 62],⟨areaIndex (0,8,9),true,(69943/250000)⟩⟩,
   .regular ⟨.polynomial 32,[20, 72, 4],⟨areaIndex (2,3,8),true,(299313/1000000)⟩⟩, .regular ⟨.polynomial 33,[73, 12, 64],⟨areaIndex (2,8,9),true,(322181/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[99, 84, 8, 50, 64],⟨areaIndex (2,3,7),true,(109181/1000000)⟩⟩, .regular ⟨.polynomial 11,[9, 66, 89, 7, 13],⟨areaIndex (0,7,8),true,(49201/500000)⟩⟩,
   .regular ⟨.polynomial 13,[1, 67, 76, 16, 56],⟨areaIndex (2,7,9),true,(2563/15625)⟩⟩, .regular ⟨.polynomial 34,[96, 42, 5, 74, 56],⟨areaIndex (0,4,8),true,(60277/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(60277/500000)⟩, ⟨areaIndex (2,7,9),true,(2563/15625)⟩, ⟨areaIndex (0,7,8),true,(49201/500000)⟩,
   ⟨areaIndex (2,3,7),true,(109181/1000000)⟩, ⟨areaIndex (2,8,9),true,(322181/1000000)⟩, ⟨areaIndex (2,3,8),true,(299313/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(69943/250000)⟩, ⟨areaIndex (0,3,9),true,(698979/1000000)⟩, ⟨areaIndex (4,5,8),false,(384017/1000000)⟩,
   ⟨areaIndex (3,5,8),false,(362691/1000000)⟩, ⟨areaIndex (3,7,8),true,(99129/1000000)⟩, ⟨areaIndex (0,7,8),true,(23443/250000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 35,[5, 69, 78, 25, 19],⟨areaIndex (3,7,8),true,(50047/500000)⟩⟩, .regular ⟨.polynomial 16,[81, 8, 5, 101, 30, 98, 67],⟨areaIndex (4,8,9),true,(269853/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[102, 3, 76, 40, 9, 83, 64],⟨areaIndex (2,3,7),true,(5967/50000)⟩⟩, .regular ⟨.polynomial 20,[100, 4, 9, 0, 10, 81, 60],⟨areaIndex (0,2,7),true,(1711/6250)⟩⟩,
   .regular ⟨.polynomial 36,[110, 3, 58, 6, 109, 82, 70],⟨areaIndex (1,7,8),true,(18731/200000)⟩⟩, .regular ⟨.polynomial 37,[108, 74, 10, 97, 102, 6, 21],⟨areaIndex (0,2,8),true,(285663/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[8, 98, 75],⟨areaIndex (0,8,9),true,(142201/500000)⟩⟩, .regular ⟨.polynomial 24,[4, 85, 6],⟨areaIndex (2,3,8),true,(156217/500000)⟩⟩,
   .regular ⟨.polynomial 39,[29, 12, 33],⟨areaIndex (2,3,9),true,(142057/1000000)⟩⟩, .regular ⟨.polynomial 26,[87, 10, 78],⟨areaIndex (2,8,9),true,(21877/62500)⟩⟩,
   .support 29 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [0, 30] ⟨areaIndex (2,4,9),true,(105967/500000)⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,3,9, true⟩,[76, 91, 11, 5, 18, 2, 85],⟨areaIndex (3,8,9),true,(291487/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(291487/1000000)⟩, ⟨areaIndex (2,4,9),true,(105967/500000)⟩, ⟨areaIndex (2,8,9),true,(21877/62500)⟩,
   ⟨areaIndex (2,3,9),true,(142057/1000000)⟩, ⟨areaIndex (2,3,8),true,(156217/500000)⟩, ⟨areaIndex (0,8,9),true,(142201/500000)⟩,
   ⟨areaIndex (0,2,8),true,(285663/1000000)⟩, ⟨areaIndex (1,7,8),true,(18731/200000)⟩, ⟨areaIndex (0,2,7),true,(1711/6250)⟩,
   ⟨areaIndex (2,3,7),true,(5967/50000)⟩, ⟨areaIndex (4,8,9),true,(269853/1000000)⟩, ⟨areaIndex (3,7,8),true,(50047/500000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,3), 8,0,9, true⟩,[75, 0, 5, 109, 75],⟨areaIndex (0,8,9),false,(8053/20000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,2,3, true⟩,[76, 1, 6, 110, 79, 4],⟨areaIndex (2,3,8),false,(451359/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,2,4, true⟩,[77, 2, 7, 111, 79, 99, 3],⟨areaIndex (2,4,8),false,(97767/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,2,9, true⟩,[78, 3, 8, 112, 79, 76],⟨areaIndex (2,8,9),false,(539859/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,3,9, false⟩,[79, 4, 9, 113, 79],⟨areaIndex (3,8,9),false,(81947/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,3,9, true⟩,[4, 86, 109, 19, 24, 5],⟨areaIndex (3,7,9),true,(228767/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,3,9, false⟩,[4, 17, 96, 15, 79, 1],⟨areaIndex (3,7,9),false,(74021/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,5, true⟩,[4, 90, 97, 100, 47, 95, 28],⟨areaIndex (3,5,7),false,(134937/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,4,5, true⟩,[5, 91, 98, 101, 80, 28],⟨areaIndex (4,5,7),false,(110721/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,3, true⟩,[5, 90, 22, 99, 124, 118, 28],⟨areaIndex (0,3,7),true,(150461/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,8, false⟩,[6, 91, 23, 100, 14, 10],⟨areaIndex (3,7,8),true,(20807/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,4,8, false⟩,[7, 92, 24, 101, 103, 21],⟨areaIndex (4,7,8),true,(94549/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(94549/1000000)⟩, ⟨areaIndex (3,7,8),true,(20807/200000)⟩, ⟨areaIndex (0,3,7),true,(150461/500000)⟩,
   ⟨areaIndex (4,5,7),false,(110721/200000)⟩, ⟨areaIndex (3,5,7),false,(134937/250000)⟩, ⟨areaIndex (3,7,9),false,(74021/200000)⟩,
   ⟨areaIndex (3,7,9),true,(228767/1000000)⟩, ⟨areaIndex (3,8,9),false,(81947/200000)⟩, ⟨areaIndex (2,8,9),false,(539859/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(97767/250000)⟩, ⟨areaIndex (2,3,8),false,(451359/1000000)⟩, ⟨areaIndex (0,8,9),false,(8053/20000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,3,5, true⟩,[3, 94, 0, 51, 100, 4],⟨areaIndex (3,5,8),false,(341271/1000000)⟩⟩, .regular ⟨.polynomial 0,[27, 20],⟨areaIndex (0,1,3),true,(698907/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[28, 104],⟨areaIndex (0,2,3),true,(174563/250000)⟩⟩, .regular ⟨.polynomial 1,[4, 96],⟨areaIndex (0,3,9),true,(140777/200000)⟩⟩,
   .regular ⟨.polynomial 32,[25, 106, 5],⟨areaIndex (2,3,8),true,(2531/8000)⟩⟩, .regular ⟨.polynomial 41,[110, 107, 5],⟨areaIndex (2,4,8),true,(280549/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[136, 21, 3, 120, 94],⟨areaIndex (1,2,3),true,(56303/500000)⟩⟩, .regular ⟨.polynomial 11,[9, 100, 123, 8, 12],⟨areaIndex (0,7,8),true,(101757/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[29, 101, 110, 14, 90],⟨areaIndex (2,7,9),true,(172857/1000000)⟩⟩, .regular ⟨.polynomial 42,[130, 23, 26, 4, 16],⟨areaIndex (0,2,8),true,(37381/125000)⟩⟩,
   .regular ⟨.polynomial 34,[131, 32, 27, 109, 17],⟨areaIndex (0,4,8),true,(62901/500000)⟩⟩, .regular ⟨.polynomial 35,[6, 104, 113, 23, 19],⟨areaIndex (3,7,8),true,(52357/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(52357/500000)⟩, ⟨areaIndex (0,4,8),true,(62901/500000)⟩, ⟨areaIndex (0,2,8),true,(37381/125000)⟩,
   ⟨areaIndex (2,7,9),true,(172857/1000000)⟩, ⟨areaIndex (0,7,8),true,(101757/1000000)⟩, ⟨areaIndex (1,2,3),true,(56303/500000)⟩,
   ⟨areaIndex (2,4,8),true,(280549/1000000)⟩, ⟨areaIndex (2,3,8),true,(2531/8000)⟩, ⟨areaIndex (0,3,9),true,(140777/200000)⟩,
   ⟨areaIndex (0,2,3),true,(174563/250000)⟩, ⟨areaIndex (0,1,3),true,(698907/1000000)⟩, ⟨areaIndex (3,5,8),false,(341271/1000000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 43,[6, 105, 114, 34, 20],⟨areaIndex (4,7,8),true,(2963/31250)⟩⟩, .regular ⟨.polynomial 16,[7, 9, 27, 137, 26, 134, 103],⟨areaIndex (4,8,9),true,(280669/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[138, 5, 112, 34, 10, 119, 100],⟨areaIndex (2,3,7),true,(1923/15625)⟩⟩, .regular ⟨.polynomial 20,[136, 6, 32, 0, 11, 117, 22],⟨areaIndex (0,2,7),true,(11377/40000)⟩⟩,
   .regular ⟨.polynomial 36,[146, 4, 9, 8, 14, 118, 106],⟨areaIndex (1,7,8),true,(47921/500000)⟩⟩, .regular ⟨.polynomial 44,[7, 138, 12],⟨areaIndex (0,2,3),true,(708423/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[108, 14, 103],⟨areaIndex (0,2,9),false,(34489/50000)⟩⟩, .regular ⟨.polynomial 38,[11, 135, 112],⟨areaIndex (0,8,9),true,(287757/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[5, 122, 8],⟨areaIndex (2,3,8),true,(160393/500000)⟩⟩, .regular ⟨.polynomial 39,[31, 35, 33],⟨areaIndex (2,3,9),true,(2377/12500)⟩⟩,
   .regular ⟨.polynomial 46,[127, 124, 9],⟨areaIndex (2,4,8),true,(17551/62500)⟩⟩, .regular ⟨.polynomial 47,[32, 37, 9],⟨areaIndex (2,4,9),true,(239633/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(239633/1000000)⟩, ⟨areaIndex (2,4,8),true,(17551/62500)⟩, ⟨areaIndex (2,3,9),true,(2377/12500)⟩,
   ⟨areaIndex (2,3,8),true,(160393/500000)⟩, ⟨areaIndex (0,8,9),true,(287757/1000000)⟩, ⟨areaIndex (0,2,9),false,(34489/50000)⟩,
   ⟨areaIndex (0,2,3),true,(708423/1000000)⟩, ⟨areaIndex (1,7,8),true,(47921/500000)⟩, ⟨areaIndex (0,2,7),true,(11377/40000)⟩,
   ⟨areaIndex (2,3,7),true,(1923/15625)⟩, ⟨areaIndex (4,8,9),true,(280669/1000000)⟩, ⟨areaIndex (4,7,8),true,(2963/31250)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 26,[126, 15, 117],⟨areaIndex (2,8,9),true,(358857/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,3,9, true⟩,[114, 2, 14, 15, 21, 3, 123],⟨areaIndex (3,8,9),true,(60291/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,0,9, true⟩,[113, 0, 6, 147, 113],⟨areaIndex (0,8,9),false,(196341/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,2,3, true⟩,[114, 1, 7, 148, 117, 5],⟨areaIndex (2,3,8),false,(220921/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,2,4, true⟩,[115, 2, 8, 149, 117, 137, 4],⟨areaIndex (2,4,8),false,(383533/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,2,9, true⟩,[116, 3, 9, 150, 10, 114],⟨areaIndex (2,8,9),false,(536829/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,3,9, false⟩,[117, 4, 10, 151, 117],⟨areaIndex (3,8,9),false,(20319/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,4,9, false⟩,[118, 5, 11, 152, 117, 129],⟨areaIndex (4,8,9),false,(105099/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,3,9, true⟩,[5, 125, 148, 24, 28, 6],⟨areaIndex (3,7,9),true,(238097/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,3,9, false⟩,[5, 21, 135, 18, 118, 2],⟨areaIndex (3,7,9),false,(365781/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,5, true⟩,[5, 21, 136, 139, 86, 134, 33],⟨areaIndex (3,5,7),false,(527339/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,3, true⟩,[5, 128, 26, 137, 17, 156, 31],⟨areaIndex (0,3,7),true,(61089/200000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(61089/200000)⟩, ⟨areaIndex (3,5,7),false,(527339/1000000)⟩, ⟨areaIndex (3,7,9),false,(365781/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(238097/1000000)⟩, ⟨areaIndex (4,8,9),false,(105099/250000)⟩, ⟨areaIndex (3,8,9),false,(20319/50000)⟩,
   ⟨areaIndex (2,8,9),false,(536829/1000000)⟩, ⟨areaIndex (2,4,8),false,(383533/1000000)⟩, ⟨areaIndex (2,3,8),false,(220921/500000)⟩,
   ⟨areaIndex (0,8,9),false,(196341/500000)⟩, ⟨areaIndex (3,8,9),true,(60291/200000)⟩, ⟨areaIndex (2,8,9),true,(358857/1000000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,8), 7,3,8, false⟩,[6, 129, 27, 138, 15, 10],⟨areaIndex (3,7,8),true,(26949/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,4,8, false⟩,[7, 130, 28, 139, 14, 23],⟨areaIndex (4,7,8),true,(97271/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[30, 21],⟨areaIndex (0,1,3),true,(704449/1000000)⟩⟩, .regular ⟨.polynomial 1,[2, 132],⟨areaIndex (0,3,9),true,(353823/500000)⟩⟩,
   .regular ⟨.polynomial 48,[24, 4, 25],⟨areaIndex (0,2,3),true,(356471/500000)⟩⟩, .regular ⟨.polynomial 32,[26, 143, 4],⟨areaIndex (2,3,8),true,(80967/250000)⟩⟩,
   .regular ⟨.polynomial 41,[147, 144, 4],⟨areaIndex (2,4,8),true,(283271/1000000)⟩⟩, .regular ⟨.polynomial 5,[173, 21, 2, 157, 24],⟨areaIndex (1,2,3),true,(121761/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[5, 22, 4, 0, 134],⟨areaIndex (1,3,9),true,(122379/500000)⟩⟩, .regular ⟨.polynomial 11,[9, 138, 161, 8, 11],⟨areaIndex (0,7,8),true,(52533/500000)⟩⟩,
   .regular ⟨.polynomial 13,[31, 139, 148, 13, 128],⟨areaIndex (2,7,9),true,(179343/1000000)⟩⟩, .regular ⟨.polynomial 42,[168, 22, 27, 5, 16],⟨areaIndex (0,2,8),true,(155727/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(155727/500000)⟩, ⟨areaIndex (2,7,9),true,(179343/1000000)⟩, ⟨areaIndex (0,7,8),true,(52533/500000)⟩,
   ⟨areaIndex (1,3,9),true,(122379/500000)⟩, ⟨areaIndex (1,2,3),true,(121761/1000000)⟩, ⟨areaIndex (2,4,8),true,(283271/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(80967/250000)⟩, ⟨areaIndex (0,2,3),true,(356471/500000)⟩, ⟨areaIndex (0,3,9),true,(353823/500000)⟩,
   ⟨areaIndex (0,1,3),true,(704449/1000000)⟩, ⟨areaIndex (4,7,8),true,(97271/1000000)⟩, ⟨areaIndex (3,7,8),true,(26949/250000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 34,[169, 34, 28, 147, 17],⟨areaIndex (0,4,8),true,(32521/250000)⟩⟩, .regular ⟨.polynomial 35,[7, 142, 151, 23, 19],⟨areaIndex (3,7,8),true,(10833/100000)⟩⟩,
   .regular ⟨.polynomial 43,[7, 143, 152, 36, 20],⟨areaIndex (4,7,8),true,(3053/31250)⟩⟩, .regular ⟨.polynomial 16,[8, 11, 26, 175, 27, 172, 141],⟨areaIndex (4,8,9),true,(71959/250000)⟩⟩,
   .regular ⟨.polynomial 49,[151, 5, 26, 157, 150, 154, 20],⟨areaIndex (2,3,7),true,(25387/200000)⟩⟩, .regular ⟨.polynomial 36,[183, 3, 9, 7, 14, 155, 143],⟨areaIndex (1,7,8),true,(98273/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[6, 175, 12],⟨areaIndex (0,2,3),true,(364161/500000)⟩⟩, .regular ⟨.polynomial 45,[145, 15, 140],⟨areaIndex (0,2,9),false,(686019/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[10, 172, 149],⟨areaIndex (0,8,9),true,(145533/500000)⟩⟩, .regular ⟨.polynomial 24,[4, 159, 7],⟨areaIndex (2,3,8),true,(65653/200000)⟩⟩,
   .regular ⟨.polynomial 39,[30, 33, 32],⟨areaIndex (2,3,9),true,(21847/100000)⟩⟩, .regular ⟨.polynomial 46,[164, 161, 8],⟨areaIndex (2,4,8),true,(17731/62500)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(17731/62500)⟩, ⟨areaIndex (2,3,9),true,(21847/100000)⟩, ⟨areaIndex (2,3,8),true,(65653/200000)⟩,
   ⟨areaIndex (0,8,9),true,(145533/500000)⟩, ⟨areaIndex (0,2,9),false,(686019/1000000)⟩, ⟨areaIndex (0,2,3),true,(364161/500000)⟩,
   ⟨areaIndex (1,7,8),true,(98273/1000000)⟩, ⟨areaIndex (2,3,7),true,(25387/200000)⟩, ⟨areaIndex (4,8,9),true,(71959/250000)⟩,
   ⟨areaIndex (4,7,8),true,(3053/31250)⟩, ⟨areaIndex (3,7,8),true,(10833/100000)⟩, ⟨areaIndex (0,4,8),true,(32521/250000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 47,[31, 35, 8],⟨areaIndex (2,4,9),true,(6579/25000)⟩⟩, .regular ⟨.polynomial 26,[163, 14, 154],⟨areaIndex (2,8,9),true,(365343/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[27, 12, 156],⟨areaIndex (3,5,8),false,(326009/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,0,2, true⟩,[152, 3, 14, 15, 152],⟨areaIndex (0,2,8),false,(467797/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,3,9, true⟩,[153, 4, 15, 16, 24, 5, 162],⟨areaIndex (3,8,9),true,(30931/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,0,9, true⟩,[152, 0, 8, 186, 152],⟨areaIndex (0,8,9),false,(384827/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,1,3, true⟩,[153, 1, 9, 187, 158, 21],⟨areaIndex (1,3,8),false,(421951/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,2,3, true⟩,[154, 2, 10, 188, 157, 8],⟨areaIndex (2,3,8),false,(108679/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,2,4, true⟩,[155, 3, 11, 189, 157, 177, 7],⟨areaIndex (2,4,8),false,(376549/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,2,9, true⟩,[156, 4, 12, 190, 13, 154],⟨areaIndex (2,8,9),false,(534081/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,3,9, false⟩,[157, 5, 13, 191, 157],⟨areaIndex (3,8,9),false,(403071/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,4,9, false⟩,[158, 6, 14, 192, 157, 169],⟨areaIndex (4,8,9),false,(83261/200000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (4,8,9),false,(83261/200000)⟩, ⟨areaIndex (3,8,9),false,(403071/1000000)⟩, ⟨areaIndex (2,8,9),false,(534081/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(376549/1000000)⟩, ⟨areaIndex (2,3,8),false,(108679/250000)⟩, ⟨areaIndex (1,3,8),false,(421951/1000000)⟩,
   ⟨areaIndex (0,8,9),false,(384827/1000000)⟩, ⟨areaIndex (3,8,9),true,(30931/100000)⟩, ⟨areaIndex (0,2,8),false,(467797/1000000)⟩,
   ⟨areaIndex (3,5,8),false,(326009/1000000)⟩, ⟨areaIndex (2,8,9),true,(365343/1000000)⟩, ⟨areaIndex (2,4,9),true,(6579/25000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,8), 7,3,8, true⟩,[6, 165, 188, 26, 193, 1],⟨areaIndex (3,7,8),false,(185779/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,3,9, true⟩,[7, 166, 189, 27, 33, 8],⟨areaIndex (3,7,9),true,(61441/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[7, 24, 20, 186, 188, 15, 12],⟨areaIndex (2,7,9),true,(182247/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,3,9, false⟩,[7, 25, 177, 22, 160, 4],⟨areaIndex (3,7,9),false,(180963/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,5, true⟩,[7, 25, 178, 181, 128, 176, 13],⟨areaIndex (3,5,7),false,(32283/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,3, true⟩,[7, 170, 2, 179, 22, 198, 37],⟨areaIndex (0,3,7),true,(155329/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,8, false⟩,[8, 171, 3, 180, 20, 13],⟨areaIndex (3,7,8),true,(111021/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,4,8, false⟩,[9, 172, 4, 181, 19, 27],⟨areaIndex (4,7,8),true,(99521/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[34, 26],⟨areaIndex (0,1,3),true,(710189/1000000)⟩⟩, .regular ⟨.polynomial 1,[2, 174],⟨areaIndex (0,3,9),true,(710871/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[34, 203, 24],⟨areaIndex (0,2,3),true,(732719/1000000)⟩⟩, .regular ⟨.polynomial 52,[35, 34, 23],⟨areaIndex (0,2,4),true,(362617/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(362617/500000)⟩, ⟨areaIndex (0,2,3),true,(732719/1000000)⟩, ⟨areaIndex (0,3,9),true,(710871/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(710189/1000000)⟩, ⟨areaIndex (4,7,8),true,(99521/1000000)⟩, ⟨areaIndex (3,7,8),true,(111021/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(155329/500000)⟩, ⟨areaIndex (3,5,7),false,(32283/62500)⟩, ⟨areaIndex (3,7,9),false,(180963/500000)⟩,
   ⟨areaIndex (2,7,9),true,(182247/1000000)⟩, ⟨areaIndex (3,7,9),true,(61441/250000)⟩, ⟨areaIndex (3,7,8),false,(185779/1000000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 32,[31, 186, 5],⟨areaIndex (2,3,8),true,(82739/250000)⟩⟩, .regular ⟨.polynomial 41,[190, 187, 5],⟨areaIndex (2,4,8),true,(285521/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[188, 11, 179],⟨areaIndex (2,8,9),true,(368247/1000000)⟩⟩, .regular ⟨.polynomial 5,[217, 28, 4, 201, 31],⟨areaIndex (1,2,3),true,(128947/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[218, 27, 4, 202, 32],⟨areaIndex (1,2,4),true,(133991/1000000)⟩⟩, .regular ⟨.polynomial 7,[8, 30, 7, 1, 179],⟨areaIndex (1,3,9),true,(68611/250000)⟩⟩,
   .regular ⟨.polynomial 54,[5, 188, 31, 189, 19],⟨areaIndex (2,3,4),true,(7923/62500)⟩⟩, .regular ⟨.polynomial 11,[13, 184, 207, 12, 15],⟨areaIndex (0,7,8),true,(54177/500000)⟩⟩,
   .regular ⟨.polynomial 13,[39, 185, 194, 18, 19],⟨areaIndex (2,7,9),true,(186571/1000000)⟩⟩, .regular ⟨.polynomial 42,[214, 6, 36, 8, 22],⟨areaIndex (0,2,8),true,(64791/200000)⟩⟩,
   .regular ⟨.polynomial 34,[215, 42, 37, 193, 23],⟨areaIndex (0,4,8),true,(133569/1000000)⟩⟩, .regular ⟨.polynomial 35,[10, 188, 197, 30, 25],⟨areaIndex (3,7,8),true,(11149/100000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(11149/100000)⟩, ⟨areaIndex (0,4,8),true,(133569/1000000)⟩, ⟨areaIndex (0,2,8),true,(64791/200000)⟩,
   ⟨areaIndex (2,7,9),true,(186571/1000000)⟩, ⟨areaIndex (0,7,8),true,(54177/500000)⟩, ⟨areaIndex (2,3,4),true,(7923/62500)⟩,
   ⟨areaIndex (1,3,9),true,(68611/250000)⟩, ⟨areaIndex (1,2,4),true,(133991/1000000)⟩, ⟨areaIndex (1,2,3),true,(128947/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(368247/1000000)⟩, ⟨areaIndex (2,4,8),true,(285521/1000000)⟩, ⟨areaIndex (2,3,8),true,(82739/250000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 43,[10, 189, 198, 44, 26],⟨areaIndex (4,7,8),true,(99839/1000000)⟩⟩, .regular ⟨.polynomial 16,[11, 15, 10, 221, 36, 218, 187],⟨areaIndex (4,8,9),true,(147057/500000)⟩⟩,
   .regular ⟨.polynomial 49,[197, 5, 33, 203, 196, 200, 26],⟨areaIndex (2,3,7),true,(4111/31250)⟩⟩, .regular ⟨.polynomial 55,[205, 220, 218, 14, 225, 198, 188],⟨areaIndex (3,5,8),true,(7371/62500)⟩⟩,
   .regular ⟨.polynomial 36,[230, 4, 12, 8, 19, 202, 190],⟨areaIndex (1,7,8),true,(12563/125000)⟩⟩, .regular ⟨.polynomial 56,[17, 194, 15, 217, 6, 8, 37],⟨areaIndex (4,7,9),true,(254213/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[8, 223, 17],⟨areaIndex (0,2,3),true,(747911/1000000)⟩⟩, .regular ⟨.polynomial 45,[193, 21, 188],⟨areaIndex (0,2,9),false,(341397/500000)⟩⟩,
   .regular ⟨.polynomial 23,[9, 12, 7],⟨areaIndex (0,4,7),true,(170881/500000)⟩⟩, .regular ⟨.polynomial 38,[13, 221, 198],⟨areaIndex (0,8,9),true,(147177/500000)⟩⟩,
   .regular ⟨.polynomial 24,[7, 208, 10],⟨areaIndex (2,3,8),true,(168021/500000)⟩⟩, .regular ⟨.polynomial 39,[39, 20, 42],⟨areaIndex (2,3,9),true,(242841/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,3,9),true,(242841/1000000)⟩, ⟨areaIndex (2,3,8),true,(168021/500000)⟩, ⟨areaIndex (0,8,9),true,(147177/500000)⟩,
   ⟨areaIndex (0,4,7),true,(170881/500000)⟩, ⟨areaIndex (0,2,9),false,(341397/500000)⟩, ⟨areaIndex (0,2,3),true,(747911/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(254213/1000000)⟩, ⟨areaIndex (1,7,8),true,(12563/125000)⟩, ⟨areaIndex (3,5,8),true,(7371/62500)⟩,
   ⟨areaIndex (2,3,7),true,(4111/31250)⟩, ⟨areaIndex (4,8,9),true,(147057/500000)⟩, ⟨areaIndex (4,7,8),true,(99839/1000000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 46,[213, 210, 11],⟨areaIndex (2,4,8),true,(285839/1000000)⟩⟩, .regular ⟨.polynomial 47,[40, 22, 11],⟨areaIndex (2,4,9),true,(71453/250000)⟩⟩,
   .regular ⟨.polynomial 26,[212, 17, 203],⟨areaIndex (2,8,9),true,(372571/1000000)⟩⟩, .regular ⟨.polynomial 50,[34, 15, 205],⟨areaIndex (3,5,8),false,(156019/500000)⟩⟩,
   .regular ⟨.polynomial 57,[24],⟨areaIndex (1,2,5),true,(128947/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,0,2, true⟩,[202, 4, 18, 19, 202],⟨areaIndex (0,2,8),false,(462169/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,3,9, true⟩,[203, 5, 19, 20, 32, 6, 212],⟨areaIndex (3,8,9),true,(158019/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,0,9, true⟩,[202, 0, 9, 236, 202],⟨areaIndex (0,8,9),false,(378099/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,1,3, true⟩,[203, 1, 10, 237, 208, 26],⟨areaIndex (1,3,8),false,(207383/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,2,3, true⟩,[204, 2, 11, 238, 207, 9],⟨areaIndex (2,3,8),false,(5351/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,2,4, true⟩,[205, 3, 12, 239, 207, 27, 8],⟨areaIndex (2,4,8),false,(14663/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,2,9, true⟩,[206, 4, 13, 240, 15, 204],⟨areaIndex (2,8,9),false,(531643/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,8,9),false,(531643/1000000)⟩, ⟨areaIndex (2,4,8),false,(14663/40000)⟩, ⟨areaIndex (2,3,8),false,(5351/12500)⟩,
   ⟨areaIndex (1,3,8),false,(207383/500000)⟩, ⟨areaIndex (0,8,9),false,(378099/1000000)⟩, ⟨areaIndex (3,8,9),true,(158019/500000)⟩,
   ⟨areaIndex (0,2,8),false,(462169/1000000)⟩, ⟨areaIndex (1,2,5),true,(128947/1000000)⟩, ⟨areaIndex (3,5,8),false,(156019/500000)⟩,
   ⟨areaIndex (2,8,9),true,(372571/1000000)⟩, ⟨areaIndex (2,4,9),true,(71453/250000)⟩, ⟨areaIndex (2,4,8),true,(285839/1000000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,3), 8,3,9, false⟩,[207, 5, 14, 241, 207],⟨areaIndex (3,8,9),false,(399783/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,4,9, false⟩,[208, 6, 15, 242, 207, 219],⟨areaIndex (4,8,9),false,(5153/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[208, 20, 238, 17, 252, 33, 236],⟨areaIndex (1,2,7),true,(97331/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,3,8, true⟩,[7, 216, 239, 31, 244, 2],⟨areaIndex (3,7,8),false,(180241/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,3,9, true⟩,[8, 217, 240, 32, 42, 9],⟨areaIndex (3,7,9),true,(126293/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[8, 29, 24, 237, 239, 17, 14],⟨areaIndex (2,7,9),true,(95997/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,3,9, false⟩,[8, 30, 228, 27, 211, 5],⟨areaIndex (3,7,9),false,(357879/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,5, true⟩,[8, 30, 229, 232, 179, 227, 15],⟨areaIndex (3,5,7),false,(502359/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,3, true⟩,[8, 221, 2, 230, 25, 249, 46],⟨areaIndex (0,3,7),true,(315647/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,8, false⟩,[9, 222, 3, 231, 22, 14],⟨areaIndex (3,7,8),true,(114067/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,4,8, false⟩,[10, 223, 4, 232, 21, 32],⟨areaIndex (4,7,8),true,(2029/20000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[3, 225, 1, 31, 43, 18, 8],⟨areaIndex (1,2,8),true,(55181/500000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(55181/500000)⟩, ⟨areaIndex (4,7,8),true,(2029/20000)⟩, ⟨areaIndex (3,7,8),true,(114067/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(315647/1000000)⟩, ⟨areaIndex (3,5,7),false,(502359/1000000)⟩, ⟨areaIndex (3,7,9),false,(357879/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(95997/500000)⟩, ⟨areaIndex (3,7,9),true,(126293/500000)⟩, ⟨areaIndex (3,7,8),false,(180241/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(97331/1000000)⟩, ⟨areaIndex (4,8,9),false,(5153/12500)⟩, ⟨areaIndex (3,8,9),false,(399783/1000000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 0,[40, 31],⟨areaIndex (0,1,3),true,(178927/250000)⟩⟩, .regular ⟨.polynomial 1,[3, 226],⟨areaIndex (0,3,9),true,(713917/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[40, 255, 27],⟨areaIndex (0,2,3),true,(752997/1000000)⟩⟩, .regular ⟨.polynomial 52,[41, 40, 26],⟨areaIndex (0,2,4),true,(743363/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[248, 35, 6],⟨areaIndex (1,3,8),true,(307571/1000000)⟩⟩, .regular ⟨.polynomial 32,[38, 239, 7],⟨areaIndex (2,3,8),true,(338619/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[243, 240, 7],⟨areaIndex (2,4,8),true,(5749/20000)⟩⟩, .regular ⟨.polynomial 33,[241, 13, 232],⟨areaIndex (2,8,9),true,(188997/500000)⟩⟩,
   .regular ⟨.polynomial 59,[270, 259, 268, 4, 231],⟨areaIndex (0,2,5),true,(46543/500000)⟩⟩, .regular ⟨.polynomial 5,[271, 33, 6, 255, 37],⟨areaIndex (1,2,3),true,(67819/500000)⟩⟩,
   .regular ⟨.polynomial 7,[9, 34, 8, 0, 232],⟨areaIndex (1,3,9),true,(4702/15625)⟩⟩, .regular ⟨.polynomial 54,[5, 241, 35, 242, 22],⟨areaIndex (2,3,4),true,(67631/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(67631/500000)⟩, ⟨areaIndex (1,3,9),true,(4702/15625)⟩, ⟨areaIndex (1,2,3),true,(67819/500000)⟩,
   ⟨areaIndex (0,2,5),true,(46543/500000)⟩, ⟨areaIndex (2,8,9),true,(188997/500000)⟩, ⟨areaIndex (2,4,8),true,(5749/20000)⟩,
   ⟨areaIndex (2,3,8),true,(338619/1000000)⟩, ⟨areaIndex (1,3,8),true,(307571/1000000)⟩, ⟨areaIndex (0,2,4),true,(743363/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(752997/1000000)⟩, ⟨areaIndex (0,3,9),true,(713917/1000000)⟩, ⟨areaIndex (0,1,3),true,(178927/250000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 11,[15, 237, 260, 14, 17],⟨areaIndex (0,7,8),true,(111667/1000000)⟩⟩, .regular ⟨.polynomial 13,[46, 238, 247, 20, 21],⟨areaIndex (2,7,9),true,(39641/200000)⟩⟩,
   .regular ⟨.polynomial 42,[267, 6, 40, 8, 25],⟨areaIndex (0,2,8),true,(337251/1000000)⟩⟩, .regular ⟨.polynomial 34,[268, 49, 41, 246, 26],⟨areaIndex (0,4,8),true,(136893/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[9, 33, 8, 247, 30],⟨areaIndex (4,8,9),true,(147167/500000)⟩⟩, .regular ⟨.polynomial 35,[11, 242, 251, 34, 29],⟨areaIndex (3,7,8),true,(57259/500000)⟩⟩,
   .regular ⟨.polynomial 43,[11, 243, 252, 1, 30],⟨areaIndex (4,7,8),true,(101771/1000000)⟩⟩, .regular ⟨.polynomial 61,[17, 244, 267, 36, 35],⟨areaIndex (3,7,9),true,(50667/200000)⟩⟩,
   .regular ⟨.polynomial 16,[13, 18, 12, 276, 42, 273, 242],⟨areaIndex (4,8,9),true,(60009/200000)⟩⟩, .regular ⟨.polynomial 49,[252, 7, 38, 258, 251, 255, 31],⟨areaIndex (2,3,7),true,(4281/31250)⟩⟩,
   .regular ⟨.polynomial 62,[266, 14, 2, 22, 11, 256, 36],⟨areaIndex (1,7,9),true,(106403/500000)⟩⟩, .regular ⟨.polynomial 55,[261, 276, 274, 17, 14, 254, 244],⟨areaIndex (3,5,8),true,(118753/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(118753/1000000)⟩, ⟨areaIndex (1,7,9),true,(106403/500000)⟩, ⟨areaIndex (2,3,7),true,(4281/31250)⟩,
   ⟨areaIndex (4,8,9),true,(60009/200000)⟩, ⟨areaIndex (3,7,9),true,(50667/200000)⟩, ⟨areaIndex (4,7,8),true,(101771/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(57259/500000)⟩, ⟨areaIndex (4,8,9),true,(147167/500000)⟩, ⟨areaIndex (0,4,8),true,(136893/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(337251/1000000)⟩, ⟨areaIndex (2,7,9),true,(39641/200000)⟩, ⟨areaIndex (0,7,8),true,(111667/1000000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 36,[286, 6, 14, 11, 23, 258, 246],⟨areaIndex (1,7,8),true,(51347/500000)⟩⟩, .regular ⟨.polynomial 63,[24, 250, 20, 273, 278, 2, 30],⟨areaIndex (0,1,8),true,(160607/500000)⟩⟩,
   .regular ⟨.polynomial 37,[23, 251, 20, 274, 279, 12, 44],⟨areaIndex (3,7,9),true,(32443/125000)⟩⟩, .regular ⟨.polynomial 45,[249, 25, 244],⟨areaIndex (0,2,9),false,(169937/250000)⟩⟩,
   .regular ⟨.polynomial 64,[13, 44, 20],⟨areaIndex (0,2,9),true,(168573/500000)⟩⟩, .regular ⟨.polynomial 65,[282, 16, 11],⟨areaIndex (0,3,7),true,(63837/200000)⟩⟩,
   .regular ⟨.polynomial 38,[17, 278, 255],⟨areaIndex (0,8,9),true,(297667/1000000)⟩⟩, .regular ⟨.polynomial 66,[275, 6, 13],⟨areaIndex (1,3,8),true,(77553/250000)⟩⟩,
   .regular ⟨.polynomial 24,[10, 266, 14],⟨areaIndex (2,3,8),true,(34451/100000)⟩⟩, .regular ⟨.polynomial 39,[47, 25, 50],⟨areaIndex (2,3,9),true,(8311/31250)⟩⟩,
   .regular ⟨.polynomial 46,[271, 268, 15],⟨areaIndex (2,4,8),true,(287771/1000000)⟩⟩, .regular ⟨.polynomial 47,[48, 27, 14],⟨areaIndex (2,4,9),true,(38933/125000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(38933/125000)⟩, ⟨areaIndex (2,4,8),true,(287771/1000000)⟩, ⟨areaIndex (2,3,9),true,(8311/31250)⟩,
   ⟨areaIndex (2,3,8),true,(34451/100000)⟩, ⟨areaIndex (1,3,8),true,(77553/250000)⟩, ⟨areaIndex (0,8,9),true,(297667/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(63837/200000)⟩, ⟨areaIndex (0,2,9),true,(168573/500000)⟩, ⟨areaIndex (0,2,9),false,(169937/250000)⟩,
   ⟨areaIndex (3,7,9),true,(32443/125000)⟩, ⟨areaIndex (0,1,8),true,(160607/500000)⟩, ⟨areaIndex (1,7,8),true,(51347/500000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 26,[270, 22, 261],⟨areaIndex (2,8,9),true,(76841/200000)⟩⟩, .regular ⟨.polynomial 50,[41, 19, 263],⟨areaIndex (3,5,8),false,(294841/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[28],⟨areaIndex (1,2,5),true,(67819/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,0,9, true⟩,[261, 6, 292, 24, 10, 258],⟨areaIndex (0,8,9),false,(369349/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,0,2, true⟩,[261, 5, 24, 25, 261],⟨areaIndex (0,2,8),false,(456913/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,3,9, true⟩,[262, 6, 25, 26, 39, 7, 271],⟨areaIndex (3,8,9),true,(16127/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[261, 15, 290, 12, 304, 32, 288],⟨areaIndex (1,2,7),true,(98037/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,1,3, true⟩,[262, 1, 12, 296, 267, 32],⟨areaIndex (1,3,8),false,(407931/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,2,3, true⟩,[263, 2, 13, 297, 266, 10],⟨areaIndex (2,3,8),false,(84313/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,2,4, true⟩,[264, 3, 14, 298, 266, 33, 9],⟨areaIndex (2,4,8),false,(44511/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,2,9, true⟩,[265, 4, 15, 299, 18, 263],⟨areaIndex (2,8,9),false,(105863/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,3,9, false⟩,[266, 5, 16, 300, 266],⟨areaIndex (3,8,9),false,(39647/100000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (3,8,9),false,(39647/100000)⟩, ⟨areaIndex (2,8,9),false,(105863/200000)⟩, ⟨areaIndex (2,4,8),false,(44511/125000)⟩,
   ⟨areaIndex (2,3,8),false,(84313/200000)⟩, ⟨areaIndex (1,3,8),false,(407931/1000000)⟩, ⟨areaIndex (1,2,7),true,(98037/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(16127/50000)⟩, ⟨areaIndex (0,2,8),false,(456913/1000000)⟩, ⟨areaIndex (0,8,9),false,(369349/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(67819/500000)⟩, ⟨areaIndex (3,5,8),false,(294841/1000000)⟩, ⟨areaIndex (2,8,9),true,(76841/200000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,3), 8,4,9, false⟩,[267, 6, 17, 301, 266, 278],⟨areaIndex (4,8,9),false,(25509/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,3,8, true⟩,[9, 274, 297, 36, 302, 1],⟨areaIndex (3,7,8),false,(43349/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,3,9, true⟩,[10, 275, 298, 37, 48, 8],⟨areaIndex (3,7,9),true,(130487/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[7, 33, 26, 295, 297, 17, 14],⟨areaIndex (2,7,9),true,(12683/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,3, true⟩,[7, 34, 286, 30, 42, 8],⟨areaIndex (1,3,7),false,(170279/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,2,4, true⟩,[8, 35, 287, 31, 41, 7],⟨areaIndex (2,4,7),false,(75481/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,3,9, false⟩,[9, 36, 288, 32, 271, 6],⟨areaIndex (3,7,9),false,(176737/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,5, true⟩,[9, 36, 289, 292, 239, 287, 17],⟨areaIndex (3,5,7),false,(485951/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,8, false⟩,[9, 281, 4, 290, 23, 14],⟨areaIndex (3,7,8),true,(117199/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,4,8, false⟩,[10, 282, 5, 291, 22, 36],⟨areaIndex (4,7,8),true,(51639/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[2, 284, 1, 34, 48, 19, 15],⟨areaIndex (1,2,8),true,(114301/1000000)⟩⟩, .regular ⟨.polynomial 1,[2, 284],⟨areaIndex (0,3,9),true,(717049/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(717049/1000000)⟩, ⟨areaIndex (1,2,8),true,(114301/1000000)⟩, ⟨areaIndex (4,7,8),true,(51639/500000)⟩,
   ⟨areaIndex (3,7,8),true,(117199/1000000)⟩, ⟨areaIndex (3,5,7),false,(485951/1000000)⟩, ⟨areaIndex (3,7,9),false,(176737/500000)⟩,
   ⟨areaIndex (2,4,7),false,(75481/500000)⟩, ⟨areaIndex (1,3,7),false,(170279/1000000)⟩, ⟨areaIndex (2,7,9),true,(12683/62500)⟩,
   ⟨areaIndex (3,7,9),true,(130487/500000)⟩, ⟨areaIndex (3,7,8),false,(43349/250000)⟩, ⟨areaIndex (4,8,9),false,(25509/62500)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 67,[34, 313, 28],⟨areaIndex (0,1,3),true,(362213/500000)⟩⟩, .regular ⟨.polynomial 51,[46, 314, 28],⟨areaIndex (0,2,3),true,(774761/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[47, 46, 27],⟨areaIndex (0,2,4),true,(152383/200000)⟩⟩, .regular ⟨.polynomial 68,[316, 50, 6],⟨areaIndex (0,3,7),true,(160933/500000)⟩⟩,
   .regular ⟨.polynomial 32,[42, 298, 7],⟨areaIndex (2,3,8),true,(347191/1000000)⟩⟩, .regular ⟨.polynomial 41,[302, 299, 7],⟨areaIndex (2,4,8),true,(144639/500000)⟩⟩,
   .regular ⟨.polynomial 33,[300, 14, 291],⟨areaIndex (2,8,9),true,(6077/15625)⟩⟩, .regular ⟨.polynomial 59,[329, 318, 327, 4, 290],⟨areaIndex (0,2,5),true,(95151/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[330, 34, 6, 314, 40],⟨areaIndex (1,2,3),true,(28477/200000)⟩⟩, .regular ⟨.polynomial 7,[8, 35, 9, 0, 291],⟨areaIndex (1,3,9),true,(1311/4000)⟩⟩,
   .regular ⟨.polynomial 54,[5, 300, 36, 301, 22],⟨areaIndex (2,3,4),true,(5753/40000)⟩⟩, .regular ⟨.polynomial 11,[7, 296, 319, 14, 16],⟨areaIndex (0,7,8),true,(115519/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(115519/1000000)⟩, ⟨areaIndex (2,3,4),true,(5753/40000)⟩, ⟨areaIndex (1,3,9),true,(1311/4000)⟩,
   ⟨areaIndex (1,2,3),true,(28477/200000)⟩, ⟨areaIndex (0,2,5),true,(95151/1000000)⟩, ⟨areaIndex (2,8,9),true,(6077/15625)⟩,
   ⟨areaIndex (2,4,8),true,(144639/500000)⟩, ⟨areaIndex (2,3,8),true,(347191/1000000)⟩, ⟨areaIndex (0,3,7),true,(160933/500000)⟩,
   ⟨areaIndex (0,2,4),true,(152383/200000)⟩, ⟨areaIndex (0,2,3),true,(774761/1000000)⟩, ⟨areaIndex (0,1,3),true,(362213/500000)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 13,[50, 297, 306, 21, 22],⟨areaIndex (2,7,9),true,(106723/500000)⟩⟩, .regular ⟨.polynomial 69,[58, 304, 326, 7, 28],⟨areaIndex (0,4,8),true,(17277/125000)⟩⟩,
   .regular ⟨.polynomial 42,[327, 7, 43, 9, 26],⟨areaIndex (0,2,8),true,(351899/1000000)⟩⟩, .regular ⟨.polynomial 70,[1, 8, 44, 9, 34],⟨areaIndex (4,8,9),true,(306107/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[329, 0, 45, 307, 28],⟨areaIndex (0,4,8),true,(141627/1000000)⟩⟩, .regular ⟨.polynomial 60,[11, 35, 10, 308, 32],⟨areaIndex (4,8,9),true,(307127/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[13, 303, 312, 36, 31],⟨areaIndex (3,7,8),true,(11767/100000)⟩⟩, .regular ⟨.polynomial 43,[13, 304, 313, 1, 32],⟨areaIndex (4,7,8),true,(104787/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[20, 305, 328, 38, 40],⟨areaIndex (3,7,9),true,(130881/500000)⟩⟩, .regular ⟨.polynomial 49,[312, 8, 39, 318, 311, 315, 32],⟨areaIndex (2,3,7),true,(143321/1000000)⟩⟩,
   .regular ⟨.polynomial 71,[21, 316, 326, 7, 18, 23, 37],⟨areaIndex (0,1,7),true,(324713/1000000)⟩⟩, .regular ⟨.polynomial 62,[327, 16, 2, 24, 13, 317, 38],⟨areaIndex (1,7,9),true,(57269/250000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(57269/250000)⟩, ⟨areaIndex (0,1,7),true,(324713/1000000)⟩, ⟨areaIndex (2,3,7),true,(143321/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(130881/500000)⟩, ⟨areaIndex (4,7,8),true,(104787/1000000)⟩, ⟨areaIndex (3,7,8),true,(11767/100000)⟩,
   ⟨areaIndex (4,8,9),true,(307127/1000000)⟩, ⟨areaIndex (0,4,8),true,(141627/1000000)⟩, ⟨areaIndex (4,8,9),true,(306107/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(351899/1000000)⟩, ⟨areaIndex (0,4,8),true,(17277/125000)⟩, ⟨areaIndex (2,7,9),true,(106723/500000)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 55,[322, 337, 335, 19, 16, 315, 305],⟨areaIndex (3,5,8),true,(959/8000)⟩⟩, .regular ⟨.polynomial 72,[51, 8, 25, 19, 56, 316, 307],⟨areaIndex (4,8,9),true,(76847/250000)⟩⟩,
   .regular ⟨.polynomial 36,[348, 7, 17, 14, 25, 320, 308],⟨areaIndex (1,7,8),true,(105369/1000000)⟩⟩, .regular ⟨.polynomial 37,[25, 312, 22, 335, 340, 14, 46],⟨areaIndex (3,7,9),true,(135903/500000)⟩⟩,
   .regular ⟨.polynomial 56,[25, 313, 22, 336, 11, 15, 47],⟨areaIndex (4,7,9),true,(7003/25000)⟩⟩, .regular ⟨.polynomial 44,[14, 342, 24],⟨areaIndex (0,2,3),true,(79209/100000)⟩⟩,
   .regular ⟨.polynomial 45,[312, 30, 307],⟨areaIndex (0,2,9),false,(84577/125000)⟩⟩, .regular ⟨.polynomial 64,[16, 51, 24],⟨areaIndex (0,2,9),true,(185739/500000)⟩⟩,
   .regular ⟨.polynomial 65,[345, 20, 13],⟨areaIndex (0,3,7),true,(326189/1000000)⟩⟩, .regular ⟨.polynomial 38,[21, 341, 318],⟨areaIndex (0,8,9),true,(301519/1000000)⟩⟩,
   .regular ⟨.polynomial 73,[41, 10, 6],⟨areaIndex (1,3,9),true,(330603/1000000)⟩⟩, .regular ⟨.polynomial 24,[13, 329, 16],⟨areaIndex (2,3,8),true,(353991/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(353991/1000000)⟩, ⟨areaIndex (1,3,9),true,(330603/1000000)⟩, ⟨areaIndex (0,8,9),true,(301519/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(326189/1000000)⟩, ⟨areaIndex (0,2,9),true,(185739/500000)⟩, ⟨areaIndex (0,2,9),false,(84577/125000)⟩,
   ⟨areaIndex (0,2,3),true,(79209/100000)⟩, ⟨areaIndex (4,7,9),true,(7003/25000)⟩, ⟨areaIndex (3,7,9),true,(135903/500000)⟩,
   ⟨areaIndex (1,7,8),true,(105369/1000000)⟩, ⟨areaIndex (4,8,9),true,(76847/250000)⟩, ⟨areaIndex (3,5,8),true,(959/8000)⟩] ++ state24

theorem steps25_checked : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 39,[51, 29, 54],⟨areaIndex (2,3,9),true,(289903/1000000)⟩⟩, .regular ⟨.polynomial 46,[334, 331, 17],⟨areaIndex (2,4,8),true,(290787/1000000)⟩⟩,
   .regular ⟨.polynomial 74,[44, 25, 9],⟨areaIndex (2,4,9),true,(85651/250000)⟩⟩, .regular ⟨.polynomial 26,[333, 26, 324],⟨areaIndex (2,8,9),true,(199723/500000)⟩⟩,
   .regular ⟨.polynomial 50,[44, 21, 326],⟨areaIndex (3,5,8),false,(275281/1000000)⟩⟩, .regular ⟨.polynomial 57,[32],⟨areaIndex (1,2,5),true,(28477/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,0,9, true⟩,[324, 6, 355, 27, 10, 321],⟨areaIndex (0,8,9),false,(357501/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,0,2, true⟩,[324, 5, 26, 28, 324],⟨areaIndex (0,2,8),false,(449163/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,3,9, true⟩,[325, 6, 27, 29, 44, 7, 334],⟨areaIndex (3,8,9),true,(165237/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[324, 17, 353, 12, 367, 36, 351],⟨areaIndex (1,2,7),true,(49417/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,1,3, true⟩,[325, 1, 12, 359, 330, 11],⟨areaIndex (1,3,8),false,(100029/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,2,3, true⟩,[326, 2, 13, 360, 329, 10],⟨areaIndex (2,3,8),false,(207167/500000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(207167/500000)⟩, ⟨areaIndex (1,3,8),false,(100029/250000)⟩, ⟨areaIndex (1,2,7),true,(49417/500000)⟩,
   ⟨areaIndex (3,8,9),true,(165237/500000)⟩, ⟨areaIndex (0,2,8),false,(449163/1000000)⟩, ⟨areaIndex (0,8,9),false,(357501/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(28477/200000)⟩, ⟨areaIndex (3,5,8),false,(275281/1000000)⟩, ⟨areaIndex (2,8,9),true,(199723/500000)⟩,
   ⟨areaIndex (2,4,9),true,(85651/250000)⟩, ⟨areaIndex (2,4,8),true,(290787/1000000)⟩, ⟨areaIndex (2,3,9),true,(289903/1000000)⟩] ++ state25

theorem steps26_checked : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,3), 8,2,4, true⟩,[327, 3, 14, 361, 329, 37, 9],⟨areaIndex (2,4,8),false,(344153/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,2,9, true⟩,[328, 4, 15, 362, 18, 326],⟨areaIndex (2,8,9),false,(105369/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,3,9, false⟩,[329, 5, 16, 363, 329],⟨areaIndex (3,8,9),false,(196309/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,4,9, false⟩,[330, 6, 17, 364, 329, 341],⟨areaIndex (4,8,9),false,(201691/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,0,9, true⟩,[9, 337, 360, 40, 9],⟨areaIndex (0,7,9),false,(74491/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,3,8, true⟩,[10, 338, 361, 41, 366, 2],⟨areaIndex (3,7,8),false,(32831/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,3,9, true⟩,[11, 339, 362, 42, 54, 9],⟨areaIndex (3,7,9),true,(272501/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[8, 36, 28, 359, 361, 18, 15],⟨areaIndex (2,7,9),true,(216081/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,3, true⟩,[8, 37, 350, 34, 47, 9],⟨areaIndex (1,3,7),false,(156239/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,2,4, true⟩,[9, 38, 351, 35, 46, 8],⟨areaIndex (2,4,7),false,(27377/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,3,9, false⟩,[10, 39, 352, 36, 335, 7],⟨areaIndex (3,7,9),false,(348189/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,5, true⟩,[10, 39, 353, 356, 303, 351, 18],⟨areaIndex (3,5,7),false,(466063/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(466063/1000000)⟩, ⟨areaIndex (3,7,9),false,(348189/1000000)⟩, ⟨areaIndex (2,4,7),false,(27377/200000)⟩,
   ⟨areaIndex (1,3,7),false,(156239/1000000)⟩, ⟨areaIndex (2,7,9),true,(216081/1000000)⟩, ⟨areaIndex (3,7,9),true,(272501/1000000)⟩,
   ⟨areaIndex (3,7,8),false,(32831/200000)⟩, ⟨areaIndex (0,7,9),false,(74491/500000)⟩, ⟨areaIndex (4,8,9),false,(201691/500000)⟩,
   ⟨areaIndex (3,8,9),false,(196309/500000)⟩, ⟨areaIndex (2,8,9),false,(105369/200000)⟩, ⟨areaIndex (2,4,8),false,(344153/1000000)⟩] ++ state26

theorem steps27_checked : replayFast facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,8), 7,0,3, true⟩,[10, 345, 4, 354, 30, 373, 60],⟨areaIndex (0,3,7),true,(326563/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,2,9, true⟩,[11, 346, 5, 355, 11],⟨areaIndex (2,7,9),false,(68169/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,8, false⟩,[12, 347, 6, 356, 26, 17],⟨areaIndex (3,7,8),true,(120823/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,4,8, false⟩,[13, 348, 7, 357, 25, 37],⟨areaIndex (4,7,8),true,(105591/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[4, 350, 1, 39, 55, 22, 18],⟨areaIndex (1,2,8),true,(59407/500000)⟩⟩, .regular ⟨.polynomial 75,[42, 4, 369],⟨areaIndex (0,1,3),true,(186069/250000)⟩⟩,
   .regular ⟨.polynomial 51,[51, 379, 30],⟨areaIndex (0,2,3),true,(79889/100000)⟩⟩, .regular ⟨.polynomial 52,[52, 50, 29],⟨areaIndex (0,2,4),true,(784313/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[381, 56, 5],⟨areaIndex (0,3,7),true,(164671/500000)⟩⟩, .regular ⟨.polynomial 2,[382, 35, 24],⟨areaIndex (0,3,9),true,(724993/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[48, 364, 7],⟨areaIndex (2,3,8),true,(44643/125000)⟩⟩, .regular ⟨.polynomial 41,[368, 365, 7],⟨areaIndex (2,4,8),true,(291591/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(291591/1000000)⟩, ⟨areaIndex (2,3,8),true,(44643/125000)⟩, ⟨areaIndex (0,3,9),true,(724993/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(164671/500000)⟩, ⟨areaIndex (0,2,4),true,(784313/1000000)⟩, ⟨areaIndex (0,2,3),true,(79889/100000)⟩,
   ⟨areaIndex (0,1,3),true,(186069/250000)⟩, ⟨areaIndex (1,2,8),true,(59407/500000)⟩, ⟨areaIndex (4,7,8),true,(105591/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(120823/1000000)⟩, ⟨areaIndex (2,7,9),false,(68169/200000)⟩, ⟨areaIndex (0,3,7),true,(326563/1000000)⟩] ++ state27

theorem steps28_checked : replayFast facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 33,[366, 16, 357],⟨areaIndex (2,8,9),true,(402081/1000000)⟩⟩, .regular ⟨.polynomial 5,[395, 36, 6, 379, 42],⟨areaIndex (1,2,3),true,(149653/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[8, 37, 4, 0, 356],⟨areaIndex (1,3,9),true,(180279/500000)⟩⟩, .regular ⟨.polynomial 54,[4, 365, 38, 366, 24],⟨areaIndex (2,3,4),true,(76633/500000)⟩⟩,
   .regular ⟨.polynomial 11,[7, 361, 384, 13, 17],⟨areaIndex (0,7,8),true,(120237/1000000)⟩⟩, .regular ⟨.polynomial 13,[55, 362, 371, 22, 23],⟨areaIndex (2,7,9),true,(117789/500000)⟩⟩,
   .regular ⟨.polynomial 69,[63, 369, 391, 6, 30],⟨areaIndex (0,4,8),true,(28887/200000)⟩⟩, .regular ⟨.polynomial 70,[0, 6, 45, 7, 35],⟨areaIndex (4,8,9),true,(325037/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[393, 0, 46, 371, 29],⟨areaIndex (0,4,8),true,(148413/1000000)⟩⟩, .regular ⟨.polynomial 35,[10, 366, 375, 36, 31],⟨areaIndex (3,7,8),true,(6069/50000)⟩⟩,
   .regular ⟨.polynomial 43,[10, 367, 376, 2, 32],⟨areaIndex (4,7,8),true,(6803/62500)⟩⟩, .regular ⟨.polynomial 61,[13, 368, 391, 38, 40],⟨areaIndex (3,7,9),true,(34321/125000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(34321/125000)⟩, ⟨areaIndex (4,7,8),true,(6803/62500)⟩, ⟨areaIndex (3,7,8),true,(6069/50000)⟩,
   ⟨areaIndex (0,4,8),true,(148413/1000000)⟩, ⟨areaIndex (4,8,9),true,(325037/1000000)⟩, ⟨areaIndex (0,4,8),true,(28887/200000)⟩,
   ⟨areaIndex (2,7,9),true,(117789/500000)⟩, ⟨areaIndex (0,7,8),true,(120237/1000000)⟩, ⟨areaIndex (2,3,4),true,(76633/500000)⟩,
   ⟨areaIndex (1,3,9),true,(180279/500000)⟩, ⟨areaIndex (1,2,3),true,(149653/1000000)⟩, ⟨areaIndex (2,8,9),true,(402081/1000000)⟩] ++ state28

theorem steps29_checked : replayFast facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 20,[397, 6, 50, 62, 14, 378, 33],⟨areaIndex (0,2,7),true,(168799/500000)⟩⟩, .regular ⟨.polynomial 49,[376, 7, 40, 382, 375, 379, 33],⟨areaIndex (2,3,7),true,(18993/125000)⟩⟩,
   .regular ⟨.polynomial 62,[390, 13, 2, 21, 11, 380, 38],⟨areaIndex (1,7,9),true,(124957/500000)⟩⟩, .regular ⟨.polynomial 36,[409, 5, 13, 10, 21, 381, 369],⟨areaIndex (1,7,8),true,(27381/250000)⟩⟩,
   .regular ⟨.polynomial 37,[21, 373, 17, 396, 401, 10, 29],⟨areaIndex (0,2,8),true,(185847/500000)⟩⟩, .regular ⟨.polynomial 37,[22, 374, 18, 397, 402, 11, 45],⟨areaIndex (3,7,9),true,(57627/200000)⟩⟩,
   .regular ⟨.polynomial 56,[22, 375, 18, 398, 9, 12, 46],⟨areaIndex (4,7,9),true,(300607/1000000)⟩⟩, .regular ⟨.polynomial 76,[373, 22, 5],⟨areaIndex (0,2,7),false,(418057/1000000)⟩⟩,
   .regular ⟨.polynomial 77,[0, 400, 30],⟨areaIndex (0,2,9),false,(332951/500000)⟩⟩, .regular ⟨.polynomial 78,[8, 40, 15],⟨areaIndex (0,2,9),true,(212097/500000)⟩⟩,
   .regular ⟨.polynomial 79,[13, 60, 14],⟨areaIndex (0,4,9),true,(774969/1000000)⟩⟩, .regular ⟨.polynomial 38,[18, 403, 380],⟨areaIndex (0,8,9),true,(306237/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(306237/1000000)⟩, ⟨areaIndex (0,4,9),true,(774969/1000000)⟩, ⟨areaIndex (0,2,9),true,(212097/500000)⟩,
   ⟨areaIndex (0,2,9),false,(332951/500000)⟩, ⟨areaIndex (0,2,7),false,(418057/1000000)⟩, ⟨areaIndex (4,7,9),true,(300607/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(57627/200000)⟩, ⟨areaIndex (0,2,8),true,(185847/500000)⟩, ⟨areaIndex (1,7,8),true,(27381/250000)⟩,
   ⟨areaIndex (1,7,9),true,(124957/500000)⟩, ⟨areaIndex (2,3,7),true,(18993/125000)⟩, ⟨areaIndex (0,2,7),true,(168799/500000)⟩] ++ state29

theorem steps30_checked : replayFast facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 73,[39, 9, 6],⟨areaIndex (1,3,9),true,(38181/100000)⟩⟩, .regular ⟨.polynomial 24,[49, 391, 15],⟨areaIndex (2,3,7),false,(99977/500000)⟩⟩,
   .regular ⟨.polynomial 24,[12, 392, 16],⟨areaIndex (2,3,8),true,(91581/250000)⟩⟩, .regular ⟨.polynomial 80,[1, 21, 9],⟨areaIndex (2,3,9),true,(323759/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[397, 394, 17],⟨areaIndex (2,4,8),true,(4607/15625)⟩⟩, .regular ⟨.polynomial 74,[43, 23, 10],⟨areaIndex (2,4,9),true,(3993/10000)⟩⟩,
   .regular ⟨.polynomial 26,[396, 24, 387],⟨areaIndex (2,8,9),true,(210789/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,0,9, true⟩,[385, 4, 416, 14, 9, 382],⟨areaIndex (0,8,9),false,(68251/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,0,2, true⟩,[385, 3, 23, 15, 385],⟨areaIndex (0,2,8),false,(109579/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,3,9, true⟩,[386, 4, 24, 16, 35, 5, 395],⟨areaIndex (3,8,9),true,(343221/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,4,9, true⟩,[387, 5, 25, 17, 11, 4],⟨areaIndex (4,8,9),true,(163207/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,1,3, true⟩,[386, 1, 11, 420, 391, 10],⟨areaIndex (1,3,8),false,(97197/250000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (1,3,8),false,(97197/250000)⟩, ⟨areaIndex (4,8,9),true,(163207/500000)⟩, ⟨areaIndex (3,8,9),true,(343221/1000000)⟩,
   ⟨areaIndex (0,2,8),false,(109579/250000)⟩, ⟨areaIndex (0,8,9),false,(68251/200000)⟩, ⟨areaIndex (2,8,9),true,(210789/500000)⟩,
   ⟨areaIndex (2,4,9),true,(3993/10000)⟩, ⟨areaIndex (2,4,8),true,(4607/15625)⟩, ⟨areaIndex (2,3,9),true,(323759/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(91581/250000)⟩, ⟨areaIndex (2,3,7),false,(99977/500000)⟩, ⟨areaIndex (1,3,9),true,(38181/100000)⟩] ++ state30

theorem steps31_checked : replayFast facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,3), 8,2,3, true⟩,[387, 2, 12, 421, 390, 8],⟨areaIndex (2,3,8),false,(404943/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,2,4, true⟩,[388, 3, 13, 422, 390, 33, 7],⟨areaIndex (2,4,8),false,(65527/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,2,9, true⟩,[389, 4, 14, 423, 17, 387],⟨areaIndex (2,8,9),false,(520473/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,3,9, false⟩,[390, 5, 15, 424, 390],⟨areaIndex (3,8,9),false,(3879/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,4,9, false⟩,[391, 6, 16, 425, 390, 402],⟨areaIndex (4,8,9),false,(397549/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,4,8, true⟩,[9, 398, 421, 36, 32, 0],⟨areaIndex (4,7,8),false,(140421/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[6, 32, 26, 418, 420, 14, 11],⟨areaIndex (2,7,9),true,(236603/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,3,9, false⟩,[6, 33, 409, 29, 392, 3],⟨areaIndex (3,7,9),false,(5326/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,4,8, false⟩,[7, 34, 410, 30, 15, 407],⟨areaIndex (4,7,8),true,(54869/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,0,8, false⟩,[7, 0, 411, 414, 12, 36],⟨areaIndex (0,7,8),false,(29471/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,8, true⟩,[8, 1, 412, 415, 9, 409],⟨areaIndex (3,7,8),false,(148657/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,8, true⟩,[8, 404, 4, 413, 30, 23],⟨areaIndex (0,7,8),true,(24227/200000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(24227/200000)⟩, ⟨areaIndex (3,7,8),false,(148657/1000000)⟩, ⟨areaIndex (0,7,8),false,(29471/200000)⟩,
   ⟨areaIndex (4,7,8),true,(54869/500000)⟩, ⟨areaIndex (3,7,9),false,(5326/15625)⟩, ⟨areaIndex (2,7,9),true,(236603/1000000)⟩,
   ⟨areaIndex (4,7,8),false,(140421/1000000)⟩, ⟨areaIndex (4,8,9),false,(397549/1000000)⟩, ⟨areaIndex (3,8,9),false,(3879/10000)⟩,
   ⟨areaIndex (2,8,9),false,(520473/1000000)⟩, ⟨areaIndex (2,4,8),false,(65527/200000)⟩, ⟨areaIndex (2,3,8),false,(404943/1000000)⟩] ++ state31

theorem steps32_checked : replayFast facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[9, 405, 5, 414, 44, 411, 410],⟨areaIndex (3,4,7),true,(12971/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,8, false⟩,[10, 406, 6, 415, 22, 15],⟨areaIndex (3,7,8),true,(1981/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,4,8, false⟩,[11, 407, 7, 416, 21, 15],⟨areaIndex (4,7,8),true,(111009/1000000)⟩⟩, .regular ⟨.polynomial 51,[34, 436, 24],⟨areaIndex (0,2,3),true,(415509/500000)⟩⟩,
   .regular ⟨.polynomial 68,[437, 4, 2],⟨areaIndex (0,3,7),true,(340919/1000000)⟩⟩, .regular ⟨.polynomial 2,[438, 29, 19],⟨areaIndex (0,3,9),true,(371229/500000)⟩⟩,
   .regular ⟨.polynomial 81,[45, 30, 19],⟨areaIndex (0,4,9),true,(97633/125000)⟩⟩, .regular ⟨.polynomial 31,[7, 435, 412],⟨areaIndex (0,8,9),true,(61427/200000)⟩⟩,
   .regular ⟨.polynomial 32,[42, 422, 6],⟨areaIndex (2,3,8),true,(23233/62500)⟩⟩, .regular ⟨.polynomial 41,[426, 423, 6],⟨areaIndex (2,4,8),true,(297009/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[424, 15, 415],⟨areaIndex (2,8,9),true,(422603/1000000)⟩⟩, .regular ⟨.polynomial 3,[7, 3, 37, 444, 410],⟨areaIndex (0,2,8),true,(599/1600)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(599/1600)⟩, ⟨areaIndex (2,8,9),true,(422603/1000000)⟩, ⟨areaIndex (2,4,8),true,(297009/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(23233/62500)⟩, ⟨areaIndex (0,8,9),true,(61427/200000)⟩, ⟨areaIndex (0,4,9),true,(97633/125000)⟩,
   ⟨areaIndex (0,3,9),true,(371229/500000)⟩, ⟨areaIndex (0,3,7),true,(340919/1000000)⟩, ⟨areaIndex (0,2,3),true,(415509/500000)⟩,
   ⟨areaIndex (4,7,8),true,(111009/1000000)⟩, ⟨areaIndex (3,7,8),true,(1981/15625)⟩, ⟨areaIndex (3,4,7),true,(12971/125000)⟩] ++ state32

theorem steps33_checked : replayFast facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 54,[3, 422, 32, 423, 20],⟨areaIndex (2,3,4),true,(20843/125000)⟩⟩, .regular ⟨.polynomial 11,[8, 418, 441, 11, 17],⟨areaIndex (0,7,8),true,(63803/500000)⟩⟩,
   .regular ⟨.polynomial 11,[9, 419, 442, 12, 16],⟨areaIndex (3,7,9),true,(14759/50000)⟩⟩, .regular ⟨.polynomial 82,[432, 13, 429, 14, 21],⟨areaIndex (2,3,7),true,(152693/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[0, 421, 430, 1, 17],⟨areaIndex (2,7,9),true,(280189/1000000)⟩⟩, .regular ⟨.polynomial 69,[5, 428, 450, 7, 28],⟨areaIndex (0,4,8),true,(154191/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[451, 7, 10, 9, 26],⟨areaIndex (0,2,8),true,(7913/20000)⟩⟩, .regular ⟨.polynomial 42,[452, 8, 11, 10, 34],⟨areaIndex (3,8,9),true,(350141/1000000)⟩⟩,
   .regular ⟨.polynomial 83,[2, 434, 6, 10, 35],⟨areaIndex (4,7,8),true,(119183/1000000)⟩⟩, .regular ⟨.polynomial 70,[3, 10, 13, 11, 36],⟨areaIndex (4,8,9),true,(178391/500000)⟩⟩,
   .regular ⟨.polynomial 84,[3, 427, 14, 436, 24],⟨areaIndex (2,8,9),true,(443547/1000000)⟩⟩, .regular ⟨.polynomial 34,[456, 1, 15, 434, 31],⟨areaIndex (0,4,8),true,(6367/40000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(6367/40000)⟩, ⟨areaIndex (2,8,9),true,(443547/1000000)⟩, ⟨areaIndex (4,8,9),true,(178391/500000)⟩,
   ⟨areaIndex (4,7,8),true,(119183/1000000)⟩, ⟨areaIndex (3,8,9),true,(350141/1000000)⟩, ⟨areaIndex (0,2,8),true,(7913/20000)⟩,
   ⟨areaIndex (0,4,8),true,(154191/1000000)⟩, ⟨areaIndex (2,7,9),true,(280189/1000000)⟩, ⟨areaIndex (2,3,7),true,(152693/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(14759/50000)⟩, ⟨areaIndex (0,7,8),true,(63803/500000)⟩, ⟨areaIndex (2,3,4),true,(20843/125000)⟩] ++ state33

theorem steps34_checked : replayFast facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 85,[0, 429, 16, 3, 31],⟨areaIndex (0,7,8),true,(129313/1000000)⟩⟩, .regular ⟨.polynomial 60,[15, 5, 2, 436, 36],⟨areaIndex (4,8,9),true,(358679/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[17, 431, 440, 6, 27],⟨areaIndex (2,8,9),true,(225801/500000)⟩⟩, .regular ⟨.polynomial 35,[18, 432, 441, 7, 36],⟨areaIndex (3,7,8),true,(64493/500000)⟩⟩,
   .regular ⟨.polynomial 15,[48, 2, 1, 438, 36],⟨areaIndex (2,4,9),true,(203821/500000)⟩⟩, .regular ⟨.polynomial 18,[462, 0, 21, 16, 23, 19, 430],⟨areaIndex (3,8,9),true,(175617/500000)⟩⟩,
   .regular ⟨.polynomial 86,[6, 13, 22, 447, 23, 444, 37],⟨areaIndex (0,2,7),true,(366751/1000000)⟩⟩, .regular ⟨.polynomial 49,[442, 14, 1, 448, 441, 445, 38],⟨areaIndex (2,3,7),true,(84733/500000)⟩⟩,
   .regular ⟨.polynomial 37,[28, 437, 23, 460, 465, 15, 36],⟨areaIndex (0,2,8),true,(202299/500000)⟩⟩, .regular ⟨.polynomial 44,[435, 0, 466],⟨areaIndex (2,3,8),false,(80349/200000)⟩⟩,
   .regular ⟨.polynomial 65,[467, 9, 6],⟨areaIndex (0,3,7),true,(351299/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,2,8, false⟩,[437, 3, 0, 4, 2, 1],⟨areaIndex (2,7,8),false,(743/8000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (2,7,8),false,(743/8000)⟩, ⟨areaIndex (0,3,7),true,(351299/1000000)⟩, ⟨areaIndex (2,3,8),false,(80349/200000)⟩,
   ⟨areaIndex (0,2,8),true,(202299/500000)⟩, ⟨areaIndex (2,3,7),true,(84733/500000)⟩, ⟨areaIndex (0,2,7),true,(366751/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(175617/500000)⟩, ⟨areaIndex (2,4,9),true,(203821/500000)⟩, ⟨areaIndex (3,7,8),true,(64493/500000)⟩,
   ⟨areaIndex (2,8,9),true,(225801/500000)⟩, ⟨areaIndex (4,8,9),true,(358679/1000000)⟩, ⟨areaIndex (0,7,8),true,(129313/1000000)⟩] ++ state34

theorem steps35_checked : replayFast facts clauses state34 steps35 = some state35 := by decide +kernel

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
  exact false_of_endpoints (l := 450) (u := 0)
    (index := areaIndex (2,7,8)) (low := (93/1000))
    (high := (743/8000)) hb36
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmmppmStage0
